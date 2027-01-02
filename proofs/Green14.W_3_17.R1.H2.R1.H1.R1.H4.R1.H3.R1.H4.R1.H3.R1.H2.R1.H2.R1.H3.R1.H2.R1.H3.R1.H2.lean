import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificates have 139860 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 124 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2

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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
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
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 139 s.2)) M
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
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 139 s.2)) M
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
-- names the most common cells. The last 11 indices also take four
-- more bits. Soundness of the case split holds for every cell.
def choices : Nat := 0x11384836291680814070707c14131000c0df6137c82032157ebde2423023b4e4210ec09ea067485dc70a7f3bc00278306c1cf1708cc4b0e86421e6108207c14f80a0583ce7758bdae126fb96002614b4d9aee7b0e5d00c158606ef414071e422752b85ae0490b1a03518a6de0d1248f5ccd9153e930321a374804f6d3f07ea26db793c3b7111540241c189808f3c11c9448723487c206722554dc2a9e59ec661b54348d5a264a0bd2f0b8f6ca639ac9c4329290d8cb438c0e6bf20b047436373b0c0b2342dd507738a70a64d64359704633274cecc2d1fdb0a96a10926a31e1a57c6162b250a8457ae8b85d3695cfc5958ad8e84432294987d50960ac544fae4b665612d578bb6212d60912f98cea5140aad2aad53accde97

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 117 i then Nat.add i (Nat.mul 11 (Nat.land (Nat.shiftRight a 8) 15)) else i
  Nat.land (Nat.shiftRight choices (Nat.mul j 9)) 511

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 117 (indexOf a) then 12 else 8)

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
    trail e [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState (140 - 5) 279 (0x440004100000000000000000000000000000000, 0x11002492012000000000000000000000000000) :=
  (br 103
(br 82
(br 123
(br 100
(k 7 11 0x6c0f8da28455e8d808093b0060e661e28833830cd22511b1fb370ec66244ec96a20146e9619e64e276332441fb230cc952e3652fa1481d6ef0767c52071a711070fd818d83107b9b81a17e3a0e1fb1ed1be2332034ba3e1441c6dc40cec290e20f52046e9fe22df03330b)
(br 104
(br 156
(k 7 9 0x374502202b689b584513434e404228fe89a1a088112efad034090ecdee5b44c236b97223268494876639144585f402a564ce2305f4b21a38974924f88842135b42efad05131fd29c4d110461da5949090b)
(k 7 13 0xb0d11f3816251cf0e1a118a405b400a1b075a66b211a4c231a926350f6f3b68d67d06e020b3eb78167d231b311c4c7269b816926121d8a8303e8076c3a367207b4dc2c3dc7d931252646da3e81a8a08835c4c23ec987b405839f5bc7d23313b))
(br 94
(br 68
(k 6 8 0xa21452c76ee28b144d0053e437053b04c0fed5a699d681ea2b311442e390e6f4770b8981e49ab6d)
(br 84
(k 6 8 0x8c4846520b83e889bc487b80b110e4ac393b11a16d63b81e09117d9f1f414beb081f98f804e452e20fbd)
(br 76
(k 7 11 0xf549a347404c18895ef0b8744d6415184143a1ee13ad342ef5c888b9110dd3261008f7a7c8374d32d441711050cc0b8d03c04b91f99b8ed6805ad07ccfec3e8fa47d21303d47f77a5f60d6537208c242e2635cf81f7a5eaee075812073580f4ff38bec881d61f30ba244c0f24cde8d71bd6d)
(k 5 8 0x8327990601017061a1de0fecbec11ad0fa1de876d03d40eb37d8887b8891d0b89c680f78dcb))))
(br 98
(br 76
(k 6 10 0x1313acdea2205ef39031ef07bc4414011b93ac611fd0dc4c223a13ac52220fe84474390782cd6078381823221fb91b4e46a7591a3e60886e3a5226ce0141c4c9c445f41fd08818b911bd31)
(br 156
(k 7 12 0x2d8e8ca3cb03d49ea5de04ccc3fb1101ea14858f780f68587a8e806224a41ea3a19a6a7a977835b19140f2e840d3583a1ea330c20607a8f6e5d686a1a8e80e5de1778266603b485de0de240ed23ef1da058fec660994844fdc1c4241e6172a098e2566f94845f59c5087a95a5cde889120eec892610745de67d91fd0680b1d110331)
(k 5 9 0x11149889229018fa220c3420d0302c445262360027203c1c0c03596733)))
(br 110
(br 76
(k 7 9 0xe21f1181d1fb03bc8fa1ae1c2e4c248442c0fe888e4141f32685c76b40f2286e71078374fb05d1222160e05b58961f9abbdc408aff81ede29fefa62149246b0a48d1a9e20d81b1fb7901cfade07836fa47320e83c6e6b038087ddb49836de8d7167)
(k 7 11 0x1486929158960e720dbe87d23498371102cac5202dacfa1580c1f147c038071f7d9911a5802056027205cac2c1c3385b58bf134a372961fc88be8d988bf5c9580b110d67d1f2b1b00c47df46ce52d0412858e37a1c40f52f3902a1ea22888781ed1a9c4442c1c0389a721a388d44a23117d8d))
(k 6 9 0x347c360f0e5b403663126e221047c1ca0b68411f1b2b06e05514121e490f52259644b38491fd1f43504ac89017121d6672f40b8941118d))))))
(br 179
(br 117
(br 98
(br 96
(k 6 10 0x2c81b0706ae83e4af0fb416af4f121019252314c7cb3321c29ea5693d47e34035303432b3020ee34972c82e0e1629964475d358cb887f66701e667b50feccf1b16068bde25195935)
(br 60
(k 7 11 0x6103061ab218c344b6a358e21ed0307b41f9dab88681f34c8f6ad4dcec17a8529e23a22d4e9e20f30fb8fbc0c498bca435949fb8d67de1acadf48c07b8479c7ee3ef0a456031f7b51b0bf2df8b2ae9c710f303fb2b1d8442c211c41dacfdc813887b4092915a98e20ac220e166b7d8d)
(k 6 9 0xa303d4565df1a03b1a763305f91f8d1d91a531d8798185cafd91b8e76235a164cc53a68cc221985c9ea5de538da1)))
(br 94
(br 81
(k 5 7 0xd61ee57a6ed44d02f5a38cdda9fd82e0b934990d0b590e299489495aa70fe84ff3f76d173b)
(k 7 12 0x2503a3f20f70d052332efb50e2118fcd95e1fd04977c688e370528e372101a37871afa42d1ba7fcc81983aebbc740d65ea5fa52eee2035355a4b02e1cade91ed3b0762b77411568202c7c0b8d0bd6b4ec565a83b23190a63ad69607b8774f361e60bbca456469d8193b0d83325a9899a73b0d2f41e71a3a389f420958d899592d4cc835e958683b190edad2cbd8d6d17))
(br 96
(br 149
(k 7 10 0x1d889021a5329c5a3b14ea63b2687982d2ed0b54d9c0c07ce783811586ac8479bbe9c6303b46c8aae6ca4c5e3408d381a1b19034711f9171f070576b00c242955e9c2e0f1a3587ec1917c8ffabee11071b23)
(br 135
(k 4 4 0x5a5a8af1b3f615e34575381)
(br 145
(k 7 9 0xfb071b06ef458fc83928ee0f30a444991747e45c0701e64c2467606a460e08c1c942eb8e1c4caec186ac926a54597e49919283423868fb43cc4f70353306cea62381f1f7b103e1f74a046ba0e4a3707c712b0db5)
(k 7 12 0x3f21981c5a0969c5d4c069980e169287b8095287680c463f31a29c5cec031f98245b6a0172fd07e669e951e22c0d3f70f75eb88034f500c4b4a0d2d6d02db51b02709169181e3445459287e62d0d3ed05c0605a4b1a048b6d6e42d2b88a4a37791476577d2329))))
(br 104
(k 6 11 0xda03e719a9826998670e1ab207f5b4ec0f527fa9c29571ac54661da68d61ad7e469092929cae2fccfd96482da6a4fdab45c3587b8ec0f94d118d)
(k 7 12 0xce418b068ec4eb0351c5e069f98fc84693046af4a20d9c1d369ac58b14cc1a4c34640d0134a1281e2c830d1f9234ec8301c8d5dac6d07b6348d2b0d706961ae94158c9ac34235563e06539d8587989605c68b80f3070c24ad60e4d29903fada07d8c9ad047c1298dae352c220f78fccd62c8db6a53192b350f7)))))
(br 119
(k 7 11 0x74a205347610ba1ee0ea26e0ac783fa110228e964c804c209151912c1fa1d8ac1de3883530fcf1c352c74068bd2ddc0d12c3dc4b12c3cf1d44169786c1a199047629876bdf7207b54d9cdc54e44cd29b41501258249b258ba5a88c041a131e1dca21afa0443438a38443f60bd43f6116ef1df1c6c711c564366c1fd3809191f90b26171b54b296b)
(br 113
(br 147
(br 151
(k 6 7 0x29cae2d2381a0f7845c471088351e6c0b40c7ee252847aa8fbe4686ce3a9586d4330ba95b5612309)
(br 156
(k 5 9 0x9b0c45d846301afa4d85826940ed6cab9a80f8879b635938c3e06dde31b655c072d71)
(br 171
(k 6 9 0x633f1b0667f060cda8163bbe816365bbdf53fc7c0f9f93613c182e114bc3accc80ed1b26dc65fc3ac81607f0618cdacbe8f81ef1914826d4d41b0f85c088f85df4590b43e3f2b52971)
(k 7 11 0x388596a6a8e252c908c25741fb07ed3d46eb0f984e34a0fdc5f3a580b0701826c2c1cc47c196f8a6d405816ba110707ca471033f26407354f94a4d85b1cc40fd8163ed14d087e4af36033f231b))))
(k 7 13 0x1ccc5405839659201e6c07158e80e964d8160902bd907bc1be8e80f80b1f999bb94d590d1366206e6cfc9603fa1d9908cd66d64bc1b66a4d89417721ab212838a8c91a0e8567d8e389047d8d02e638ebf203b1c02da0384eb6a87bbe81f7d03efa965964a6854ac6607c5e0101e6623f73e26a9c0701970339))
(br 111
(br 125
(br 151
(k 7 10 0x2e4cd4c0d0fe87ea5c9706d976a2c81fa973ef369d89a1f6dc9889701f74267720b574854c7ec2d69764370bdedde5a1b34edde0f8fbd2eb81f717dc9e9c15a8968682d6f139141f66cda94a2d2303f4a75314f144b0f31f5d07)
(k 7 9 0x7eaa503e1fa0fa9b89444eb509de9c370343da5a17ea39781ed2f0580b5329c7e60f69787eac8a70fd29c7f5be10894bc1d9c0f683f42c07e9d8c433531fb07d3e03f41f71a6c8541a3ede23025231ed2f070f3))
(k 5 7 0x69143bc10f6d780edf3080ece0fd8714751b9ab0b))
(br 115
(k 7 13 0x74a2291061aa61356a82531843de4d5a98e381a26cb82e309c4071d6417a38dc662a1b44ba682e22660208894310d2906e18de8887b86e2a0a4341ed7107c144cc360c3f1b7d03dc394d070a42e088220347d447fcfec119caf78930d811362d1d2c64184cc542c1fbaf)
(br 125
(br 110
(k 6 10 0x1d1880380a68fe8070fcd372403a886958023f301c07a52943db92a24707ec1f0995ef1f01070c43a0c66535f43418919321a3b8469b161d8a47b4bd2c2f104cf8a2f783ccce762b15)
(k 7 10 0x2f43f64d2643f6070d0fb1ac70daad1f4680d0fb83bcb42f06a6960b972a20fd81c8e1e611c3cd723de0798a89a0f987bc551a0680cb81a0683854834bc73b06e7e614a0ec7c9510a8675ea680e1fb510d2b))
(k 0 0 0x0)))))))
(br 151
(br 113
(br 147
(br 173
(k 7 12 0x62528c69729406cd8f78540e0cfc4b93d41a4de38fe4f25a07de946c1a8a983368b1a0fd46ac6418543f9b77062969b610b406969481da895356385de3b8c65c7e06188d417a98cb8fc542eb77b1c3fe1748f13ed14b77a958f824a8fd63eddb459b23)
(k 7 9 0x1887f360fc7f25a6cab81862199f81a4b8d00c9615234711c22b8d888d5ae094a465a08f162389c474a0e5a9e4a7a52dd5df1dd16115bf62069682f2d4703045b14ab892a110fd834b48d1f8441f0d479b29))
(k 6 12 0x5e80fdf0548b03ec8d1f9ad582a7ee45ef879296a06856442477269a41283d4da624db9068db2e8367c0d18cb819c8387e4f8fc94521fa245322104237386cc67c3197391fb))
(br 125
(br 111
(br 162
(k 6 9 0x1976a509dc628ea7b9b4ec169740dc76b788ae7c44dccb81ef07bee46c3f4c40b52c6732093065a1a5283ec331ed0753)
(k 7 13 0x1a5a1984a98664c8683da3fa0b436e43f44186cb94229a583de1a07b8189768455d711f1c46e7c450dcb8759b20663e6f15968dc1b71d7077a7a50d3f50332ed3ed057ae0d6f8fb4b4229dc7c366e0d831990db77915c4744b0b44222ae8f29eebda4b9fc845531f0fb07))
(br 120
(k 7 12 0xd187241f64c8319d96b88240b6258216ed884746d4d0d591733228c3df726238cb40fb0a6963f323a10b25ae2b07b58e76a22583c630de4a68320645ade264b194a191688502563b5117bc3f2c94d0d0713206c186236de41ac8360fdb51fb)
(k 6 9 0x681b8e0bc1d8387e3bb81a3b8371d441fb01a0f8e1784d0d970745e20a89371d640941f1c3eac1d838313b1fb03426b7883a563f63b834a75aa882b354d074b9f)))
(br 161
(k 7 13 0x3300d140f71eddf0ee06525100f70f9d94e4403456100f1c55e215ff292c4940c08eb144a58ce0d4c1b3f3244b6b56288a6447ec64894799922829af6f19bf32030d6ac7c6b8f7937160f8ceac061f61e26c3fa770f06c540f6878763f15d535cba0990f70fb5dd5519107)
(br 129
(br 111
(k 5 9 0x7c8d28b0703e453c5838f781fad383ef8128fdd88475888e43427708847e71fb2d29)
(br 115
(k 6 9 0x288251fb719921136a2d488a539b4668e0cd1f7c409034e8b0eb28c3de6a03f5acae1f64a18cae459f108cde21185d5c8a7ee1b296810eba7c907)
(br 110
(k 5 8 0x168b9111d8382d5ac3f62e0947ed24b4232e81eda751074b)
(br 119
(k 7 11 0x748a26d15a51c457108e3a6d198ee0ae5cd838331ed07e3db320f68da2b1fb57388af6ae31b40fd33088cb378d2a2e6c1f541bed70f79922838230fdcc86b1f4d81f07d5e32d08a7ee20bee3a0a8bc75c1c71e38612139c5e3ae3da5a8ea211c42b99b08e16e39d8ae22b88e31716a3cdbb87ec711129)
(k 7 11 0x790f6ec83daa235d84471edc907ec94b45c2d0551c8b26c3ec3db3223a9c0accc5ea82ea2469be5e2108b83de0aefc5899c701ed1ef35075b4a2c434e4a05c8ba72537d5c4d9fc87ec631ed47c907)))))
(k 7 13 0x451153bcc762590475a97a85ddcc2036d5664412c8208c254d1c0e3121ee0f7925122a12d60829289046b535c528c971ef6d28c976333095901fb88887bde81d088b5c722a8b88da45a58f79122a0f560481223a2474221ee168e3ae1c77d740d8483fc60a47dc51c292f9b0c20ed968e0bc51c2dd7d507df32c0e98c451ef234709159119)))))
(br 88
(br 200
(br 156
(br 117
(k 7 12 0x12f181ed21128d9420f6b681a28beabd3d44b4d9fd8257ed1bb49fa1dece0782d6418c3ec6c0d4571af5df8128bc4b58c0b45388609788177e8a12609144bc639812af1781ef3f24a1ed1b4eb0940925dfbc0938afb8690f72843f495fb44d868f9367f607eb381e0b59b905a726900f5157ed1154a5ed60877b58096be323)
(k 6 9 0xc2a726cb82a1fa078fa973e1143c451f434d2721ee096fabd2f0584509115a43c612c8473e1981dab9c1182d54a8491cd80915976b8f))
(k 7 14 0xb41ed234c7cd89f094b0d60b1ae3c7236259181e01ed2c28a1c83df4097140d4b9f6b1f3107cda330342a048e8090f1c87b8121b8b43e1a2696a600b698f9b1ac26064dde1213534b01f074ffe122d4c83a0ebe39b1c8120766c9b09991720eb9be36b8f0963319718fceac3f30b4640f70b130d59))
(br 193
(br 117
(br 104
(k 4 4 0x22131a29964098d6d)
(br 98
(k 6 8 0xd6591aed4068dd9ccc039aed46c2fd02d3466110443dc110227f61e0cc3bc0bd9096709446599b8d)
(k 7 10 0x1dac2a0791c0eb2333a847bc35c19d246da0f781ed536d06c3e0fa98371a96358d712220bc3c1ef45b59164eb00eda1da06dc8c9587b8690c8177eb6b250d80d08c1c6416b21288ca730998461e6075ac84f12309eb1666ce02c1c1b251ac16467f71a02a1b06838c86d0d02d7eb3fb8d6bb59b)))
(br 113
(k 7 12 0x681f26f6c341f17be85e26c35340d15071913611a591ea9b1f43be35a4450f98fa568b2f0f20c2d1f0248c18cf92e560f8136a232d5b4b54d9b1b06c8a7d11765aa079c584b088388e7c099701d60f31507f6470eb771bbc5aa7119b8d00f927d05affed9090d6b)
(k 6 9 0x2d41785cb40fb0f83a580e05a0e4ec6b500ee60441c7d16340a89a1a56135f40dbc8da5306cc47d1a0e967246805dacb42b87aa2c1d2c3c0f11afa2894e2b4d074b399f)))
(br 207
(br 117
(br 96
(k 7 11 0xd219359281636129061ab208a1f6128d86d6b0591a7c88a3582c8c7c230164742448759fd8114940ed074f90fb08a6d6b0591b3816b31a2c80e0d23c94071b95e4b1ea7103e46cfec0d835ad5e07ca759b48b4d67b5)
(k 7 11 0xc21d11e2a0fe93ac8e3de9fa23daddc35929f4a723cd6af2eda5a8d626cb81ed3fb3387ec68880d590346e111778559c8d97331b441629b85e3901e60ed71a0e20ed63600f3fb8d0db387e9581ed5c8377e2fc8e0e3e820b58c12b58dc681203834098fdbf20d1c178480f8b0723534b))
(br 113
(k 7 12 0x3dc9a1a07b81a8b4b19978a72bb48465e07c460e96038bc4f91ad48ad31a0fd83e8d07370f0dc450198e93604e39b5983031dfcdacda868c8223301d31070541a33361627a9e516012fd73e3e9580b7d3896adb36361c7241b16be8362327de48a1208c24e2171a25a6cfa0c9f4249b0b0d6b)
(k 7 11 0xc22a160fd8d1161f524243c44848228907190e4611c8ea9a580b8d00e3eb503da0e2d4b1361ed0f839b825238f2aec607da46f6a4d844568b1a1e0a84a5e12915a41a0361afa13d5e41a609b4310f51ed074b0fad256721ee1dc621e57958443589a0e32af06f9251848231ed22c947bc8b7d0f0f20e934623da0d07394b9f)))
(k 6 9 0xd36a2609c7cd8132b02d33da898776b8f9b1b1a49ea0fd8250da7a83bc8d2098387ee2c191ed4b0272e01d2e7c7d05872564b2881b0589b687b80b8f9b8d))))
(br 95
(br 200
(br 156
(k 7 11 0x964ce22f0d23a729f03c3e979c82eac0b185ae3c1ac978c17928d8424507d8692d1d0d2720f90342c388e96c7edf80d4507b46c349c83e49412869b6bf712d4eb025e30346e940b7103db260d23dc4b6e4e32313)
(br 171
(k 7 13 0x1cbe8840c89cc87b4ec168644c7d05a8a991e393102c0b6b590fcc130916d3b338c444ac66164488fa7f8b25da262cc7cda7c80cc2c7e626a63123c26b27ea073221583da6626a61c8320cb89321f9b8d7785a3da26760e63cc42d23c2d647402c5a2638817568f5ed4eb00b1685a9d626a6311d87691e03da32713b13b929)
(k 6 8 0x445e0b64ce2268f23c71d39c6713b132924c2d1f9b8a586b579881307e6d3e4134d8e82f2758712fb913293b1b)))
(br 214
(br 156
(k 5 8 0x9fb6d5689cb81f2071c42c03b8c7cd80b971ac17361ee0bc163ea2c420e1eaf9f)
(br 176
(k 5 8 0x1f81ee07e899587e520071f1dda8991604c1c64070b8f1f47d6d1483f0719919b)
(k 7 13 0x5e1e190760e3f3990276a17878655c1cda9369f264864721f9899fa8458fc95c1c9b1fda87d89b1fda94a384703cf80f36026d76aba0644c2cb594b7782f0f1c83f07197901e7e01ed5263f4a0a4725e191ed2d03e5a3f31181f36a0fced53e403e82310f47cf94c0883dc3cfcfd40fa98fc3ec2f00e3e690bb41f65a2617864171f3603e3c2d5a46b2d9b132925)))
(br 193
(br 101
(k 6 11 0x1f220ca0c390710f6877ba5b4bbc11315b4ef1c0da35b65c5c909c48d970356457b6a262c913b9b13)
(br 192
(k 6 8 0x1324c80eb51f13478623b8c47c3f9b1b0e4071c87b8070f9f1bed71e14dac4d2c61388fe4079cd8f9371e9f8d)
(k 7 11 0xb178e53e06c885e3082dae3c2ed2d456364b1625e38b5c68720f90da11c70bb66cb4344c57cf82ed158d84230b58ae342f4b05da712d0d130611305b58726b0d8f07d6b1b04c721b22dea1284a5a2f058e437ca2961f3e1cc880b6b8f0d6330d14d2c69358563bb5878dbbe08879c681f2b01a3e3204a46fd647b6b58078d0b9b133f5)))
(br 75
(k 6 12 0x392b23c163900e2d53064ac4c348f4482b969c5ac0d046a60e3226034645e7296058c2729f1748e238840f0588ebfe3da2ed7f90bb5f40f50881fa79259db08fa6b05b88993e9b8f8d)
(br 192
(k 6 8 0x99070d60e2d13132228c97c78e23b8c47c05c7cd8d83163b882609b583a58967708a7c1887a7d371e0bb4e3361c66c22cdbf7f0805ab9c66cfe4451f138d)
(k 7 10 0x962bc74b8d63b04cac3909a5bb80f2b37c7296623e91ec96f84d2c1a22205331e910bc1a0590846599902cfa5da2736034823bc74b8163b04cac251ca5bb80f2b03e52cc4179ac94253886d25bd8d1f4ac238986888814cc782f250681e2f783d3c4840d9901a320b2ed139b4f9))))))
(br 81
(br 200
(br 76
(k 7 14 0x7e89826dea03f44ca40fd1d122260b3e92232489238e974f875863c483f44c596fc89493e910b38e97a71d06e3ef1782c4c0b0301fa260581b7a9720329164034512e26036fb01fa27d23a9ff3203f47cb2489658e9f04e5c9104e5c13c74fbf787597a05d381fa9fe3a1a4d67f101898932252e20fd9649719c3f44c7b41f989a440fd0361)
(br 60
(k 5 10 0x11e4784e3412a344d2247361dc710eb8d1193dc5de2343df43f73e00e645927bb880f9131ed0fd)
(k 7 13 0x5384b72048bcd2460f747cd81ee5de409b44f75ed0f685da8f9b04d13c72ef3fb035ce8d5680d6d469fd80d1f9898094682db90d6b8f48cdac83da2ef01be94d8fb5806b20463f6468fa0b2fcb7581772d7d24787dc7ab01f23f67d0365ded73e9fe7f2a111a1e1fa00e3c16191a496370f0f731)))
(br 119
(k 5 8 0x1c3f62f18e5a87cd826360d6b076054fd41f636370703b9b1b6b19)
(k 7 13 0x12452af11a1ea490f7038b585d783f62e4ccfc2b0fd0f030fa235c43ac52d20458d0d87dcd80d5ef4d9369ff3205b7d36e205eb369603dd36161bbc2dbd4e10f8071f6cd9f87d81ee1d6360d816b8f0acaf6b01a991769866c59164bbc778e46cb87680b690cf322ed19e045ef05db4f371fad64614ece1fa35cb8180707c86a3804c4a3c6b05b4b7781a8f06626c41f226c245e0d0f5b913)))
(br 192
(k 7 11 0x4c298c7151a19c63c21f1b2b198b50d81f535a928251ac1e0403b5d3c6898191b9102c09a041c641f1fa35ae3e6c3847f21c8fcfa081e1f92b80e260387ba991e38cf98a58af659434f362bd6b367f603f46626e141b381b1fb13f1a4b3f901cd63e6225a343301d2f84131f0ddc706a64780e2646c7ec2c0b0f3f03)
(br 62
(k 7 11 0xc43104e34ec0c4555e1fb9f00fdbf5c78d9f8188f1b2bcc4ac1c8bb4e2ce0f81e3da71310721ee0308c1d4d2c8b03c0c9fb0c6933ed0b464230b89102162be7ec7ea811f35313112fd60d1bc888d670234b813103236233f8f9b)
(br 49
(k 7 10 0x3dc06c9068461f1783e3f3390623da4f83dc9a3e32961c81a28a5c8a7c058781fa06a99c81a38969f26e440d22c31614b8f0171e06d61984118cf81ea69647cd8fd81fa07da96a201d2c118fc68f7a98039f6b5869a72b8581f1ef199b13)
(k 7 12 0x12c4b6b00e96af9f0dfaf0b03f6161e060781a046a6fd6c74b6b91064710e20e26cb499890330849f416d71e1321eead20e3803670fd12c6f7188e354c9911ace0382d4c3dc05b1dae9d5f362616abc8b0f703f6160612c7ec3214e0616d71e28c88a72f7a7f9c4df8b0573605a994e1fa06143374edf61136f5))))))))))
(br 92
(br 116
(br 117
(br 149
(br 74
(k 6 9 0x705de060bbdbc1d8c0369c3a063285fe3a0e2cd360f323e0ec0c3b07532051f079302465070427e669074ca0eba2f68d30e9b550748e4dcca4c99691f23)
(br 66
(k 6 8 0xe27635554681a38819360e0fea6e647c2ea64243f63da0ca5de35070428e1a8489b071ff5a6657401615326aaa08e3fa9b071f23)
(k 7 11 0xec03d47684bec508c2d68d0f507f4a10f5a70b8198967a303deffa24c1c2ef1fa8ed8e3806994983e2eb49185d349181f0719c8e4c11c997d89b1ea3481f23932fd1fd0273cb581c8c9901e4c1fabfe83d44d67235d24c34242ed2694e0fa685d232edd39b81)))
(br 145
(br 188
(k 7 11 0x4a0b4978c1acee4c142c45a3fc65e0cd260a2a9681692c085a6ae36d0eab8da3517b4c611dffc3d428cfcafb876563e075848b3500a5e21ea1aafb86a56aa07e5e40503dabee790ed6d1e43b9305d55ac1d9788b512a24a26dac350ef37c3a0ed097f827a1076b4796d3b03e8e0e9acbde9bdb0f3325e20b49d820a3f26a9af169b555d07)
(br 177
(k 6 10 0x141da51e312978b10535cb4340f7589ae89a50bc4aa6fd1ff889db178afea96641c05128993b01d613b408f83c98c66ef03e5d0745034b493051ed)
(br 45
(k 7 14 0x1687b97434529296206abdb62a56d451aa33588fc8daaa0e83d457ae0fc902bdabb322aafdc49b2f5360a0e8145aaa076fc0701efdb514340ed7bc3b0217a1a5d0712b6f18f8251c332a55d071320a2d0d1ed0256b2d094142e8f681d5d129d83b811f0793)
(k 6 10 0x24cbc437cca944b12499274e0a04a77265a368d58fc6099073b931b459352843e66d3b1f1b47b4074ee4c2d034148927b9946ddf0bc5122d1d071f132bd6f8380d99051ed8fdbf))))
(br 188
(br 185
(k 7 12 0x1124aa50bb7a4b1a11d85da336107bc2ef573ed1845c1d9f6984749b03de4a0ab08129f98a8fa3de2ef8ef5f907d022ef054d68430a144212084bd5d260a87ff8c3b435177a8d383e1f5984bbc6d3514e7da638165)
(k 6 9 0x52b8b8cc2eb08c2912f14483b81185226652c493861691224581a507090c22ff3f315c9d1201c27a77fd29407615701cfce0461170c227448488b2f10b8124e0a408bc41289076525))
(k 7 11 0x352dbf0d4e2094eb0aae3439a8bbc03acd5e42a977c3a758bd4501ce2ab7e4a408bbc0c630ba4e634f503deba2503a660f3ad09d64b4277261f983f35522838aa5f82eb845810324c45d77d24dc6224fbc0c9319ac75c71c99c4e369116941cb41a838b41d61b43dcecbd148173b0503c98ba0ed36de42ff1b4ec7fc2c4bc5b65fead5ede300a2d03df807810345251f))))
(br 119
(k 7 10 0x74a23715461a50ccc24201d44550906d1f891d984a5c421c21028b47f8d64b317f8ec8df5ac0487f47bc048281ed0384d0b28a11f9b08fc693024096b205368e46960740a0e930bbc6b4fb03b023de8b23b300ad54020e461ed091519)
(br 115
(br 149
(br 160
(k 5 7 0x1b2150bc465096fe48ca71128870301ee0acaba3f619684630f72695c1f0611521230547)
(k 7 12 0x8d941fb288a8c65509212460125d87231fb24c931f015aa81234703037879b640f326cc8fa4c4ef15caa5e20a89a131a46ca08c6ada38879a880fdb2875881b30fd81ef83835551670228502ca40818568c2869c940391c15543cc8c239302ab2edb241c4992b5942711b9468193471f61))
(br 145
(k 7 12 0x89015c5146d3241d0d3ec48cc2458c0f186e0a81e62f91387b8384a01d44520a289baa81f91669e6460916bda8f63c607b942ca0ca4ab2db0ab6a28f86487b8e944090688a47c96511c04c4838a8f68448bfe8425550701c240bd1c4a2edf8bfe843f2a7e32300a071f014c7071ed93)
(k 6 10 0x7620fa2926890901c230c6ba1c43d494232f133204351c43d4cc9c3887a8e3120e12ca112da81e30248c1d61124e3309617d)))
(k 0 0 0x0))))
(br 88
(br 117
(br 126
(br 66
(k 7 11 0xf781f61f051752e0f829f983de052f03ec6b87bc5defa02978fcc81ef02979180a6700e9d62301c2309a7a503de2e290e325038f83d60f7d091d3968070178c7dc5ac03cca0c070acbcd2461e01c6e1f635c1c7c0501c3ec05034e44a3543cc1c7f8c991682505e31bc182fe3174252e938ca8ba1072319)
(k 7 11 0xaa82268bc3207e0a5c8d03c323e8e439acfce041171fa1f66b8f83a5c1687d9c6c5508fa087581207d8380e1e038c83a2f0240fb070f01f60ed60360c64038cc7edf805178642d0f1f4704155358f9f989ee0d6238c83ce8f580e46978895fb6b0ca0e3214a0e72170fa1230f3))
(br 156
(br 66
(k 7 12 0x3a403c1c12aa3d602c3d45617ec3d4fd4ca1d80fb0b1facbb1d7aefc3b01ea1fa02e9ce32fd22280f05acc387b4591d87b43f52ebf60481e0e01c3fa76bf20482d640b0240ebf5f906a2816451ed1eb4eb03de0507e8f83ecfa0f052bfc838f83ec2d1c2f0b40e1e2841dac0916459275083858bde272fd9ce1ed11e746b271eb970161ed4e8d60b271ebc723)
(k 6 11 0xbc4087e8781e09024342c03cc743d40f32b10207987adf81d629474fd00fedf83de8f460f31f07dc8127871eb0f71121fb42518cc40df902460d63df12520f580b1ef5fb0f50fd67))
(k 7 11 0x508f94276510792308da4349681fdc51ac3dc5c7cec1eada146a11ef07a8ec3f407cbce20ac7bd42d27617787ab6aa80fd13fc1da17787ab6a758aa590f680f56d1f4714e8b0eb6a5ccc6d0798368c978afc7e61fa561a1b47b41de07ea841ee3e07d83ee0fb07ea841ee3e8e25d541f60ce1de4a11f3f337)))
(br 115
(k 7 13 0x7516269ce089ab30203e0fbb14122c1c3ac3903f6f2608ba5fe50f18f8ca460e0f8391eb0e6848f14ff61e644b14818d2041c83879a58128d03ac1c83879a58a87a8a4338bb45432823394ba10f33301e2a00eca3eef803d38e806d383a69ced8b21c9385e1c076f80e0d5103ec2c8fcc80e46720a966f802839c8a8074381f20a96ca51331be1e03d34e4a202296d)
(br 125
(br 66
(k 6 12 0x93a1a0041c0eb5ed1629d0d590960e0687fc8e7d41991f4e90709d7b4b3c613a28f8790703e5e01e302c1d63f7b14138f8f59da2c6807583a58043ec03a65e4158041c15451f1ed)
(k 7 11 0x1f1743ef8d058e0a47d8a0758ca1458d20c1d697020760a51f247be068c168f78458d408891eba32b0fd02f4b04b1f468e8418f5a0a686be81da0bc81d828fe8747c1ed01a563b03adc6963e71c6dc8551581a023e7e60e0347c1f469d815289341eb1ef1f4b470f3))
(k 7 12 0xbc2f17048765503ac1e61f60e1c45e69552901c69058250f55283b185e0b06d6b34aca1c240917f89c761f07551421fa0f6b6a2c68b12aa38bc4b1d9541cdc23e487ec7107b51c5c13b18961f61443f2509d1d54d90ab7ca3323e1d83eda3da0e0381ed1f473701))))
(br 95
(br 119
(k 7 13 0xcb88bcd238c460423e4705392f1f980e610a20e1e0a75c0e3b87db8b5838e0829ac02f1a3817ad74ec8c8b4703b8e720e329605f76947155c4bc10ac51ce20ec57c6457d0f08e1f9a151b1c5de3e9c4edae34710cc7ea71470522b0f77d1f4b2076b0d05a0f69151d4471968e3d90fda394845511dcc252e22cca4640341c0683978968770717dc8a22f233901)
(br 115
(k 7 11 0x22db44ca203c0cc5a244db43583dbc419930a2831905811fa581e6b02ecc0b07e38ee02eccce8c3da02dac1e332ef8d1442f7a24bc33511938c5c9cb7cee19a883878080b89189dc815129)
(br 117
(br 171
(k 7 10 0x2c6d1903cc3eb0b4fa9fedb8e0ac145a5de3e80a0299a6c2a82c7e8c85da02b89371fa177e369c446b6977913462f4bcd60bc74eb0332ef084e2993b9302c42998307407a522c4b3b0fc83dc141d2883dd547c3da8e0b47d327104a711f5524c0f91f053f3)
(br 156
(k 7 13 0x7f74e2e83b6840b470fec459281e0eda0f320e38d607c778d63ee1288e84232388f26dd7462b71c7b4158da5d6578284b2d308ae1e05b88e8166138c7edf81e3bb081f2115b4bacaf0501fd4ff2d388edf81ed53b6876a7580b0ed288d67d05ae85f2272066cb4176f181ed6d570f2b542c24603da815f92f0781fd050b473b19cee2fcb68574291e040b0f3b30d63fa155b43c3b0f3c72ef)
(br 181
(k 7 11 0x3de410fadb4190ae4ea16b00f1f074707cfce0438dac5e3f36f5064bac56b5926320a7603e5a711c4fadb42325bb8ce348ced7422642b969c4facca0a7e607646830778a3eda5107a3c0cd83b2d718c72ed03e624693586d6b0ed3b4eb0140f794605465da25dae241a5b66cec8c694729)
(k 7 10 0x10641ae8716b1f20c38a7aa0d7411b58f8798e91f4103ed6038bc641907a38fce04710784d91969c5ac1197802ae9191c1c64ec1d0798e21d02bb8711d0fec3cc838e17687ec05419324647691823e47712955))))
(k 7 12 0x40f33308f1b461497781a034cc2c020088d1a5e03404bfd3fc831031a5df424686601c7550348ea10bc7bc470f78798011ef3283b470f3a3015be80474346b94804bf1c07ec0401d7ee23a5087ec968e1f68564b1efb93b6d0ac7e1c65e23809759d87980380b68039201ef1f4ca4db41d2c07094bcc9011fdc70f0f7))))
(br 151
(br 125
(br 111
(br 167
(k 7 13 0x1f07db407bcdcbde3f66468ee16868f87e8c603a967d61f6230144a4f52288f8407d89aa73bacd74fac8a16868f83f602868f6c08a545378a58d198f694a332304fc69906ebdf663647f41a3bc687e8f977806d28dc772ed2946e3de35c9d63ee34e014b46e1b47dc57bc5c8f94a460fd0f3b)
(k 7 10 0x1694892c512bde1d8ad24b4340536d32552d03ec0fd1f457105de1ef035240f698cbb62bf25a29e065c7133090946e1548d0620d2e84b4450dde3da24c1968682a9d9683edc4368bbc772e528dce2661b8427ea069bc4230f320c3dabf2335ef2d051fb))
(br 108
(k 6 9 0x204028fd81ccc092903cc41dc8fcc1fb23810470392a20f82d095e85a3f6465e2880e3e8d0cc3e7e6490d)
(br 120
(k 7 11 0x681a0a17836f41766474a20d071b46d071b68d7b40fd8510f51b23e1ed6d03ccda413b070f03da3f65e26882c15ef1087ec52a6b043f60ae314a0a0e1b72038090f5142c9a53b511063f6070d3f3)
(k 6 9 0x10dc88c1c1fb2f0b4e21a0385a4b2f1b62103a586bb87952eb80e1fb0d5105e36a6e381fb2f01544834d0070d1d012b2074dc720c268f8387ecbbd2c4504b5d648948c25b9070fab))))
(br 129
(br 111
(k 6 8 0xdd1ccc0e0dccc3bc583ea8371f3198216ba388eb11aa8e43b207d88f3ee2a87e8fd96948291fb0291fb2d1f308e6e662ac2707b575a4632e90d394edf8b0725)
(br 115
(k 6 10 0xda23f1a4d48df198a28b6f47371148b1ba9cae453eb0376315250461fbbe11e4481a75107)
(br 119
(k 7 11 0x3b12c74071dbb80e461ba943da8e388d73707b4b51c07b51c8aee0e5e207b4b43b0f7eca6c11cec3a5f91023a3b075c41d57e92d15c6e66ee5201dac38b58964eb1f30aeb88e3a177a841ee553146b0f33b2d51)
(k 6 11 0xe2e311f2407da0cfc8e3f65a03da3e0546dc9208f6b783da5a8e6e1f583ec3da094bc43b07d98e3e0f8f6a3ae43d4c71d8c95681e6767d6c71f3647d6c70fb0ecda3db4e649923e611e047eceb98b07))))
(k 7 12 0xe30483b9db59442aac91e341d288148a06b5cecc271915dc7c770fb9100723a8c89b8090d6129251204bf3121462b121ea04944090342a0f12da0a944649ac8e12078933062510d0cd2eaf7729ab0b3df07718bc5983ec3e0e0f6979663a8e159119)))
(br 74
(br 186
(br 156
(k 6 10 0x1fa1044f1c7c0702a8e7201d60e1e04b5c888e0627ba9c3708424e21b8e4168edea29e6c3ac872148c29c1c2dbc144cec910da672f96395e0f5b3132ef)
(br 188
(k 6 10 0x1cee4fb6ef03ae94539e5362601f0ed079dc74b1ac9b01226d647690762ef610feac2ef1fcc8fd82d528982f12ce9f542ba951cc22616538bc5083f5374e130b0f05e0a3b390703)
(br 184
(k 6 9 0xb031300ce43905d23d58476f99030b1fb01226098c88e19390e404a38185868120b07d83a511f981a0b03c104a1f7b061c2c02877d89bc7ecc71f8b1c11ff87787c0b6f4737)
(br 196
(br 161
(k 6 9 0xab0640f3ef91076720f032ac2b9103dcfc390781b78ab1907403db0f3ff0ec7fe8700fb6f438583c0c1ffa09f989860898583c2134b78c70f3ff47)
(k 7 10 0xe3f3130b4056903dcad1ae74390bfc3c3b71c5de0e960d6265a358285a056909b37a744c2c9d1d9c8132f0d96efa7098587838183f31c4140ed019bbcb44c2d0285283a09f99c86adf91c4c5889962720a2d1900a03ab26c9d03130b0d))
(k 4 5 0xe978fc20070b0f033f)))))
(br 179
(br 111
(k 7 11 0xaf6507e6660969c1c3096d78988d2ed78df1f998a75d1beba8e3f56419061a07d8ae07632045da61238d09d4793074aba707608a50734918f898583f6b303e42238940f697884c87a4210844bd20e332f0cc12835ab4e03ee343e3ee1981ab31f5d0700fb8da71466f24cbac7c7dc3300ed9db31f5d4709a1f71f07ce22ed0f7234ab1f0fd130b39)
(br 117
(br 156
(k 6 9 0x760f4eaf2501f2d6b1c95e0ff19281f2d0595e4b1fb7e18ce51cc72f68076b08ea36383858f89ee5de175a140731d848e3fe0425ad60b6f3b23)
(k 7 11 0x2d3f307c40969bbd4a467608cbc11cde4693333f31268fdbf07d1c1db1c1c8c642308c5deda38e0c478ed6964c87e63e0c8fcc3305a3c19b80b1f98bb5bac11ce4cead321d8256bbf1f980b55c1a3c981626464fa03b580e1905c7edf8d67e601da0ed7190667306e3471f0d))
(k 7 13 0x83c16380d4703823c19ba3504167600d6f3f3412b05de8ee90bbdd20e24c7d040d020a397da8d38822f78f599d340d46d185f6ad20c348341c733b339097d212fa41c1524d2c56820bd1a0d1f9054eccc656b01c616f80eca96332224d04118c838393eb1dd94269c9871c56c9977815a731d341f4385864dc0b28828a3c19069615390d33ab)))
(br 117
(br 111
(k 6 9 0x675fb2bc7cc23e11ac690b1f07cc1607c82c8c02e6c7cc3ae0c6b29c578f9c0cd8370b0f713d41f17586a0c3f4ec8d5699c0f8587b8058f8ce0ece8c6b1dcce41b687e8238db32ef)
(k 7 10 0x4680e9603a9c2647c1c64167601d2cbbc2ef01d7267606a644b6183012ba25069c62ef8d8fdbf0d677074098e3683f4ec4f72ef00ed608392b8c7e3419025ad02c74b2301c1a01c7c19234b0d2720b8d47))
(k 7 11 0x8434323f34b07d06661252c0b03da1ea0f1a03e8e414b3493247081414d7d0d03e5603ef263e96096e48f1a0e721ee02ebc332cc211f1c4cd1c2ef1d8cc0f7a7b87dc7c1c38a380f9f98551c1c2ce40b05a963f6048e45e178a342c1c3c0c118ba3e8e7d07c077d17879022ed1908dac193708e7d390d91))))
(br 67
(br 186
(br 119
(k 6 8 0xee46831b8c70f8d090ec1d97c686623e380e473b373903eb392f0bcd2370f06403e66dde4577716b29)
(k 7 13 0x338da30151f46b685e1d87783fae0dd1e0f1c29a301d601c1677a6a3c70a429a326c0e370f982cedb43c3dc028a705139d817ea3b5c7c1ef3b2f3901cda4b076ee058a4ccfc3c0c4107e84b1d0eb0a40b00ca74ccc6b0780142d843f4da0641906ee961474cda661dc64050b292ef1ac184720a1fa02b681819b33302ed0b0329a31ac3111263466d3334c5de9629c7ab))
(br 119
(k 5 7 0x5e6b18447390cca46407d8fcd1c5e038c9b81f03da8ed25e328d771296b8d)
(br 115
(k 6 11 0xca459023eb36a884e07610744714ebf23eb411f901c4136e38bbd34e52c0385fa8e720251c0fea0c4e8e3e32945b42c0c538fb47e43ed146bf2a7474d00d848151330665e288c847030b29)
(k 7 13 0x5e0e8697ec9a0e935bb4dac70342f5f905db032e520154ba758c869583dea16381ed971342a10b52374b1ef5f905b69d83a8b2688381c70977d0d04b1a5e525199d99c80fec08810fd1f07b43ea3177b69061c47d6a73b198fdb7781a1fb20476da0bbe341f07e8c5deda3b0fd2703e8e07b51c371fb210cc0fb07252f3903))))
(br 100
(k 3 5 0x4b1d28d58291991)
(br 58
(k 6 9 0x11a07d80b29832643201a0c2c7b5b441c095409b7c2c2ed294980601ef85da52019cc199d981096c180b2907b426059481b692220ce40c19168461652aa1c8de1637cdf8b132ef8d0fd)
(br 64
(k 7 13 0x33258968e17839c81d27f95e342907abb89a2694a35b4571374c0f56d3324d060b60dac93194b20c4188cb43e7ce2648d54239180e0591908076b05b89ce8737dbc7b6343f44c030a5dc268e40c1d296d1dc5f91faa9c0c9a66458a55e1c62ca707c8e8471d291b4e40c3f41c8664c1f319c1a5d58aa8d12635c1bb8da3a9722498376f830e5269677b3)
(k 7 13 0xb0139b2500cdc3ec131f69188a00c4ff1304d5d371a1f6870bec0300e6c97d2a104a16c689ab83f48c09a4406330fb04c9b3ed2349f081ee27ccd81a573308e260304626ae01a466c1ef1abda9ee072dd62c8fcc7203990ceac340317e9bad564a182470b03370ab0d290988e19394b8311c560bdf4a2d8d0661a169c6353ac8d471306644af031ed))))))))))
(br 132
(br 151
(br 129
(br 111
(k 5 9 0xf69299a2c712901c5a7101fb1d2d290493b085bc4c25a07250fd03325079b)
(br 115
(k 5 7 0x9c82170222e23811a7253307c702e0e333f)
(br 119
(k 7 10 0x26ca23903fdf07990ee52ae2e47e992b8389bb90aa3e7e8ae23383ec0eb2f103ad449b28817cb26c74a5151c0ef1ddc9b1d267333f1c807770760e2a1fa6c3ac9b612f1df03bb29b03aae2d4ec6bb58eb8bb93222521378a11888391c3f1c71dbc43361512d)
(k 6 12 0x2e0f8220fb26ae605365381da4755c70112564e38b807da3e4c587e07d992de28e1fa0e6384a1fa6383f4e4158fdb25360c4fc3f41fae5c71ca41f87e81107c7172d))))
(br 125
(br 108
(k 7 11 0x51453b8108164a89dbb85ed6c9778a21ea2683d44a2275d44ef1c01829a40194aa302144eddc64a8e3da85a294249d969981819c4892031eb4f9028323aba1b061fc9dc2a87ae387f283332301416aa8495d01a2b88e2529c70c23c90aa2ed3303070cc2d1d00b32455d0d1f)
(br 94
(k 7 11 0x12c20c41a2abbdcb883b6d08cbc2e8bc1ae2174ee1a5a3a0bdc42f09076120edc75d2c711c75c5eeea322049c44d0bc0f501ced449a9d79217bc2d891f98b57116dc8e82db94d0d0f701c5adc925c433175244a0b91d18aabbb8e1849092f052330ce2544334dc90715d3541271b91d2d43336dc90eb571310dab)
(br 98
(k 7 13 0x62da0c5dcedc4038bc50a045ef356d0db9034567e61ee0bddd962f7b2e040e9621a5c97bb9dc880cf851a1ed17a8e23a1a2a8cc7ecc41fc87b6843fb96198830d6709a2ba71f6e5c08ce5ef07bccf120957bc16c38f58fd85ef711127da5ef2d1fd3b03)
(k 6 9 0x1920d09b92268695906760fe85e4dc9135b6169086b684d8d00d83118199818935b6acd41161c1f6e23b87f2635620d3a24a7bd38e2093f90301b1a6d0f78197))))
(br 145
(br 173
(k 7 11 0x7bcc62d71c7eaa114c6a91ed470237a4904d8f50c61f1e24c1331128631dfac838133b5124635143b8e48638909cc66671951824e6318ed4630db1229304ce8c58b59123adb254cc3d60c449a831c725e3dee45e26d89a113349870d)
(k 6 7 0x1c6c42a87dc6a40a6c434b125b51844a0885d44470fc872fd0d290517e47ee35d383de0f788856245d0674e894702a7189d75107))
(k 7 11 0x3f9b15a819e4a7790ec6122547f3622b8bd4c907eab0fb274bd487f20fb4380fd1f31fb145182662ac692a30ef98f570e138603ec0fb5799387fd0fbb14503a2397a938cc140fc17646b07d9785e1fa8eb89d6110d2d0662393828ee199778229b65e3863bbb5dc8fcb75419a64148726c3ed140b5af641b6a5e232cc7620515f0c5e550991))))
(br 145
(br 116
(br 115
(br 86
(k 5 9 0x1c0503b18350d5c42412838faa8096b839182ef06aa5fad02511121a05c9046625125b5)
(br 94
(k 6 9 0x90de0a448fe41d8c6b83807a9092700e1ee6baeaa5142a86206afc9383a95890987051550723024ba114552ed154fbec4341497e85c1412c4811895107b5)
(br 88
(k 7 12 0x11a7883fa046c4140ea261c240f46038fe44e00f52512eb983bd1465088127ee1d8712bc622c441c8c2f108e250d45044de2bd538bfc71538fcf18d77d28838fb68120743514648fcf180692a2847b10c47e78c7c4ad087e41231809113f9072301d630d034940dc9b581)
(k 6 10 0x1332450521497eafc9c63fa03eb8f99246da0a45fe3f94ff08e8407551128e1125df4255496da307bc04ad415841f4981))))
(br 117
(br 171
(k 7 11 0x2aa6c71c09a8aa6603e0382c445da7ea22c09a9622fd04a2223b6eb80b16c3cde387b802cee1c7ea4bc71037ad7204bd403d61ec40f521d7ef55b4d43b0f87b435b503dace3f2663a63a6c3dab52643da4f12f100e6a028f686d3519a6c7efc168f68d73519889819b1f475d)
(k 7 11 0xe76d114bd232505ae21b66c0a47e5b4d78c7cbc250d93ff2537daeba6a0958ccc05f1c2d05f1d8db2ba6bb6412e39768665ff529aaada817799b1cbb41fcaec08a22e8bb463a01de5ed5f7551ffcbeeba256d352305ef07b8758166c2297bc3b0207a87405508bb6f46f8f78bb45df16da6a10235470bda3f24a4617785de357f90056d2ef5ed55331f07))
(br 86
(k 6 8 0x30434150358c1c049a86a1a05fa161a12838faa88117682a1d369a8391803d424d4bad61a82565176b189b35550db5)
(k 7 11 0x8c3da1481a123adf36d185d6b057c94eb249783da5c9583e1ed07b43dd6a921b0271ad45d0bcfe48c224bf8c0ed2ea541c65dc91231bf0d1f9b0071f5510eaa234f10c4091da30bad62f0bde892f4b04eb316bc90c4449fb8bbc50afca6c7d94491ef05f94eb2f51d0d810bc1791a589b6bc90fdc3a0ed888a3e1cd628a55b50d6d35))))
(br 171
(br 115
(k 6 10 0x4385c4384aa88723e0e2c1317050d445c71dc1f312d62d0e0a0f8fc01444771d54a40e51e63d55506235c787038aa0243f23a5d0a6560c14364148b55c7b533)
(br 117
(br 201
(k 5 8 0x9bdb3500a6a07b45c5ed5a87b4d53c4bc4355281f9b05bf0749b3501e941ed26db6bf1f0547)
(k 7 10 0x5f8052fb8b9166a8e388bbc33350666a1fa971c70e1682ebe9e31f9bb90871769fa9a9340fd03f51c4403f53ac6db9352b20c26c08f9542d0b60c059fb9625b0e4085dada3e6a0b6e41f47119b0f703f402a5e381ea2b2582d35870d55754350cc13af69ac18b95f9ac38762ad98fd882edb1087dbb9050bb42edb10bf6645c87638cc566a3f26380fd352b0f71d))
(k 7 14 0xfdb91aa6852a6956e467409b4d4ac0f829540f8baed98833f0e32c42c4a3f363f0fd56e4b9136667e2e314836d2b204aa29199f9020a958cc152682a9426b68ce1e5c0c6bf4eb26a2c0855bf076c5b46d330c65ea7d15412a2bf8dc871a75c09f8aa7122df8f8448e83a9d607ea3b7e9b021147c3a0ed8b683a293699c19126cdc81289bfb59b358f)))
(br 126
(k 7 11 0x1f0712eda05c7f44488eb8472e1a86a3e05e046a47360e2638c465e118382bd280f166a0a0465e07d9341c3ac1781cd40717819b8f204119a934d711aa846872a8482e1182333252ed3934aa0b8e103120e1704a0fb35c7c1d54170bc8b4729053fab)
(k 7 12 0x23c8e050778f6b02447054ad5b88d616814bc63c395433098bc16ac2f43f4d40f838880d48c14bc4c8ba46471f07cec05158880a11c7c2d235fd17a3e0a85d6465b326a0e261745607bcd44c2a0e17a4702570236d45352f8f9b25))))
(br 149
(br 117
(br 171
(br 200
(k 6 9 0x99819b155326a2047686ce338ec2aa05b4d41ee368ec830cc240399819b0f52046a4087b87120c44ec891fa9ae38e24fb1f98b66ec4c320c44836d115320443de0e048d3597)
(k 7 11 0x8417ea6d3fe1ea2fc165c0516ec8812fd17b79d3762c605da676610a643f41aa6ccc03b323c5fbb60d44212999ff0f500aba03970ae5da05b361ee6b63060bf536aa2a80b320db37333a1ea074722d0505fa47bf55b11f))
(br 186
(k 7 13 0xbf10b883e971946a1708f7e7111c701d110fe41f127a33383de07cbfdfe49ada6a07ec4ec3f43b0b9b63683f4fdc1733359b070450a176cfd8822ed089fa80e5382a883f5073887aa6c2f501d5d3f56d1b43b460f80f1a5de1c4711f1d3b3314e6a29cd5b4821a43ddff5620fcdc4239c4741d471d0c520bb49b6138998da0c20b72113b0fd03)
(k 7 12 0xc7198699987014124d86a4ccdc08841c090d53732d24623847072306d9b0734cc80e2066c2359a6ccc1fa0a063e0461201fac6e21184818280fd03eccc155c0907f4c99b238353f90d6c4176f57630ba6a1fd0da81359b06b368e0bbd8e9b430bbc5c4dc2b64d55c210bee4e6a124630c2e82b0dfe6fc0f8d66e94a52145078d)))
(br 125
(k 6 9 0xf707083352b0d4bab3330d08981975981a1941c1b121fa04ae2550fdb903381975994a3fb45a04764d0fd0503)
(br 129
(k 6 12 0xf839a45210e6a094d55410aa9170c24ae22992aa814d94a4504a6f11f554585f1c1fa0f1a468fc52c688b2326ae44a0e0887d235c9ab4cdc784f12ed4083f60b5a444c21fa9b03)
(br 123
(br 111
(k 7 9 0x135243b3f1129adfb30931b2e01db6551106844a4c0cbb68ca0cae21eaa711102229a234c404e58c4fec670f5a360411539dc487e81f8106525090bf465250d2ed01f60e0fda5c7ede2088ab4e1db97133)
(br 108
(k 5 6 0x1e0664c723024e233290214903349831f950d)
(br 116
(br 86
(k 6 8 0x1a6fb887ec1084822e20686abda069083f36f1076e5c61c0883822e20d1f550d4d2408445120494fb41c6527889224a857b4d465210923)
(k 7 12 0x272a87b855db11490448c34aaa64538891875892025c446e4114d00fb2aa88e843fa15532763789a889885c888f682332038248c5d4a81b1a0f81b0f3203822490923358101a920e87e6088e877afc80d491fd0992e5c53ec7e6388e8889a3f34909c7))
(k 5 7 0x1946524848346d01a938e760feb7c6faab883438aa848882109075bee20fa224d1f0d29))))
(k 7 11 0x18a6c2759bc49b922188899094d937061a6a1778d41f1779626aaa044d48c3f59b0226b2e1c554fccc309a8442083ae6e34418fc269facd9a86bb8861c66c4acdcc87c136fc149b87830d81)))))
(br 129
(br 111
(k 5 7 0x49981fb090ffc1c07a848887ea6c09b4a660ed7bc094d0fd112f)
(br 156
(br 98
(k 7 12 0x8ad2179397ae9348bcb40e1023b07074c62353a2ccda40703d48cbc4c5706a1ee130717024d21683e354eb070aa132201ea6a0e0d20e6a4626223380f503d53c4bc49261269a8e21d84c881125bdc3)
(br 96
(k 6 10 0x7705a278ed23ba045c09a471c0709a460444458758158758568a5e5ea2da44c278a081ea4f70eb104cc25116452f37da44c08a1d64ddf69c903bd241776d8f35)
(k 7 11 0x95a99203b6c8b130922392d2aa042e61211c4cbc47888ada5141acb40f507630ac5c83d41dac5e8b02004c5e955c8e5e48b4968cb2f16808fab5655b4aa87aa08099a91821910221ea1348b4aa998483307b866266aa505c33ab48826b9244260d4ceac45a554024472c09330cc3d42ebdc307c7)))
(k 7 13 0x8f22049b2910fe3cb5c416b8c3dc43b687c2e8f0670e121ac2209845c61d4a5a5e0577a2935024bd6903f56a0fb071106ac96d17035bd690b42b452958e465e26106b55288b0e408461d64177082261143d5ddb407a9fa999ab484511b48ac2e112f8f9b25)))
(br 147
(br 113
(br 173
(br 88
(k 7 10 0x636c88b0e34a948c36da60c40a8cda8646418d2a5235d4b095872b8ef83c652936ee8a519b4a5971b66c8e3436a1e5c5d07aac66c07a8aa6c2208b25b50cb505b6a178ae61dc4a40ef2541ca3124fbd2ae296aa15433872fd1fe4db0ef6910e0a32a4be8ffed9a50d)
(k 7 12 0x7132c38b690e254fe48c4397888c74db4618ed44702621561c7ea670ab0e621f69943a6720f0a043ff14ad91cebdac7436a30a048cbbccd0c40988814f508cbbccc8d26434145599a5c2f6957c267463f55b9097333baa86677a31fa64177aa85df6a877126c970469ee839b4b09b83870d8111))
(br 157
(k 6 7 0x11a5fac50c7c83136da77270d0e3431f0865de0e343366b1a5a1c6863e26dc42d2b87f8e34634c9326c8fc1835831f707e4354d270d05)
(k 7 11 0x68d46cab9c6b5bf4306a0f4a294bc77c5aafb80d52d0c7bc5eae520d65d3671a6d2c11ab96b4a860d66ca58d0bc351ef296250d7dc26d0caaae520dc90fd360366d0c6a3b92cb15e88ef8229725a6b0e136da8a1be9d7aa3778f78dde225aaa6cae50e1f1755c1f8fe87f365a0a524d86faf5b4c4bd1fbb9be07580e57377a38fc7be6cd422b778923f2d11c971)))
(br 157
(k 7 11 0x128d5984380a3e6202edb0e028f9af19c6138491a19c60f8281497ea6c12e3058d01f9be326c8d0c430efc62e1b2201ee62da77488648ba6bc6860d3f3234469aed82735174490ba7d61fcbcc49788db35272343029433125e043188d0c0d97358709ab)
(br 105
(k 7 12 0x3aac94519b0477c066318dc71fa1c441f999a824b69a82740a7a96a5de5a8bf44944bc9a99a180505d6caab888c68cb9b0aa4140a7a96a5de6687221aa0408976d4cc1faa83f33d9156ba1faa88818662457dcdde05118dc309)
(k 7 11 0x4a014fac861561c3e8a00c1407e9d8d61cbd49c45971986a2710c43b521d16c44306efd964aeaa8c78919da833358709ab06619c6e1845c74303e3a0f9aebf24e069685da6c92c1b6a660a3778fac120f8283b0fd4dafc89b6ef229363f09891bbc2e978865e3ecc6a1c24d7053310c42bbdc9ae61112d5591))))
(br 125
(br 157
(k 7 10 0x2650620c1f7521f0500eba8f04d078e6a4b81f60a09b1cd408c170c092f29251e407630cca707bc087d61a44e94d65c128381ef35489187ec68c1971aeab1a82b180ae30052f9d7991f06ae76312e29099908d11e123f24d3597e38703f4470ac3bee419c79a85c211487b83f34f91481ee6a175d830d)
(br 155
(k 7 11 0x26875021d88ccc1307d802b77a96048e5c049181207db8aa80903ec2609ebb891d56e409116da2651aa9ae398e870f8238778f8355d83331c40a2941cd4ac34024e267660c667032e4181b021257bd12761fa194bf49a10667661987e80fd8197670503)
(k 7 11 0x196c90945ef0bf6e42524bf6481207255d19263cc84b8c3b0f81fa972503f40d15c40d01eddf8d42a384b215f9691ecb2517025456d29e5c32d15c6da0fd3b034cc8711811b689e3a584938dc70c2d38c8ae30e526a0191e26e481f17e8fca3afb82d1f01fa471a07d1c0da4230749a5a0bf6e407e8f96819080617bd4401af79f6ae86a0f78f21c1f6232d2505)))
(br 157
(br 156
(k 7 11 0x12944570bf5732aca588671fe36594c2194cc6a9e25e2529a43b430c885efc14177dfae44390f02177b6a19a80fb8197e3008828398227092ef05de226228604116d35102272e144ca0e309943f9268884e38038281ea126a910fd23)
(k 7 11 0x1c61f6112c214aba54260dce4c967c63e03f335e306a9507718074d0bc40e7f21246ba02e4481544ca0f32204c40394e2eda6bc63e862ce24e31afc63e188cad557234303f641f1828224a80b0e4a91b084949297e13e46b067e64c835e38707e2f121c12ba662b83651067e0460c245de3290d))
(k 6 12 0xcc6a5c98f1356613241f6d901f8c30ef82555c443b88235a9284a07daab8e380355107a8e81ebbe66aae203d42e6a014da1da512e9992a1809830d13))))))))
(br 162
(br 77
(br 100
(k 5 9 0x307db894a3880ed4461208aca1207db89f40798cc52aa08e9ce2861756af01d160191)
(br 88
(k 7 11 0x9417561282c4c3ea58611ef04ac2fb4386366183f46b0751e13a118a1bc80fd09e21eb559b13136d71e0ab36267647988168f042120b1303de7da1c343231c4308fcf0cdc2932a6c1ef3084c793622e6ccc73118669ea459363dece3b0fd13b5)
(br 76
(br 101
(k 5 8 0x6d690442ed6af0361846ee41b237d0852a3ed204442c59a7892a0f728dc9ae0b0337c3)
(br 62
(k 6 10 0x58162686338021f4169d7865f607b81606136d04c8e5c0f68581eb508184dc307ee2d4d012f501ee9a5081926621e6733e15442b5139b)
(br 218
(k 6 10 0x40f9130584b1702f0c87263e89600c944b8192e6b8fe43cece6404e425132301e60fd3915e427113b5)
(br 244
(k 7 11 0x990dc842f0c2d0584a07e969f590e05d295e5fa52896e6644301e643a71761909c44c0d2490a59909b9842e03662060f70515d0f78bee046766027226d820e0b12ce40fd0580607e89c38882f20c41ae928bc6d970339010dc561b9985983cd2f3222161309495428842d241161c31eb)
(k 6 9 0xd391660f73901fa9b993889aa88121d4b321ed131102f7d983dd341b11ad40ce4041b8186e1b8ac1fa22161301a391f985a48033761c3)))))
(br 70
(k 6 9 0xd74a9147cd8261fa2b59661b2c7ac009caad9c3f400cdd1e0248a3d9e6ed4821982d224d82d22258cce43cc4b4d8b86120c3cd2c1bb399e18613712c36333901b3)
(br 58
(k 7 14 0x3da27a8bbd1ed60c413338c5c29ea0997786509b853d45de4e47804919089a7bb58040ad3b0c1ed130b330e4c308c5de83391f585de8630d84440d9fc81383ad18818798130320d72a517bc3b86388367f20272676603dc41ab70c7ad961caac332a89b3da8020f70aa1e6074e4041ed1103310fd)
(k 7 14 0x263933afc8fac5d6098e49208b08f5809819fa87249308f5ae81d1b7d06c834b930733f9619c6d02cfd40b2eb272b411b28f581eb6565b68bd6850ccc130da0e40685cc19b9d68398f10e46f86158798f583eb1367b50fd046fa0b85abc0e87e83dd66173931))))))
(br 87
(br 88
(k 7 12 0x97062a92c3ec9f0ac9f294f12842b14a78bfa8d8165584c308f5e18da1856648252c1587998986760fd01ec39f046acfc2e6843ccda31437923c8fa523d8647958ce8f9b1b00803dece1d60f39f0f1ae3c26963681756145b44c368f5e1a19191e00a8803808dc3f240f9130a58f6b09b5)
(br 64
(br 116
(k 5 7 0x5d3e8334908c674e16119b4088d998dcfb86067a70b3313)
(br 108
(k 6 10 0x314924c1be1aa8163924813118b0dc26009c948d8612f524b2ceddcc30462d970220ce40d8fb8aa1b3f90330c262224906410074c11f0eb9067f272133b0f3)
(k 7 10 0x1729e23d69302c72058e40c11136d07acce66198da76472e06c4c1307b8090ccdf0c03158798f59561f589b3da97202d1b0307b9c809887e83dac30166e00684622b4442cc3090f0306f921243c24fa0bab3f)))
(br 100
(k 7 12 0xbc1f60f7265548e0bd143b9f07bd282d1181c0586a20c30eb977360a54331861d72e7de6e0a46e1b8880e03a583dc07ab010fc910d865594a221be18784822af0fbd022a866377c7a8d807dcad39bd2899552186c40c186df80f6ef0dc7443df21c30ab7202998928756160a21a3b83ecdc14cb82921231bc37d)
(br 76
(br 117
(k 6 10 0x14a556186627d87f437810f30bb308c673301ef3219c23321fd1b0447b44b12d9c8db65c05a0a55230b9b)
(br 125
(br 151
(k 7 10 0x308fdc03ee42f031b370fbcc20d85e9d6231f99fbe48310f2c456061be0d6a234b2d9f0c9a58f53244f8758ccdb4b0e019b8da472e0bb33066b8d8832758fcc467ee45914109f6869f7e48991b20d14210d2d051031b0a2c99fd3f7324fbc1b2eda5b3)
(k 6 10 0xcfcc232f10766b55506e178600a0616005215db30680f7833706e9f5ff04a14199093f321e6067e74a0990d1181a37660a264dc23028d8b30f70dc37d))
(k 6 10 0xfcd24069f7afcb321954374a220443430948dbe803e77252fa0b8302c6cdd5e002de008df0c0b2c424013103092110fe43cf240f3094b9f0f)))
(br 70
(k 6 9 0x15a03c72abb5670fd00c00c78018f31235acd836c30721e60e4cd9c1cc9a08369ebc25a88cfe411aac2c1043cccce439a501f68798bb4cce4040194a373933c383b3)
(k 7 9 0x211355dab3852004ceac0b1cae41187b4e4040cc43f43324d04198461e672621cad4079836027262cb3f901e60fe4e4cc6c27934f5052ce20aa8721101879b2c0b5584c0600802bde3e8fcc023a03393383b3))))))
(br 107
(br 88
(k 6 10 0xfa3601e367ef20559b1b13188c31b4d9f9186b0ac3f43f7154b66c4c018fb50119b66e3c128d84a463f51c4bb40eb687989b58e27dc343)
(br 76
(k 7 13 0x36c2fa03cd45be06cd6fa3592889c428a5c5db7e0d8769c4252accabcb48e263e83bdc97948e2563083f3311458724e21183464d9a896809c8118703cd547e2b037862892422b955290f)
(k 7 11 0xaa1b106821e7665990c148e3c20247a1a7a8010fd05273667f207e8f69888207202239723e6cc4131c89b0686c4c83149c828538605a46e70d9c80d9c08c37d0c592088c554560d81d63155290f013360f8f3f)))
(br 97
(br 76
(br 117
(k 7 13 0x5a05528ee42076ab948660887e81903363607ba6c432fb0fe8bf60f50187eaa828e1be8fcc79219ce4303f5e64c053cc18864daa91b5929aec30060dd687eda8ee1fd01587020fd8337106fa07aa2c97176b4b)
(k 6 11 0x5a3a1a6b4440092dbc3dc3c07e61d1dc1e7ae02a215b30ee1e159f39066860046eee6fa54d61e6094e2023781b3c30251f9e19b84a1882469250fd0f00b5e0f0b03))
(br 88
(k 6 9 0x79310cca70f312c8c128480f7091b03b42389885d58aa0b928660f31b0589801c8c491b0f3a11f52f0d0c3303dd1e0205b4222771894802024a342316b4315e268f9bb5)
(br 70
(k 6 9 0x61e63d61facb23c9147c1cd80f7970031f366211f6b368209b05528d80a370b1312ce44bc3b3)
(br 64
(k 7 12 0x112f78160607aaac3be8408c3daca11a11eb00b1b0ef30c3ed38991d699a1805aaa4c131f70c6c9f018048c3cc0588d54030bd4a40236ef661c9ac3901658d6b30720200237573e3d6ee0d81b0f306c047ac3f4012cad601a10c31eb550fd33b50ccee07b80bb9030fd31)
(k 6 10 0x22cb07b4ee820a8aa33650971e0ceaf85ac1b0f7172660f700a02888046c6607aa8187e988208dbb8618d9fc8369ea1c816aa1b830f3b3)))))
(br 117
(br 76
(br 116
(k 6 10 0x6b02e37511f983f5d38fb484e2d65683d4210f6b385c07daba46427107cc363da3a166608c0feb6bc83ddac6d0b35)
(br 108
(k 7 10 0xe217a87cc842b170bec5535dc83b861f306ba71ad9cbde5f62a8fe97699802c9843061dc14aa061de0cdcbec17699ccc2e3fa1e60373f3830d846418682511168db58360846cbec2c1405c34148b0b97681a018d8798e4111b85d281a37c381)
(br 96
(k 5 7 0x173f71685ff168d82d1b25d2a1c359bacd46b995523)
(br 98
(br 48
(k 5 7 0x7994e0f3110301e70201cca0cb930e0de471b537)
(br 66
(k 6 9 0x352923366d40b5c8340dad51c028d9548ca4bf4181b73b5376720403992660c1790732212901918427103ccd6d47ac14918fcc061b8a82e3e613dc3ee5a0bd4e3d6673f70f379)
(k 7 10 0x1f31d1723a00afa46365606b051b2a919496a1f9ba4bdeba0f370060b46e1604e21ed0aa3e949287d73829546c8c3703e65fa1687987e67d64235b88ce6b6a0786e1b07cec40f0f51d0a5810f3037977)))
(k 6 9 0x288930b97d82e0d85a6ea2cf020346e1493acbec272f567330364b170ab328333a8b685f655128aa3a1ac9604a51ac940feccaa80db43f32944a2d6b4b2397)))))
(br 88
(k 7 11 0x2fd83d466295549c274b00a028d81692b5aa9487e85a0b69c1716bf5d292c331685083accdce946c17aa7a93c42f51eb559b230fcc198b4941b169940f507983ac1c16928f78a7258b236b01d77e0f79180e9a575b47b42d0c1687e6672b0b43652509987e8360386abe6c1c41c0f58b6b43b5)
(br 70
(k 7 11 0x35a586ba504a0a12d28fccd8d652cd8e76b0582b6ba51b0fd20986a51286e264343f2570509e942505a966e0c461fc8462e9949401977847065a5c9f4e40f703dcbec2c140b40b7e2322c0dac070ba51bb3)
(k 7 12 0x4980f51d4f703d47b41ed45b3904ee2a8aa38b6916676a1fa2a83cc35bb81a02ae9c8161f3568199d98035109c2302d547d0140290948adacab1768842c6ecddc55154be4339c432c590b58691ed0b4333016da271ad8609c146caa521584b163305203551bb88522a99d597e23018dc333f33ebb50fd2ef))))
(br 62
(br 113
(k 6 11 0x136410027f2620cd0e8c4327c093698253360125fe0ef550d9898286466a0a416aa009560c011325d0b29425548c290056ef014bfedb5dbf0cc0a1f7cad2858199aab69424977d1b3f)
(k 7 11 0x4b62ab0fe442508666119283f0f5248da441b0d4353f33ab0965071af030464a129b633a5108de1862330aa7e3129025652343ab0b06543230462b0b044a46c0d8d4c47e11a1d5a45f429002675600425293f0f70fc76119a84608f269d162d0107e4a23299f0f))
(k 7 11 0x6bd8aac5591086915581ea0612ca1f98e2b1290a644094fcc12926538d5be81c446bc0c6503ef3f2921aa85fa1280c527de19d28de18527fd329c6ac2c22e041e6258ee5322ab3f01c1ef09008ee08ddc1ee76533e1e0fc0c01d28152a36418680d977d22d2e16819482b068381987a9f818552397098f)))))))
(br 182
(br 97
(br 62
(br 90
(k 5 7 0x148f5a342acbbc7aca31ac69067c8d2083d702359b)
(br 110
(k 4 6 0x19d843c7234866a3b0f7043a3cbad)
(br 94
(k 7 13 0x2ab0ceccb432fb03e6eb50bee34863d60224a09a8a1d68761181ee8e52089951535d5b0d0cc40ca18029d60c7a4479282d063fe0275a3f1a489ddc8913b41cf78911f1190e64135a90c1aa091e41ad8d6ed02676311180191b52f59b)
(k 6 10 0x2340c83282dda2acca320fee198a187604d06365cb50956a8600191411f04cd6344d244448f010950f4c47a691e02099a8132507aa1a788821a98826913b2f59b))))
(br 42
(br 90
(k 6 10 0x1865262098a322765191a2ef419f0bbc76058e43e8d8df0c39010ef0039f93b30c39010025de6186b29b93be91b196412ef0e4ee353cc2701756132ef6391a288d84a51733b55b3)
(br 110
(k 4 7 0x2180155418028208b1c3db1a43cb)
(k 7 11 0x2799298792618881f0d8778838a08f0d0c30c02721de4c97ea141c5219d80205818fa860a26f8b0607a8bbc76438dcbb31cc00d98d837c30dc4cecb31c82386458444e365c0224e59a3c272f1a098510f71900a1977887962070c72358e522325f70c3dc896583efc6218bd4131759381713618fb92d69d81eec30884652558117dc34331c7)))
(br 32
(br 70
(k 7 12 0x601d097782513018075a76208c4311b1de381eb350275081eadda3d66b1a08a083da621ee18cb92e914786b911104c6b8f3503c208fe9de3c44968180cd823a1638c423d464f1a135104c4a7208e6ad5aa35bb403d44cbb49a9e336d6018c937c30131c629b328236b131943)
(br 98
(k 6 8 0x13112868cd407a80ddc890f58020604c5c021eb425de638550ee4a02065de6204c060187a835c68982f5b9418192bb806172ee064a0f5ad3b)
(k 7 13 0x620b82fc75a10c02230f5d9859808b9897780f6d69fcd0c439b4110c4300b056b662195b3682dda59823293104d22765ea218225deada300fa1350e4032bc07c75a773e208ec110c4a4ad244bd4ef1c0f9068c011480c13112ef0a41ea0a4c43fa4a2485f8ceecc0d69e26a9141002e3913b9b77)))
(br 70
(k 7 12 0x23d220f7059b105376a6587ac9b418d2cd363c8033b1424f1419bb59f94f32bc918b12f1ad248a3406d60edc46e07cc687d8d1b888282389c68b81dbec683bb937c32cd3617ec5de62619d9664db98f5949665ff5100d8612021de4d9969b6fb18f963d603dc4536622340237c3037d7b9133b8731cb911988649be18098e459043eb14aad1f466207a8966dac9b1943)
(br 94
(k 7 13 0x6294a6c1f34d83907f45d4e5381c8d17e310d474c130fdad01ef72470e40491244166c312466ca4bd4ec114d84f58d2183f43b77ad01ee765eb9603d6ee7601ea0fb9147dccd95a1eb2b5bb50d0413145544adc91c4407e85c4d220f534cd31eb05d2ecb05118d2cc041d8883d6ee07b9894813ad2ac9f63d66ed432ef)
(k 7 11 0x7209a118d0e6cc1da69123f511ada3cb0b94f58d04504208f8cb3f920aad98e68d30c3bc73554f891b9196064b367604602111eb2ac8205c6cbd41b4f3083561355b32ef772ac008d87cad27aaa818558dcb07ac156e40cc40c6ac4a22684a40184ddc3d6e42f1a5de0183d4018bbc7ad1a4a31186131e4aa064a0f5ad3b0fd))))))
(br 107
(br 62
(br 116
(k 6 11 0xc70038fdcfd44cd53e18a6e043dc02244a41a83c78c9071191611919b1b536369a89b587d71c3)
(k 7 12 0x1ee320131b712b1481f2190c4133b1fb881e4336aa0239b6b055193e762203ddf45a87d8051f2d66c3dc642366e3c8d236fc25469189b58360941cd618c78ae341791e131b0e478ad543cd41a8781e127d00d9887978e2d6089c5f4a70c3f11a455e031b97139c301))
(br 42
(k 7 13 0x1b2ad98c414b58041b4f30736661a1988398d978104ff1340a18511cc0d981ea2b1490cc71c1b1860230ca46c3bca320aa8250fb5b0d0cfc14851b9238986194b14bc710139b30a4327e2cce4272e0d6272eda5789214b8e18c329468d686278e619867f6619f80261826d64e619ac029f94f304c013955b3773b)
(br 12
(br 66
(k 6 9 0x30d04c3310263de1ed43001c73121d18191c432aa064ac059b17131270c35898c50cec05da5a716b0ac820f68ed0c644c07b50dc70c0ef36820fd8d0f35)
(k 7 11 0x2b45683a5e6d041ca6f155a4d97a9d88221d1872176197a98942218ad042f53106ab3619c9dcf80f694a6cc46198a6cec3f426cbd49b3f0ac139b35410598e8c47acc32aacc62351b2937c625746017a8db894e1802c3390d5220c9583de1f30fd133b77))
(br 70
(k 6 9 0x6d360526c044dda8974da0afeb7682607c64144b83c131b86618651e021de16a6c0f700d19b9130951a01c33b053869707ba6cc61c0118e3127dc782716099db58269b1943)
(k 7 12 0x148ad3629c4d2e21cd986c530c7acc5b44d8c4ef72008138b43470ad25040fd3b89b77413f1ac9560894256bc30113894e1be922321c43de2ed174b86d17c70118dad08c23c68778e2aada1fa2aa34a211b5bb898772881eeb30caa8e386522b1c4b9b301393b30d663f0ec3f43589a7c820070c07e1aa9f85295b377166ee0fd31a3)))))
(br 117
(br 98
(br 12
(k 7 11 0x158b97781ea0f707adb536a13502b172efb503da3f527bb6837c15b4be47da11be0a17b51be178d0a5548cbbc393b8077d1bddb43bc5502ca50703afa1df1a466ace4683707cd7bc84e2ee11958230f85932560bddc7d62103eeee2ab72132ce5646ef8e23777c31be7d6471e4ac6d109c66c5c2348cf2ce29f1c5ef065bc41eb3f71ef6d353b)
(br 22
(k 7 12 0x8113d66c4d459540f5172ef02e5df6a00c6caa045d25f210e4a3e5c908fb8c308df8237247278d01ef811323df4e223d637cdf638d1ac1ef111eb770b92f791c1ed11271ac1f391f78d01d68168b158e2aa46888ad254b93ac0e24a0a3de976d179b3b)
(br 76
(k 7 11 0x60a4d401c0874447ac0f79fb8475f948ef84fb27fb7c7bd2e231a00c7c468d0d4372100d1a3ef2ee4691a42713c86fbe02cfd73e235a34af031ef116704a0b3eb04ada8d018fac5d01cc8f8110b0c91cd88d2345d87be4d972c30b8f9bb83207b63406448bdfacbf63dec711ad)
(k 6 10 0xd2199b2a8224f50447ee6d1ed4b89ea37d8fcd89aab1dcabe14f50447ee6d1eda31341d26dc85cbbc22684440f791cd89b81224534207bc3d5b53d423a5db407a39382311a11eb358d))))
(br 94
(br 188
(k 6 9 0x11c7da434a3da82a9a5e4ee762a876872a88832b5359b2501d64de9a8e7bc3b0d53dc3b4b87697551a97c86b36db1a08f096d6b136d601db49b2ed551ac17075d1943)
(br 177
(k 6 10 0x1f148dd1a148b43b3eb01736e246d5aa80b3b5a9124d87583e34d44691a76522e02c7c38cdabed56658a941b1a2202e1d071b43)
(br 67
(k 7 13 0xa22b0d1b85e7703ac3dd5a361a8bec376d0e336378b0b85e0e97af0c162ab5948f855291bbc85635817b6458281aab36821acac0d0b5aca48b03eddc0f9259bb50d6569bb306ea58b05ad626c3473090b970172d6b07c916170f2509456048886a09d91ed8d1ae0b47c091b256b1c4361ed1943)
(k 7 13 0x30e3412b586a1b0f68ca18520eca43b2b17032f2b54696b366a0366a028f68ca197883b598885fa090bbc02db65cbec4b8fb87588c6912c302c5cac12a643ac89359b01d6a71e75dac7135c6c3da32860762e562343ae6c3893616eb8946c251ed19434eb05c53b583b2ed04a0e2f1ed19435ebbf))))
(br 90
(br 96
(k 7 12 0x7a93ac0d03896fc0f474583fb17bcdbd21ea2e129185611b48692e98e7ec1ce90a43adac0b8385c68b1690c9aed427a82e356603bc7d04171180b9719ca447178de906b1a1d7020fad220f9c09484682d6856469aca438975b4236b11e3415be4915eb173b)
(k 7 11 0x6a53c086a0f57d0341a86afc902121637cbb4a58123cd5ac0302c6a23dac090b4f78d2301f291eb05e341701de3e4b9042e118d05009110b85aa9778031eb468368d6f9811861ea388a52ab8afd8e3d252084e2bf283173bb3))
(br 70
(br 96
(k 7 11 0xd635eb8d65d25019d8061901c036b1f4309a0605c2c1cb90183c17af258d0476900c14b9b59d92807250ca180391c165d604f3b689702cbb4bac97e74f18d232346947118470e1588d972ed2680f520c6b392e46a388c4414129dacd1a35a1c0734b3acc23b6c6918b853a24bb40c2319436f90ec1d9291805cb828d6340f79a83e2319430eb)
(k 7 10 0x2893684172ed22456171ef01f0511c5d861de0db390dbe407b4a6348d0eb2840f687b8c8231ef1db58dda1d6866a06c6ece08a2dce0d60aa2761bb31180a1abe8357dc3174352d6b30c17d904ec142e350b8d97))
(br 96
(k 6 9 0x199103dc388cabd56e4208465eb120cdc823a70c91a41864977fa4176884e25fa389f5af58b823328f78ec21a34430710c8c7bc76bd6478ec1ef08f6b058f9fa87a80515158df641658b0eb35)
(k 7 11 0xbee551af72471b1ac0c2fc987061ed4487f53444b3a89b83fa0487f6fc0b1ed134d6289342e16431a0fe40c515293de348cb501c721ed8d03e1145c696a5ab38eca43ac475c8167ea0581d69f203d57e5723d6075945047f427bc691cb83e6901c07118485baed607b43dc1ef1eb2e51e2fd09d71fe07becbc87583a03a1ea0e7f223a083a3d61288c1707795eb194335))))))
(br 87
(br 157
(k 7 10 0x1c8d98d1ac463c034c4238d8f558678f5588c381a25c35ad5606a3e1a08e1a53666539052183e038a46c366ce94114facce30491aec69ae14b7787cc1107011071f0a46c4b94944ecfcdc2943c3)
(br 167
(k 7 11 0x8c7e2247cd87e489b0187956350bbc3a363491936030f26c663c240cae47e2208819721111b364d959ac780b5637c0fd3b878182ce9e977cac52d3997be2386165ca3ccb03dace1fa2372ecc36405770687e809778670fd810323406c70062596019426f9887f596893706e06033e7610a943fadf0c80503012b39)
(k 6 10 0xbbdddbf1e8e1929086a55f738d161e478ce481e06b1b2e51a65020621874d2471e126195c6eba521c3455690b)))
(br 147
(br 77
(k 7 13 0x7e83edb20218a1d881a4448cd9862314b22c3070fd860612ca144ca1210c26ac23917d02901aad58218d3494a2b2040c1f0c2c1f84a23430914815c731c156d9b911920cca154d89b21a386a0a8db3636120485537920e4d8565c6d2359425c0424548c814c80426cfbca5c41f989b43f8109038f)
(br 62
(br 110
(k 6 12 0x11e6a0f986ab19c62658f351102cec648445a1e8f0100e8d0b1dc08808ac795811bb8791e1ee4b83e3607dc4d217865214aad0c57559943f01125df3b0b0df1f0446cbbccb3f8f03)
(br 94
(k 6 8 0xd63449094a70c970e38653564691a65513e85a53220093682002360e23310120226d049ee36a7a9ac6c7956510b4a408c2454239b8f43)
(k 7 11 0xec22c45bb6348f3a51e52045bb4626a860090d5e0d806761aa18fb886827e618763f9039710c3f58fb46d2e0091c781a05d7819961188836466c144532336970c51a2323e5c1d8fad5365591e0ed78d0f70a407ab02a65238f43356d30c02018523d6aa4791e06360fca42a1ac7830c7dc6cfc0e5c8d4082a949a852027e00a040c011befd62981919b77)))
(br 42
(k 7 13 0x15a232ef3122c8f2ef1fe58030d08853662183e9d9d342411b4f3077d267993f093568f978111e463b0c4772eda10e0443ad0c4524910f2c7bc0f759c59872e0a6440bc33bc70a41114d58b31f94c883f0b0377)
(br 32
(k 7 11 0x1e14b1a0e036506235074b80e3c55a7c3c03e1aac06ca4a23c447647cd90df49723c447625e3e6c6503f4440c2cc326c8c59e19d871c347cb80c03558ceb3110e232b36180cec0b6455603710789b915580d7f67ec1546e4556033f7729)
(br 22
(k 7 14 0xab0f06353a441c0f503650c52e038f27c17787aa45949b55c7c681124c7918491e479591f36437d03e2225e3cac0b8383ebc740c7cd8ae550aa623f6500f8fb8fe5c4d3ce1fd04888185843ab01c7ef8603512ac46031d87f653e58ecc72ef35da497244edff4444dc780c340ec551ef0f7c700c3f765661c4ed660316646e088dfc47f22ab7729)
(k 6 10 0x3b0d477421ad18bd4ab1aab4cb1ef2445ea760ecbd65f1c3b23cd41ef1de391e039b03a318f976d05403650ec06521fa00d94a22cc76e20f2900eb42931eac067d62085342a33f77))))))
(k 6 12 0x875655b28c81ab3329c83282c440890d94bc53ac1ef3778a4a228d39327da07e90d94290f782c46e4431a8863ed32908723ed328447efc5715c1fb1a1a812513b4323c3))))))
(br 192
(br 42
(br 100
(k 7 12 0x478180e1c63c0c3cc058192c0746dc5c65386489223212f8e8b712938cd9718f011cdb673a65c41b22d2f8c250704a6614852063614a5ab83e15b6c2a3620a587b80b0700c7752a65cdb652a5b8aadc91e0063cbdc65291e0225aab89f6240dc1756044ee6f86fa006ac0ce9c3ca3860e9a0081e8f2b03de8b30ddc6c30c6cc78c30c62ef8e8b7129bd)
(k 7 14 0x6f4f50fe48f67232ac0661af68036b5ea7bc6cb84d0ac4f14b46a081f8dcb9fa301e9161e58aa23468154d11e02559287bc2761155ddad7a008524780b5af53d7842a9b855ab61c69fc83f9c50043bc071b95a776f551f31c7))
(br 32
(br 100
(br 107
(k 5 7 0x1543d2c1908c1907008963e6c30e040f8d8b43ac94618dad4c328d0231c7717729)
(k 7 14 0x2440732864fa0660e061600cc758bb8d8c7772f00c715580dded4a4190781742d920e4291c7cd9221ded554b5c3290a42903858710f8282d71558f03244911907d63be3b89481b16b883bd29e41c47bf1e021d6006ad2214b36465525c063c38c04e31e0b03896b02c0f06606970b0706e29c37d4d))
(br 88
(br 164
(k 7 10 0x23d7a221cb68086bc9369482ab5948371ce1854071c3bc680f9bd172eed6533e408073258414a3bbb5c7803cb43cc44969fac3acfec250646e1692bb84a3fe03e4963504a108c3de770f31eb139b)
(br 156
(k 7 10 0x4ddc630209c7adb45089adb564084627a3046bf2079a7ab686601c8c233fb11a1130fd0fad4a2943cc7d6d6109ac2a16278942ee3fb14a36824a07585f36d50a7a83fb074f92305400bb8230f33b8387864a3ae41c36a853d4074f91891b5c7cd8394d188728203d86fa47b58d8a417346ee8238ddc3ac0fa1119f)
(br 68
(k 7 11 0xa611b8960784e948f01077382612cd804428759dcbd012f01da09b58fba148f07dd0a0ed139b03b43ee020e03dd84a76383dc4c3b88a69b8d83e20c826ee1cc1defa72963737c7203c60aac7268c8265f81f4a1eefa0798e26d60e03ddf45f838458e266e5e86d1f9b5c1b2f1070f70179)
(k 6 9 0x2f512c933d64d93e5ea4d879875942ee3627d2c029be30ee36011b803c609939d74b31c041de4038a497560d7c6079b8f23))))
(br 94
(k 7 11 0x816b0a6440eb131b41d67f6478021f7b512caa2bb8c05e40eb2684780875b5af49b2688f016b5ea7af08c34b0dd54fe45c8dad41de00ed71f363b9866e075aa9fca7c7cc41503f5a2609826aa0d8d71e2946e4413b50f39b2d43f32d5dcfe4156f4e40506c4d1332e1be826ad04c4a3de5a9c4daeed63e960c4ee488f91d848f6b19271c3bd0141)
(br 58
(k 5 8 0x2684c1f700e847704c1c07c29ea01e060e04c1d3d49ee461fa0d63e963341)
(br 104
(k 6 10 0x139b04cde9ee12c8c2b896013f9234f5310ee260bb46626ce26c4c5d8606626ce7700e6f841b5bef84199c66f8cd5d9c22c3134f94f78d)
(br 98
(k 5 7 0x319288c139101811136fb02503b1807635ed4f50f21383a7a825134f72367)
(k 7 15 0x4780c07589400b5b0c780c11e47b8928dc14e3016124c079c7a44110b898d80a079c7f1838178db8c4d22ee823e0969ead60323c260270a0a2570a7a91e134f767230642e0127b84a01095060c4641b3da8056b00f9050277705e14f527b87c948513d57b46fb3f92304d1209b722609a26ce520a01031f41e01918d9b)))))))
(br 62
(br 100
(br 107
(k 5 8 0x4b2b0356b0c894031f3608c61b8928d83ee1bb9864a3e68929)
(br 157
(k 5 6 0x11eab23d234a08e6d224d05077291b25829374dc3)
(k 7 12 0x1921580c2c11968df1486b931e36488459aa5a6c3c01eee03bec98f0358f9b2e41e6c3030b07154071b00322336a07c0423cb4043c14a441411cda4429ab0119e330c4a0076a661de44778f9b012247d6a54b0736dc7829563bc79a95639b6e3c040b0cca70c6c4de383f320580743b630f849119244852a01d2bb87d6a54b55716b)))
(br 94
(br 84
(k 6 10 0x58e6e437c31a81e9b00267568f0221482806ad1e8ec22ba3c290f7023871261a6be8521483df0c0b0081653560281e6a1a8d89b38858a55407d1ca4063dac0a4d43c29c3bd)
(k 7 10 0x991e294f523d86136d352b72c0f8b465e2b7db58225954ed67f6260aad635809fdc8cd81327aa35dc1ac66269eada0382d0f5aab58222880c8cd986910ab22d7976a23cc2bd010098fa0c7aee4ac0fe1d680942d56348d3530c05b40d43e341f2a8aa0b5aa34d44c01919b41))
(br 88
(br 104
(k 5 7 0x2788136703fa2685416d0554f73f717b4b5dc1b5291e130723413a5e323)
(br 96
(k 7 12 0x6c3b489a50941684038d8dd34070160e7feaa2146c0ce641c948c16bb8663b8d81f2a503e4fac5fa4a823b8bf49acf6a194b42d77225162fd22d359c0b02cfac9a35e08892d314fac892fd25418d1b42a838c82c6bb503cc3c3dc17bcda0e3200f428eb96b09d60e2e41dacc48138c891584c1d9c8c2306c025eab97a0e1e3251d7271e08ce31236b8d8f)
(br 110
(k 7 9 0x311be28fa6119ca40c47f0cac6c064acfa1da4788feddc03dac1c1cb0df4e209a73ae0e3e829601d341f16bb83fb4203e2aa857701e7711a14112d8a12cb44b7eb3fb27e88242af4feddcc43bb587f64f14d678d)
(k 6 12 0x1d1e20f8eb8d873c617ada020e78d2d0425838224b2c586013183b675423661803b212ce48e1c969fca878c0e5b40409a7554e23580273c696823e044da021af24136d29b5))))
(k 7 12 0x971e6209b8506ce488b56b1f987b88d280f731026aeb504ccf1a9ee48a3435c780cc40f723d2372823e83050c51a146449a0e005b51911dc644238f6b23ef4066c6b619043309677b900c046cde9ea2755c853f915d9c8c01b8986aea704c57c35ed19c674f9b897bc0cceece260161aba9d3de365c0651ef1faaa8886f86cb9fa3))))
(br 100
(k 6 12 0x8f1b7d058ee1fd9041e7c6b50160eaa077b7d8fa449147816065a058aa00a3c7800a3c7bf581180c79680f39b14c89f62419648bcc9e33249b2940c2c1cab022291bc37d4d)
(br 94
(br 68
(k 7 11 0x2584c9b268c2771548947e2a7a93ddac4da3c4da5ebbf5c8daf227c2619553661a58aac38d3f90955a8b1565eaee47986fb122e47d919b61172018f5593f869a1127e7866180ed736d02cbd63f35cbb958b505828eeaab99b131f)
(k 6 9 0x798773fb005b63c7727b9b50323362a8fe51256b0e583f96b1b44d224486b1fc8f5b0e5da8160b956168f1f168c347b5c49869a4083e4de0916290043ee3f568f2f56131))
(k 7 14 0x1e22c34d308fa08155dd5b1a3f973e044df61ee016c20e03cc2dac0c6d46e587e8308f5a343f461134c20c2b9411f0c90f31f1fcda83601236b8f04b3e83c483600c68023f9b561912bc8f269960f36105089716b0103184ee07693dc4a460799bec26879b387f2831a2736118c233918671309b130561af6c6a7a889186aea7138d4f79781))))))
(br 62
(br 202
(br 117
(br 96
(k 7 13 0x16a230230f3214f7418862d5c6c3723f30d28646af1f38d0600eba2be48650c8e04208f85ea46b5077233fb8d0832aa08f8126321f8e344f11f9da82a87f4244a9f67d237eb02d8d0b6d6e42d1555c8ca46746d7882873188e3f515da8075a9fd80f5a545b391879a95e57f195f6a129186bc70f983525238107f4222348d231181d32053c40722c7cca71f686435af890f33b)
(br 104
(k 6 8 0xdd542587b8440f6ceb382c1821c31a86ac36319c20ae4bbc6aeeab1a258d413c52d9cec7734dfcc359d8d23)
(k 7 11 0x56ed2a9ad047c5221dac87810ec3ce345187b413676045de46b5ad0e36a1ed09ee26e991c0b3807359196a0b0f7354303582c7ac6a231a0587b41f55066d4b5059aa180f38d218558d1eb3b01e627b88c68118d3511b7282ee104cc0b0f681f6b0cda83aa72343adc7)))
(br 107
(k 7 12 0xfc922d504852d0f03c641c41a5a05c920c0f234033646131e0019b230903dc1f2aa59c84dda87b8c855618ef1c9623d6a23559b0f07031cdc8abc64831dd2c0d0172413371e259c88d03f234b0eca51b72469aaa87a38c313e76314b390b1090396207b555618790806c08870c5a18e4386072960a20e18ff181f1f82c188dc3237d)
(br 157
(k 7 12 0x18e97c3186a96f03ee1b0e166192e5d66f070e4b4110251e0343dce4d40f70538e9721c300b1e2466c640d534c4ca1046229469a87b9c83f9f04d4b9f41c31fe307e961c86a1c3f03dc7e07ba44ec7c160c4d86a9b0f0d6ad22c38d30cab00a0e2e84e18885dc3c94323)
(br 147
(br 184
(k 6 9 0x3f1e823b047ce84aa91e6f053f2ac0084c780616d243846020f82f180480aac64010fb5)
(br 188
(k 7 11 0x910628756294a7074b01eac3f1540337221e0a44d8084c88e30905e23f94307ab191e41ff83b4263410eac1dfcc11ead0cfe42c051928ed20fe42c3ff954fe4bb920e04b471fcea80f1886219a86a435d136863f90d4bcd2aa10eac2ef6107f24f727abb83b49b4f1358d37c9b0d634874e0d66cbdeaf36aab8629227bcc435433f901098f)
(br 164
(k 6 10 0x16356309de444da891bbe1dd547791007b63bae8840d63ab096505a02149c48eaa1e0051fccd80812872207e12b155ab19)
(br 196
(k 6 11 0x589740ffd742c91096ac641c2147956321a1f8b85ae128fc5aaa53ef37785e1937785ede1365e3227fe5a377851411bbe75bc14d53480b49958771234892911e3c9119e3)
(k 7 12 0x3f90c72f1e10fe4773c9ace89b1fce386387b8891e97772ef3ff26c1aa1a6cccef0e120131e020fe63c7791712d18f16ab01109c74dc8835c31deac2c05867b2227706b5691156531c2383b71cfe4113b8ee1664b79778f26b1e0e0688fb1045365d6192ae3ba39fcb78393607b90dbc9106c396b198663a6c3cc36502ef3c8fe404b435c98fe3)))))
(br 97
(br 177
(k 6 9 0x1368207b80d22763e14a5c068f244ec8c094fdd54244b43c04ab0b8d082315548a7c919b0643ded42a87f246160286607f20e46b531ab1943)
(k 7 14 0x4a168940416558949b3f717681da0311e1da07dc80cfdc032ed010fe42d54294ba4a210e4b4078c3918672020b0c8723f30cf18f81bc3dcec051a0ca18f68722466c4daab48782a9b1af5686336a479369f26d3ed21e0083f99543190ab553f90b23))
(k 6 9 0x8d1b82347010fc902ed5508e3c232f0f003568f19090229730dbe341fcd596258b7956559ffa08faa8863f9230b035978d06f9fa511ec418ac67f8c7c03b539))))))
(br 212
(br 157
(br 116
(k 7 14 0x1866e3606cec3f264983f321d8db98c30ed03b41a5d7302606e1c6b18ca1319463ab098c83197aefc63b93137ccc3087b8b90f3abc71fe18d821c302677320a56ef1b4ce18fc9838331330d8f5c5d06caed653e385de31284fd9404c1d748d052b92627ced8e3f071bc323)
(br 123
(k 7 11 0x1560a5707c717e0a57970c47f3215c2125cc83c989f0523023148acee7c4f8665fa1fd5e9dcb8421f1c984c914a1ac77e23104769d60e41fd894faf4c463410c61ee77738e0dc529abd3f1b)
(k 7 11 0x1300f3b9f8d0e41e132b1061b9f4b0460f8f31c6b971319c0f7310b91f9cb899dc38886bc70e65c9f1fcc87de2943592325882eac03dcef1c08a942c6b059dcb89826650c43dcce72361bb5c25c4cecd73f0d8318e658d2305)))
(br 167
(br 107
(k 5 9 0xfd1a0521804009c822c30fc90027225dac4c1e5a045ac564300b885109a18510d0119)
(br 87
(k 7 11 0x3c3226098d23727c043f2405a5da23899014b178f9dcf8b9618c91b013b970cc560680e39c8c39f03d86133725c3bd39f81803098286f86563392e8200e7d2e76220470c10d89444c810341e78e3fab430b)
(br 97
(k 7 11 0x111d8329608b24170204dac1ac3d44ca232668604d0c09a1ce80f8a9891a31110458602cc4550eac0b1b80bee24ec3dc0400b2c3dd0d443b3b87ae386b01905dc03cb00cee7c63a06346187b9d8963b3197)
(br 117
(k 6 10 0xd62063d42bd69b77c633897b75c64ee0d87ea51630e81b3187b95e040f0ac3cc8db503e28b187ba197786d43410aa861eb1fbc029543dd4e5e219e51aa2da778e1d837336be191a3b1197)
(k 7 10 0x2943f90106dc63c8d0c83f010f11e060eeaae31a1f8640307bc780eaef846879bb8649f0f510224b03ef53a2c6c473e021f921c4231eab07111c7c314a362a94a2b1e562943b559f07f2472e528aaab5cb0c7c2ac3cd748cfc0c0db880f351ab05615318f430b)))))
(br 177
(br 107
(k 5 8 0x2587e8d0fca6e4220c9ac14098ca18df8f01)
(br 117
(k 6 9 0x29dc1103e348203ccbec0f323445b4ec0286c4632878e07f437833b1044b369d84b28b7c9a76ce0a03634812595405a53b1197)
(br 97
(k 7 14 0x2d7e193641b1f70ef5f925c033b1fd0030b1fd5ff042bf2d7a50067631ed4763ee63830ef3e97518538e12e7c4b0f73b5509676c70f306c4607b8f87b4913b0177e0fb8aff8913b831a403715552888389dcf8294798862079d87be3831ab47cb80805c08cc0d87be3d58936b8f14451339143)
(k 6 10 0x47a58140514852df1627de5a0ff7c163c550288726154141f1b710b031623888aa8042aa0e3c165c1907eb847a1c98c98f6923))))
(br 187
(k 7 14 0x122025a6f83c2d0294b88aa69068583f303fa46d72d6b3b81e614da986820799ae2fca2c14a70f30770db4ec35cb5ac230f6ac42d0f1c370e2ce1bb68da3463118a72d1b9c5be05a9532a24d3b09a764997e8163fa83b9050373b1c6342f0e5c4c973083c2f0784cb4099585e524371bd)
(br 169
(k 7 11 0x7eaa13292d428828f8ec05498ba362a94986027dec20b64c61e49bf4a04cecba6fd2aa8dcb8133ef3656a9903f8f0f36f8dd28133b06cfc1b3ef2d0860db986b185699a18026eb310c68c9f0b4baa546cb9d8a51b5a9faa8180d9dc2d02ec9485a1faa07e48aa14afc97031b13d7)
(k 7 11 0x863b2306f5f1c068c2ab723088cb8aec9002c24c8bd2646d72d0f192b10056210c4ef4b40f9183e260a362183b0fa182c980a02cb868c22b8175ed464118066eb11d2828a51b57005bf030465c340fbc361c4323690b))))))
(br 232
(br 157
(br 116
(k 7 11 0xb10c664630fc984499b186531498f8d89fe01e358c1f04c989fe32d095c6c940700e63320947c13266391a6a324957eb9311b6106c620ef19431618d0363f9630240e69995d2301b071288d941111837648846c2b250848e270c0d8380e512e91898581a7483865ab1841f07131b04c0389e3c982f5d2319)
(k 7 10 0x1f8191c8f88cc418c1c6c09479181a16319cc6803dce47c46623182c1f1a0c91a11978788c38ca0f91a46260f88c6432988c66507bc69c828a103dd3d4d41b3188c63119fdcb8633504d3e46ce046257a5ecb8771f638224b2ef9f07c3dcc40dc1a5d1b4d3fc3))
(br 167
(br 107
(k 5 7 0xc3313901063358d4d9365e1e31c6a862d4d47e1ee0f19)
(br 97
(k 7 10 0x33658d4639778a13b8082cd43be3a6dbee347106d228f0128440cd81ee6a26160d6ac650ac88adc74d81ee6a2632860d8e31f0dc48fcc720f1dc7226d543c2c8f12c5535c3b4655d43ab1931)
(br 87
(br 145
(k 4 8 0xf701b5156aa0e6e405022ef26c566a623f)
(k 7 13 0x154063f30dc032d27c1ef9202720d88d36111631a08efc425e1a93e4745da93646d2aa324df0c07be480878461f2341bc92a9861f7558f936477e1b8235d43690ad3655a1908463b8cc863e46954460987e3321d58370db11fbf155a40284786ba42bfe468cc869910c7cc9118ab235517416fc3708d0da78423aa8ac5537570b))
(k 6 10 0x6a26d543c08e3a5d36350b0d6d42303c1b0b0173646b535670e26607b95a2ef330511d08e06b5378e31ca26d9b07b9a8c82203dc3b6251c71435a40cd99ccc0f7350b43))))
(br 177
(k 7 12 0x1198eaa1e2a8bf498d88c142e340fb9546b8f6a0e266060cc1402eb8680a5e32866595a0f765aa8d403d54025de009a9bee34010ab1222294b80d1e0647c3dcc401f31150cc2335a1ab0b01b05ab01644650d840f00ad40506414a6cd43d548f01310aa524b047228f9b3f035131943bd)
(k 6 14 0x770fe8247f72e9b07992eaac30db8e9706d2e233fb3501ef8e07b9ada90ec31181f71b39916af255a88cd59c861c44c17989c836c303f711b550fbd))))
(br 157
(br 184
(k 5 5 0x7b9de389b3524472763e4d91e91a51ad22ab053f)
(br 176
(br 123
(k 6 11 0x309a86335433c8a103a18f803a18bbcc21f350c6238e0843f8e369aa7587686121ac461792136c7961a501c77038864c1ac610a94a5390bc947ee40f948529abd3f)
(k 7 13 0x10ca573614b83502988fc65431925c096361cd432849850c3102851a70384731022626ac2863200e86ca17560126a4a17abf2a106809250ed354eb0589694a2c952f7207cec039aa18c8c29706a9d60e16264a8bc01d8e3421791e61cd46103d28780f7528f99c0f731de40f71f3539))
(k 7 11 0x798e686970961c973853dc390292a7307359d03b41ccbdf92e424b83dc9461b680d6b61cba6c4f91fce3ec83f76d168c330dbac971de78c4b23c271a07c4c3b4783e1c440371de41b2420e1d92e3842d931cbc687e6034972a64ac53a2eb25071fc300398b19d84a58864c72ff071f4393)))
(br 167
(br 176
(br 196
(k 6 11 0x6a4780325136b1422684db4d53606d430f7354da095655b0934c4a5269f8581a8f04e1415099788ba9504ec41413a519184328f27c1ee033901)
(br 204
(k 6 9 0x25584b12c43b47f924a6181e02421c8fc066b0991e3f01806d6133f700c7fb623c721c978dc8623b0361a5)
(k 7 12 0x3580786c5524a0dec40b5d1867484095ad0dae0ed0e4c17881ad735aff985746bf09f787200a381ee063fdba5134395e8084313190062664934011f98f6bb1630a9b901e1a9414adbb67ee611c54ac3c70ec6b3e0d63c27371a32536036a04e94022e4854a160aa3ca51319433f9)))
(br 190
(k 6 10 0x3f0100f93cc3dc0674ec810c986020ccea183b0f30027f3369730c390131c6ad73b1a25f0c251f982f10f71d8c8ffd0e4c018fa34034880a27360fcc4c3563a44c7131943b5)
(k 7 10 0x1d8392d27d8e4b1a0e65c5de0952ed61c809a86a9efc72fc7e6012a466d41ed1778726b10c64ee4f6401b5830928065a0272358985a21827620a09ac494643909b25136b026a34326d865d6164da943b4319931f)))
(br 177
(k 7 13 0x1f08f1f1ba5244978f11a1f8f030501b8f0343123360936b0087b8d988031b00d221da760391f2d12a3e360b6a294027f21f00236c71a0055a8c8dd58936b8f48a1b0819478081f41c7896720a06d229b1943bd0af1b9b043b20dc1828c71a0360db69de381bd79b09b3b1ba511b360c82c3dcd47c350168f6e38d4341f2f194313)
(br 187
(br 107
(k 5 7 0x1db922f1f99c886578fccb4e2260bc6c29c30f)
(k 7 12 0x4a0326cc30301f1bc329712d5620a43dd225a184a46194cfaac6c3c4b9c41a36830b26c2689b72760eee71c3b9b107366c83cf1ed41483cf1c25079cd8f8287697c31376a4bc683e4bc68768178d8f8368d8f6896344b25e36fc1f46876a7589b1d8f9376a03d8e0dcd9287b52f1b726a05a4a0bb91f982db91842cd401b72366a0b9b4313))
(br 184
(k 5 9 0x13bc706c21cb43626763e00816d49b2441e0bb36122d8f0111e1b4a05836e38f053f)
(br 176
(k 7 12 0x11a3f902f1335562e3ae3e02661c938a4cfbc090fd36e2060fc290371d76325cdd6d711e920335cfcd78d0fb88051f7b0a5c0fb88f212072605a272e098186d29ae27cec2557fd7f50a6a4d81ee0ef0d240663c204cd4352f49a1c3803469629d3f712348726c60ef1c55a483b4d46b8497963c663c9bc8c30c8059b139336d5d6d504c130f7b1711f25)
(k 7 10 0x1c6545a58a5c2d7925d8fb24a0264a1a31c145ae2c66b80f9518c3e0a41b1256240feb80cb6d4168194ad99725c86ba5290ee21a1c43b2d031f12e769b0772ed931c690c9f63bc98658a94865a589630e04cb4c30b2eb051f2593))))))))))
(br 202
(br 42
(br 188
(br 167
(k 7 12 0x1880bc300b81c34f900b81c32ebb304c19c4e070e5c40d98fc3f0336640cbcea7d3c43f2458a2e8779d85da2167274b27c0f11184611d551ac1405a69870c0c092ccc92ea970ca503390793e0acbc78083313017860f6898f58256c91c7c42011035a67054c4fd4211eb4f904c130b02b1e13191d2442e858ca331e1dacc7dc7130543)
(br 177
(k 7 12 0x8fcc156cc865de079897a5990c4c3910c4e0452814864ec23e0290c8412c780b488635d2843696110c84538b5231e0212042261f9b0d29220f0c63c040c47f1ed63084c650f8c0b0c8ce0ca18983201bd1ed)
(br 170
(k 6 8 0xc78769f1f8788f010631e8632d625c4083cf0ece3491062c38686fa0861e78e4b90e043f311a2e432111b8eb31f3b13)
(k 7 12 0x324aa1bc849a1f92aae89886fa2a82546e4955848f23c437a7d0dd65da21132f086263daae0c45da01108025e07a3c216531cee81290c2863b1ad661814d9e1c682eb0e1a1be84b3b11a761497bc421ed3b8ee5181679703cc0f38d2ad99020e9dacc0b0e8962581c7431309))))
(br 184
(br 100
(k 5 8 0x2c148692e6f86890138600c1409c31a556e400c255625ac30e04c33b29bd)
(k 7 11 0x3982625877d68130d0f7c709c07b4144c084144e059c2589803021ef2e01ee13c73b7904c1f717a81de4e1ee411f01cb78a5540a6e1691ef40b6b0aa06e330caa064ccdd6128f8030bab050d00631c35455417e9840c320a6e26097c613e4cc9629090bc43b0ed37c305da1f1583b0fc8981e69a661a370b52e334b057db3))
(br 160
(k 6 10 0x781e067601998031a468033b006351d84010b636f423c689846872bfbd219b390c8d0183286c221de8382d30c26342b824cc0519431327)
(br 196
(br 186
(br 68
(k 7 10 0x265ebe24ef08fb075287213695f15fd0049dee60088e3a377ac4fcc098e9b8725989924b43ef04d863a3708e72132d5fd2ff1dc19a78d197a7e0fc746e0e5a4157f67425294fbc3f1d1f987e1bbd7f63d4b46e4ef3ff)
(k 7 10 0x2197a6210d84bbcbd4cb188bbc0701dbcfc3b67c0c35a16cb43007615e9acbd4c4cb218c68c079b5af4fc2f4e405a38fcc4f1c370388e2cc4c344a828741e3bc11ce20adfabe29e201d2a1c84da71c07330ed3b9d))
(br 110
(k 5 7 0x218fa2510a7f8cb432b504d30650ece9c65d9904621ee21a8c413f4d)
(k 7 12 0x3dc768d3b81ee7e04d0ecc21801433f110c7fc0110ec45a6d90877e38210ef7700f3f813baf890e1af1d0e3bc9c8165902408136b618fec3cf1ecc810799f8433483cc3dc9a62084045e9c8280f7610e6f477131705d629250a486243907b549cee740284c39619778c47e1e603cc3b4bb330cfe044b7741)))
(br 186
(k 6 9 0x4c823bb31ad664b9d99809130dc0ec609cbbb89ee2f6ce86f2ef658cb6f5f105de7fe870ed0e2611fd977823a8b0e58a2b13b4f33f9c7)
(br 190
(k 6 12 0x4ac0975e1826d6010704cb137e19b94a388fbb9c4e6f2db3004137706f866183dd56c2bd11c22c31381970210e83e1804014f715c3f9a500b798a2798ec3bc9c1305de3b130d87c7)
(k 7 11 0x29a0fe4bac7eac23bb30f330c18a187f228b7693c46132c7e85de7ea1e76630c034e208ffd5c133b97810fe41de977703bc4f78ef004fda1778ec3bc658bbdac028604c861c3b42bd872c3e8b9d9973a03cd3e4cb434f74f321c2ef03cec3bc6591e5ded6014327c7)))))))
(br 107
(br 157
(k 5 12 0x2d08702062720a0ec9fab36b2045ea62868d03e6c7f8c30ced2e0cc34d81e71a4323)
(br 187
(k 5 8 0x23918fcc520c567920272584268696809c8252aa5a6cc3290f)
(k 7 12 0x550ee5b6a05d2c778d1e4234f5045361da83250f192e22066d2e0d66d84005024736ee131e006441ee0f1131f36322d446120771db8e18082538e184d2d0d154465e3f34b390aa960b87d6c7559b0f0340f7430c6230912cd8c8380f70a41ee31cdc8abc643b8638e960681b9208c04266e3c235364a2e468a5543c00aaa3e1291978fcc3b97c686a05293947)))
(br 97
(br 177
(br 184
(k 4 6 0x9bc70f68dc4dc89360676018835625b5)
(br 188
(k 6 10 0x2b44323f1cc56605de8100cbd50cc400cbbc761e67763d99fc896914b82f5315680d228612f1c0377b32703cc7637c221dd6c88776b8f819b)
(k 7 11 0x1a4b43700a0f3ede0ec873e129f4b39f20ae85a246266c0f412109143d51661df4a4fc61385a16f38ab07273f910c911d938fe5bca5e326c1e677558d234bda47b98867f210c255d31c8642d2d51ae947c43014df643b8ec6a1dcbbc6b56259f04a3f36ab6a01ee78d10c0f7416f631ed)))
(br 157
(k 6 9 0xb495070d56f2109b81433f95731d3e619b9663b13a59220f9b137024d8799de378c37244ee0c9b2cd371a30cc5364d998129bc74323)
(br 167
(k 7 12 0x12a0f47b58161fcb784abf27630bc476e14d9bd54193267b51e3778fcc06ba1775c8f6b2d064140f2110cbfa12cd94a959f31d3e056f551f00c864d9fa8320f1c87a85509ab0d21e19324bda796303c32aa4b6a0f8deb563032868d02c0c9c7b40599a5c0f3b32cc9643c725d8e77234eec7b33f9005c902e547cc92529d1a975d27122320f9b23)
(k 7 11 0x1bac4a5d13ec1db1f65c87aa44775503c161de3c47aa9661da91234184b488f1bd644b41937a1c2461c245b1aaae20dde910d4bfe24668f090d900f577cd929710779f550985055290175592e231e249b331dc819b8f090f5b509448c6849bec9086ba079c684c793e9b0f0ed3618a58318f4319e3))))
(br 87
(br 157
(k 6 10 0x12e6abda2106786431dcd6ac1a8799dd0207b0c61816c405a51d9c8ff18ab0507e9f37c3832ccc34323)
(br 167
(k 7 10 0x7e3c6fc7878b100cfbed495232ad941a8063df1e1e006ac238f1909097638d11a4e3da1566686204440c8c2c1ed082aa63ac405a5e31f09c8c029dc3cc233bd1a040cb5002bde1d03ce36cc44cfa5c0cec2313847234f931c1e6c3008e82723053339)
(k 6 9 0x780d05190bf5be0f23c64a433328521e3ba8d8eab00c430066c8e049b13646ee97358f091dcb32334803830d0b)))
(br 77
(k 7 12 0x122018946330c7f5a488f780c2594430076f438faa902c3349860e4601c1858234b84823090702309070a4ee44646382303360ce3411c90034a26ee5c49bc90869bb526c8c247bc9b1f87eb41c01066025211a043e1980a38e32d0cd55c40c40a78cbc78974dc09669b5199839b34d87989b0f326e04c309f354b391fe312d0e0fe1c18b34dc68cac343237d)
(k 7 13 0x8ddc04440087446ac8d0f0ef1a03650961e601a7de2a81ac7636a0d57dc8c1c2591cb86605038f00d4bc4248c4bc083ccefc71a0d7d064ab4f87956c301b29286191a183383030472f1a161365a0546aa8053f1dc18409de34243bacd1cb32584b49193607b0cec0631e45562aaac649f0f77b529))))))
(br 157
(br 188
(k 6 9 0xc32f49908c32f990bca44b8988e1ba512e160becce4142109a6107348293e6d57c38d0cb221443cc5d0edaccc990ed440db597e38980a0f8bb323de2646cba7661c343)
(br 184
(k 7 11 0x30e5c5d07b83b29173905827cae9470c567e6132b313972c587ae096763a0fa643dce4143401a263d611a500f7c703de5cec5d18e4d5d6b9843b6ccd74b9fe192e0f701ee729a03dce51c1f7d70537)
(br 176
(br 125
(k 6 10 0x39c3fa1c6c5521fbd0d053325e2384d9c0f703c2f068144cec5c0ec3b5ce0f5e908d50d6301b72bfa5c3)
(k 7 10 0x3bb92387f2dda64b184391ef64cc337186c73b977922c33b7361045562f4ec990ef9dac73876e60a110b1317b32e70ff24375f3d287dec7872e07e1e60fa510c9e203e96e461a69f8f58421f83e947dc0d6300ed588fa94345289858c6992c43b70c140f82c1403b574859263c31d07))
(k 7 11 0xab0365c5a52a380525d1ced3e4348e42ff0c9e5c15cc61ab92eab0abc70ed5fe180d9739050730c0e1870c40cb9c82eb8d2199861e66e096260f718e380d61814dc9766722e831c3cd357a0a1a61a598603b434150c1e642b938434da930c564b35d0cfcc570bf40f35e9583bc34b0c3861eb43990721c13a5259ae07432d93))))
(br 167
(br 179
(br 107
(k 3 3 0x1c808435119)
(br 87
(k 7 11 0x31c3cc22264b8761bdc8b31f11879a581a0f9b999725601e6bb324cd58130f3212f07b4a50d1034bae27588f2404e41dc588dcb00dbdcbf411324bf10ae95882cb431fd10c393b538571cd8946349f2b0f30b)
(k 7 12 0xac2b95818598e459dcbbc318f69c4427600b5181970772f8e01f3b4319064e2d6663fa13d41f7208f811513b97780ed5f88e7fc4685909dd982bd6a183ef660b8e4960ca88465e778e1e613ef7e0fbfc8430f35ed1914a3ed7ae2600c550f96898bf0fae82043d4ccbc50c6e21aad44373919324b352897927202088226e47aad0cab030b61)))
(br 75
(k 7 12 0x161ee4b898162b1b0680fc94b27c761b80cc4bd3f05de6204f1d2e76266249abd3f1b0278e3903cca4b89b593e0ec4f1c2e346912d5c8d5404c7c36e22b4760f684b57ad04696513bc7131923c6103cd36ac146b43cc4c2d0c2187eb6adf8846c2c5e84d543da043c7615e84d547cbd308db8e1822c7ee9a1f922683fab19184dd445125d3ec22e86cc90d4d3901)
(br 218
(k 7 10 0x3582c970b4e457c94b064344b8322d1ed6300f30d277872e63f324c93e578d0fc2206474a1663e4b0685d1f37990dd5f0c9701ea21c868e6bb321c84b9d8fe65447b4269c95c8f472301)
(br 36
(k 7 9 0x1f01529c5ae3cc703dcecc22cd8e0f783ced34041b12c361f9a6d29c70ce40f0978e38866cc3ccc7430fcf0c4c0f8dc7fd1b2ce343cc272eb647e08f6c7f418cc826461e68614b321b4dc30b)
(k 7 10 0x1319034130f30b04c360ed4c97888f6bc481639612698e9713a5036e23714a9a178601eea32e46872638e026b87e1e03d44030885819c7130f31c4260cd8e263247956130f30b4323c0f511c8083f3009c8528fcc8c6366e09b883721834a51b4d0bc38fd)))))
(br 177
(br 107
(k 5 9 0x3d1a0e434d20fc44a51aaa108fcc3b088c9ac140778e26328608c3da328f01)
(br 117
(br 94
(k 6 10 0x288440f8d0460280a5de3da3286258374a2e664e21ba35bd4971d0bc6917dc844a554a7198376d8b1481ed2f258b85228a347fc71551102c321e60a1c43da0a0b433b)
(br 90
(k 6 8 0xa3f30d8dc1daa8162aae8163f20a0602c6c29ccc16045501e6160a76a22a81e6171a0d88d1a0468d1f9058197)
(k 7 12 0x5a0ee042f11b69e2c1428d089a3de0e4fd4031f35188da13b330660a2a88cbc8b014442940d35161f988c081a3f33b0b35c86321e7661fb9451607b5340f6b3a8828441b25a345c2f388e24b1c59c14cc0ec7f2234a089163f20f709f263e70de0c17abd544225fa4b3b058197)))
(k 7 12 0xe22206588038f2d0591e0a5207a880f4785a055ff290471f92085540552c985a681b8f2942c47aa8065c19d724c8e240c8177e21418287e74a2ac2c3286478e5a4430fcea47fd02aa81d8290c0e4c02d8c1634009fc966019db1876aa6b8432ef6518e7f24880cec7dd3cc771f783951318fa788db88021681464163da1083cc2205828913b18acc040b433761)))
(br 187
(br 107
(k 5 6 0x147e66107805218985986809c968392b2181b2f2971)
(br 117
(br 104
(k 6 10 0x41828a4468d6392620c146c672301ee57670bb0e3604419b82ce21c46ebf2830bb40de9d45b41ba8c0b38280526a0471c70bc311b026d173b)
(k 7 12 0xa3f30463ed3b2d6b017a9ba6d086e1fd2ed00c72a31ae716b47882e39a11769d99803050fb904ce019778553f3014052d6b0bac3d61182859d879d986f561836aa0582afc82d0d1bc180a1f7318bbc4f900c14ec3cddc0f322c3da1f9977a18576614815861f9a187e60fcdc46e0a1e61f9a581e6058fcce40ed3491d880546aa8c3391b0147b4a5232f3bc7))
(k 4 7 0x61588b49105291c452c90f184d20d0b)))
(br 169
(k 7 12 0x35c145a355ae0aaa005b31f81cc8057300a8614bb861311f819f785a05d7551f013a50fbc7c13d7050867600c7cfbdae5b26154a42fd44ec553ef61132e62d09f209b75f3d294a73294fbd565c0143cc029902c9f205e7a5035b63ef2d026730d630fcdea04e1cba0a2e94aa81806386eeb329d564817f948acb35edb918efc290313d71b)
(k 7 10 0x26320f23014b1132260b92488ee510f264435f8f89968d805b0918232d05ccb482609c186c1f0141694815542c0c028b54a55c18c8991b0bf60c2e5c340d2955c3097e974ae01857136eb175ce219391d28283c0340dc71483bc70f72b89828c8bf05036a2c299013d701d880643511f2d93))))))))))))))
(br 115
(br 94
(br 116
(br 145
(br 132
(br 188
(k 6 8 0x551dca40a003125e2273e848bd0aaf82b5f816cc9515550701c8a25062521fcd9855bcc0a838a20a5da07f3667a513efb5)
(br 164
(k 6 11 0x23d4ccbd070902e2289225020520496bec0954974db252ed14452b33efb1112510bbca42b628a2f41c1bad825dabda35b15500ea213dc7f25df6607582e5de520d45ea622f315d9)
(k 7 9 0x1d74863893501312625122412050de0ac6254249c075ec9dc4717cbc4514a458848be0e6d814120fe654de642f8381a124e6b9fc437bf23a28a8098928817d1888c26a09cbd4371f312a13126252095893702868023703a1fd890d091587)))
(br 92
(k 6 9 0x88a41e09c6a472287b847a3311500e224b09f60eb6d03db46622a1544417788c5804879a8cbcc0701c4a55272ef61b32315a6145af680d151ed93)
(br 107
(k 6 9 0x556481d63fa6200f8201d55148c3182883b7aa87580ef5f01d55146ddc03a36232f36f0fe44723c1b3)
(br 97
(k 7 10 0x3f94987b4c4551fca643da5de24ecc2a046aa0e4700a22fade5e6055096b3651ed429f8ecc129381e23ae954fe7a48f0411bb80d889487b83607bc759832a2a1d607583fc821a8821bd383db12622a07f8525de376875ad40eb1b0f745)
(k 7 10 0x4081ee0e4a9285e7261facc8c2f34f96a6f60d682a25015e9c122918f78b5c101fe1b5a8aa2bb8a29f17bc54b537b06b42f78a9264a02bd38245231ef16b822d45515dee4153b87e0f700e4a2a36038fc01d15b4073115230eb6b)))))
(br 149
(br 92
(k 5 7 0x1e472cc2ac20a812476137c03d45425841c741ed49)
(br 62
(k 6 8 0xd60bcc5584ad1ac1b3bb08aa081fc8d82a1d236b0467e9a0fdc5584243103f9076f0faa95a07f547f23ee308fe431996f1b9f)
(k 7 10 0x1120c6135a9a360e1ed07b41284c9815073582b724907c42598557fcfa8e36c217782397ac4988aa1e603cc4d2ef614901b776b0c584740ea7c1c9f2cd2584bcdbc610c20e8d630c28e0becfe47fe3090838be10b08b134cf838faa95a2481d6109b30549a59a4861071de923c1)))
(br 147
(br 113
(k 7 11 0x4611afae0914150eb0703addc5c988cc5c988cd13aa1fc8bbe05840eb609140da2bb9aa1b49b0a088a1f026af94505146c1fafc6c22b88220ef2aa38f838076f09eeee8a465e07bc549e825358474e0841b3457749)
(br 101
(k 5 9 0xee1dc628e112f4f924493b9840eb02e8a4484ac91a4cf403b7386ee0eb088ab55971)
(br 157
(k 6 9 0x2f7708cfc0f972251b11bbcf81f889347bc450827f23f1eb304414525964fd5dd242bb57cb34ff772ca888203cd13669208c091b773041145b39f61)
(br 129
(k 7 11 0x3e49c41f5bba38774734877e327491528e06cad52be18929784a0d50514074483577d55509c0e469304a1d617ddd146c246083ac44c903ac44c41b608473f93048c361d62243ac1fe0d87d0515de7c22a7c1c2b848224a771b182a303adbb6b4ee467e38d261d2102fc483bbcf82513adbb4070ae247c442aa0c2dda3a0941f542721230c60e36930915)
(k 5 7 0x9f549fc92207198480e272f47444d9a4a7c8c2f393)))))
(br 129
(br 110
(k 7 10 0x238a24dc93041d6075838882a08be853bee4de98862188aa1ede9c100e03e0918471f71b0eb089bd1f5621b1841cd43ac17d8ffc071138c487f823b99bb43ff54c6952711b0eb0e61f476f9414577)
(br 99
(k 6 10 0x7e607c1166a43a422c803875a983ee5303d4aa254523b087907007a90f5156247482b2d23f309)
(br 100
(k 6 7 0x3b81c075838d8ee463b86c77230fac8203addc741d34070235a46075ab47b54c2104117d8fed6a6820f4e0809230d8758122ab4841732f4577bd)
(k 7 12 0x450fcc7769045776927491dc3eb0fe92c621f9a881f4538da47e6ee82548e908c21fd18d8212a2bb8fcc548955caa31093529a548eb484854a3988a6960243ea9450f68560bd49183de6920944947f4592a4471b2a5543ac2bea9c40daf9345155a945772fbd))))
(k 6 10 0x2eb0ab81c2930ca80507fae58424e3d842504118a624bc1885ea2224d9f7d06ec222424a42909c47c09c42585148f05d115063c25841c610e209890512ef591d299101)))))
(br 151
(br 167
(br 110
(k 7 10 0xe934e426c7e181ca687886212aa455718d770f05adb9f5c781f3eb610c2776b0f9c48a8ba2e988e31e370fc512247ad1e0fdb988784ff35988a81ea22c483c45a97787d840f3078a6d9888220c8a8e20c8abb91e19b32b)
(br 173
(k 7 10 0x318a646c30822b2203d232ecb88836e20752c298ed9b09c851144f63d427d51661a59a38d8c60543d4117eb0f8aada815d524764bf0de6e6bea7a488551c8c641398c318d8758fb83da2ada88e478226acc1f1154502a4687583f155f58f504e3623d5b78f)
(br 145
(br 93
(k 6 11 0xfc622c8666131134aa7e1f66b80f72a83f4c47eb3d503f6c46c07f8cc14aa06c7dec6d45f9e87fae1facc25afaa683f5bcdc66d23)
(k 7 10 0xfd5e81e0ff07a227e1f80b6a0fbd9166ba0f12e3f111fed84f48c2cc941e2f494f5842a9e8344754fdc11d984c9eb08f783de0d1ea69825f836bed62b1e13624c20743debf3f598883de59a99669a59b089b128e0fd66220f7c4868aa1ed14c8c4d6c9989a220fd0f8b))
(k 7 11 0xbbc448f98a59dc2507f8fac4d330944411510ce3cfc08f0e3c732e468343f46a87f222b9283fc3710953246afa9ec798659390a7113f23c541fa6c815d5474f90949ee07eaf68279cca58ccfc3ec3c1543e234b03622666a8d3466497bd8c541a918543f43c0fd391d27))))
(br 177
(br 97
(k 6 10 0x468cd2e8f0f4660decd2d242f68523ee22f6a0c527a1e8e8ee4b4927014360db88f41be3191051a1e83223673e4891a918f38c231ed1904e461b0e67b07023709)
(k 7 13 0x7e2a0a6a4941b4684d44c7d9cb847afa895824605c3c17f048e3c7c36982bde2ab345053aa360be558fd54084bb8ba0f2a40a248922486c187b424642889c54ea8dc26441562c140f6ea848c94ac828ac83d4644481e231275929bd2a41204a7588b173eb12d240f904c482a1e074323fa090551fd193157832468487b8b21ed152953))
(br 182
(br 97
(k 6 10 0xaf078b28303d6eb41aecf8836b09b30d632c909cf4c90afb67a122a01262d6af0c44bac8c4270ca4730f966362ce7ed4b72ce7d342fc749cb39f5511)
(br 107
(k 5 8 0x3f1d2494b88a702535b45117d81a3a26edaa8cabc8fb3)
(k 7 14 0x6ddd2ee24b9742f349391dc2faed8481f5bbbb8c78479888849773f07e8789a08c265c4903e048daf93444e6cc0784632ee2a2a83d45551044a7b8124e738711b684eaa08c22a70248b04b9a6b68ccb827553f0175519150951f710aae2921e8dc2fc38be3ee25e0275f736d4690eb113aa84804622e6beda09c74275ff55192959)))
(br 147
(br 173
(br 70
(k 5 8 0xc2361ee0d967065e63ee0bc4194ccb91ac8278311a984b2d4ce0c971788971e2723c1)
(br 213
(k 6 9 0x8f5501529288c8971b6b24e7ac21fc7c184a390fedc5f5ed20cc63ee360a27a3220c3ef573d6117d437cccbcb78dc18f23)
(br 226
(k 6 9 0x23d5406b839295d9066b1590cc158f58e0aada8275ed0fb8d98209d84333912e13d1cf68cac833611c8f22b195383)
(br 239
(br 44
(k 5 7 0x1b9711036e252258638311b996636322dddc23978f)
(k 7 11 0x72d94b23d54194786319111587247b0a59b60c0fbcdab2e61845419595523d2c8c08382aa2df048e3e343b8c8e46c890c646830f51841b06d8dc4a4118dd6633ef12e46ba225ab09c8610fc44234efa306c3d236eb166360fbd54150d1ec188d8c6483075863b50fe0c4bafa8a48edc18556d4b383096ba0c6dd3e225123c18f7eb))
(k 4 5 0x1bc429a31c4ac643ef2ce5cc1778f)))))
(k 7 11 0x254588687de2ccfbe0c472a3211846270a696bb067a03ee55c4290a52459adce5741f9f18296730b3955f83192508f613d1c8718f1cdb8e33e388b1550d19b50465e248341f92354d5c9bf0b35fe39525c346403b6557c1e3903c33c64a128be149f7ea8523ef09e5c6325b1711b))
(br 132
(br 173
(br 145
(k 7 11 0x1cd8c4658aa82723db07ea1ef890223de522a76c548e8aade6b1bf1495f0ccaa1284e1ef830fc92abb609a1f933832c5541ee2a98e08682abd07bc87638910e669713a68220889d2e54814cd342abe1987ac5ea882e08460892e9a150eb054d76f24439998caa2a85346138663dfb60a87bc0abf062395)
(k 6 10 0x44a5d75223d610875511a778c91f354924e2c6023620fe96222be7a0d912901d5f290a57b620f58219a0c46be524e03d3eb113847a0d1d0f4fd554068e9560c81239739))
(k 7 10 0x3247dbc0fb787d84b9c9b828b51e8dd24154666e1e7e1b8e20d028dce65d7438a48289cb8829382c7260c5fa162aa4b835f12e565d0abc22fd456312de1f7322c43ecc96f09c2987418685587710506f0d1187df62aa14a2c7de3f733b519))
(k 0 0 0x0))))))
(br 101
(br 186
(br 132
(k 6 11 0x891387a177da87a710dd65d8305df6afd63e21c6e47baa30b0c7a42123a0ced4034bb44a71d518c842524114f40a13906661b520c4345c0d0dc1b721984ec27a179519)
(br 92
(k 6 9 0x47099982c8310612ca20db5760f7470bbc6a0fb1b48c0f5b6c189cb8090b0c8d696af0d43a1191c44c551dd89b08049789883471539)
(br 107
(k 3 4 0x1ac32b903c51a3135)
(br 97
(k 5 9 0x25ac3dd8603e41eb1778d47f4121e2260bbc6a3d61779a69f0f14f5b501fd6b1d1ac2e951931)
(k 7 11 0x481e235771c84f878bb8170f1394f502409024947bc0f11abb8774f5978d354a30f1024940ff0d42f1f89770fe46a721a82a3eb0c87de3904495fc43fc0f9a8451c090124a2ac3230eb3105c2292a5cef7207f4c41ea3b8eae43acfcaf0bbc0bbb97fc390e57c7711a2f0878a7a8451eb01e32e57afc97e8976d05f617df08bbe5c3c47f43b82a3e25e03b4d572ae0b098d13)))))
(br 179
(br 132
(k 6 10 0x46ec460269cbe5397df4e4b51b85de5ff309281d9505e9c270bafa590605cfdc5f2ef252c4dc239d25417a705d7d2db44a88c9c174ad397ca9b53319)
(k 7 12 0x2341ee1ed1c835570b8235e57da8058758f684a3303e6365c04979ca9898360461e2420fb4f52bc1f71a11aed4c578f8dcaf8d45062360b57a3b084611c0844e20bbee46a170b08c618e865840fe1db9887108e19f8261284b0623190cc171339537d01b6519bd))
(br 165
(k 7 12 0x11a2e46a284b532287f25f04696333129979c8460ba4eb217aa48c2410a0c2e364fbd5d7423c26dc93536a1c84ea904c1868491fb9b8c95ac2c9785e4a2c85c3429b696a1fe3e2068dccc20d64dc4aac84a58c8d66101aa61f812a7720a6c31a6aae29834578d170b)
(br 200
(k 7 13 0xf787881f2c208c241fc84cabe82335c132afa6217c2420e5425f5640ca7df407b9b49f310eb0711fd0489af4fa1e31a17805c6878aed1207591b465da26a60665e72066132a19868cac9a95e07ca344c2f12c6272178c465f40be1272192f59110e30ddd88c59397d0c4640d0b17)
(br 132
(k 5 7 0x902bc6b284895b5716b030cac18ae2523097d)
(k 7 10 0x1ab683de570f15a812188e36aee08cc409b51ef0ee39311c4fc6c2ba04242b84cbc686a2798d65c570eb02422713102c95713f256b1ac0f10361e23a9ea109140751e2ae12d71a0e83a2fdba298b08b72ef18c1fa1e2177a7980eb5b97787781d6308789a846ab8b71f2f0ff0b7e3c1bb05704978928eec9088d91988111ef075dc1d62ee0c2309b73f7d))))))
(br 156
(br 81
(k 7 12 0xd52a03918120386c61954ff3f912a121ee5ba7d342501ee4d973088f24946547c417c492604240d4244c1a84c7ed85c8e9242faaffad42a3e21217bd1c0758f884c78b1225facb11f10913556b012aa839b87c80b89fedf60d5347ac3c42ad898cf869438dc37b701c7424319f150f)
(br 86
(br 88
(k 5 8 0x651d1fc97a8f5982057053f52cb9539249f6810f103c40b1be0ed61f635a5d641eb536d)
(br 95
(k 5 7 0x8f0784a2c98a1f7b6556b1160f07bd163fa264382a0b6e490b)
(br 165
(k 6 9 0x3140a02aaa6e138a6aa121e2683da5da2b87d8aa14c3bc09553f715c2328aae28aa211849ee41c2704c2115b9470b)
(k 7 11 0x3605abc6e9fe6c846496357186d7142897783c6b01f6e0e164783c070b710ef25c095912e9d61b7821246fb0e2685e607db68070b0f11303c451d91240b0f1136b012d6b2aa02c3bc0788aa5c2489d9e28977d87037150f054e24702a3a0e16094248b30a5cdc4d54151852e260f905b9))))
(br 91
(k 6 10 0x479341ed118e20e26590075a4b2a3ca212388bf71070b6b0bcc4d0be24bbc0f5448789161143bc97c55ed0ff27c3b40fdbb1671e65237d11ed63e83f43c6eb02726070ed04c49d90d0b17)
(br 71
(br 95
(k 4 7 0x7d8f6b0942c5de7c92fa1e25cc36e490b)
(k 7 11 0xa84858650b1c5240f9f23c8f1b8782a1612aa025a40fac243a23c56dc1c3282a6eb4753084dd6c38a36c1c1f58492586e42cf40f707e91e0f4d2c80743c56612ca17d65ce31e0f788f2484cb85b58094fc7807b32087595f70c0ab08610b0543c243581f2163e9381612c25e97a15090f1d00ebc92e435a2875bb8ee5cd187887cf837b87e87881fa3abb4935))
(k 7 13 0x32a983e4b70594ff5ab296e0ff61894596693864788b5307d9169ea22d4e445345b7584a0908d5cfdc1383dc1c2357b90f0630f714d5c1c27056e51c2cf413094da2f0f08e2a162e1128236a9b282e531535)))))
(br 161
(br 81
(br 186
(k 6 8 0x1ae321f60bce51d4c0c46c8a3259cfb080f492240a0719592d48303e5954c390be368319b313)
(br 165
(k 5 8 0x1344d0517ac85e26319141f60e238bce43f0f)
(k 7 12 0x360e7d20d6441915649501d6433314ff3f91f42641acaf8121ee03e44ed4612c92afa5a89978806cfedc1c03e624376a260376e7e317d03ec9633594f301f2c107db2914fa0d93efa621cd141cb6cc99499048aacc389f4d2d4fcc07d97a7d6a2e85e9f0fb4d3932483d94a88a8707da0c7d1b0f725c66b30cd4c093f4d066b213b51905)))
(br 86
(br 165
(k 6 8 0xf2b5204a6be2c54d6a1f607ad51c07b783f1fcb7aa81f87b79e4c63da0e2cc321f87c18724a924955ad98fc643f0f5559)
(br 179
(k 7 12 0xea986218b794c2ac18336ab25f222c4c5a8769177eb23084c0f351b90b36a6a1460f3e106c9428b79f98a826879c186ecce41ed0d8585113308c21fe06df43b47e2d44cfcf0d042c83c4547e3683c6e43fc3b7)
(br 186
(k 7 12 0x8b22ed4b3519b5041304c3a3e0787d838120fe8fc2a1eb207d6ac229acd1661130a63a1b14c7e1f60e03ed24720fe8547e1e0681c65643cc29b7ad4b20982bb55bd660c59b514cb559d32f900e6259a5d64fe42d43c4b22a3f0c21e2590f303c9a1d0b22a6131a341b907d6a1fc819656eb03c32975d5935)
(k 6 10 0x3ec958316e2f071b01f2276a0260e3e30a54b70703b6626362c95e0c8b2cda978807838f21c485bdf46cb30260d04e0acc1a798328e964c4593587))))
(br 91
(k 6 9 0x1d0fb412989a3f298384219328fd641303f595519053072c8a9c828552dc3e3f0f31c75c1cb230502029ca681b0f36b8383e47a681f830dd898e541b577dc3)
(k 7 13 0x166244cac9fc83120d6624929fe1660c1f6beb5061957d0845e0e224544cbc4192defa3610925ae1f69e6164d61c1505966320becc2a308261ee099469c1b47a68c87e1772352cd1e598fe2f0c1449298d71bc843ec1cb503cd4c53651312409599c8050fb2242a6a01dbc4895ff5980a2a1e632b2aa098133787d8382fcca0c875519593d))))
(br 91
(br 176
(br 95
(k 6 8 0x6419bd0463259858981607928bee201e4a710fbdb01e2dea1f87daab58b7098880ee20465e63f0fbdb4381ee13057d)
(k 7 12 0x711c41c5e058398f3291eae2109126924a04ade2075f28b8b591e3283dfe48f6b1c80f107717d04a2338be81d60ff547bc3f776b026165a8fc6414191f88c0b1047e320eaa1e62d49a55190145e260e6a489072d4623f556b03ad128b1ca1c39057d11))
(br 171
(k 7 11 0x70b01f9f4d5b81eaca49b8be8657d23c7209858b24b0fccc641454b5839531f00e320721232216bb516a32b2aa1e600e3efa2cc3851134e4b58b190508959038c80e44a3ed41951c1b5aa8888f6b0c4d67221c24d9eca28633202c991f06165983f56a5a8fd48305551917)
(k 6 10 0x2f59924e22cb28710f1025465741028b20f10a616118c828b2209644fb5307556500e05530b2aa0c82a08a8798fa028c862531514d94533f110e2d6178fcc3c358cd9807193f17)))
(br 86
(br 171
(br 147
(k 6 10 0x1660c36b5164075a9758d45c299652e12b53d04c194263de8f110911e1d1f10ca3a4e2c86d6a325a89bf58a609d9564161f0fc6f5402595640da383f4e41b972155)
(br 149
(k 5 6 0x3c6ccb71f083c1b31307e3604f056e3e0e04d55263e8351d478353)
(k 7 12 0x83091945949134da511113166511112e131e44b2be8050901e64aa098d8091b418a641d9cb83f5f403f5547c53931869a3d28c19f99c80a2cc1436fa167160a260ab62958312b726507e4e3da4a90e248bc54e4f460caab2a25d34f43d60c240bc425942b6ab23788b4d07eb19b6052716e1fa4aa681213551b0a60b263180bb22cac4c1d955b50719)))
(br 100
(k 6 11 0x204bec0b1970c092f9342688b2828b7235a9ef480f5941e8151adc8cb71b070ef1ac89024ca0b22c65342307d8bed4c1c04414e207195955)
(br 105
(k 6 10 0x64254d6ac21ed1665e611e083ec079aa8d482b32bed43c40f5553ec551e81f07daa88d6a9838e2072b924127d0940a071959)
(k 7 12 0x2f3b919310263d604cf43eca359304135a97983e077b6db8721959413046b30979847a30cac9888e3f707ac23fa4f707ee7203ecd2aa54894f584bcc49e9a0811c148d2672daa62a00e9c846329a89072f302a8c9799ac8d07823e89ee2ae98112f30f3070f1069c5888c8a70788887a5f613d65e6ad1d208799ca983f30248e5e46833e82f69798387f27a831959b3))))
(br 100
(k 7 10 0xe320b1270cb90be03a689a2e11a98c8880cbec5a8828a60bee35acfc87da79906b513dc4e5bb99183dab54f30b3062c82eb525235fde9012e383012be461de7a03ec776b0365e174703d2f6f5044741f60e1e04892d6530b0510fb2b446a60e1182e3de20845ddaca3591955)
(br 99
(br 92
(k 7 9 0x482d946b012aa0e048bcd622048c89fe154fcc0ad21184a39c82f470999411838cac83e3500e0a3d20c7a075500e6a1fc50f303cc070507f43a253d026463d0099d1391827230fb07552f361)
(k 7 13 0xc4656e01e979879d98c4643a03ec3c122f01f6aa329a01e3eb54103d42e1ec498db838193104a1f6820190fb232f33500e1791979883820c4656a1f6aa4188c094c48c3ecf5acb511c4717154473935c4a08982aa3994fcc23aab5812074b32355071959))
(br 105
(k 7 11 0x1fc87981e6aa01cc3126a03d21896101d2f36f08ee923c103ccc31b1187883d98550d47bde46f6083ec7c27dc48131f1ef2506d8655183d23eee3c8f6a081f36a0122327493e807daa8392465640507cc0f98904a8e1d0985b08552307c87a067541f209557f5126233d029558c1907c8552309470753)
(br 108
(br 186
(k 5 8 0x3d490cb083d8303e4e46a68e0c8bc479782871391842c323a0e03cdc2921959)
(k 7 11 0x321792ae32564c64bac0748cbc0e8884a0d84a4b587104b5c780e16449048b1d06cbdf70c2729932276f0823f91f9b1da84f7530328e09593846f3f9a9064948c06425640587783cd4e0cf40b2c9f4511440b499863ee27611d2102c249909a8e46238da3cbc378d9c24f7230c21153077806bee094c591f70f3831905))
(k 7 10 0xb7b502a8bf43edac643d0bdb988b22f32d43e820e4c20e8983a9838879f982f1128784cbee409be8318b2f1f45e1e60a015a407094bc3c12ad4bac130fb04adea0fb556b171f4232f20c6207f352622aa9918782618c26d43f9026a44a46836b3dbd))))))))))))
(br 184
(br 151
(br 110
(k 7 12 0x177dd8c267b703c6e7e119a8370f886e3d5cb99f873661fe1778d42efb30c21e7eaa2cce4db37878d83f730dc1e3601fe82f207c361df66c2bd452dc5e69512c3689269facc4101b0327e87780ff4fd2dc0a0ebad0f68c075d6dcb99f83366c2bd47)
(br 173
(br 177
(k 6 8 0x1ea5d0fcc66eb290fc45b38f07b48a2907ec26e8f9103de639f7228661b14cfec5929ea8f686397298fc13acd180ef530f50d19)
(br 182
(k 7 12 0x3b89cfcd9b30ef14db4354088c1fa11ec3860fbe3dacfc6703f40fda31f83ef59810efb308c1fadae603ef2eb233d99e43d01904231f8d65de39dd83f65cb38f1e6c47ac0f452b32edbce1f88f0db31b)
(br 147
(k 7 13 0xc6eb11249b63c98cdd67de139e57584b3298566db6497c97fd61034460fd0221ef01cb83f4233268ecdbac0dd9b19f79662987e9c60d975d3901ee593f07e853112fa876cc13ad564ee1eb08a8b13f2dc3f40d9714e1b3f1665d7f47bc0f53068c3cace578c33b52b166dde811e81fab30d631925c1d60ccbeb678206c15333fb78f)
(k 6 8 0x12e910072e724b83dc1486ca83de63c91912e3d611482999d987b2e722487bcc625cf41ef920a87bc0b2a32be2cc3d0687bcbb2e72034740ec48a92e5fd1ef19db))))
(br 145
(k 7 13 0x3ef5a8230a494fd2e25704a767c6162875f06ef896aac725be64b3b51af6a268682ac86f318aeccb302ac87a1f77a01a3e3d6339648f33db86efd91181b62ee1fe068d81a478acb80d1e87780d1e8778f599c3f51407a44bd1b01db2a0a3da0d47)
(br 194
(k 6 8 0xe338d5c590787f1e38ea40fd3947a492833249f987e6d20ccfcd20d24c7a380f8b0fd25c6453d)
(br 201
(k 7 12 0x12c1fb2222592fd6448ce8dbe112c25f527b9f8661faa26e03fc2251cdd2c3729999f867330fd0f0661fa164ce5ce4199fa5e3c2cd2ede6e1e8dc3d25c3fc3ec28a06899289b8253f0f1c97d846531facf64079fa5d66223f6059d8f1929c82517c4b027e0fd0f30c3c916a58422d9c79eb581e8f0f5be51374749)
(k 6 7 0x229e9326e2301fb1ebb50fd1047a8f08a7a720dc7ec590dc7ecfacbb07e8361de8a5de5d8f4199ec78453d392f3b3))))))
(br 101
(br 92
(br 186
(k 6 10 0xeb0b80347670b0ee0252aee1d67a3b868c8976d350973d0249537195903f43ed77672ef0640b0f4770d193f0ce1eb770fda3)
(br 179
(k 7 11 0x12e0c32a324a8f985c0dc4c8e0677095842d2c1f311c6a16254645c7c950f9a5c2e0f90756ea317783a2efb907cdd6691725cd42db43d12223ca9f592aca0d2565c1d3f1908c1d3f00c2f4e570b33)
(k 7 10 0x1a963307b46b591665db4091665c1ee2207da190b0d0678c5c6f2c843cee30544bb68cc34274b0902e9631a5cccfa720661a0911d48fb2a32348695777308b91d125a5b45497f8122157330b3d)))
(br 100
(br 186
(k 5 7 0xcc3565821212e42096b0f4bb0f701b0858095ab5af4238692a3d090ee3395375919)
(k 7 11 0x19ca84beac80b1fb02dac373243d48f1570bbedb80d8e85c09957d6101f6162888e1615f070df415edf0417036a4e31b836546564578896e01998fab97712a3223d21f46cc3370ef09519113561036f414164460da9488667d08e96c32a322292e92548c897a92125c25ac1fb42442d62b83dc0903610b3d))
(k 7 11 0x1ac3313250d8d21fb3ecf8732501333250ddb87ec3f4125ac2ef04e1a3e32da0e8e4d6028c817c33582e33761f4aa3d090299808b6b581fe6d2a52a66326a0186bce0881a326b6d02ef07fdcb699dbcbac83230aec931edb80fda8c4eed6ece359f0bbc40b387a27dcd54bbc13351fb19c333db70fdb5)))
(br 111
(br 165
(br 147
(k 7 12 0x5c7e62261022720bb7094453ef094fcc1b434aaa6162cf544b9f79fc8ffa42308e41140adc7da617ef14c530f7088f89667d6bb52920c2169614c2d2e3d61554d12332a4555d970eb0c21ea30c48a9610b5f509)
(k 7 11 0x5993e3f625c3fcaa24a5c1fa66721196a1fa1543f54c0fcdbc844e156244e127e1e0285484e0f3534932868bad9328a26961051fb0c3663f0f886707ba9b6b9d14298a61ee372a82916d557470b))
(br 186
(br 100
(k 3 4 0x5b0cf88e6b09)
(k 7 12 0x27c33da87ea5c0b04c0fd85b087983f60fd8170b13c1bbb304e8e4911c23828fd80a6e0d130161de210161de8e2fab584a98b21867c07b8bcc7ec3f6d457b08370f91303ccc14705c6f1fc8798fd85d981e6058e8050162d1c16598fd8341bc2c3ccb311371303c0eb6b09532ef0058341237c1132c8449852426163f7661291c2509d1c7ec1a2843cc226e08a4816370758470b050953a3))
(br 179
(k 7 10 0x1a44c6c83cc22264a25d64243307992e228e7223d796e0b89c510749c28b7d2c251d4c473759a43a0d9148e079d9cf825845103ea61ee0f94c3f407d83cd4d66298c10f3b32fd372cc513fe916375a8afbaff89a07eafb8a21ee5fa8e05ecc1f5361130b)
(k 6 10 0x49858161f60664b98d7d424fcc068942c0b4f884dc7ec049f9b089224858970587eca3d65f5096bc31646b0787e62604d4cb26e12eb27e61954dac24441cb58fcc0d0b1787))))
(br 91
(br 176
(k 7 11 0x724d5b984264a8b711ca888e5f4214a894120fc7ec8ab74f315d2a090ef6b094120f90240d3907ec3f7302494726a07ecd45df76d0e0ddbc1c9bacc0b3f1fb5516e07eecc4c2c5be184c1a957d05)
(br 171
(k 7 12 0x970ef5799769b8245bc7994140507e9c8fcc2eac83f59a32c453097d0faa64bac83e230e0dc4c955aacaa8b14aac95207b9776d14269f81ee95a31943d4959f7d05044262e324381da51050fc65531fb0a3668b2cc3777d71c89858fa2512e7e795a8484a2e03f52e3c92a9897a91f9acc381204c78530919556b)
(k 7 15 0x2251fc604a7efa120c8b8fa3e8247d33b31f4ff0c2984c3809472a612d2b55523c722e9f4261608e4c9509f18c828ae07f8211771ca6adc4d5b8fd82b90beac81249610984bb68cc22a70e2b82c966c2929f990c2929f571fb0426eb5fcc816ae26aa0c2136be08453412b5f5433c1572cd3f2a0e944e4d72e8bb535989859ae95190537)))
(br 86
(br 171
(br 104
(k 7 12 0x5c8726b5c9778d42a8dc0bce0c924bbd03a623cd4921a8c8a9357d06a320a0da6a92133f3270fa9a0a97d84ee76db71f47d0b07a12b164e0ab2322c88f095502408bf5d49eb59f89ee0c80a7ea5507a92d3672ed0727a6bb903f6597781b30240f5548542ef4d393841a89ceadc2c351e89a1f9051953)
(br 98
(k 5 7 0x3e9ac390e572058e62524d712ad44c7ec67b7)
(k 7 12 0x16e351904a16ca1af040c8d7722ab22e524263f64a9ac13894de32591c9ea981e6110b82f726192a0c9768a85d64098bc597986b1307ea0513170263f6a207e6ee593d29c09bb96534154e06cc7d0aa778f0591a8b22212aa16424f595ac6087eca6ee35928583a32be84ad6027a30752b1eaa4f69e848b14af387d8b270559193f)))
(br 161
(k 7 14 0x13194043721109593f07e8782c47ca8c80fd0536eb130b5723c23848843e544c824e4fccf44ba9c38a60fd04ecc137d364c11eca9aefa14664975fd8898c8425d2cc4c2c14090243cb3108fd8c1571342c4c094396e130501e428702821056eb4d1b29759adcb3c1099503f47e2f111e3a0fb05577dc3)
(k 7 10 0x12aa3d6b18612057d07ad6b700a3f64e03da5f6920adb9096e3ee0848580a1ed024155532ac20a7a3202c42491fb00b829e8cacd987a1eb48133d5721c0f550fc0591b08e4b27a1202e6508f2b167a23c98c82565145840ed470b0553)))
(br 126
(br 92
(br 95
(k 5 6 0x6b05426162541423828680b26499621305e319)
(br 77
(k 6 9 0x4db81e6ca0ac38162ed0390b0d02da6fc0684c888b0f953d0bcd5a02a726137048798d6677755)
(k 7 11 0x813d1a87287064f4aa121852239194c316320a0f4dc498c8290e04aa8b31905b11a43d04b58e34982922650919271f31840d15035940d034561cbb1778fc39025845de1e60799aaa87d6238a80f339b309594130bbcb30ed1d07d94409b915c1ea6ac20a08c544732ace2c15390dc6ba9613d0b)))
(br 100
(k 7 12 0xf9064896b0903bc6b7907d857494581b12bf20d62a1d490f50b064162e1b82c8b7dc30910f37c48a97d04938322e08edcc208dae92d6167a45af4b70b96e0b0b96e17e95fd06f721ee185c3bc9f0b9ab081f2650b316238b8c888b70b07ecfa1de0f46e7d0ef1acf85d44140da240f7a4a788758326ba32f46b250641b6b0121ea16c37603dac6b0b112b26b197755)
(k 7 12 0x3f6179b0da96e130bb3cf8c23587f3129200b610ff56a48fd8c1190a2122880fb9fdf18b8cac87ee040fd86b3d02aca88c33580a32b202d247ed84bbc191677c090dc0f56ef0d8aa169a07ec0a3d9f0147a33161161002f1ac9ac645cbcc177e080f3611867c2ab085f04bcc02d847461b08bbd247ec04e18090be1892173d6b0142a171959bbb3)))
(k 7 11 0x3092418534c1957d0909afb3e26a7d66264a8fcc970c83c3fc151765db4f44bac817783f73ae76d9753871bd2e26be82627d35f70cd925d62b24abe96226320a048de58828c83f9f1fb03e51c30cf83366578bcc5335971355)))))))
(br 85
(br 88
(br 116
(k 7 10 0x8f6107eca47e602f5f908b2a08a33efa0fa6e1d152fd623c1cdcbc2f496505949631501fb878bea88110f1619f0f18461151820f16109054811080f5a909611d02ac21ef491f49a1467c4250f619f0b)
(br 101
(k 6 10 0x530b17683d2ab58a616ae07b8086b9733897655308f6b3f7590596b0f7224a61fb420fb1a00accb88a1fb0fd12ecaa6de25e165ac160fd4b80f16553490c4770fd8118d7dc39f)
(br 126
(k 6 9 0x650d6922a2c83ac04b09643cc05817d08291c5965b54c134bcc231a20a880f51878807ad1979c68c40f541179f)
(k 7 11 0x6235abc3897789bbcb8a6490d68a2f3298987e80f770c2d6c307878cf94233a84bcc675dcb9988f6b1765ea0bc2087589aa935de5c4b87d830d0a08c43ac610f19f1115f2e0788a2f3298987e81fb0fd330b20f99701e2820f9f113703f412494f81ef30ce43f5b43084877410ecb9873e223301))))
(br 82
(br 98
(k 6 11 0x1887f8780f79778bcca7426194cc31ef2845e69b5a6183cc634179dd8b51b00a015f90bbd46359cac5d8c70c2a52235442f3ad01e0207bcfbcd60989c37d907145f63413b56733)
(br 104
(k 6 10 0x2bc3905818a4660df9c662287b46c2ef0f6c682aaf051102683dc1e342cf41b1ac150b8d1701ed312c94a3c1184a643eb05df728a1ed033901)
(br 110
(k 7 13 0x3cfbc5d2c3fb8d06c6b8d02e5e6976a00a362e05e63e976a5de258a7609acfa235fe0047cd6a01f0c1fb01a72ef07b42fb85818b8058e9a63b4936b1a40f1b8f838a89ea2ef02a02111f0d31da3f60e70df4a4011f5aef4c400a88726b150b861170f51442a1703cd71a1e9b8a2170a98404442ef0d602ee479c41fe0543b4a31b7637cb158615312b41)
(k 6 9 0x2c0f058160a2e308e4dfa7945de816059a5744f7091fb8fb4a401d85ac1a5745c2c01bd0f753))))
(br 70
(br 89
(k 6 7 0x2a62342c030100c5e5c1fb0cd2e329197994c3f46112c2ef0f13102d4c2caf7a47d1f4a57a9ee30c1ebeb51f7743)
(br 117
(k 6 12 0xd60acbcc3f60a3d030f4dd1b660798f402af52c5d4c3705d863330cae343f4330d80a3d3703e4ce3d0b8ee9ee1c8f422172ef8d97)
(br 173
(k 7 11 0x8a2f06d1c2c8765c59c780814f1466c20211a59eb584880d745d22964bc358a607228ed9e4808531849a2233b308ea6060a720413f36114a1803879a2482c22bb32343f70c46e185307432348d051848e873da1ff912bee5ea4b92e1ef0e17dc8605474781eec27d6018a40fd29c6d08458d410b)
(br 159
(k 7 13 0x25c6f324ba280f6901faa25e94ea8b34bea8fe78e3402a986230cd2d5437702ed2a6005dc3f514592f41d6a7323e03fc660a756365c8d0fd0fb03947b58728fbdd512e2e6b87ed7a0200a19fc8011cd983f52f3236148ca21e1be829bd089860143607253ed08ae84b0547390d62b4b07ec0486978f23)
(k 7 11 0x8d9700e8646cbe081fa97450376625988fd86646cb878831614b9798163d07da470b430e41e02a611c06a64d2bee432a58dc061e607be192e07f18035f7873d21853b34b82e562c998b23e965943dbd4b0c262330fe4451f77434121)))))
(br 64
(br 110
(k 7 11 0x10c292f0c4452630d0c8c0f0ac53860190d6a05d981fa623f7121485e65ea0b0a418a381a2872970c40e240ee11c33129006478098a8875896290f16b2d44b2f32180603f4ee9eb6a2f321cf88d6431110c1e82c22ec0ff770325882b32b13)
(br 98
(k 7 11 0x5206caecc6d14988521b0027d68b0ff19da8a1070f683da614901c361ac4eb47dc24b68083da3704eecca1fb3304cacbcc07c898f42e195246b13b903cda020085cac893094a282355005b4051e88e07018d53)
(br 104
(k 7 11 0x2300235aa802ae2b93c41d71debf200ac8262487a05130f50745e5217a93446e634931188a0eb8d1540200c6ac87f81d61fb236e4b246964a42691ab25e2c8dc4c46ec09b38650987899e34133391b5a7753004018d5933)
(br 108
(k 7 11 0x2483a309f58bc44042c82544a6058362b9f5848bde92c296002c38608412c21686058131fb5110c7d60b6102c860fb8fa4d4c0c3cc224243d00a483eb890308b0826111707ec0f109c587bc01592bbb07ec0107ec0c4d2b0ff02207adca2809b9009720611538d77)
(k 6 11 0xa5460b25292da04597925f43c40f1896510492c2668605825930ae7a058d0147d94092a8147a5201c922a866a25eca0101e6018a5b474d9490b4353)))))
(br 52
(br 98
(k 6 11 0x3f6490f19cad0f798807b57e59c3e260f7a4b68043d48b007c8f683edb44d9c1cc4984040f6e44cc26e6605eba1ac4dc41ef0f1b0e4bf23ec8c681ed0f3372b)
(br 92
(k 7 13 0x4102c82dda1187c0301606930fd9e28093930812160258406ca960268748eccca1216861e6338cf3e2025261fb312e3b5a0eb39fa92e0242eccbb41948ece840581da3e93b3285943cc0f91a720581d9d199826046340b03124168601a5b288608e7d68b394bbd6d)
(br 104
(k 4 6 0xc5004bd4c40500a4c03184048c015933)
(br 86
(k 6 8 0x3c41f9878a485c0b069210f591503c42256849908a878a09258407d64543e87896435c6898b806592bb3)
(br 84
(k 6 11 0x5e0d8480101a4c361509054bc03490f30ac24858180b4b0bc4e3e8dc1bb00b1ef4b0180601b7881454bd2b9f)
(k 7 11 0x651527c12c204809613947808c22f54582c0c01074921686004860e1183b40105e09655420a7f078c7c0242d0c05b081c980b170a86bbd20845846c590b80f9891381b0f34484b081b02e25841317031045e1311112bd09c58263de0fac958009f59fec1e2c21705c05cf8b08183de0997d1e37412b9fbb))))))
(br 196
(k 7 12 0x2283ac0f591857a30875d68c266860183cc0b4697a1feee3310c9ee2fae5d21fe4680cbd7768a04c1fec2150026b0ff7719aed66cc005842a0031a8b665e81ec286ee33410860fd10d7ad141d61f4610f43593100207a1a48860cce6cc010fd2f16622171353)
(br 160
(k 6 11 0xa984295e882c20230858c23087807b8fdb08598815593099a18ad6107897a61415dcf86208db4628a1fa02d32da05a180209ae47a018d0fd53)
(br 40
(k 7 13 0x164aecc329f415595ea180b4346d9bb80651d5f789098fdd9999660ac663f76a1fa02d0c1e60fd04ccd4c19454576619401593eaf50c9346d9bb81fbb333026b5675987e8d3550160f3234319a9f081f57a86ee1e246a7c66820090c0f18d11dc645b5b33f90234b46d9807a8fdc2a1e0b4359bb8448fdd99983f4431983d71916cc43338d534f9)
(br 28
(br 208
(k 6 8 0x10ddc1150ddc661fe0b31a862c99a089646bb8789665a8c21e3ba28bd690fa0b09610eb4331)
(br 220
(k 6 11 0x2d0ddc8d0087e91259330cc573488ddd6611a997806299983dc0a6e51220b0e183f6530b430ce31452987e848338d0192c4c0eb0018d770f19f)
(k 7 14 0xe700fd730723d1a1b01d539c7c4070c43aca73a10c1c8f011f710c87012701e6198a9decc450fd24d4e841343f57dd7a0f703c42a02d0cc4662f6cddc00a287e84805805dc66864e3a1657ab377062521fa3695486a65e0192cb329998981d60f302ab5770f19f)))
(k 6 11 0x2caecee0ff0920b8048621da86c3cecc748bd50ddc3c45a8de0fb8d7719a082a865231b1fb05ea960799c878d98770f11843acb2860fd31))))))))))
(br 175
(br 117
(br 186
(br 188
(k 7 10 0xc1b34b8568d25a988b0301f6a697c225f04d67f25d83c48d354d6ce1fa1980ecc23a840c0f30fd53a30be41fa0487a8ac22b5582518ac0aa6166b0318245672ca7c33b587e8da0fd53292ef04b07d505e529fc107dece17e81f61fa9f8d6b07eada0fd149760f34b5335)
(k 7 13 0x19b383c4334f7115663307ef081fa7f229832b087894c3f4bcc5306f1ff87897c9984ff0fb5ce9ee415f904acddc070ffc3ff1fca7987de076f0f1354d68a0de167aa61fa5de60983ce2c914456b6081faa6f26a0355d098d07de0b1b87935078d59ea83f9071f7acdc46c530a7320372f1059d2286edfabc227d04fe4591abc2a65e612e1dea6590377917eea8a6c1b18d350fb))
(br 179
(k 6 11 0xd56305fb1a1f60c6b38bd51b1948c7e60d48cd504812d52997e85f56eb6a9ff594e31a3758ffa6538ea8d8c61ed0d84e9bbf5562a61f66e160535d29250f9)
(br 165
(k 7 14 0xe098d128dc3c05deef26a61621e1f603c6f2f35363067815b83f5667fe0a43b45f97ccf885fbf8ac614ffc1aceeca9918b104c0812b1026844701b75a9a2c688a6335d621f66e0d0b08c4a0d6b)
(br 123
(k 6 13 0x2e0c66e124fa46131a05e36cc118e26b1788372f16f279878846d91c58edc370fb8d0fd33024711b85df4ac230cc6a024bc50b023e826de341ada96f1b3e1aed40fb1143bc092f18d0fd29)
(k 7 10 0x450fd5e81e34964f88d6a0d2584bb78a481b614b87aaf408c243d512bd078d6b046960464f301c3ec3f52e661854c38bb81f6db2e2988a1eed92fb87e87ac68582fb4b591a0d0c3263fa01c59a42c03c7f40392b4b5823b75afb859b7591c68496eb1b0b8517)))))
(br 89
(br 157
(k 6 10 0xf7328d71295acc5c27fb288c0da581e766c206cfe41b36d96047eee863d0c236170944d6118ca92317a9ee36811fbba18867a1e03de340f305340d9288c7bc14c08fddd0c69170b)
(br 107
(k 6 9 0x358a40f69a80dbba18d4247aca1f78968e3d09b52011584c787a0c43a1ef2047eef52139a422bb87bcbc950c0f7a18d425172b0f)
(br 162
(k 6 11 0x2a42190b270443d71ae25e707eee868a162d525ca4df04009e9124b949beb8d61b879287d813979a1c9806d705f2f07b9521ed64a36025d53f0934861478be1e8a020f91ed)
(br 147
(br 113
(k 6 11 0x3f0a9e30907dad410d762a079d99ffb648c229e8020f5093ef6103ad6e01286368d450867d66cd487a024600a344084da83ef05dc1a834cc352b08c3e2810197)
(k 7 12 0x21a28a66c9f7ad526121831debf2a15c98661cbaf8272f87dad4975aa4c24f4a4290a4b38d018460521fb731aaa0a49406175b7023f774307bd2e6a1254806127aca3541f84aa4947bc3f7128fcc33269721ea12c20027d625a9087c600daaf81b0ea184bb878e20d08c3cc25118098ddb350e27da69171b269231bc6c2f39343055d9233d0b))
(k 6 11 0x6e711744e7a3779fc55ee129107c81b15af84ed21e1fb94c2c0dcfe44e966083d0c0f0307e6690f07c9f781f217cfcc3e548d21f181f2588030fb49938011ba180e243c1ed07d88c93270b5347)))))
(br 101
(br 82
(k 7 10 0x4782c19da89604a99842cf4af0500c2c9b8a808020fb0d67de70d988fad7008616c8788542634388eed708c25f4c40f135c6cf8078835f6340d8af4595613e9887e81f63e9182e960e88ccc3e8e8ce66611b3fc3)
(br 110
(k 6 10 0x24c7a8e1aa5c2344bbc781e25c9aec14b770240dc5ac0b0ee3ab90465de119a87883bc78ddbc42f1386fa57de88d05cfeec1ab5abddc770361)
(br 159
(k 7 10 0xee0c79c41ffb0594e21e204612ca3fe8fbe3e240ccfc1ee298ac8808234706c44bb8dde333b8e85e3cfbc47718944611894e236be649148f1de8c6aaa0663bc7a8fbd5594898f230866a139779aebfe23ddc741fb331b096b)
(br 173
(br 149
(k 4 8 0x299a48d2628c6b1aaa499e8c28a7d)
(br 151
(k 5 7 0xf107704a61dd846e5ab8ac8255ddb2c3861545)
(k 7 12 0xffc238108f04770d4ffce3421f8c4973306ddc74204bc4c432624bc41ef811fbb889770ef1e65309881b27b9f99e182a2ef0fd87f1eaa0cd94139f7b09e8ee2706177892f11dc62332343bc8d08dbbd525e38654846967a478c2650d47f1e46ab423892e06cfcc41c5fecfccc06cfd85df0c312987e408fe3ddd0c4b3d1d6b)))
(k 6 8 0xee610b0290c4080b82fa0fdf5c70c22aa5ac6b30859e80db5b88f40fc6f0df40500317fafca99e8ee47430b27)))))
(br 105
(br 159
(k 6 9 0x6081312fa00e242312be843250ee86352bbd08923770f6a98782f46c943f3102ee7d61f99291a183baf5f41b092306a123f3252b05d8909036b)
(br 173
(br 149
(k 6 10 0x1183c412aa48c3daa6299f52c450309a19b587b704a645410acc14d154558d530532fbb648d0c6c9195635acfa451d)
(br 147
(k 7 11 0xb381630cc6cacb063ea4259305e21789f59280ebd36455c18fa92301d6661fca047eee41184746cb51543a461288c075561904388388c746cac23082ef0a0748cbc419d9b670c199f583c4b91abb9723515558d07ec2ed771ddb2b5a103)
(k 6 10 0x1fbb8a677856d8638f0da14dc073f317445410ea15b66a551e8661fb00e467e611a6a0f106e662b61a747881770bb43e68133897dc3)))
(k 7 11 0x5903af8f50dac0730a2d1e1603dac27a22cfcee350b21f693534b0166ac32b0d4772cd9861b50d87b4fccc0701c3e83964dc7e61e6b01c60b0b186c611ed0b430dd16890dd6c3370f3580e9f11fb8c23e60ad8401dbc54cc27da219acfdf540d5f4cc7d4b8b0b1d21)))
(br 97
(br 110
(k 7 12 0xdd987a2a208784508b23bb2f3b32dc543e835415d075487d35090f8d0aa16271ac5c2a8589c2e5997ccf89c62ef2de356603eedcfcbecb73bdea587e8b03c4966a012ba010f09ead60b1d00e210f3ed03ac3f646a283c4966aee860d45de00d9855ad5e560486907048fcc3c1f9383ec0f30367e89453f701c8a473ef0b03)
(br 173
(br 149
(k 7 12 0xb703c441c10f6dcfdc4b0338d0f52f115494b7033ef2047a93156354c770fe848d10cfac9e61e26495483821edb85e2251540cfbc0ffdb246934312856aa3648635230ad56354c1c2ce7cc3de860f7d0544a364aa7a062b45)
(br 129
(k 6 11 0x12c8d551dc411994c6a2a861ea07ec7ea66102ee86508fd4d4253ef0468635530713b49863b8467e86fa3f3)
(k 7 14 0xee152243ef0723d1447a250c08f563d12564a926623648e34cdf47e786037b66a1385d3ef3eb06d050c4b03b4ac8d35235543ba243d42e604c43f90fe6047eee7d63b86d268201d702621643cc598135152db2ea7a89eb02449a8fddc750c0665e60eb3ebc11751446875896375d19adb80c78962a4fdce73ef8110b6407aa3dce22aa9f781f7d19f5a257aa646933d6b)))
(br 187
(k 6 10 0x5df6603c2c05876aee346e561b9981e63f079ac355bc6c3da16861e986fa116961f6a1ea83e42c743715e0a3d0b82ec32b1342a671a0f40b15531166a1705f0cfd2c3d03b7)
(k 7 11 0xcc3f74fb81e1ee967e06c3dc3f405d22023f30f1b8456b3d7eb06e56030452ef2b8d1866e3605cfca696df21f983c3325e1be87a2b05546660306256031b07d991186cfc6b0081416a6960fb86012b0037a2e82c7b160383c16a69617a017eb1facd47eee4986e050c0b031d27))))
(br 113
(br 149
(k 4 6 0x331a85ee41540a56129a4b8fc4e9fb7)
(br 147
(k 7 11 0x46848a8fc024550c17b54d53e1710cfc7bc8c5b938352dc0f7354f7368a87de7e122dc542e2b9f0702c9184c08092243c74d4118bc3ac075849a8a83db707d76e2f3e024ac008ac26045df6607d231b2f04543230ac6c24fddc36c54d408d66122a0476e2ada020496e9a66449f4012347c42345092b97)
(k 6 12 0x1648d2344eb64bf887f8bc44623424ce5c7e5b8b86aabe456dc895b8fd96f2202204bc6a094db2b2f7727c5c06686b26d81da4243103eb4bb7079f151dc77892256e660ef5ef12bd2b3f0f)))
(br 98
(k 6 10 0x10042e660170f515ed847b31a17adc047bc091b40489078998251148cbc7d1f48c74addc3ff6c8120fb773641533b716a1203c4adc7ec23624f407015303)
(br 99
(br 110
(k 4 5 0xd2c1236dc25db8fd96e2500312b7776b)
(br 187
(k 6 12 0xf47da39cbed2208d4ccc44989dca742199dc746b411646ba71ae241ed07b4754cbcc1d539aa183da590f7154170f4fad2c890f69aeee862c9583d37033f)
(k 7 11 0x4d06c0b0daab58a63f1ffc236eb4981ea964981ea838ee350d43d5221e8d41d01d2697aa37533ed0166a3599859333f10c0746aaa9d38ff20adddac4f750a99826b2997983dc1b1e856030daa9fc49127eb24cd6591f112edc21bb96409031d27)))
(br 107
(k 7 11 0x77046a62e4fddd541ed3b85e3de2e205349f178b81d230f6a981ea094fd023de4080e8fd97683a7e81453eb774306c5e215b8d45884a985e2f1a4084189770843b8d97812aa1e60ef1282b7350be5eb7172b)
(k 7 11 0x1347bc07bcbbcc43577430947746be87a80e7c1d5b816a753164071647f7640fb03bb9623f31e8aa123f7120a772aa011020e1ed082d78977430070905d387a7789031741b0ef08c09b95506f4f8606e122f9ed3d07e64e2f01334d10cb7332dc0c5c058ee82420fac3334d298ee1fb06f6e2424119f9803221dd0c1dc246f6c0312172f2b3f))))))))))
(br 157
(br 116
(br 145
(br 188
(br 108
(k 6 9 0x5304ea619a7bf08b27f2298f808b082208b0a987982b590f62cccbcc4f8a27f21e65de2f68a63e3094c298f8ffd38a62eaf6871b2a98faf85f50f13f981)
(k 7 11 0x38d5dca23b8b81e21b4d4446201c367f21f07a8a6aef7a05e653331103ac5fe027048abeee7e288220f8126aee52b22a4152647f183997c581da22b1ca838179a9f192a9fe5fe1743c4075903c4da8a2c81228838789993f227fb6c66199767e6041f309abb89504edb246f1b01c7c0b5d313f90240fec89085d7f16d8384a47a286cbc5d06d7fcc133955f65))
(br 168
(k 5 6 0x3c403a98f8ee530a60e9ee298fc080441c7d4c65332f3)
(br 176
(k 7 11 0x1925e7f207af93fc21028fbd84a92a4bc47e1943c43b407cd47e1ee1a194bc512615d0c2311a8610f72f9627f3723f1f722ca83807175aa5e17875af69021897785de4ab09a9620d43df5487090eb01e23087b9a9798fb83f0f74525)
(k 7 12 0x62309a862309af180b81eebdab20a164de6ba9ed8378887994bc41c4aa1d44590147f594dc1598452621243f25f4cb29a85e21f92fac5dc10d397d638205d640e375945bc48ed50595ed47b153e301ee1a00eda1ee2201c3bc3f96577451f))))
(br 149
(k 7 12 0xfc4a77355846c930a41d62a5347ec4d53230614d6ef03967527d61663f129dcc23ee3693410924c078a886aee2a544947728935846e7c171180f3b3078a90934a6b084f70fd085dabe07d9604233f7749)
(br 123
(k 7 12 0x268d8798a2308d9f81b950281ea89076522489028771ac483b28fc06c94508881e302466a2048cc489028e71f5f77292f00399a8823a70ce24d4932f8fe423811abbb288f0711e9f64d014fac0da7d93506558440918466211bb8c23508dde54a44a9058447afae4c24d233f091343526a245c0f31a83e14e2f5310f1232ef5103ac313bc4823350f1299f)
(br 147
(br 97
(k 7 10 0x3f32446654c78a91f91dcfe48f5383d5349c19c88361ef0ce46541343d46d1f527d61dd15260fb8622ebba28da08481104d091b0f1350fcc1b090121ea17a37704d091b4b0361e7673e00f55ef0f3b32a42e62224314fb3f90a543023f77204413f4d49)
(br 90
(k 7 12 0x6cb25213fe54549fc84b281f077de811bd4906612ca5da082dfebe2f4bd3fcac148468e32a291ed51288c6cbc651957d452234362e9348d9453c2598b32365149fc848360f5878360d904fe40f11eb024fd5945293022289a2f928d8e32f134242897825948cfc14b48598908a7f29e20fa381f656f111684bc1b1147d0407a83f120fa88511b170f9f35)
(k 7 10 0x5e8227e1261fb9528a4833270965032c38b3491f21e30b360a496643c62a4275d650d4a4248d6414f18096514918ca9f198fc119f8f585de3f29112123f089092f2906c1f3e6a3de06ef4bd510bc1a8cc6c25948906a5e9f1b290eb25)))
(br 110
(k 7 10 0x446c110f31440fa282247420460ee64d0b8230f302307612f5510f13500717a91a24bbc23448d45cc41f17685c038372b12116103e8a013821e21fb05c3d07452308c0f1228384a23951b3577)
(br 100
(k 7 9 0x109f783caffca9849477134bc22a68483896770d9141f9f18eed2921cc44e322bb80e1de4ced978f9421fa913462222d9c3f107edceb4a14f14d00911a10f303cc3de38cbcbfc271e4de239d0978a95f5495f09c07a14d7723)
(br 105
(k 7 10 0xd9a812a38dbb9266601e24621fca9c8143a69984d81770c32604ebeeba07aa3c0f5247420660e369341091dc7e6648463f60cc7ec7bc2ef298d62c1b176a05de55243b8d8ee3e4c836124a548c48b531254231298798de533305f5f91f5dc8ac1f3577232f)
(k 7 11 0x104c14905c560fa4d18310789fc8be4a0fc8925ed5f08322613f91b0920ef451f38c8a092628a3e08e5e7de251041c6e05dc3ba281c921184a98612309e24777008a2bb91d09787a7901de8a3e3b87cc236824935bd))))))))
(br 101
(br 123
(k 7 11 0x212f91fd21ce72546a28c9231b03f76e6504fb0fe9f789f61fd7ffa72f888281fa3bc6c9c5f50be516547928658fb3778d918494211b6f760d91cb81b312de367c330d9f8b836389080d884fc7eedc0f7c483c43f607bc44d7714fb06c5e7c0daf814bc2c97883b47e128c208c68f78148c21ccc6c110d8dde4a465e118463de251fb9ae1ef1d0f50995)
(br 179
(k 6 10 0xa772e30dc3ec07b8b3321a034ff8c7c129892a7e361e86c8c0d978bb40fa383a1133530d4a61f907e8531f92ed0b8986608c25632eb2726b8511f90243dccb52170b)
(br 165
(k 5 6 0x68d7a9250844a0d192a53e97390464a8d45)
(k 7 15 0x7cd71cc6f186c11e46124b0964932849292e365e1846533099508c8f4bf183292c687c6ea412f8c590da9046120d9506cbc643c964965e72023096b03dc36a42c11cb964970982c13bb0f71738c1336e12b20cc25965c670c52e7c286ec244bd492e5da921ee5485da490d0c4095395178c83f92f05fe5f3e0d435642f4b391187))))
(br 91
(br 179
(br 125
(k 5 7 0xb217888c4d9f09a7130c687ee189a0e8e2238d0fd13)
(k 7 14 0xfd1160e375103e1a2700e1da230ba5edc118481a119f4d8f0848b0f109b28270706d6e098f03f52b16176100f70d0b7298768b2531643ccfc342c8799bcc9b22686f18f86e1f6231ccc925036c41f0f987e232a194bc8c6c646bb04a69a6a9aa0d86877836230f31849f2343f5475c1c131704dc9615981a0f365a90b))
(br 95
(k 6 10 0xe4a4501eea72116e1eea725e323c991f9847a4928878f6c9f099641ef0e1a0d6deb660f722d6226049391307ec3cd407e8787ded81ef0e2f80f3077101e60e2239c31b)
(br 123
(br 167
(k 6 10 0x4f8d41d4fbb93e7e2287e82ea28584b217104cbc610981fb6e38cf80d8f3297c7a9798319f1f83f43cc00fd51bb4503f41da51238d0bc31aeb88d8483f5d1c6340fd28844344537d7)
(k 7 11 0x118d82409690726e423263c345f00981652123c09af30942c34bb407e8da3c10b893447918329187a8846c1a5da13b601da37922284636be5b86ef1bbc6c8e2424bc1fb17c948a304b7712104aa33e6e23c0f0f5251441fb1b230995))
(k 7 12 0x14cb732964721652446332e1884e7c07bc7887e6220486c115d83b47e61a9a2f51fc608e3424d23f301db1a1f2c86d48123c8d8612983f5243c0d048cca84509258bd251b0361fa1e0d8c978ca01c3ecfc0971c68e31f0d23c54b088c4a120241fa460fc24943c0fd391bdb35))))
(br 86
(br 161
(k 6 9 0x2543f61f87e64210727121098383fb7951b05ba691b2b872e2de546a1fb0e07e8843f60fdbcb3098fcc83ec94a96626211b05)
(br 156
(k 7 12 0xa30bcc53c52ed144a703665b93dc391e96e268982c14046264eb74dc32ef01b2ff4ff1ac6d133282fd478498c37874e6b2e0d83913050fe40d8270c13052ef30d0e5e6049b20e03b186cd43f9014bbc1343979b787881fc87fa6048702772ce5e60bc0f071303c594d43ec231a84f32efad13d40587073a78979899a878871239244c630f67b70fd)
(k 6 9 0x11264d4350147ecb71f1ac61c3184146cfc1ec986ecc0a66a0e5b8caa60a871f0b940975d9a1c3287ea5f0e4c254145c599c96e0e1fa039f87eb3971b0d)))
(br 81
(br 161
(k 6 9 0xd32e6a0dbb82607d447f3e0e234bb5923f30a680fb134fc64a7d8bb5467e54511c81f61b1908a0fb4b8c87b8263f308129f3903ec36329a0a3292a549c92a332e144c31a319f87)
(br 156
(k 7 12 0xa22503ec6c133085f6c08a1ee5de0269c9a6b2e09cfc380ab702f5069ad38052ef1aa68369ad38c60497790e6a9a272e25c0761139f06db61fc934f4046125de6314c7d3416cce471824350f7bd08b6e22984a26b3e1e05e7c61b31845d80a5df6e9a00e5fa04c78b2b71ff17fd38dab74d3597c3)
(k 6 11 0x1ad86872387e588e43382530501cc2650ff0c29f1c393e191c82cc8f853065867e0e028fd8a61eb0cfc8e0fc64178c3ec61d982e9283a1d4e4c144c67d66459ad86053f1b)))
(br 126
(br 88
(k 6 8 0x11a4680f145a7db8e7d841f4680e4c8c84a070b536500eb27930f8c3f60288bc3e31f0248b07059ad86051b3f)
(k 7 12 0x6218977902459080f34d09b306e6501d862cfc9314c3f2b11fcb642a54c9e4c538711c3f1fc83dc843ef8c2f4caa726298fcbe0f70fb073d07c1f2ef03e1e7660646c191f4fb08bd1b7711cc203cc7ecc9903209b90b6553163c60b6181475dc633724fe187d8a2611b3f05))
(k 7 11 0x4f92838c297116cce41305df161fa03f44ccb720a003a7f9343e7d840bfc9a166b139700907134144c6109b5811c384812d2048bf2363d070f0fd3506961a927e3c24d99c8c2098fea3c2c8f23c1c3c5c2ef06e06c7a69a86e038780e373883e2cca1fa1c44c8f9f17c3)))))))
(br 202
(br 67
(br 116
(br 145
(br 188
(k 7 10 0xee311dd4d7a8e478142102ec8a96b02a3da802003b64e54d8a380147004bfb2a3de0c6563f8c2a426d4be458b31fb502a1da17de45ac8b0f5f1fca38379d4af8fe6545e87862ca3fa8beebda3f9d52562cbd4792b1ea2fbea97bc7495055507)
(k 7 12 0x81310bcccc2cbb8cc2fcea98070d270b24711c7ebeee8a3da0ee3eed7632440aac984cca98f054bd108e83aa8aa770a566b22cc344ef02a380e1f7b623f90c47e02bb82a2ef1f99ecda9c607b97d143701ee6b9fbb783aa88a028bd44527476b82f50d1b83e20eab620c47e1e67701d6a67b20be5897cbfc5f3ff07164dd547745951f))
(br 149
(k 6 9 0x3908e1091a812039099aa84e3da01d6201f556242aa3e239241f9988ed9610068e23c3f752d617dd541c7405fb531ad647490923)
(br 147
(k 7 12 0x393e0f7f186aa8cf8384f1e8e03928630fe42f3209987f26346249a8a84203919f9224105f75531da9aa810e91838357727650ab6a2a6d5840f32356a66b2598626602abee0e0ad48e9520149238f090a4079b28a5240971c68c6210fe5253f6a188a445379088f45271f71)
(k 5 8 0x929f9507ec1559210c2e2049ba4424938451283cf878080a28e473e0fac6ea242090f3f3))))
(br 86
(br 108
(k 6 8 0x4cbcc13551044104ce33a0a26838f802004641c47358648d0380849186b190b8a3023fb5)
(k 7 12 0x68c216308799798cf6e17adc0c0b2902c1a17003258491ad70c048842c23190507e60b17918d60790da816b503e16422f03e0e29068cce86e0b0bc1619531aa12190580652d69ee0f83ed0554fc129c46e35550422f09b881c3f61f604c9ee35558d00115018384c3146938f680102c0c3da8e2a8042f0982c0c478b78f17ab7783c5ac171a1223f0c0601072397))
(br 101
(k 7 11 0x3badd64052aa9cb8b751a985c7703dcc2bd3f1441eea60a298ee5183ad4cfd546446f188f8d0120695710e23de6325c305fa1fd6bf181f98d4f84c383b8c26a472e3f1c51400c267ed555ac29812552311fc608c7e48fa72a84c6cb8350543c4cf6b3e020558d090fcddee2d61547c343f06eb1f4753050b)
(br 111
(k 7 11 0x30858721c91c164e14c2c2474012032e72025442c3f0fb70550f8554723b31dc1781076de5ce44b84b2804aa9f8797840c68aa472e0f81e6aa17b3130fe56a0783e169a1c82e3f0f0580ba59881fe7f6e1b82d347ec4711c2dac5a934146759aa85c4c358decc0582816aa0f33f619f)
(br 81
(br 156
(k 5 9 0x9a47804a61ee17809130bcca133577012374db740cb8616b1144a8f01b3)
(br 161
(k 6 8 0x15430cf8c27f6a04d8c9f39b9d147b405718fe49ab527c193f550fb1543215466cc4d098b307619f1f)
(k 7 13 0x3f190711f8c29b88fd87d84d2cc7f3a2f1041f12ff37cf8380f905e31f01f28e36d2ad62f090258687e30d612c31341400a7f3a32090fe7d541c8c2f1ed14c5d8380bc60d61feeebbb52c4bb4f71fc91d985de0adbcf823e7970141a1783b42f312892ed61214414b563253914c01d05867c3c9f06a0fdbcfacd4423978f01)))
(br 71
(k 7 13 0x72130fd8298fc653e0e1fb8aa87d839190dde210b0d21c0ae223f18f8c63da718164f83b8c3da8e07fb69159afb80b6ba909230d60f4500fa38aafa8559fd5890472e1183dc9c5507ec8d6b3e4a0a82ac39505447616b09010240b2987b8653090902bd13154dd61342b6f1e132e00424008bbddd247713b38d)
(br 92
(br 61
(k 6 9 0xfd9adcaf0758c21e65e60c8b86f1bb0320b176a2dbc43ac0901e641071f07d979aa80c83918e3190fb1541ae31f05)
(k 7 10 0x483a240eb309a80bb7178645c0fc5dfa61d6079940fb0f9798bbc3cceeaa0299c5de1187ac356f1194160402dbadbc4de328287584704858090b2f359812190242d943cc0758aaf6dd7e420c59841d6146cc2e309941604208bbc3ac2f07996074c0fb27b86f103ec74bce740fb410f313dc3ebdb7c5))
(br 108
(k 6 9 0x17bb318425fd27c3cc0325e61e6414f83aa8f9c611f3e0ee32513e0e17f51e03c68e0c9ac3f9010923)
(k 7 11 0x1f47329846132afc83da38dc21f66201d5426d8f18518f8aa963c6823e07b41f60f10b9a8251705cd40907c1edcc40701c5d9c8e7c050ca0a3f60586edde0dc173a42038146554c30281906504b14acf83aa8f80b631ed02e0bc1c128384aa878250707751cf69bc1d5407051902e0e090b233f)))))))))
(br 58
(br 110
(br 188
(k 7 12 0x170f0a80f66025ac8fce116cc7c19d544c2a52116075547048186a03878807b4645cb30f3027161ed352f305cceb30f19ef000a6dd8c26a5e60eb4f103c40767064fedd2c3f0d4ee2fc97c3c584078bbde80f15e9c6076b771943)
(br 192
(k 4 6 0x967e12c7c02c7c41cfd5429b5)
(br 164
(k 6 10 0x42eed68601de4f103bc9e2ee351ebe703c7f2b1434501eb21bc8d65db36904bae4759d88f87123b58861e0f91763f07e2afd6216b03507430f090861e6bb155)
(k 7 10 0x10f545d098fc8babe0184c14370c87fc2feaac5cc84b72cc5f58a193a383d607f90ddc1b8161a5fbb0dc86ef668a568fd6617bd20f30565e777665ea186b43f34101a8b6609af6ec6a12a1f7d8dd839f8f8aa8018f59f8c286008fcad43271ed))))
(br 108
(br 188
(k 7 10 0x5864bac4b04ed60b8d8500b030252e746f53f9550c4595d2fe8bda7064169afe611ce4130b030501c92198e80aafa8a9592a57c74263c0511f8c3591d740bb094e541c64070eec253090b430242f2f4c2131e2544317885d1f8c47071901)
(k 7 15 0xe421070051c2604d3fd4e00a6a283a1ba484d8c130fe51cc605c4ccc0581e752376aa199149f22198c82bb01fe3ee2fea0bb97786e7e2184321e310d14fe6d4189052c007541f33a4693dd97603dcba952f4bc261d070bcb25f53701f25ed88c97a5e0583e40b81d88982ce89682aa2c4642620b768321990f4da82608486ee825e8161de4327451f))
(br 100
(br 188
(k 7 11 0x782d540a0583222054f705e0e5900e322e0d425540b059d112120257e42c471702db807d92828320b5529009550f0242c0c2f5fac4212049f980bc6240e8f094f76b0aa121619ed4793f9f18ca338a8226b4b071943)
(br 192
(k 5 8 0xddc44a0dc176e2f050dc051aa5f186f6a02b9c079502c3719b155)
(k 7 11 0x1e064942197b43bc277321d50421de0cb9d885b89f0c3bc6a434508e0e908bc2fe8385f0702ca80f62333a06416058bfdad2c4b1f1415508e0903dcbe07797581dfce6f2163012062f8cd0c9c056dc140643451ed1ac1f2b7043bdb11900ea1878a5a4191b8d65362421def46e0ef7a8603aa8c85207dddc6307436b09b5)))
(br 116
(br 86
(k 7 10 0x411ac49191ac325e6b20c87ec7707ec9dae241181c1ed47195365104421903c3203c8412192f35903f603c329eed6ce2ed890aa1e0b0c4654c540067dc226253044bcc6b07bcee060c4243147154903f95507b56b7e039191618b788fad1d941bac94c1131151903eaa1ed4161)
(br 92
(k 6 9 0x2a8387806039848e2a1606f121e0b490e3492388c7c11cfb45dabe3da0463ecb020f981f556511c1f07150f319)
(br 88
(k 6 9 0x55840b650d62a2aa05840783cd857a3da1203d4dd6120b02c816b65030c784b582c5404b28d21f7a3a308c41e21942ab2312f43c43cc32ac8c4bd0f18149)
(br 84
(br 145
(k 6 10 0x3eee290bb4544b3b8eeca01cfe4b5038f8ab584601c4e469f93f9177855074a88c7c0388e6ff5f04f2a9feb5770798f6b08092a88e027f2028a5123e048ac5da0f31edbd)
(k 7 10 0x1131e0b14b481e60389c164782e7e4fe43dac24781c16058f68525de5e8dcd617d842c840f05a049c742ef154fe4211f03c163da8217ddcb23f32f461011b8127e61e3889c120cae2b204cfc9fc8bbc3ed60b49))
(br 145
(k 6 8 0xee327c845e1b100e4f70f13f90e303a7bf08bd0707f9fc9181d155e813ac8e83a8232d6b08f6871b5de8d6c21647489176b58a88e30af5a08c2bdad1f)
(k 7 10 0x7eb120782cfdc2cc4a3c6b2903ef5a43f90f6b082f1551fc81e3da07b5841ed65214104e520263dac03da12822abd0f0a45f610b1d19452449943da3f603c454ca07894b5804b2b583c6b2edbd0163a0b878827470f6d683e1ed416149))))))
(k 5 9 0x650d2ee348d0f50044404c5c544685b2a585e520f687c0303e33a0387dddaa8020b8d530f7)))))
(br 70
(br 164
(k 6 9 0x270c3fc66234d43dc410b20212198cd998601d95acc90fd92c61e3243ca9328043f0fd8c3c2474152131ed69201acab37707f1607bbde8ee17591943)
(br 188
(k 7 14 0x1347186964300848432f31f8009f5c6809e710e3497017f34f70c3090279c471f4b0d634020c4250e74024320a968d0088e864e3fe1a4121601d1e1203804645d238142e740582816068d008090b43274d21c04d9808122a43213920c82d1d0d7c048cc0423c2406cc47016c21af0ca4076509433f9)
(k 7 9 0x4287c635d0d14238ff88ebe4d03dc0103c32864e0090d05147c97134fc097c2a63f051fb0fb2cc860b90c7fc2110eccfe41ba1acd34430867d63fe1a83c161ee1894c04b7887bc9d351406a488e9a0d41c350b0f700b43473f9638d)))
(br 88
(br 74
(k 6 10 0xbcf85787ecb27e6e328167e1a5601da3e239f14d952c663588e3f0b1ac7ebd01c189185b2849046b05a4830ae861471ef0f9f43)
(br 90
(k 6 9 0x14b788370ff1d0dc9682069558d13004010ff026ab1a3b2e07d546107f2ab1a1202504bd0a97a8ea182bcbd6d47ac078f589aaf0ff010c23e6e0f88d2c0f8580eb1ef0f439f)
(k 7 10 0x23c05a9898a692298fcca822c816276104cb26514d843dc532ca365c1d3fbb19c7e21fb498427e87584b0eb679f27c4f80a343d4554694847887b48e7d2eec235d9640a0bcd665c0f6a0a199a7880d00e2a352e468748666338e2af0780830aada87cdc0f1439f2f5)))
(br 64
(br 74
(k 6 10 0x7b43f0fd0c6603bc7f23f43e310d8c166062604b0cf89f2b19a0aada83ff4100ec2139f1844706b5966276a14d04619fe31f0fe459b0cf8260b032cc3f4f7013667f29f4323)
(br 90
(k 6 12 0x1eb1992c59468138d7f30963e8d411fc81f13105867c268e47c464fda8293f0e224f8b32e07f88c8f1f46d98083e2088c235527c7c7acb5166ec1d61fe4bc308c0a0982d2f1a3317)
(br 86
(k 6 9 0x234190b832171359c14fc268f78138d028d70e220180cb8c21124853651903d6c282860c88d0f100a112767972f5)
(k 7 11 0x298c20f105ea0887583903b503e432f5236b319f0c31a3293411611651a07bc248cac03567151a2f660f59f847ac958262e478022ec20b31786173f04c5900a2c2e5230855231fb075964465c0fd83ac4c3f07eecd867f4c3f0e4893705818bf6411f8273e561f948c210586cd2e021125661b30520a553f2365c445aaa92f8a8d172fbbb))))
(br 100
(br 116
(k 7 12 0x12ba3709c6419938583f60c875834b5c49359c893b912ce1e60d37eb0919485ac32676a0a9e31ad157caa0ff7727c53190eb2b4820eb330e6bd617d87b8798f8489a59c1ac1c643addc5393c6b44d672b467190eb3307ac89077090f53670f323)
(k 7 12 0xc9c40c91a3a581b879ac86e096101a16059ba6e181f0f683201c64169a46962d464161a30ad40b4d3705009296b078ee331b8a4640eb11c0b0e908076b01c3cbcbb0b80e331b8798cce861371860e968208e1da5f601879cf8f847070280bce029aa0f2a0286e8f621f60c91c0a058ca0b8f56a8480c0b292355))
(br 86
(k 6 9 0x11c1f603cc1c823e0103cc3e0fd9c45da610fb050120f59768a8d617685b295a0f12082a92c2860248c551fb30265da07b4146b8711064490c9f683149610197)
(k 7 11 0x5da0b20802430582283a6a60bb42b2f5006aa5f6633e0162388e7de956910f8d840588dc6c23f665e9943959994fb41cdeaccbb41d02c131f07da583f66c2a61e601897860100c2ed4b171058401aa8610971a59c60426e8e05c0c4d547c20817470ed618db3054ca45d982e5da0bb08610104c822e5f6194164f71943ec611543b4823e961eb0f353bb))))))))
(br 67
(br 211
(br 117
(br 108
(k 6 8 0x177af40f945771dc441180a3e8e713583e40c111343d8b0fd1ac5cc308cbcc1e2590fccd63f702a333)
(br 98
(k 6 9 0xa1b2a8052a83e168e06461e83e458342d1c0285b88b717e45e7160a0f91c5ac3d43511d02339a87881fd048fdc3c45383debf27decf6e0e5b43767046ce1f6134e43f78b0f12f3338d)
(k 7 14 0x7c6b8d1c44a371f9864370fb0e36e810aaee17268d57a1a9ac243d404aa80936aa9a934440f918cdc150b07e4aa4d1fd02cd612671a1782fb6979ac942f5511c0c05848090b478d239706e1f61103da3883cd7aee963e1780c1d4b179918370bbb82e0b8fc81e27f217a6db8970b87a92e1d11358d9f)))
(br 107
(k 7 11 0x1c447849e9c81114d1c28a5869c89f10cc8179f4704812861e7e60f915eda2286302ac868893f1443dc3b8d88ecd1d5e221b622210f03cfdc08a39f582e0e83dde241157f80e7ee369dc75450c11ec4a23da8b07552b2652919)
(br 132
(br 145
(br 101
(k 6 11 0x11848088fb682a87b4465dedaa61b5bc5421b47c3b46ee8608f0d6d1f28d4c3dc239738c255c5543ec3da233f)
(k 7 13 0x28f6ad400f1658826244423333f07f30e239716a461188d98080965015c63846ba38f83b8c8ecc156243de6f07048091105d4414fd2ce30893f4b88a29b80de23a1e68b1ef2881d07893507cc098953113b6448fbb83789013126244a982a849f587bc04a9c499895892f323c335105c7bcd45428da83f9070fe6d48fe323b343))
(br 159
(k 5 9 0x1c47ecc1f6818cc1197f8129a3f91197288033f0f08a6e9114f2e721e91c09716b29)
(k 7 14 0x4525d54d907c4e2aa40b18c7676a2370c3ef0763d5aaaa489220e0f02a66310a4d4c71e864606a244bc625943529430a48fb797876b0632ac388c9b2e5125ca404319965c65233f3144523d0f5c76e0533bb28a50cb797871aa8621978b6caa46120a56ee218c7de221f79c4a42404093f3271bc2a3f0247e6500ce4715b8ca4ef1958c24a5ac433f321)))
(br 162
(br 82
(k 6 11 0x1d1981ed44a2c7d67e38818cc2c1c40c96621180c2a0fdb512d4ce402c3ec4b531aed5c40b4706ca6b53729054110a85e7c08d2c07dd0916ce67460081f6234b1ef3f0f)
(br 110
(k 6 9 0x2e3de24c950c021e2d4a5c4189b88e05b88033f00c5c3c7bc0f01f168e58b8b785327120de1ef3f0f4d)
(br 75
(k 6 9 0x1c5ac0f6a983ce206926a68e1611ce2722992207bc2624fc3cbc47359461182858ca224fe8d261e420f4443d0fc245fa1e068554a81784de1f6937127)
(k 7 11 0x6a461b82c1f983a24550b6502ca50c05818a43f40e2aad76a1f984707a985919f8913fe8fcd948e51994a60228603a30f79f878dcfac1f87d803314b8473eb11d983daa672388dca40d8bf4e2d6ca0a13507ee6aee8651a9b28d60187d86651a98df124600c3eca33787bc8e8437c48127ee91117461ef333eb3f0f2f))))
(br 167
(br 87
(k 7 10 0xc686120552e131ed60fd3e1ef5f06e7e9f3d1dc631f6a98553e066ab222ad39f8487809055b4220211e3debe2faa88aa129623cf4010928998c835150567c1fa17980e5c0f111c6e8a0fa986e154fe46c3e35c023247232f311b421d05e1a825de478dc091981b339)
(br 92
(br 173
(k 5 8 0x218ff8dd64e45318f680210c3dbacc6462583f3654393)
(br 187
(k 5 8 0x3d9515064370aa86321e6a20552c06722a87da1e64aa181a16ca18d2cca1552c862a030f)
(k 7 12 0x56c980b15155948c930f07daca075adc6a2a1e696598dc550d3315455d50a26347029180855b14a87b402aa88ebe4618cbcc2ab393430665112b125f911190f49519650227da513900fb25379f8ca00ddc227f461e5e058cb1a030643924c86325fa5e60348633ae3546404a30758c016a8a8c68d18d0d942f030f27)))
(br 82
(k 7 10 0xaa581fb1a00c3c03850ccd45c032d4b53f4b03da0fd066d4fccc0b07c69e81fa4f8cc061e60a1e834029f83f765aa2fa5c1fa46365aa23190d95f3f2287938d515092d4193f1445cd51b8a80c450f9f01)
(br 110
(k 6 11 0x8c7a2d4bbc6f3f55510c4ee2a2886b1e2e0a85c3d42243c473885a8a18e239030fc0eb17daec5797d9fa89dc973511)
(k 7 12 0x10c2c7a07e995c40c455b41fd8944446a8d9aa8e0d3302f662247bc236f3f4b089351121e0f3776503dfaa2a08c455fd1ef1463c236f3f43190810db18b5352f31f70d4ee0f50aacc010fd4b8ee155983f53cc3c443468024323450902a960251c0faab2818a21bc6c461e08d2a518965432f)))))
(br 147
(br 111
(k 6 9 0x128240905e4a4b849f7888aa8e0453f52ef9f0482aeaa88251c2c3d0940917e9e88811045467c5e0fb4bbc533309472ed6e07c0fbb59fb110d6a9309712907d6a10965)
(br 104
(k 6 9 0x9f06b1e1209a71098f04a1272221c81e87aa68159f03dc2b6e231e020743de72190263ccc49a99c6089941ee36233f29)
(br 90
(k 7 11 0x14ecc440a9fa8451c024fb5442c171f847910031212251c8a82353b31901ea2e086136a2a38836127e1e1f982c208d89445230904143098d6510dc60e9f693e224f9fa80f1431187b6a120892ae3863394d6e35112bf23ed5b8d51c540d50c1b3f096529)
(k 7 10 0xb926522f054973e8e1fa64258520fd4f878afaaf68168a121f8162a0a61286ca025bacc65202b3e0b9fa58320c9f9987e60c8326a2e8621817a58d88cfca47bc9409148627fb0036f8a1103d4b7111514cf801510f54c2f38c66322f66064cc15290fd39))))
(k 7 10 0x44a28b01754e46f046de7e086333f77a30f0119f9f9878231f9d484641170b210c63da008fcc164618c2e4c2404b05b1396b8f9c61f60147dae25930020c4543165431ed7180543932319)))))))
(br 117
(br 108
(k 5 6 0x35c68882eaf358181fb0fd0645c35b880a6f02a333)
(k 7 12 0x288207dc687880615014a42ece36d9c1f3410ab1a0b92c22826db3d1882672ef7701e25e62a84b2523670226b07da5a0ddcf9c6272a8d9055f82cd68a5b87f57a1f62288b0e1b87d8fcc0fb195905e4a17aa87a2a894fbc0c8e5c230716b030bcc1e21553dc7dece676a02554251ac247a5f9ba286b251aa5fabd050fb8d0fd))
(br 162
(br 110
(k 7 12 0x124e22585c3c0ff0f683ac2e0f305c53760fd892cd840f302d7d40905df8166b2509443452ada84a09231c44b25014dc3ecfc029280f3311f8162e1c6ed852c0fb188190cbcc050371b310302ca4170dc3f71054bb7)
(k 7 12 0xc43f56604587be7b4436eb070f250d76f0e5356e3601d5e6f029f87d9b88a1ed0de7e1f6e25e16e0a0d0b00b7e02afa9e81b0f23edc3582c6d2494050347b43f0154c3edc49c2a8a61606277a4c16521980ecc0d6beaaa29231ac5f5551b3f01bbd25254dc7e611e46bea3548c95ac128beb0ed5230b4309))
(br 132
(br 173
(k 7 12 0xa9843ce8c618118c63028c82331b5c78d62505fa324e0cb1d1832db11ebead6c2660c8d61ebd12a3220b5b29620c939486b6581770194f527bc48cd02518f680e46a60c8320203b30015f55fa288f6b550d66630a9c7f3024cdbc3872191940c2aeaadca48e5c01738dde66553f)
(br 194
(k 7 9 0x1aa2aa58bea86e305539d5014aa22c3afa868012187b9540507e4e51e1a0287e78c940f70aa462f301a9b6f2eb315412aa919f9e9320e475547e6e314c1fbb0fe5dd149507b954951aaaa3a023f30571)
(br 159
(k 6 9 0xce431fa281bd4cc8bf370a352e28a1b92b78853bd0a81fe330f464fc1bcde246653460974519052519971a900ee32a01c3dc947bc128979937390fbc3e5f509b5d6a2951905)
(k 7 16 0x9745358fcdc4b525c5271a19187729096a6776503ee1e6bbb31f1842a04695895f52c49495297700725153307b80e290a624551941cb1050f753264d6952547ae323b3a30cc0b8f5c6476619cb97981ee290ddaf2f6e7180a254bf4dc25075512c8ae32644b95550fb1143304aaa960ee3233f19))))
(br 167
(br 173
(k 7 11 0x2cd861282c5e3d2ac689f1365c7bcc61c42c744ef498f57d40c4487bcc62a31864e2721c88a1f7298c67de7ac218c7dc971facd163c0436c7de62c24d00cafad48d8658135c6d8c5e63ee0cd84ee1e2009548f4d4504aaa1ed5343)
(br 110
(k 7 13 0x1767e0012ef51d307e9882a2ef772541ef177a8a3c5c0758bed763f513b88817bb1462c2550d04412ef7707bc82bb115260f12ef1f88b085517c4a861f7a2297d43908af8061605aa45f1b9c97985f191b82cfd3401a343c1e6258b8310a85c061e6bd05b7)
(br 159
(k 7 10 0x2e43198af3f0a72b6614d6ebf228d4c9a5e62a2215fae578799ba8853018a6661b88d98810319b5d7b2e7202540bb94d0ef4d54a84a5fd1ef01f6d9256eb2fdbcfc3c2544464036b04a86030f65)
(br 194
(k 7 10 0x330de8fd5152ec536d0f70102523530a63e5de2985f66629bb9fa580aa9b687eee07b54ccd0c6b854040d12d5437ea8097a8943190c2a2a903c0406e26b8861a2981858234b1840c4cb798c04f474c312d1a7a478bf5aebd05b7)
(br 116
(k 5 8 0xc466328fddc1887992a3f7703c4cd843f03c7eef7a154efaab14a87b4014bc55225552353)
(k 7 11 0xf23c542987bb68539ed0f7814da59bb8771f2bc0a776126adcdc4405f61e6de0b878d98460f303ed261f582c8c5fb71508c0a11aa8bbd954cb70021d70ae32743de0537aa805355bd547c4caa8d8550fb01d61f6675303edc8cfd2c255b8a6a3b308c3602f544d8b553f14459ebc58a20fb08a3992cd554f540407d8165407eaa2a1f67a6e07c55d51506c531fb30d33))))))
(br 182
(br 97
(k 7 11 0x14897111492a07d92a9e67eee0fd19095430a429058190c74294971006aa8d3d2738c431ed03db2a3600821b7587bd1ed6bea05dfc684809411798821f603e4decc2327a87b40f4690cbcc432ef0f19f)
(k 7 11 0x773f598498f9703d8f9701366721ea07eb683ef375a3c24049f783c96341e9949404afa8091ef31929f796a530fd941ee321f9952e0aa3e7e5325712903de4a078a40965012cb0227e9fbba185f5090f4318a494bea127de0a67c12e2061e81147d9808e20d9280429b681e3f7719430ee7e0f729bd))
(br 147
(br 173
(k 6 10 0x4363086c63a46ad486521190e9ed375aaafa80fd391cd84ee0ee9ee87029e61e20dd64a361fb189325319798fb86218cb826cb83f6370c0d3db70c6022515455a31298e3bc3d9353)
(k 7 12 0xd51b1c6332a154e4161a03ed54992acb8b10fb38d6b2a1fca545314cbbc7eee07dcbaa9f785e0624754295f1552b6a0bd7712640d553d13cc3ee5307d81e38e1c5d863db703de93e31906dc60d0522ec3939f03de6eb1b2f25))
(k 4 5 0x1e85e3d010f6341929))))))))
(br 117
(k 7 12 0x1b88f1a291c4470b0302d7a1502ca4d43dc171b83a563547e607da3a58f803a59559c8c6719edc0b178d9f02ab38191847291547a2a87981a986b7701cd6460bbe2c3f7354f10d43fc1a85c2d1c11d9edccc078afc93c41fe232b1c4458fdc2cf40465e702b7671778b81c687e80a35998b235998f863250442e0491d548c471f031b80882515dc6602c5c6b11538db3)
(br 107
(br 101
(k 6 8 0x3d315ba7c3f70f4223a910907c80e84acabc040885d889fd4ac83a488887b8bb11939231200a7e22351b6519)
(br 151
(k 5 9 0x77578ee1de7cec5163a4d03e079aaac83da530f714cee29acd9888299f6d99c809b38f)
(br 116
(k 7 11 0x485abbcf8565318c4618d7c6ddc2411846362048c9c17cfc6c319fda88c1c2594770ac230758468aee131ed606a3f070b888533ed0fc441f8884bfc82b459dd941183fc0f73f07113f70227e08a9807838880f071d773eb03e9ff0244aff2ee2103d42e1a06cfe40f329a85c563f078919)
(k 5 10 0x8822ee038467e621170d6129f008865db355f096b0650755028c8d831190d2b))))
(br 132
(br 108
(k 6 8 0x6b0a8ac13a25951e12a0e0a0ae3c0903c4a1809890119230551e1c8e84371918950755191f)
(br 100
(k 6 11 0xe23d2246627048094a3c3308a1f61f370fcc12061e09535398493e4cc8a228957103aa87d81a050080eaa3e112aa0481312020ee32319)
(br 101
(k 5 9 0x771d1dc240778feb5c3d35c12d7522388e5464284bbcc46a11cfb5dc050c191a94c53bb0f7)
(k 7 12 0x140e7d6661f981c41c5db1212d608916ff21ef0120e958919011096b11c643dcd41047d6d61207efc1f4701e09072319770436b0908c11a1a38ca98449191c1a84c7822554671a07c442aa63b51b848791e23dac3a3de07f88907232b03ed61d1894cfb4650c0f79a832a6b70f715))))
(br 162
(br 82
(k 5 9 0x1987e80fb398181f6234b08c239913999f878339987e9c80ab38c43f4af07b70c33033f29)
(br 75
(k 6 11 0xee3b8ca293f0eb0860e2900c1a84a2c1c52160a80203af8466b09d5403227e0c40c3f43c0187e9cc4801230f51da3f73f0330ff2380c3f4e46b654d)
(k 7 13 0x7bc119f8461fb120dd4c3de07ec4d084a7d61e094dca4079184d3eb11d994ce4890ee1101c49183f408c3e2417d50c8dad9472225ac52299cb7886277066860cd94fc3ac290cc271fb8ce75221e1485c483d3f1861fa72654d0222909c270f05a19181726a67d60a4d41ad0cd42a3b8061652018a43f6249302a138782d0c8d4c031c87a6b654da109)))
(br 167
(br 92
(k 7 13 0x7e89b661e8044300bb8a83d4493ec1d62a10c8ecc44640182a8f98dccc0910e276c4421c59341f31faa2445dcfc030789dc3f41dc1d68632019081f591bb80c3335c6848a87801018f9aa098d012062b0fd3906e498255501e7da8b5f2343190320f251e97886930895f43231541e0b8d0965)
(br 87
(k 7 10 0xf5acca2a51a2667c041987d9b9e9b6104fc0fb9f551b93e02be1e0fc4512379b8c8e11c04fac1548d2c0a91808f7af847011b9e831808fb91424640c856cc056dccc5629c1e1247030fd39)
(br 82
(k 6 10 0x780e7c8f2bc3e0f40282672fb0ecf8a806819c81e2018a8787e89633023854b19888661600c3fc05c8e14096301f6bf32960dd3e222448a9987822338f3f)
(k 7 11 0x7e0309cbfc17ad1330208e04bcdbc47978b14a9f8c8328f9f0fb05c010fd06aca07e9781f3ebf223e7c341fbbc8877650a8ca2808c5e1e097743004bba1b2865351dd0cacfc450010fb1f1114010fbd5190fc431f10871faa5e9f150eb2cc2b0fd056320d50c021e2a0d4097743650f1))))
(br 92
(k 7 11 0x1f982d945205422320f05e02c4e461286ca02a124652ee328191a0fd390660614904842935446db0f1c97821b18f6a4c2f10591848026248c041958c8a3da499bc654523431dc350fd07b44aca0f7291947)
(br 111
(k 5 8 0xb3112b73ed05d1c3f4e450835141f61887581f3fb72903f450965)
(br 125
(k 5 6 0x3d0896a5211445890788bd988a1591624049587884715b70fd)
(br 90
(k 7 14 0x9c3f0fb18ce28d1228659809fc81ebf48d887ee1d5987f232a8a1943ec8f0263515340fd08286ca1893f6a521e20fcc245206c1f63a0dab41f70fb4f7209f87591a2912c367f6e002365e0f0580f1075a19c6028e0799423c04fedc3f1671a638f05a28491895013121fa08613127e1e0123296af29d735c32edacd148d0a48a22b6cd50c3c414cf81f67e1d6b725)
(k 6 10 0x9c248a6a075994c4db06454ca1fa04813c627ba840780db979f82a0ac782e1f3e05e45433507e829359f0125217b281233120787e536e0641e2a1fb280fb3f290eb25)))))))))))))))))
(br 100
(br 145
(br 113
(br 107
(br 96
(br 176
(k 5 7 0x1541cc91f70eb326dc0164877e15545025150119afa2531caf920a550fb)
(k 7 12 0x31cbb73179aa83e0adcb71dd7acc77318eabc28a0b954115824a1b720d61a6cf188b320afa3e009c96bc103d0eb77450d76e1e9ad1404591656e625b9f4575910caa8a7a4a4605a2b8e2f787a2aae008c72f054fac73d070f42f5ef2247a2a1ab2ab9287d82f79e855849907415aced87a932ae1eb345c341e8a87a8a0258445236b0183))
(k 7 10 0x1be6201f66b775087f83e6212824c3122a2b81d61e61a83a3ed0c581d6075d087987d1f0ae23db3d77651160ec7057450f99e89fa0d8f5b5bb8aa18360f306eec31590362e17980d981f050fdd54c907c3ec07551b2040f37743652b))
(br 147
(br 116
(k 6 9 0x2a4333bec95704656394a6177451840557dbc5145071b1156ae303addcb93eb081ef5f14a955f8903cd441c7c38f270477450ad941e8ca1f076f07f04c7451523)
(br 176
(k 7 12 0x91501d600dbc59723ef611671659a896e1ef2df7ca5895f154241c488ef8e5f71687d91cd80eb3112de1a1dc3ec05cce0bc289b79b33184b306811bb875adc140d558b0b94906009bae5ca52654ae60d0700ede3b994e3150fb232b)
(br 171
(k 7 10 0x551368a55071149bb77707d2b15c2ebda991b6330f55f55903cc6db99a805dc0040a2d1533978303cc2e2a82d71958798050f53514a55c917590555911257821e61543d47de6aee52982a55f5071f)
(k 7 12 0x26c459abb8b3b201ef07d98b158072308b33232f3b308bbe23fd136e1141cdf6115ed8feacc610468a0f98f7ef8038f875ade2c6f87595bbcd8120520e5c551ccaa4c8459116d2cd8894bcc9987d8be5f7116947c1c5517d47c07dea8eebde56256dc554aa2816af8f78070f7afc49c67a1f7360f46f2643eefad3dc3e9533231501))))
(k 7 15 0x5f3d4aab87a8312aaf1f6051f3014b9159101f7223555c2adc90f045406e466c0fea87a01068a51e92834b90117203a7aa06e0cd87a010683d0126f4f5582662b6e0e48be936036949b01f595dc879e9aaea83e8e81a51a5351f4a90eb1526abde0a13633a50f307ccd45415c2a2b239b0997d1f0d172f59)))
(br 119
(br 107
(k 7 13 0x3083a760ae7a9feef7203eca4560f3077291587d8568a0f3551b1241e6041a98b24e683611d0879b281b06e843cc540eb336046091879cd8522b8075c4c7897bc84ac176849f6a4109485474231becb527a26f055254919127d1f029b104a28db5bba199a0ef36ec41e69ae6c66875becc0f43cd6e2243cc7adbc22bb8df2f14f8c1f37483cedcec1384813121eb46051501)
(br 105
(br 116
(k 7 11 0x8b2109b074b7183eb1b838a8aedf3e87d2fc9be1eb828e459dd141404913722f88faa09dfc115246ae0f8ee46fa42c22285522b8d1c03de64bc4df7122838f84503b41c4fd0ef1eb00ebee0380f160a01d2f107330efad0bee2f12283bc91a98332941c8c33d90361e62a26f0452dab8c7c8909bc10eb8f1024bc40745230bc2f451b776b)
(k 6 10 0x848d1d2d4c0510a6d84119520e420a73da6f0755036e6082a6bf28e4a9fec533eb07051f42abbb59481b6b0360a075aab0cddc80fb61112611b9b0f3))
(br 108
(k 5 8 0x29268118086dacfb1201c6c0046e25bcbcc11be883176bc1)
(br 92
(k 6 11 0x451ef3b88a2a0487a89070bc407d7228072f16ba5bb81dc4afb809d1cfc47ac2fb83bc8578924b3808309789e93261075515230960e6692c740738b8ce34b7706e4903dd7c7bc7789151f)
(k 7 13 0x2b38c36239b042451b081450f1f770127d0f7a480f9e0915dca43b948759361514a8aee09b776ba3da81dc63e03853ae36125dc37b3a74543ee09166c8e25ac15c082f308e041e7823048c3ac8b3603db832a3d08a3e60f55cfab92115878fa857192c1fd17681d645b99b6b77055c19532d7edc601d7be02570121eb828e048ec0f5c16b07a1eae3451561)))))
(br 129
(br 116
(br 107
(k 7 12 0x2d5c60ddf812713e97685c709f47ce3230fa1f70eb0443e875bbb787723be8cd2abbe3a28d978088f21f7229f5928aa12075dc17dddd14442fba284b831e2179eda30221eb5f08cf5bc3cb5c8cd71f7d070560565daee15cd928d7070bd49188a0faef9ac96f1b57)
(br 147
(k 7 11 0x6c8072ed01c2e8e0bb8aae094a01dccf3021681ddd14187840492a95e45e63ee0380f62a56f02a0e0ebb84ac28a366ba241b16b881747b502f83c652aa4511744838f8aeb505c5a5885d140fdca27078c29448542d2ed090a56530c591251170723)
(k 6 9 0xc1251824a3e68937e2c4502f16f5512918f20f71f5305c0eb8b01d7be574737c15574511471a38d715071f015e3471122a0a8b8391a9808111707d1117532f)))
(k 6 12 0xa5ac5e1e9360894aade82d01007ded8bf19c5ac8b0042fb114d08edc128f78a3120fd68c3de510442d342891db8b8c1b92dcecaec20e7d9f))
(k 0 0 0x0))))
(br 113
(br 147
(br 173
(k 7 11 0x318c61d6364b836308df71ae81cd875c18fb88903ef36eec6d90033ef730113ef0303efad038933055b62976d841f707ddc60f9af69dcdde6e0c619f79126636e14b96397cc73ef739b106dde3ca24cc7fc8c319f793cc63418f34a3ee376e5292ebe633c96ee34b8a72f8fbb8dcc775981b770300e6cfbe0c6180cfbc5bc0f38ee8601a555417d78cb9639f7b985f34f1e19b2345)
(br 110
(k 6 10 0x309f79755455528aae252a38d855b91469473df37d4a8e114aae20beb72a22fac4b7d1c1cdf2951d847c8b2cc718be24551c612fc0eb2fdf3d23)
(br 201
(br 82
(k 6 10 0x44610fac1fd61890e23fbe061fe0b53ddb19e240ccc2862cee7a03e67b06571de2e24c73eb1127a1eabb08e322814c2e607ddc61f62fa8f8382e38ddd1ce33d23df9b)
(k 7 12 0x191ef81f623890f45f3eb1581f77187c1c0fb0fd91ef83d2bc588a228f8576fc58ac3ec1c228f60c0fb571dc63be061e83db52fef88e3daed238901ea45f195cf43ddf619b1be895f22422e6c8f7c57613d49))
(k 7 11 0x5a2f83954e205f6917d78edc0771a2918be0ac4933c61f617da60d1c22b98fbc5714b8e570ef264afc20e27d8bfe36117fc607060b42eb45379a7b80f5296dc1f68a7de17d71c2f83b6dc8b07c6467a2b88a3e1c71d4a1f614a8e3e1e8a50fefb98fbc3ec0c470f4e6529f787dcb8ae2d5282fb9f6e383ed5f570bebefbea54707df4a1f797f8e1f7ab9f68bfe3df3d232f))))
(br 107
(k 6 9 0x8d0d5c1c44a361f60f684be8bbe07a8b8e57248129c7546c3d0a8c4310337c443fedc9c1b08c3ad6e00cffc22418f897bc83814509)
(br 97
(k 7 10 0x5b81c0922e6d1c6f829a56e01514240c23af9067a2b8a28e419256e7a4e039142454330576f87fdba288a0cc1c0d94a2db9381b1f70cedc430d8df71946856e462ddcc233c92e3d7ce1b834509c3)
(br 82
(br 167
(k 7 12 0x300c7c8b11606338a9399972170f5be2d5c6262ce3354221f60943ec7c2b87d938acd8df1f31c770fe87b620507eda77e6c1ef448cfbe03f7e6cccdf0f8715f537f546c476983bc0ef0fb2147c8b29c3fc8e6c3381854cc9ccd348341f71509911141f62314a2211533be1fe3e1c49c12366f844a137d9c9c230933c3)
(k 6 8 0xa917ce0a99906df03ec47ce2b8ae52a3938d95a138a9981b1bc1ad415239b911e44611f38dc660cc942f371bc3))
(k 6 10 0x1dd77be572b22c2b3e490b40fb2286d5c335d87f407be168e17716c18ae471b37ed4a511e0dbe47364991)))))
(br 129
(br 110
(br 97
(k 6 9 0x4fd0f59c651ad1166c38c5ea41f207f4541f20e8b969723b0f45c1be96e4113b89074b0536e250a5419e9f995a148f996a383c9296a28089e85a11d5890703)
(k 7 11 0x170edbe32cbed7c47cc1b06c2e475203f664362205a0617831bc48c230ff079077d699e0c2fc85dbc48ceedc2ed6e1f9b781b7883b3788bae88303cb89175960b8a237f241ed3d5f11f31be2f522288a6817691a596a13ddbc8cec52a58fdb8381450daede360de4317071f0251fb22edc5c89109122e1d94a185207c3236b))
(br 111
(br 96
(k 6 9 0x1c77c6e666f968d5370b48a0fb71d90a82d1e9c45287df1a391229456132c9e632ccd3baeeaef99663116d4467a0b83ec466108ca50fbb72507)
(br 159
(k 6 8 0x234b05a460fb771625a0955ce29d61688ac8e21b0aa1b29912fc9a3885225570cf7c3ecdc2e6c4a42e4a6c55c21a51a45f5b1df2d1fb)
(br 82
(br 194
(k 6 10 0x53d27d6a52287e6692948c3e0fb53471cce21e9c4b5643c88cddabfa228ae1f6230ef428fd8662b91896330fb17dca5890ec67bfaa2507)
(k 7 12 0x15c1f226b48b22d7ff7c16a3c191229576f304a896fa581fcc8d061df5a1485d64ec5398cde27a2537eb4df8b37cbee1522489b967a3335338c07c9f5b7cb40f696b0964a52b9c7960faa1683b03ed3cc1cb25f58911cb53ff0965fea67104b8919a38763307d50473f31b998b57d77c1a69c1c172d255d))
(k 7 11 0x224f40fdc4ef8ae30c18f987a298107a07054b567540ad3dd5d721d80eb15703ec9625e5c19e87657c18c6ae5207981e667bea60f6c40ff40afcc3ec9603ecb4b96f95cb11ed15c8c1d342bb7c572315c7b4f4834292c259f5a2c8a1f63f641a3a99be1f99e8692d296115d063b03ecce661d87dadf0f4e63fa1567bb5927))))
(br 92
(k 6 9 0x15c1c8a264dc270722b7847272b5240f6a3978f82b574c82bdf1fb138ee0fdafc87cc2d8911322ba0fd93a48df77288896f935dca41d172f23)
(br 97
(k 6 8 0x64a688aee22845813b8e93946a108b029a38d15dc451147c36820fd81e6079affef9c6ae3a420ae461b0eb0822577459b)
(k 7 12 0x9b291b0525e9b230a4a511a38b11b01fb77290b9197807ec6ddca486e41d0853257149584e2a175dc2f5a245dca216323be3a491f33885226ed437ae228385e9d4d91b5c48b9292d75c5f2e8bc8c2293845a9210705e569dae4cc29771fb4d)))))
(br 101
(br 119
(br 169
(k 6 11 0xfd8b103450488a6ab58aae31ac8e019659abfe289ad7d14bc452a8068e4e3e11edcbd2f4c2aa47451b08ad6470af9a0b5bac56ef7a0e9760d915df0c5e9f58059b4503270fb)
(br 161
(k 5 7 0x1664230806422f184d72103ecbc7ccb426c1206c2362385e3f6b333)
(br 165
(k 7 9 0x418a5b59ed185bac0fb41e58a5452654a5a5e136c28a58f1846c71be0c0328d2969081f3c320c0c0688e944730af60cb447e327084214ca38e68a5bda86ef1997889ca52d2309d96139525ac66eb8309)
(k 6 10 0x3dc1fb0307d8aeb72c852a381a98b77f91585fb44ab9f6de9784d8e83b862ec75361ef7a0147ec8300b6f4a8e2957eb023ff07d4c1d5baffa281938895f1e4c63cc1a28c6834709))))
(br 123
(br 169
(k 5 7 0x162091ac6b9f1989545271f0242ab26f4c28a361140c1bbd00c557183a611bbd270fb)
(k 7 13 0x6d2e590c201db8d81f7d48d9528aae3f67184537d481f15c0c091d4507dd88f9862c9057129bcec5141f63e61be3a3f61787d842bf20e9141f63e7520c5141f622377a048c2bd8138cbd9fa91149ed21a7dc64e2284812598dfcdbd4952d88f993ee3184265cb3333d166334bac93e211fb37))
(k 0 0 0x0)))
(br 97
(br 119
(br 107
(k 6 9 0x774903eedc9c039a5162a20e190877226ec9df461682d831eb02da91f30eb1ef0b40b60dddbd416c18f580e2d0eb63090ecae41a24571160cf49c3b0b71eeda2ab88e458309cd)
(br 116
(k 5 7 0x1362890836124d8765709cd144920a91c8a126c98c8b6a29914154901ea1d6579b233d)
(k 7 12 0x2954dc65112ca23dab53d1e48e0da2e684e229696a29918385145cd3eb37c03ea83e62fb50909d8df231460dbd42bc0987aa2b938ae25d29087d8763311446b5090ec66421d66f8a53d21049b8a21a4f49c4509cdb70a34a452948e5104e685ddf1155c228380ffa58919da8b70ff2943aca50f319918a237edccc3bade24664e03fc661de0f32d833d9b)))
(br 123
(br 165
(k 7 11 0x836603de1f30703b707e6064309923e12b8c6cd8308a318118ddd24419ddbde9384912605526e2ce2c1c83057d56f31838af537a4215cdfa118cfbc1c03da9065e63ee042777b6e13a5d645ba5ef406434509)
(k 6 9 0x434900c20ef80fb814920c3b57b7bd270be25a91abbe4ba9d7b920e420ae59228f78bed901de58ef454908ba8a92120431b4ba2848921769260443a92137))
(k 0 0 0x0)))
(br 93
(k 5 8 0xf39b0485e0920c7ee243b0fddb823819da9c884d00d670c6f14180c1fb03db80e43539137)
(br 85
(k 7 13 0x254e0e02219b8a2c1c0edc09590242f6f01f63a048f7abcc66f4103de03ed7d5925f6f2f15c3de63091241d64103ec3f63797ea89fb3b21d4908d8de0f798c240fb35552de54b190839c61ed1543ec4501c231d34cf68f783b21a2b7abc07e88b6e764b6327bdc3)
(k 7 12 0x90461266598fd85700fb5f51f3271ef03b4240918c3de767a38c746243152715a9e9d9f680e8ff27a7611632edbdc314c450248c22869626f35484c187eecc2fa9731226d148e124488e121da3a0bd7d425a6d7d6243ec454184ebea713dbd91))))))))
(br 97
(br 119
(br 116
(br 99
(k 6 11 0x6619e0866aedf009359132b824a8f55dbeee6fb05966087a99d186614c2f58f37914e4c0d8df8c1ea1e2ee7607f4ec1b2f36094c8906c243d41be3c7)
(br 101
(k 6 10 0x810960b8e0b571b586c7f6066c4735d5c07cf54fdc89091828e3fa420428e1f2a03fa3e642053d1242607fe380f13f90fc083ed133b6b77)
(k 7 11 0x5715d4c11875cd83a3b5c6306e4e304beb58118386e048104696e3070ba989dc16f9f404eb705be7d0f53312a3da6f8f8951f8177050bbc1f13c5164adc8380f1334d85f8177237d07f41e20788461fd078a5998665cc0cd8411f0f687f25f5ac0bbe0895b92381f9a92357210ca22c70cd578163cd84171d4a04656b01c818507a09a9e303612570f50f77bd)))
(br 113
(k 6 9 0x5b83ecf40a8381207229e80cd815c70836b8107b028a18ea10ab580979cdda84507ef02014fdcbcc3ec358080fb05811f9b41)
(k 7 12 0xaa1543c53d403f47a1eaaa761e87a0a370f5554c0500e7a1501c41919e8b907172138c46330b8fa552e8382a980a0280b02a65a8dcd89b1f046d44184504113309b994a87d83a99bb28760764eb6f88a98471120c0c646ee128b3b6b9b31c8b9b150100f1b51d87eb1c5b9d88c05b59b1bbd)))
(br 113
(br 151
(br 182
(k 6 9 0xf6a4badb1fd13456ee2196b061e8132a31f2c830faf1dddbcc95051f30aa6208c2657043d6b15)
(k 7 13 0x26ed47a1e8a80758fbd52478210f043fb216a24017052d37beba4d90474a5a5c1f11cd9887d80a36cae05c115c0fb05232d053825509b500fbc76fb98550d83ef1cfbc0fb2ced705c45704659b778475307c607de476e127ad61c9be2b0aab9bf1677fbf17aa091726396ea824545d1722b7ed51825c8f7b7c157c0d8fb8565da139a0f785d16176de98e57153d07))
(br 107
(k 7 9 0x552a5f58e0f6a44a0f704b8e2a0e04a62164f5dc7f471d483d4746487a9543d2515572cc0f72f7ab9447d1dd5c36d65663807dbe826a46c54952cd1b12e38253d7d0703a4655154430ae4b346c2497bcf4e31525579b)
(br 147
(br 116
(k 7 10 0x9371ab80edea048cd720dab8bf1bc70f5025c6710141c388d55507c1b924df440a8d743693154c9a923572b06603e0dc8a2e3054a21eb8e49be8150e87a8455d326a78d5e2c65d987425afc8b23fa6215d2435237717)
(k 7 12 0x718831af19c4147a1acb80a029ea5c2e839525d3d232f303f2a4187980e71170b3067b660c7bb5ff187d87a460d43dc723a901c7cc4c726cf4b205cf4951187c1cc43d0ae7a6254da94aa82fb08c3ed2a4a88cd45bcd8ac3cc1463919366271026d55418a582b2f3b3171b))
(k 5 8 0x18e4a1732aaa129ea3ef5433390941bcadc98e4adcaa99a9543c1))))
(br 117
(br 147
(k 7 13 0x6df19284b21c58250aa5e2256eb02a4a12b758fec5ab84b846364b04a2a877f161ea0364b06d0c943ed3f5a3fd74af16292ed06c96364ffa712924ce31fe3fa096cc960964c2523431c4a62c5c14354bb4a42e5a1d82a9d8f876110ecd48c1f4c88caa37361d8ae1b31c60ae9d91cba5876571c62a92e38aa07ab8d744aae096042a2a8fe5260891cf9dc588b23174307)
(k 7 12 0x2981f6511e8823b0ec7d544de094c4daf787554533d650f322d2e6a0acbf63fa5103fa51371f338c0503a51718fe9789f5836e3289b87d66cb1a4cd91e8292c581ee5714cae3be09d87aa192e03ec08c5a8829283a521540fbb9d7370f9))
(br 125
(k 7 12 0xa403c754120e0ed4724041441c14d71c724065ce3077c6548d9580f73b2902a7635854ac6e0e0b73b1f5a8e33b4b6b2880e35c1d35161e033e03e0bc61289a03c517525da498b829481fd1f68b8a2551506cdc1c28828513b0f982460e02f180165c790b92918383f9c10f8a706458886eb22f5704ef8d746a8380e111ac1e238ac9da8eb85951094446e71c901b3)
(br 129
(br 116
(br 151
(k 6 9 0x2e908b86583cd9462c3d2885fc70faca276df8b0f4bf12288cd4af1a4968a85671c580ac4246ee2e388dd48e26c928422be32d29)
(br 147
(k 7 11 0x19255571284e1f452462e1b0ecaf6b5205cd55712f18af261485dc4b43ed4836ae3b9520dabde8ee52562f55c0dab87a8a85a550547d951b0b437525da12224d715c3b11877055411976d487a848c118c6f1cbd3b51254c11f0bc64cc1304bc45545232507)
(br 167
(br 99
(k 6 8 0x6fd75a810afcbc754176eb888d83351b7c77c24db7c23b78b2cec11084bc68f047c3b9db1c2f1196a60fe09798fc82887a848b63ecc12125)
(k 7 9 0x1087897e0fde275c3d43b63a88360edbc0f5a32355077c2c135df47c3b5187d511b1aefa3e0255cd77d1dcec9b1f78c4551c723a90c7b20f698e0de99788bcc553f8a28fe8ffa305cc8edea6090849becd8faeec77f18f128c6eb63db25))
(k 5 6 0x1683d17231bd542b22ad5264a3572442451b))))
(k 6 10 0x3043cd6e1ecd8ae83350de8e6b00e025522c2f3ef3e20aa2307d7025ac440081c54d65a760d4149d88b58520aa240d87cec1b66dac583808359b35b281e9541c373629bd0f7))
(k 1 1 0x47))))))
(br 113
(br 107
(br 96
(k 7 11 0x1ea2da8681f6450290c94021ded44c918e36a4a1799126b81432242a02004329e84c948c0969c1cef6adf7b622a4c620088a8631230269f6cd3a56eef6a7ee1284a360d8863b8a929548c2ddac010fb77b52d0462f3c1b3)
(k 7 10 0x2db51888dac411f36d1537c129682545b50948db4448bb4fdc2eddb00ea25aee05e646de1fcba4513591e0d981ac3acc514311707f92eddb2245da5aee2a86179acbb410c408c157fc6d94012aad4de03916d6312f3b32b))
(br 147
(br 188
(k 7 12 0x86028f4a9432aafa82e5d0d93607d98aacc81360e3d2f34b1487d8154345351c61f61bb4bcce31e8c43ec31b703d2f30fb5b9cc2bdb1fd01f64d5bdabbcd83b95a2e249b4d1340e3d6fb30d53618a7c3ac3de0faccd22174fc588631771501)
(br 164
(k 7 11 0x598123d288a82a8606ae6aa3626d36b41a8665ced808a8f781f605404bec198a97981501b70330f30b8685e6862cc2a5f60a9799376e03831607d8861fc8d66d149bb705f6b78b102359b4d3ef086e221c09364f50260c9b4d5b80e0bb9662b39)
(k 6 11 0x4b2041e619a0c1582804012f31b6f012e301c1b3015bf2758e3720e03c9a181c21d67707150105601390044dbf05566791a87f8153359dcaec1c6c1c86872711b9331)))
(k 7 10 0x15c88c123306cc7a0d86808b50d0bb43da01c10e3b90d39150c49b0acc43dc16a0856334dda85a622b6e4d9041acdda84a1768681e677d507b7050c1769fe43e6865d886462e08c5c0ff11a195978053706a87983d28146cb555911310c520798860fb09a0a4732560dc376623917d)))
(br 119
(br 107
(k 7 12 0x239b59926038875c2fbdcb7d1c4c88fb07a908fb9d81db30a979b7854879af5c38877a3a287614cd80fb132b0798b30ab7a1828d81e0f303c41e7365a83f73b3d2911403cc8bb48ce11ddaa1aa82922e25dc3d1d223225fecedac2248cbcd3617924ec76cc13ef3474ee0fb47cc2fc5b5c48da1ed03acee128bdf1501)
(br 105
(k 6 8 0x175988c051740ef0fb17552460ea6038a55403d988c525a88e6c6c209f5dc0f31bcef66530737)
(br 108
(br 92
(k 6 11 0x4f71760f31101e6bb125e60e4700bbe2aa7db34810aa052f71977c5a184f70f6c46fa1f18383d8b4701046435d9307a8e0f6a5f4023783)
(br 72
(k 6 8 0x1c637498071db59c6ad0cce4760246015ac25af6d68267dcd02e0a55044dc027200b4c2f0fd3b1b)
(k 7 11 0x4e529fc84f5a108564e6b9ae7eac62ea7ad4a7f27607686ba384ec6e4c099b85d39e383002922a85636371306c1ea58e2490a80b5836fb1212676963e9ba68764b418021780aa513d7077624c97838d845d889aa496010d91979b78261c71202d611202d7d2009c6372f3830a92aa6839122a89a18c6054d88e09890123c1)))
(k 7 11 0x38847dc8a1f581d6451ffafbbfc81b8ae64371ed070acde6423e62a8df042a884fac22c76471202d61120255230f6a98a5170b73f70feb7828dc1b8bdbd0623553346e1eaaa980a03da1da0a3607ea765daab6a08ced82084ab622f0eb03fa769b4505da26fa4483fb723ed1dc7ee3ed3b6b08c6d1ed534329))))
(br 117
(br 116
(br 107
(br 186
(k 6 8 0xae12829e84a2ed1363e65399072302f3b36f0d61d68a360b962588b8682d592ffb843bc107b5)
(br 176
(k 6 9 0x252f0397c4369781f544eb6b10f5a15cb66c1fb8f25a5e071f70eb03db5a07b43b423993b04f94f70f6d68758b32f005b307b12f36f0a2448ecbed7fc0ecbd44b4511d45)
(k 7 10 0x168f6807b114f8ca3260b78ca218c8a6a228b4bb6c6d4931ad7c119385c142f2b9122e4c88b051ed5ff2fb15c891fd007056d3eddb2d48101f045ef5323b305cae118236d0ed079ac7f423046da1da11b59f685e07512d25)))
(br 147
(k 7 9 0x5295c48051768848c5c06c9425230708cde1197994c162c2b05e7664982ed1f323058b0ef7222918bcf91203fa7d63a330fac162c0d4948c5c54d70964cd7128d849b758b8365e128360a2d572329)
(k 7 9 0x338b0b8338bd51140ff1ed02e5a7d60847f42d0e8fbb8cbcc7cc289284a46144347b704250964c15aa85c8d4c07b85545519f07f5ae22a043cee38a8948e2113bacc45b6916b10acb43c2e415b47f4a45c2945852ff20a2467d62c83dc7a5e64581c5a3da3e621c1a3da2353152f)))
(br 161
(k 5 6 0x51b0a43ec0f32d4446a1f2166e41e6350361e6350715)
(br 176
(k 7 10 0x354cc0d4a4ec460455429052b0f27623598b9786bdc94ad42ed4d8aecc375876a4c2fe65741c8c6f068460e03cc1c0fb5d8bb758ae068b90d283b774d9941ae5dade5eb529556b05ab30518c0fb05550bcae17aa8d56a5201f65a1e64095c118fc4fdc232d0f3050af7623172bbd)
(br 171
(br 164
(k 6 10 0x448b4bb4ae0bbc6b062e0e40ed605c14515c85d56f4ac1d97598c152f317abde168a93eb116b759768aa3d2103d2edbd71005bd2d359b1c4252ed0748317290d4aa256533)
(k 7 13 0x747a0a2dbd0171f70d62e1c49d320ade7652807999b782d982f474d6762e11539301f2153185e2475f714a475f7214c98245084b5e4ec0e828b5645e958cc3527582e8e16dd94a98a202b5a6c0b9699d9c18a51e8384ec12397ab209d0641ce99a982896332d1ed))
(br 186
(k 6 9 0xf9b52d40e3301c075ade969187a1e91a0ecc1d0d48c5e96304a646057233b6b08a53232f3d02f530fb711622e0f9b529)
(k 7 11 0x528ba240a45c1da0f232f359c6830f40e46295d116461180a5e2e0bb280fb41de8071ede822169a9798bddb169d9181f22d3281f6711e85a0b7b6a1ac590788798441408cc6b37a7b67361758b4177a29182e1e95ef564051ac2f52878b85da2235af4f54c0f9b52925))))))
(br 125
(br 108
(k 7 11 0xbb4140d014360e0d978b80a0d17804929548c360e2a00a2e1b126a62ed150706cbc298a83683170d331b83b0f10bb43b0467633c14d0ec3b2ed0f16b0e31619906769ab20b11b0d06cc10789df18776ad611b64553ce68341c5c6b3078c4a38a881e20343b572de361aca21a9f831c607c123bd01)
(k 6 8 0x2c94c29ae4ac15ac831acec3599b723ed2b53010a24d010242208c58223b22cc4adac5e94878522b0bb5541e611159f))
(br 129
(br 116
(k 7 11 0x7708b5871168094c891dce21d6114a7c646936b2914c08929aa112308a4a448aa3a460b4964d4c1c0b9a85a28a276404331b0b44a1be302d0eb0ed4c964dac54e31c46c259302e2d252a815a2e681d66687f2aa8aee365e3866435108eecdaf72ffb6ea4631148d264a3b8ee5f60262449875a88e8d8385e1582add6229a9282f52930eede451b57bd)
(k 3 4 0x556b0a4023b9f))
(k 0 0 0x0))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 5) 279 (0x10040004100010000000000000000000000000000, 0x411000410000000000000000000000000000000) :=
  (br 98
(br 76
(br 114
(br 194
(k 6 9 0xea160bdd40ed2dbe833190717249192d9686873672143fe737f7016f001ad49c3801ad851f)
(br 236
(br 196
(k 5 7 0x854f1a9028510a6e0582889025882d8c13854f9302c07688ec61de0146e270a9e01ad)
(k 7 12 0x930d4be1fb254fa990b264cc1b01a9e18c34d5f4871fb7ed06e10828258c3d1b885053fd8304f093fbc28d877bc84a9bc28477b09c1879851b0279b89af91c4f00c027ee1b97e41ebccb8014f1f31d004bad9c00e4aa4be47859912a3206ab422064521a3701b38281d654dc0a1a1b4f01a320283bc84f58dbc0dd5a1de3563b5))
(k 7 11 0x1f1428d85d6877ed7906d5b6a18d26de0c6defeef23782eb1f07f58eb43bc13c7eb41f2eb20cc6de1b8500a04c7fe160c0f88ff80b212386e1b9091f6dce640846c3bcdb736303d9ccde64731feb1b78214ef076a14850ef1b796707fa0acd49e04c143d02ba93c3bc6de40f47c764c60da79da8634f0089f0a351f5eb2f9)))
(br 99
(br 72
(br 81
(k 6 10 0x2fb0be41f329ee41fb5b3fb07a95850ff7ed1bdc853381f31d4fb7bd18a3191797996e2f19c9cbedbc1d0bed44d34ed5905f0a35b5)
(br 59
(k 6 12 0xd58020dd6c24b3aae3ac7e474dd1b80cac9bc9d3f1d69da016d52103bf68048b4046e9e00a48059f53a44a564170dd3c2dcca154602de16e146b6b2a5c856deb56d)
(br 191
(k 7 13 0xec61a83d2163276bf68429f2dcd1270f4bc4cce89e3ac31ce9b65e07e49dba642688049cfbd2ace0be64c6b702e5a4e00cfc383f23d17a7c0727856f0040bbaa484c132f305a0235295902ec618ee42f0a35b5)
(k 7 14 0x3f6071ba015127680109004665564004276e0093a7e1c0049cfbc2795676f216d41fb18d3d617a8bcc3d4248bd19333ede27683a4ed3ef0bd42f2ab2294d11fe804845e0093b789dab21bd3b48b3d8eb0010768e93b4631789cf5bc4ed593ef21c27e10025ea24979b79e6559c179ea541ba45bb2ab2b585d3))))
(br 60
(br 132
(k 7 11 0x9da6315e6f9931ce8324e34a445b85d1c0c064a4046e3a4ed00322692dc4e2f02d1c0c0c8899a19d500819d5089b8e84e9dadfb1da04774910103202089b8e95211512769f7802dd22ca4920042401197f9224524913cdea0c86ea8b7195f11f309ea4197b95)
(br 212
(br 183
(k 6 9 0x2a49d468504f776e16f542f7a93dcc88a63042c73a0858edc3bc2109e5c27697c647b21830341f1371fe97bbc8195b9333a6e3fd93)
(br 66
(k 6 9 0x2f3d8e7aa3dc99527b179a20b219d01a3fe9d005cc9ce53997bcc8179799bade2a9005ee2c44df80206561785f3a3a5329da0581939323d0bf2e91f14ed2f711a3)
(br 209
(k 7 13 0x68806dc643fd2f70049c0100316df1322f71397ad7c924749da2298c632f7004bc01273dd304c5ee014bdcd10093bfc82f71789cf49da04e6329b704e53be0f504e2cab491dd3a90b7011d276bd96e0bed447a51a7697b8011d2711)
(br 235
(k 7 12 0x2dc041b06cbdb22744c4e21932dd56248ba3819a26893a7696eab3fc99752113d0643d68c9916f60630ef0fc8f99b842373a1fe84247290047fa5a098643d2137b7106af537688ff4bdc01271d0429f70b63a3f23d991ed8c0f486640d23932f273639d264d73cb197b8694cb55bd400cc97e9ce17c98f5cd1bd791a53200664bf47fcd193278eb)
(k 5 7 0x7fa010ff4021fe8074c3fd00bfcea889a30740103d30042dd18e97d85eedee2213b4dc99017b)))))
(k 6 11 0x999d0166f7632f705eec607ee76663ac3db19f7802cbdd8d333b2a10a0ed4f1518d98c099ec569e215d198c5f3a61530a360fdc184295639d2f43f60d909067de03b6ec216395b70ef)))
(br 78
(k 7 12 0x34c1b2f98bdcdf15e987690e85272a4bec6fac979a7887da1fac7693ac728eabdfe47d62ac07c5143bd0f2659b9a900fda1d66553c278954f8759011f3004f204427bac2e9ac87f872d4a1c1f5c9f48e81ea01ab2fbb7)
(br 66
(k 7 11 0x13205e8c7c850e5074f990276ee8f98bd184aad80fa506852fcb64fa1d0adf32064f6396fc8f16badcf888d41f30b6322f1117a38f3790223eb3d97984fc3b7cc81ec0d7e3e21de2744ebf1f187a302412f2b9decd19f8593)
(k 7 11 0x13a9f0ff3741a5e645e98c601c4e147ccf62653c41fe4c9799449905f0a1fe2f32882dc8549bb76642f85010173a6a6e80b721714632020761d320ad3c2ec7a62782d4f017b1ba026e8bd484e910bf741f19112fb)))))
(br 111
(br 60
(br 204
(br 66
(k 5 9 0x17a098260b8fdd12227ea0985ee223df46044dcbd2793c081ef175d18379d810ef)
(br 183
(k 6 9 0x4e8bdc17af8b71b318386e1b210ef0bc421797c433a03b6ecc76e059399a0d1b97bb782709178f62f750f6094f6e8387b4f213f)
(br 53
(k 7 11 0xd81b5f0b152dfae18c3bc245b0bdc2e0c0902e0c3dd94eb06c1b0ed17588304ea8be3190d497c883d50c643533a2f7cd034898bc2d7c0e4198cbdc448b2643a85b197d822bf67287a92e0bbb1fd1a24eb08eb813364bdc2c13108bdc2f70edcd8305e237a0bdc2f7bbcd1fd6f3)
(k 7 12 0xf8b197b85ee37bf38dde5d19a3d2f92119a3e25ef062dc892f70a6ef34d12d344f47f42f717deb785edb7284e0e0badc84fc276f281c6f716e5a3fa83210ef02f7835e93bc5d68f3cd1a3ae02cf40a9983131eebc0989d7c0e2f7118eb))))
(br 100
(br 183
(k 6 7 0x122590ed41ce84e13c19061087c66401271ff6f18c8331e985bbb418f6c73a076a0c1f16c83b514d363b70ef)
(br 53
(k 4 5 0x3eb0ee687b0b077347f400979d41ef5b11)
(k 7 14 0x7cdd4b6220a44e2f17b9ee2c56174164704e02525bd50bde9ef76e1a60c4e05058bc44271144ee61ff1ec0fecc83fac65ee02e2c561127244b6138de3a62fb4fb71ec16ae884520bb713ac8009087c664218301baa16b4b649c7fdbc03b486640fe8d21da2eb736301733067293ce8117b114bc10f39228a69b184f2d96a447c4910edb70ef6f38ed)))
(br 132
(k 7 13 0x5f7133d8be2c2f0bc4cac1a42c4d241a524491f30b2640444e74c9c28a0db181da51a283e30603616010ed06c6f7736f9906c956f63d32f90110136c2c3b40b97d84f1f30dc6c2e3a0bb48472127786ea9736f02c3b6641a4fdd2a2fd5885b1ce80fe9c80702a78ac4c2c3766546226e8fe80938af830fe86e1b948080f91320cdc690b6fd0163faaf95b7)
(br 183
(k 5 7 0x20cc64198e7422a0eecc76e0599a5e2646c844cd4834bdc01271ff2bc0f90d93)
(br 66
(k 6 9 0x9d1089c5ee3dc982213c18237a0889c05cc1304c17d8ba241397d9fb889fa84ff111efa306d0610cc8014f03de228b692781)
(br 53
(k 7 10 0x1e87a1b5d344011fd28cc79a424c979060fe9522332028858c31e680edcd6f31b9d01d52d120c834eb0b607a901c0444633943d5763fae605a0f52011ff272f42fdb18690f5991fd1b299266faea483371ff2f7)
(br 27
(br 248
(k 6 10 0x18c02b1ce90663b70154a0fc9685e3745318c69da3447f45bbd0f4220d0127731753a668dedcd127930b487216c82d01271ff)
(k 7 13 0xfc90b190623b1ce83602f6c5b910ed18d063e36e2f78f6c68117bedc010fea78811990458c5bb79f10bd4135bc49fa821b7138bde440e8bde2c631107ea5ef4f136f4edc7cc02cbf5bdc0b83497305ef320bde64b40b47f403324ed210840b2f7830f43fa16b481baad9271ff04190b9cc899a91a332433a39c4ccd0d1bdb8830b2793))
(k 6 10 0x3190663175907333a2f720ca968c99a23fe4e264585d999daf05e36175a66740083939ae1ff2f711))))))))
(br 48
(br 214
(br 194
(k 5 6 0x7edccb2026ae7e2936f24c6dc99cdbd42f591f)
(br 152
(k 4 6 0x1c0a3f10cd051f02eae05830090b076379)
(k 7 13 0x3185d6f231ac83e51b18de2d0b822070bb1e997c804a783f60217888021782b78f99ae45afaa45f7088283f613091780a8b08bd85e11490b04fd7045ec926e41da99a131220ed4089849414922f179d0dd221685af6dde13c75745e168dc16ae8bc05bf44183f6077ed792647e20eb464dbd4cd920eec094eb1ca89e028880e2e2e8bd3bc170282cb5070ed1fb7)))
(br 200
(k 7 12 0x2f8bdc31ce80a3708656dc3bc0493bd8c372dcb665fb5e409e3e66e059907c58c632f4bd63732f7224a31f303b4f2bd0fe8063b46318de5272b6e0fe83fa0d01035e5264ede02e4f1f199319121731ce82d131b9bf41d5c85e56dc75274049d640ef00ac69de0ed17b839b186a4c3883bd14668fe8737ac69de0edb7034b293271f)
(br 228
(k 7 10 0x214f2289e0f8a8d147c1758f82e45518f8b183e24fb03b4fc1f1831a23a110453ec7e05c7e4f1f1042dee65f2c7a627a0c27998ea214913d06470289811057b12a1da12c73a0f89b20ed83021e701450149e0ed043ce9dec64180a833700b7e80f982e0c8b7605c9e3e2c72a0142790f3b18ba0f905c0e572145021e74f043ce0a3e2334145fee70ed1fb7)
(k 7 11 0x5de4e724c370508421797304f930ddcc85be6407a90b9cb105876821791f8b7b1ce8e65918cb2f23fb9a2c6de4e1cdbc02c7c58de4bdc0fc5f3328303f6b60fdaa42dca5927791fdc992f711506991cf061f89fdd163b40f8ddcadb9ce046f43faf25db9dcc9e67f7276f008c0b6976dea5b9093839a287c6dc5ee0216f9304cfc4bcce51fd277f71fe9))))
(br 66
(br 168
(k 4 8 0x3787c12271d01fd3a8583e53dca117b)
(k 7 11 0x2149c7c1304c5f5de0db9422f64290a2f172f9156db48c2875850fdc19a20fd93d616667440899ec9e687270370a09da8742959a45e8c4ea7ccaf5bc9d21758be332178f8c382d8741811458ac4c6e14853a50ba65f21d4161da1c423530a1f0241f25197acd73d8bcbce166674dd214fb4857501cb74461e641fd074461404529af320ac4cbca77b850b2759))
(br 78
(k 6 10 0x27789c7edc1397a8b72f51fb9e81fe13adc1fb852f54f0b74f2f58f37905e69e201da09c28dcec08162543a9e114287f83e20ed0fd95f0e5eb6eb21eb945e68521dd207c8f5ca5eb6e0bce741f278193)
(k 7 10 0x17cdf32639d18c024e519a69d63004169501fd014442c3b47edc3bc00a164f3213d1f485a1b3182517a80a029798bcc98e740f47332024e0b44c6e6fd4a81da271fb787074dfa9500ac6851f2142f13e3b4be43dca8fee983e47687b990358e542eb1f4f26411c4d8e3b410cc8f6c72a1fb99d6f7)))))
(br 93
(br 141
(k 4 5 0x565b87c84f1d17b8e21efb7bd)
(br 135
(k 4 6 0x4c2bb7052ce04cff6e41400f5a32713fd17)
(br 132
(k 7 11 0x1580dba9e8193917dd1b81fbd51c80819014a456361bc88489e815ba2b1b2f0910ed852147c096e8567332033a0eac6322f07a6d7500a3d752529132852fdd074921cb7664049c2b12256363700b5a05d7ec44050f7a543e729101b7)
(k 7 11 0x76e8fa108142cff405a781a7a6b8844eb339b4345c05ea81a0b93053f501a2e925483a67070343fa070537419339b4ff45c1749ab00b721fe87da0b562b01f3fdad338ba5c3d0ba4978b6039b83e4eb09d69e7e20f50d04f0e0dc284e3f703d61c0bbec2bcad43c4cd1fd899853f56d0345b3fd334dc0686dbcb70ef796791))))
(br 117
(br 66
(br 70
(k 6 10 0xeafdaf208b75647905dbede265bc7b3a82322f2364cab49179830fce8dd6f0f939323f102e7eaf21f04e996f672f7)
(br 178
(k 6 9 0x122068b756ba4ed7904a5207c9b82fbab2044a6339597e90a13e2c2208a7f97bd9e0c1f317a83fd08b48d2474fad3756469074567ea0ff5a4563e64f67df6f)
(k 7 11 0x9d0f40bdde7346fc9d03e4e5ed7f713c5202c5f779d3ac0789a95a1deb60b83e3d9b8a4141d4fdd22254f03e4a2f51f34bc583f570a0ac7ea6a689ba562e19a562ebda112561fe8b9fa87fa111f3bf22c229fe8bad855ae83e1de8a4ed1143e7fa1fb47a3)))
(br 75
(br 60
(k 7 11 0x51e8ac3357dc149e559e9bb4407c8b8ea9e559e9fe891292dc991ff7d1ed56559fe922527de36688ab1fe9e8523627d83e424d59eb798559e9bb44071e9fe9f784f4fb2dc6c3fd3d7d6f0854f11b318c61b18c36fe7a601412c62788dce85a8300e7ee3abeb182b968879c6edc3bde4070d87a244147a3652278b40e428ea3e2991b3759)
(br 72
(k 6 13 0x7ed09daede592acd4ab8534410bf69a20364c4e5fa3aebb781eab30e55c29a26a7de0ff644ea14d59fb82e5bbaaac08958dc7fb0a357d)
(k 7 12 0x36853f533407a9586899b7372fb01f21ea07ccfd6dcb7108f53c522acf40f52dce23e60f9ba8b71f37b4f03e76e226e27e880bc180ec60482e09834cbf6bc8b71080e9f69e5b8841f22e559eb7822488211f3754f0841f22e3e7fb5a0ac7b7216e3e66e9ee5bb)))
(br 174
(k 5 9 0x15617ad09c63409ed22688bd68880bc5d643ef3461dbc9d3e1e22ac2f30ef1f10dd872781bb)
(br 165
(k 7 11 0x1727ea1259c2f3ad1706e0dad0527ea4967911a43ef3ea79ba3fd1721c08a2cfbc05039fb9b81b5bb79fe8093375cfbc7ee5322248a50258ce552fda458147ea496f126d6ac3c41a4a5be7ea6f8147ea49abbb)
(k 7 11 0x158becab3da459cabad03f50f9ba9ec1b916700aeb5a226f89eeaabbb0640575558564f1a845f4cd6e8ff4fdc3c416dec1f33d88b385615a783e622e5bb1d5563f72bc8b75559f786b8893dd5f43c402bdaac3f5083378b4f72dd84cbf69641fb9f4bf427d76f870f106fb48f987f424b38962dd45b7b11ad5d)))))
(k 7 12 0x537a2dc345e05cbc3b42d0396f7615a4ae812694585cf4040653b434b91b46c2d276869495a2fb0525e1da05f54d27a07c348e0713c148aba022768a43d6ef0c80ea4add3c8b295d3775036320d9782475008360097c8c8242b0b856408b9fa8349fa8b8ad24bf4c2480863190d0f49da5e4fba162495b9e938139e83b404242919a02dd0ed2768b7013d2f91))))))
(br 92
(br 66
(br 180
(br 214
(k 6 10 0x2c3e0a1687d3c0c4f09e06ba51d12749e63975c23f498f5a0a80cbcc7cb116f3975a64dc1ae5a8e5d6168fd80a8397589c7c1fb1325a8e13cbfc0327077301)
(k 7 11 0x7581030880640868df99374f0064e03a6f02c74f30109ee58113c0ae663938f85f10053cc4f35f381e705d7d2c76ed00a5d62709c6e042065d601c0c9c05cc0f7854b44fce0152de700e0a0fc80b997587ed7cc377281c818087b016ff73990522602d4f9e9e713c4f730fd74d7cce52708b4f7399038167))
(br 204
(k 7 12 0x751331c54a50f4b44a0603e890201d6c1813b38d47c403814ed0453ea42818084dec4173a0b61c37689ad0cc9329da05e20989284b61c2f934687a64dfb41feb385705c2c181fec2c1837eb44cdc0996cdc7cc1304e142e667408d18dda9ea6f9bedf2a340f4d085a738b62b01828060e1a03e893b789da138f69d859318fd285ad1f)
(br 196
(k 6 8 0x7c49da06804264281938a3e90024f0e13c28a3e901e14fc6b4206840327e903e342394b49e1c4a9b82a1f30502b465f20a82b3af6278593)
(k 7 11 0xe8a1a3463444e049c2722805419bb40d475e9938ff979b3850c4c3943d2044dda29f51ec0cbce4c1121f313999d00ad70d2ec040d83016749c13c4c7b6a8acc8890142e66745b058b6190d019a31501277307b0337c4e649f50222d753481d1b1c51d09ce4e6ed09e14fc6b45104454748adc8ff4871386b442763a047421e740d270306e9ee5157b936f))))
(br 146
(br 60
(br 204
(k 6 8 0x76e01c0a79ce0840cfc160c1085a1a0183a79565b059e85ee1312816954f91f82b18039eb780b2d9f8214f16cf5bc0c6f1599)
(k 7 11 0x39b1804a7c482e0c0c02f7032f3890be06170637db4c04cf52607023992607468a038b70b03126065e733c20068e9e0c9e800d3f9dc434a78051e0c1120747d20a83d1507d30df76e00206226ac54f68e85143d07202421e9789e3d130b67a2b320720215054bc3d13991ff0af51204d3b7034f0d226193d936f))
(k 7 12 0x31af5ba5e48593a306a3e27989e600dbc9e7331e6f25182b6e07a8a162f33c96e3e6ed5fd26502b74f393a109e11030987903d308a3f1498187a260886e1103790021788818ff480fe81dc8449c818880211045e4111fe9a3ad))
(k 3 6 0x5baec444c2a9f5)))
(br 100
(br 111
(br 86
(br 32
(k 7 13 0x1a24e1f07c3bd760faef3c0f89c5f746815928c8103de3b465187bc3fb6f5abb07bc1ef2ed27d837320596c5f76e17580ff397c81f2ad1f12719e5d60bf54f61102e163d2f9086dc9dfdc05f38bac3f61df4742f2083a3592dd339f42146b7cf1efad4f5)
(k 7 10 0x16f420ff0120ff6307f6dd035a13f45913c73c592fb0ffa103a4c89f6c61eb4281ad0596787fd0839ce93b3c67ceb1d6b76a7980745b17b70468d3f684115db3c635901fa3a11ff2f3011b7084f2c65bed8024f7fba10ff066876b65e60c21224f612034840397689f2a12f2c6cfad0ef))
(br 78
(k 5 9 0x17ada742045b67ee278e8b42f2545b6efdece2f31b)
(br 80
(k 5 8 0x9f6e0030b9edee038223e618c9e6b2cf6ed13c22076dc7ee114fd1b69e11cf0efa1)
(br 82
(br 60
(k 7 13 0x4889fa6e70140585b275f95e82804a42d93fe2c5b1d4f0887f80d2905a8a4717b88e429e113fd02c2111e758c278e8b45e20d3c844f09c2d64279d0ff09e6e015756c167fadfa00b79993fd16c160243bc0b793fd6395)
(br 54
(k 6 9 0x16b2e90a209f3d3c22bfa2fb0bb5723fd8a72ed1fd16c753c1f32fd80bb60776d6c443bc02d3bc9faf273822278443d41b9f14efcfe90ff)
(k 7 13 0x1bb53c3fc1d6e42d0f98e80b0f9dca891605dc8cd2758f98e8bde3fa9e18cb43a00e7a5dae61a5647c0b5b110ff00fa78af4f089fdae8bc128a11c0e0b4f2bc1a110bae8258ce741907b213ca31dade41bc81fd044fed147fa479418220b8457412c61f853fdad)))
(k 7 11 0x3fe2c0900a7d6161700588a2cfac3b9e22cfac073957e4749c3feb43c9384f13c3d62c3f511d30442f9d3fd0b62209d79f161fb889f584f8ed26844743fd9c3d85b30a68ce23a6360ce7a1380a683a05ee85e1d75110ffa1)))))
(k 7 12 0x173740440d081ee9ee8c76ece00776ec6c03acf6e523a87fba165ee9e80f6876cff6cbdd010ff0ea7a6eab45c0de547a52af15a1ea1684e125fba02664083b40e9b96252cb4087f87f62f78759d02360b84ed051e9499812529780b0ff1980b1902cbc12bdeba068bd3b440aec6cb945999eee88ac8914f5b38b7204064481750ff016bcafd151))
(br 164
(br 44
(br 66
(k 6 10 0x2853a4f827ce22975d193a2ebc70ef17c098af1c3b407689502af975bc8fa0c0d87681f418f8d197c8b21f9f85)
(k 7 11 0x8b4e056f4239e84277d0c0ac96e13bc9e6d3a18179214150ba0ed1159d30f11b081a1792056415bc9bb413850f1003b2078adc39a11b0f8388159031ceacc2878801d902342361f070f29de1f10a0d878db86b423e25abf21590a81658180785144510d01dc80856db8778130f12deb6153c8513dd439628409b9c76b43bc518e83a1e30b6e22351f30ff))
(br 28
(k 7 12 0x319b2f35a18e143c4018e93dc5dbce318a32913c4fd32b85000ac61fe522b850f1b703c4d46c2bc3c48359355181b0ed20c7c4177387c68e15b42cb18c65d600f1d303fc1e33ac61dafe0f79b53ea7f2c829a15b813a1630f13533)
(br 52
(br 86
(k 6 11 0x2f9590ed3943a8769ea7d43d4d00c458cd900b3a276053f43b47fcd92cb3f843343f3a3441df5a0f12cb1876bf8c6a12c98e630f135)
(k 7 14 0x859d0edbb5905911a1058af7a543b5640ed7f0f1d31b2ec03b46e745f2b2cf0dda3604426151b853f87887f83445e1440a145f9c3e5d603bc6b8e0dc287689f55693ab227d5161113eb764592f5a2a0dbe4e7a30ef03c4b22cd19a8131f01debd62f7d900d5a5983851f16d))
(br 86
(k 6 9 0xc6d918c021718c021fe31e58779423d28444d401658022fb1fedb6639d0ff2dcc6cb0376e1fefe350ed18c630c743960ff0ef0c74211352eb)
(br 66
(k 6 11 0x5f30a276143c46c0285e1423c2f3975885076b9c0ade6143c46c6db9c1da5eb6583fc3bc6a8a831f1)
(k 7 11 0x2df650a5da153c6a0093c6a5ea19203b200de58c1c1ebc9b21de0958d070a18dd42a6a5a14b74064f70dc12851a976f387f0ef018097f42ce89de528721f35eb0ef2c59a1979e70224efa18101dfce81001b73985001db0e406ff6e066de143b4095b70ed73e98779a70a3e37613c4810ff6ed1aab14a87694652a7785fbafd0ed79850f11b))))))
(br 180
(br 60
(br 176
(br 194
(k 7 10 0x3a0cb6c5b0c8eb68e7020bfce7b61c40c563a3857c011fb6df3db816711c5cc6f859c6749104a022f7306419956ace97e9022d8027ee1da31fb0640100dc417b60086644030335ee3a00c8f086d037307851624f903c293a2f900b8103d37363)
(br 162
(k 6 8 0x6056e5bbc8018109fa4f52915dbf38dd15005242778acf58fe3f50a455b44f6e8a6045d94895d32bb785)
(k 7 11 0x4902c455b151cd8d760984ed4f17f222d850927ee6f363038139cc60b53dbcd2a2b07495708188db88ae7054b30a0882d4f703b79eb027eca1474852d08a850efe72441f7affc7fb1db8132905b0ae71cd8c0c032444694130fac0d3c5fc2b9c06043fc0ae8e14c6152a58b01cea230ada01e14dfe23fc0f0a634ef819f5)))
(br 66
(br 206
(k 7 12 0x2c112d0313e405d4c2a3802e5273747ec0e8bf432be0d2268e1580b17a92f8225a065d6008fd8f78010e934011103138023f67eb460778cd05828182880b5afe274a6eb80b529f22bc04f272b880213c5c5a060abe611cb61409ee9baaf011fb0dfebe852781)
(br 216
(br 70
(k 6 8 0x91244a48b088084f488082eb3ebdd590be65d699014a42d11c5f744c00827b780af99758015f429384f751169e17139903)
(br 58
(k 7 10 0x5f2cd31a4142e018b0050300c58261a4e40c467c40043a06562db749fe5ef4d004b2131a6de227fb4cdee7ee06227ea449120f54d0fb43a01bd8264a138c813032b8b0268e5b27687206223de009ba3f600401215297581a01272f90ac2e49d29ba0332008dca952afc7fe9d990047ec03278515)
(k 6 10 0x6f8ac4c75039f583a959b8e8390596c0c05898faf745c168fb40c561d01cfad3c2d9691c2e8ba5f2de6e0561ef2d175c76854fac041ed35160e97e5f656fe0884c3a9e06e563a7b016ff99)))
(k 6 11 0x1fb850393ca14dc14052f98be6f254c28b9758e58eb4293d180a7907ec3705ea4bae14708bad7d0a4f0203f6d2f20585d66e9e0bcbdc05ee8b93e1415cac0c4f51e599)))
(br 206
(k 7 14 0xd2be240885fec01728853ff02e75cbb64e1b90a5a0500c04bac011fb032d11682f819387ec2edc270073a0ae58101917eb85ca05fe4f16ff5f905af9387eedc130040105510149de2703816f34f739522051a40a056dc1381c08d2f22287ec5d61dfd25a1ca010381972ac45c081859fb9a21fb1758138197375a25a6e9ba9ed1273ef)
(k 7 12 0x22ce56a85eac7966ff22c2f52b0faf2d3c40649c5afe2cae84f1d0bd40efe561118d322d9381db80047cc16069f604e5a07ba02c0d66046916f7602009ca2e80d483df7a050490309ef60415b7e92d1caa201b4b545d0fdafc8df815bf48d16ea89fcdd036f30701f5a78e5cc88b03810b3f704f0b09c342de3e5fc94a40aa789e2ffba5e84eddf15d13ef))))
(br 52
(br 86
(k 7 13 0x9f5132dee70307c4fa9a665bc028f975826689fdc4d0295ed24fabfbaf7ae8b29f59505c02c14bad7cc5fd9903e106f5fd9901ea2e014d4f5e918eda0f98c0c3f631cfa8778098e4343f7461ff87fe5f227bb4c9ea4ec617c0f1d6637085e9d6f997f)
(br 66
(br 206
(k 6 10 0x1285d38f62efe00802561de2eb05c5f7f2f91ec971304c3f61df0200406ea00b94b25fa6f2a45d2fd00a012d016a51cbac07cb340dba028b5467b011fb85)
(k 7 12 0x1d48bb1c3bc01d48de65bc1a40609997f270242bd48bdc5c097f04e4a0e414cd17a903192d74f3f9b807a30a00c051ff02e06088c80a018b9589f02c70ef23ec5fa0082afe22ea54bc49154818380202ae87b4e889340d1e14bac018b9fc2eb81003d38e388e25fa2f71a2fe2bf09552060f0a4e3e488b4022b102c7e128c190105e72130385271b))
(k 7 12 0x1595850730a630922f851fb01fb9d85277f09b4216444a1031b8100f0a13c6e010ef072070b3ea13bf80acae3dd8248184c2484c0cbac0327bb0467d6040fdbf80fdbfc2f0a04c7bb1b1ca266584981bb032768c6658fbc7ee1e2bb7fe70ff)))
(br 56
(br 102
(k 7 11 0x1ce69d0e401bb1b0dd9a018591fe42008171f68fce068e636c76e00ca5ba17998014f02a4975278c8cb030bb7064030b0173a5700dc4bf4036e83c28162902c0d9617c99b19385f794287d64f10fdc7df6e6d7399)
(br 214
(k 7 9 0xda563a9b85b9c85818ba2942c0c44149502816ae058676c0547006165e8c83a780a270065d472d0a51f901b98474fba880c6e8fd87ce56746c27006bbaa01d88018ff8bbc25d63e1b0701)
(k 6 10 0x7cd9b70154ac69de3cb9c73c0a77a640c978810fd89ccc3a8188828033853bd33029efefd20c82fd0d1b9ce731b00c9da220a0bac8a0713b989de27e70c69de369e4c9cf02b7014f3)))
(k 7 12 0x9d8f0a42b9c2927b70de277f08e25036e9ae6f0a00e140389e02cea3c29758f83f6175c0f3b68031700b3a9e61fb0320379edc03637f27330c6005455b8e8133008df81717aa893b6e4ccc76d4f36ed0749d02b3a4f2a045463b3d60b83f79f714a9a3f29503aa2fe3720e406fc02a8a3b6c2878837a7bbf80108d180a0151c0107138f803ce9ef0a18d3f29e67f33cb))))
(br 132
(br 86
(br 194
(br 190
(k 5 6 0x374de00cf4093f139ce87add07b5a02dfc3fc0c7d0d79)
(br 94
(k 5 11 0x510260a098ecfc97d8788bcc9dad4f307a0d05e69a1e2916e80c38251335)
(br 58
(k 6 11 0x16f4e248a4749da0693ec25a7276d681e83d408808f4947c49db4e5e603fd3ec5887f8ef480c804247c61c6d284446fb044af4eb0ea7eba4754ed7f35)
(k 7 10 0x1798be40321a5f2fe35db032049920fc27e25f10065e647d87f8ff8083200ee43baa1fc345dab91aca833627a064261c0788026b421fc349d0647c047f030ff002379e435fc1900c3d68af010f40c393c868490d00cbec3fc0f53f42201a135e7b7))))
(br 82
(k 6 9 0x2b4360dec8363f100c108273435e40ff0788d53d58c004bec3fc05ad15e1fead00b7f0ff0d2235a06c602cf20ef3197d83c46c3b41b1fb)
(k 7 11 0xed2769cf066313b43d87ab1d681f127698e1c3c41b318c75a0f12f90150e1e79c3603bcf53b47c41fb07c43e5d746244067a87122033d4f50062e352eb63a100140843af997da7887f5f34087f8b100c94b11ff34ad7cc6f7810071cbcc3b46c438f424360240c5784b6c7a05250cd7f03e40cbcc0f78bcdfc3fc6c3b411c0c130d052eb639d)))
(br 66
(br 178
(br 176
(k 7 9 0x1c968dd4409ed9bf221ecfb474df2d290266e0e5342f510bc4cb4ac158a49e3a06fb61d02cb44d9c17c393c1bc58169a265e6062785a161f681a9e09959c8262e9786f22009f46e3a4f974a12f2d7511)
(br 236
(k 5 8 0xf908eff22252900f90905ae91c0c1304ee816026c61c136f37)
(k 7 11 0x1beda14129c9f4164e6d803048fc4049c1dbc201a3fe4f060ce42548349c7fc031f4346ef20ed6f04a09042ea6ef20ed8708e0ed8742870af8a28bad9c1e20133fbb3b7e997c82f03fc04e427808d55d37759f17e9a110029a178887f8110180c38dd4d089ad082fce4f404a50d0727f53797ee89fa00a3adfbc3d076c4132fd035fdd9c1d0ff032773)))
(br 94
(k 5 7 0x3bce609f22489582239011b0ed24409c38682d250d9480f15107b729111010269d6bbdd27)
(br 70
(k 7 10 0x816011b0ed294bac0107681db070a036230e034453c4541808f889da0229e06011b21c3e0a211030ed1bbf74f7003ebe6ba470ed031b9d01d11030067a9da005340fefa41de9da23a606abe6e6e71fb022371c48fba0bc442f17034506e1bedbc9ba03e74ed2eba1)
(br 58
(br 226
(k 7 10 0x376e40d0fe8a5ba0604c0c48dcafca10981a69e94e66b38bcc3ed0ff1127ea1ef0743fc5e65601f31b013907cca62dfc2926815978a1c7bc4cd417e683362830021a1283806360646ec401018493887030fc53dc3d2f45672139f4501793edbf8034fbc9aab1273d4ed11)
(k 6 11 0x1ee1506029753573450e6098778f97582b0d0086cfe20fba40595b381a7c1d02237722b85add2500822365e20f94a366b8ac940c0d9627a221ba026b858881c75836019f8527))
(k 7 12 0x13a01df421fe0f1e7143cf061f89421de5f3451fc0d112f697a5eddd0127e20083204ee81f319098ff81a7e25e2fee1fe1f8df82e034bdfc0c9c0fd41e3a60f8ce8950ed2f91b4185a1b2fc1fe0209ee82ed1f6978718b7b032785)))))
(br 56
(br 176
(br 70
(k 6 11 0x4893c033a1fed3687747909e6f98b2690b7602d8d9e741693df9c4fbbb712400802ff69a494efa10301f01374331fa0b9d244025d81db8031f11741f2f4efa111)
(br 78
(k 5 7 0x13c3d158444c074ac04e401da0a1672af03b7)
(br 82
(k 7 13 0x1584c3ccc81f292717acb14a93bd32f20f1857500c4f0980e3f4030b04f1d2b0182f4cb92853c3798183bd9c2913c5fa216fd03b4be2794f73347cfafe3e61340400a88bf23a560082c0ce4cd0dc37b14880c147d668643439064a4090cafc81de3fb338f98088f38277877d087a1f4bd4dda1dece03e47c3a04c89bb4cefe074149e0e8fdcfa01db9b3a3efe561c6bc1f0b0363)
(k 6 9 0xc64f137681d733189e5f926856929e2ce04aba94cfbc922178331faddbd0ea9129044ac141d5ea453c27019d85))))
(br 196
(k 7 12 0x4ec08089a97cd08b70ef42dda785a45011ce4ed37228b40ca7d141dfc3505d1781d0c08169da4e81a454e9088abac69de0281c3b4cb01df430212aeb426a0641d0235034060ac65d642aec210041c0d48be806e20180616dc0d00abc07dd09da52dda13527)
(br 206
(k 7 10 0x122124ed27b84ed0527c9ee8adfa3aa45f41a90a7c91092ed09daea0f8a0c9da6e27689da490ab4ee883371029d3f7a920492b75d0bb4240c2c01c089e20ef03e207028a1fc256dbf6bcc181a048347c45d6c65a37404751900c3e5d203464196fd27b8bb44880be8f995edd2dc75cb030b27)
(br 216
(br 79
(k 5 7 0x2294283007428a3e64f82f03a10b13e5d601a7d14a1630706b424f8030a1e2bb27)
(br 209
(k 5 8 0xaf271687f150b0122d270d0ea16113703a52229681c48889380803a7a884e497fdd)
(k 7 13 0x1b83b45ea0b17f86e0ed2eb0b4092ff8301c5d604ceb18014d0a8014d0f5240c14aecbb39019f452bc060272f743d36cffd921a4f8278cdbdd809381781802bb9f4501a3d5b81a7cb7bb276fd012020085d62700c9de9f13a2d48149fbd03b42bb40f49685e031b8034513808382a20dd4dc09c14120897e5811a181030b3f7)))
(br 194
(k 6 8 0x708bb7f1d4f43d03a903e4af7f428bd753d250b4197f12a6f5588ced8f4342d0bee123e6074f809bb8301c1e2bbe101)
(k 7 10 0x5e5f048db751796e229e81d48121ff915fd0a13b45457849480f6c944ed6c9148522c19b82520f6c2483370121de04f0a282ff8331914bd42f00ea44ed37044fe851fc2203db250bb101af083bf65140f68774b70363070d98ff12b180d632287782e9eb18bfc00e053d325d6f21ff885792ff832d))))))
(br 176
(br 6
(k 7 10 0x13512448ea84378e98e4f644b7987ba705a253dc0c0300d3f41d2fb0774c46dc30d497a1c80892b767279489a0aa4ee97a4ed17aba4ed2dcbf61dabde1ba5f62abd5128c753711ca349011d110f1)
(br 26
(br 72
(k 6 11 0x5d89da3a9ea6ee83a4d017eaaf78745c9afa0753c9b2a563a8019130876847751b81cd19f79f430876af7a3c404f4a331a769221c9f4ac0ed011d11)
(k 7 12 0x313a234201800c7c4bc46856e7f61160ed248ff62e01dd4d09e2787ac5818bd2d276892bde1d004160587a892bde06220c925be6e8e4035ea7804ac22a77800a7bf98768063e3022781db3a0bcac136eb0033a1da0e9b66eb9d274f185bb1fd2a26d3aec0bbf5934743aa45242d11f9dbf44f0e49ebf22485892de66fd4f713e540c16a457bc00f38e8166fd0042d0b4f70311b767))
(k 7 10 0x6f710a1240c3b6058e5ebbb0220581d08b9110224d134bd53bc0e04fec2896a447f2b13dc0c6ff5085f6512b002a223ce06f7a14ddd17a5a4ed28889225b972229ee951fb89da910f50381029b79512b6e065e811810317a2b39db3f7007025b8fd97a1305672063e25a4edbb67)))
(k 6 9 0x1726feebf85703a680a1411c70447f70209a1ea5d936e43a5201a4e02371100281c046e223a2fb3fbb7)))))
(k 0 0 0x0)))))))
(br 114
(br 164
(br 84
(br 176
(k 7 12 0x3877b18768d931e28c74627683b42163d32f93a43abd97a83ac1f05c924acd47c7c68c3c8d494eb0207c9241208415ed8c7dc0b97c8fb2a3409466f63cf0da0fa9fd818a7aef335fec4a020ebbf9a567b0e5fc35514bc1c9580c31c0f48c65d094bcfef345c1f340822c507c4b40ed3f76d1b44707eedfebe796c946c61dec53fb14602af2496c5b470eb29b7)
(br 196
(k 7 11 0x322e0ac6401495fb0a54a01d3182020094801c107c4c6089039b827f62f6e29444489d734322e5ee18f4c63084751ebc11f706fd214ef69db8bddfc008657c19210fb83fb2f5b4db21ff1f10b6075d0c8768be6c87dc840663c715a63e20ed4fdb71f50e43ee36db80f8b0ee24dc1c8447f7468117a8ec2f56d0da9fa3fbb70135)
(br 126
(k 6 10 0x5b83779cf0012bc50a6df645c828f58c05c0e1de6fb76785f30ac2f7bf2f9c503ea52004fec5edf641a6df358ce4630a4c39e475b)
(k 7 11 0x108fb80d192f717e023517e1dede8a1a8060c949e82d1f73a4df538562e7f63ff07f656f36e03b2094c26e1b85a9da5cb18282481b085a527a6c8fa97c4ecd90426ec61b975827d829fcdc0a4849f3e93f9e780e097c40778bdf042f7d90527a084f5fcc0ef1f7631f133))))
(br 76
(br 72
(k 5 8 0x6e0118da66cd0948523ea036520d8ab19c2158362a7f633d93647d6dc0a8bd4a1337935)
(br 204
(k 7 12 0xcb640f8d892c25b193b57ac3bc00d6863608fbf484ea8484a4a161c5330366f90ff698149b86456511d69e284fc53186fa43d01a3a9e01a9e3e3b21fadb7095010cc14bac1da1b3186d198689210bd85eac26e51b04047dc0849556f661a10bd451338f335)
(k 7 11 0x370083e22f7b0a80207abd8c6c11583004258858d82c2408023faf655956c2408023faf706662bd560f52ad842d0d8a9b81dac16c809a9b21f12d56c2753f10754f3718d2cc16c809b2148250506a7b19f881f5db13cdc9d0137c9d60180575441ba79b202f66c85ac645364d931f4bd8c645513f1b7ad)))
(br 44
(br 88
(k 5 9 0x3ee3d60f10547b1f0d83e1b01110152f512a1f717b8f86e8de4c50f12b)
(k 7 13 0x25bc8168893cdc023647c5b4961de06ec61582a6fb222c2d37d96d1f105d5f291589de66958f88cd049757c8e00975143b4278f4218ed1f7631b01c0bd1e08010ff0f92c010f86c7bc00a5857011f107f8191707fe295ec8561f25b1bc83e6510010b877ecb681a402722e1de0085f640387785d8d2c171fad0540bb84963c8dec82a2b0bb1e29b2631f50f1b7))
(br 52
(k 7 11 0x1e22a1f0cf39174bcb1b46d010789a83d631b23fe6e6083efb2023060ca1d90927b25b1ce98ad903b4090692d8e74fc47ac3340704cd25b181da0492c1ac67e35a0fe3f19d25b19c24bd90f109fb2c512c0f90c97c4b6f9d63001c50658e74bac7f09eade2ff08080f97f01f2be3243c17cd21019dc1cf33)
(br 28
(br 72
(k 7 10 0x560fa8aedc2b1a8d86ada5ba58387645edc1b6318c2e613513b56e2e83ac024edc1075650d637f0047a6cab87aba0274edf3f53641b63ab61074024ed31bf81fd0d1b2ff6e13347c46cd90117c533)
(k 7 14 0x12c07d4ffd8c632eb05d7f0ba32cd019dc13300f90ba01c17f9d3328cc697979e012bfbb21d42f42c660982ade913c61adc50a382fe1fe31b0413ae9c319b864a22b1dc53faf58173303fc0085c7c4cf66b6dc4b0c696dda03ac1fe4ed3199bfe58276b686cac2f5368c7428f3333579))
(br 88
(k 7 11 0x1f701eaeaab06cacc1305fd4ccdc6cb68cc360c23e3b34240a0e74041e24482fd752d0d8ab6103e44a078d5b28daa17b18c753d368eafe1735c12f61a6614b463e6699817196d03dc4d18f9b47b0fb8bdcccdca31b2b0ae923243c42f61b13c58ac1d90179)
(br 80
(k 6 10 0x1c17f9d33258ca0553cdcd90a8088305c9e3b23e2da2da04639d2c47b0f537204086773f0404ccd9318c702961de18cde3ea7f0f1054961992c9e6dda15c7c49da25b1877982637f79)
(k 7 13 0xc1319fd4633fa9f8809b0e28030f2f7790ff5ea0f8bdc2f7572e9947c40ef17c80444c6c3bc3b4a117c83b5e41f54f76307eac2e90dc021de7fc10642f74f9972921de27ff49943ed45b0c087f8631f5036539569219614f7049792eb01e03820f42e7f0d639dc50f133))))))))
(br 180
(br 92
(br 196
(br 158
(k 7 11 0x572ff5f0b15f3451b981d70a4ee28ccdc07010bec6a103cbe07838264346508065e6665c8fdc3d60197985ee622e926925b008074f9634287581e16e240c034f718d1e2975885a30072eba3c50c62f9a13327)
(br 214
(k 6 12 0x4fb050b817a3c50053eb5b8bd1c2b0293c1c072700a5ee5d6da062686d030da06ea9e6e05d65a8e1bd5b42ad90701)
(k 7 11 0x18c63519381d633c10340b0316e6d030da066e1b81d78215c2c0e0d27db4f03406370342d031705a1a372dc0d3e942f901511a3055160eb1eb179e08da151825f0be116c349c0c9c4b6470d0c40fae2c7ac7527af9b69163188d181975828072ff2c46e0a838b1072ffc100e221f59262c5e607ac1ebc10eb51a7b975815072701c5)))
(br 86
(k 7 11 0x318c69ea0eb01f20bac7f4bcc144a1453c4fb07c82868179e0829822703a7d83e407146f05d79a0b4f50f585d61d631803325e63ea27d83e41f5074fdc1f51fd2f3368abb92382f9931adc0c944f18cd907d58cbe41f5991798184f6f473708428f4a7d83e41d66d0756e4f7996080afe81e2f90358c7ee068fe85f36e14434058b89f63ea069ea4c806b9c51eb07d41f517bf147ac3ac996d73)
(br 216
(br 66
(k 7 12 0x5f222890fee4f6e00e4ebfb325280d7f3050fac043eb1b84e025f216c02008fb93db82e0fc96f4e02004fad6e9f32ce032561a0385f23d603b3818095f00c1c0405b346e5f29da5289e6e10a94051de084045f5b01889a313d743eb6f90ac010027d6df29e3d60293c029ea005d4df4fe96f5f32ebc51341711c0e9e4a35c9e60a03a79b82d17fa383a0b43b325fe27070185)
(br 60
(k 6 12 0x13b4a20e53b47517864491d2b0d07d44ed15279b84f0f03d5440f90a8e8082a28d7e43e607cb76b4edc0f98b04413b7c84fa76f4e13e2c4fbdf0f500e4e6b97583ea4f0d07d49e6f1200a2c174ff1d03)
(k 6 13 0x13182d8fe81938069ea01a2c05d742063eb12142060fac0c7d624038b085068de24a71503078becd3340b4e9da223d65389db72018346f12015d52703b7e9a30a48b14e9da0f111eb0eb)))
(k 5 9 0x506e074f028f58174157cc346ede029389e5189c159c2792803a713444074f3785))))
(br 84
(br 176
(br 72
(k 6 9 0x29018501f71f52f910a294ef17ecc5334f34f56f002d5d3bf14be56e14a1ecd01335d40f0af23c8ae02e9402be7f27005b6668cdc5011fb85e1)
(br 264
(k 6 9 0x16e2389de5fd17cdb98c3bf64010dcbe447070fd8020de441c008025f28e1fb4f54f98507ed1de1097c812e6d299b52078579)
(br 104
(k 5 10 0x124078e4acbf57e211e4e1278101e1407dd9c3bcdec6408bec290a4afb62dc5b7)
(k 7 11 0x10a2717f90a9de13bc7c3aaf82b2395ebe5f36e63d906e8e0081d3bc17a958fd8cd4700401074ef28c5ea3f6bd70a1de01d6db6e28b148f0a630bf6e852ff0425fb7215d4c63ee17e97eea8117e005d4be766dc67633340f0a9e6364be44703c2a77b796e450f81637cfac5fabe2dd7e94024e2a475b66684abf011fb85e1))))
(br 196
(br 168
(k 4 7 0x10a27797f8e11f508e1f50d01829758be0d27)
(br 152
(k 6 10 0x37a9e401b7a8fbc0bac843c060db90500cc1699b2678a66c28b8dead942815a143af14069c83c07465d6036247de4e3ea17c81e19277f)
(k 7 10 0x1a42eb052045ea6d0bd4cc5ca53701f9c12ff07346b70fad1de21c1450100366897725d60a1395c0307c8b6942eb05170472f901f04bfc072701c506e054704e021758024e3fe0f0a07dc5e66597f9083ee2f318cffc5febe00e8cc65f0641cbac030057c2eb07271f5)))
(br 126
(k 7 10 0xa96c8fa89231928d96d1f7ae8b8a34912512c2239482886dc8425d07dc6f6d2fd00a38b8c80701dbc07d91f50bc6e1091c85bf5d0522c9207aa2c92f617e2d84043c018b8c20baf78fe86db75100e3ea0c8286d973080d381719178da379084bb202be17a801850fad18238c8bb6a69c90a2eb004ffca72898405976f0fd81f5290058401975f5b)
(k 6 8 0xd917a8db32634093255a491c179a0524f6064a01932c10f51280a2201cdec63ea6e00e1e37990240e1b81dbc4fb27c101))))
(br 60
(br 82
(br 126
(k 6 9 0xbc36e58180b030021e0043c3aded240921ef607de875b2cac168180a5e0fab48492d012542d5581858891d4a8c8a80a12808a7037480672130b0ba4fb1302fb91d391917)
(br 176
(br 26
(k 5 7 0x4413e2c922a0fb98c1f74aa778164e2e061685d7a24d18927ee27826df918b2b)
(k 7 12 0x1139b220fdafb42a5aa27f291fad224293bcb40cbd07ee2adf29004a303176d004061683f722521fc063f7168c722529208e371d290884f1d031504c7214872bd8b1b4fdca3222d0e2bf2891d2b0ff03a56290442bdbcc5fbb20eb18845d472917bc5eba96874acbe401074132d291d4bde1d2b4ef0eb))
(br 216
(k 7 10 0x13c3ee2a22c54bb40c0105b9a9f6890bc026683ea9fe9f6920c80445e9bf80c22424dc021de2a5207d53fc4ff57d8fb81f54ff05512a25da054dc148e809fb9591601a481d4ff2b1169fa60e87585d07d4dc1a527df8a01c04a5371526f3a5393cffc039ba7986e8a01fe561a1c96c2f72554818095f0380938149b85d57597dc072c158087f97f93a0b40f07012ff0eb996d)
(k 4 6 0x9fae6e1ba7990b3227))))
(br 80
(br 126
(k 5 7 0x509240c1307492df5b15069031a44a5e12654116d013928d82131917)
(k 7 12 0x1503ea9e252920185ea7d601802525daa202c1f28929214a24ed151449fe1513c53cbd4ac17ca76802538012152a787a852175d2eb00c0717f89c043701c049e613d1cffd3c614011b86e3f2005d4574e01c3407144b4042b289ba7cc8018a95852175e68bd182e5497414548184fd713cbacde14668bd18159ba78063785999d6d))
(k 6 9 0x13b654acc5853182e006a20a012bc262e3604c5d2e0413fd3c4ac2493fc9e8eb2b124fbf14488a4910b5d491072b851469f629631b7f)))
(br 86
(br 236
(k 7 11 0x5fa3ff0febe4e0385fa108778287d4bac2fa78420a0923d62f8a03bfe081f01c9c2c63cda90c6fe31ed84fb4485b347d4942eb1ec7b11278278e08c982162e1de1f54b13c3da7ca9820609e062f8a3041c12db30415fc631f50d0308fe29758052eb0c38a4f0209c7d664093840e9f61c8320e420f9c101)
(br 196
(k 7 10 0x1fd8a5fe271261f782c082f8a5d600d3c5f0100c038a0067bb1377f0043ef1a484143082e297581f77f27c100a02af82eb13b88dc270d2f9c50bae045f2c58a6e009fc9c050dc03050ef2ebc1e1)
(k 7 9 0x6c8de9ea05f09322731928f67f0fb8e10f555b783d90a787d7647f3843d557826e17cdb2279905ebe029b20ede27c101132de4cec8de0ddbd3cc02afb87b0f58780877e08370bad74376f7c10faf08991f54f54b)))
(k 6 14 0x1705d2c377f16c9213cdc160f2d9fc813fa48393ed2053c5c0c150552403170113c4e17883fa07824293b43acac1fc0d242797aa8cca561fe0852f009c83a1319174bcb)))))
(br 92
(br 196
(br 84
(k 7 12 0x19a0d01a322f979465ee270a4db6e22238a32f719a7f76e06138bdc13b6db868b88e270105ef9a579fe8345b81f4a5b8bdc157cb7cd110324e64834bdc0d02d9a076e2e01d7c2b5701c50175db702e32c60dea0bb605cff403924f0a0027d62ac85245ef4605cc64997cdb81a0681a9febe648021aae4f8a331f5)
(br 168
(br 158
(k 7 10 0x52c61d62ad243719a309c320c8758495197584f191f114d0829a15686307689c0cbeedcec2eb0683fe0568e8415b712b5610c882aea5f20568c490c9d9759b93a270ea8c750f88844f6e078a508423e210a44219d13b189eeadb733)
(br 214
(k 6 13 0x28c08d1e98dc640eb5189e6e263a80220e08b6e281195a3053fd13cdc641d4dd3d460eb139d016061d53cdedc3a81f140b0327)
(k 7 12 0xb70a27fa09edc0c10ba9b80181c7c58c9da0193807c84e176e060d1fe8bed96e2f927685f202c0edc9e942fc1cbe0a8351c51128dc3a4211d741e265d65c8beb6056dc0c1a4e0b8a0853bc1da07681da330d12a47279759bd0817210f883b6dc212787)))
(br 204
(k 7 12 0x2dd460689de27056336409828ffd8c0300b4601b6b280d0f50021a4b4e4e00c0a4e9da09cfec8932d1803af12769163d6da1453c1513ca21a02833b5eb0bac4e1b80e7fa016dc0d3c3fd018b801c3f240cd3869380d6e2849c507adb4660929da7fe028be5833a2eb3700a07270135254015785)
(br 216
(br 48
(k 7 12 0xa334edc1081942c1007bf6e9e2e45fad737c0ed2fd6b9294946b7031709c061c108184e7fa1b8da7fa5b81a782392948daa33fd2843966db818b853869380e284a0dc6d034f710022ff83478501c1a01805bd40d009f781a83d91f5)
(k 7 11 0x3ff049710bd1ca30306b46856d5d03ea3e20161f053b47dc072070f465ee013a7c53b05b0d0300d3b68c1ad1802ae93b4be4131f1c5006e30ada4e438d40300c3d8c0b805745b0306dab5d079a8063eb4600c3c030083c9c2783c5a1))
(k 7 13 0x3fa0397e97bc1e039c41a4e18c3e26a5d450344a9da0693b4455d284010fad193a489da0d0ff47f417ca7697e83c4c0fbb04d4255bcbe40cd18ef049db8a0780ada04db45e14bc636087fa06b6c040d2db7ea241fea78da0a28874db6d016f501a027de04c1db60976c5c0ac64edc52540a518b8060e0395c0a1fe80724264f0a17c802032707580300e8c9f142f36288927b7331f5ad)))))
(br 212
(br 146
(k 7 12 0x9514ae68e131b69e189e90b1816c9c280200afce81db43061c47b4631d0a28a51ed194673035e40bd1b768c57f42b80803a336b98190d7909e010d0032a3aab9f885b0086bcd68073a8c8ae17260f4021a00af95cc71431d08bf1917d6c2f7104c1caf8a15c0e023d04c0129a5a36715c004fc6b4ecce0655a2b98ca8071993a31272a576d8527)
(br 151
(k 7 11 0xb48f82074b401828393803c3af24332453543ee00faace3fe08434ae278281de49c03a294a2e968b767017141c9c0f0f582fb13f4c1d76ece238426f0f32e6da007273f108a7e2be20780f474917b98f580722af884e01c9d7c5e423e085d2d039380e8a1bf6e9f32e75a7601a42f201c43820bc4178b5cb5e6b6dc9c2f9933)
(br 171
(br 86
(k 6 10 0x657dc5e0a2e1f515a939d133263e25e60f4641721276245b99276933265fa0324e3e20649edc27c119a9d7939b1eb85bbaa78f2498f889e63ef73050844ec12d83)
(k 7 11 0x84bad8c1900e8c9ca3a105d295109e3fa148e827836709e4c0edc1f6dc0e4e1b87fc37879928c294145b2d27b70de65cc16c149c266dc9e5209edc0fa45bcc8324ece1b8b61c7c5b49920c4e9da178189e62f49f14fc4334f44c6d1e93b4643aaaf5d7a0b61d3e3cde42f8d299a138c82ae4138f8a642fb65dba784e3eb2607d49e061e93c5b1f529ad3b))
(k 7 14 0x830fadb8755b85938ea0f9210acbc0160cc73a33d090663b704fb713c3ea3aa4d0c9862d6a84f401d0a7bc8139921423a56161c211bde16664c991f8d69320520cc601e1664f4074f799d0142768c8fa8ea0183a7b99d80616c063e27a6686426220236eea168840d3db4930f4755b1cd268e2607c4f4754f2113b4755b193337))))
(br 204
(br 146
(br 190
(k 6 7 0xa30f4ec1702414016adf4f5ffc190b59c0c838b805ab0e4840e7a3f20324e2d0d1447a0b434641c578641c427d094f)
(k 7 11 0xa109f2ce2c49f3d21e80c9f20198b3d183f5a31d4ec5b6728c5b674f918e28b127c8121882b3d180a0c80aea420c96e9714be4950187601b3e29463a96f14c7049c07ec7c684588c97b94a3054a854f008497f8051f105e2010923d45e20b820292e8909859d83))
(br 86
(k 7 15 0x5eeb70b7560f91723d62f75b819289e3d2dcd9669e81eba1110315626095b3716c6a1a84c9ea1aa7bb4c1084a1c6b3a13b989e760eb63608ad3eb5c83d4eb13ee43ac1d3bc51f40eb6356db8684e13932fdb6e15b6ec12701a2187990901)
(br 76
(k 7 13 0x13ac699275325f64ee280e1b85d089e5f3ea1427990234f460887581117fb7bb2e843ad382c2d869829932c9c042411658174e6e920685d613c3c4f5d092c603cc9ece9b8987a1689da6d2b0d3044ed871759b8c12701191eb1b2fa098fd85ff8201cdc02249b5426a0344cbad0f32037044b86be8bf370183a1d8c7d4ed7ed)
(br 66
(br 236
(k 5 6 0x768019b8f5c1922a10b66e267ed990561a030344f254f927)
(br 216
(k 6 8 0x1b975a768210d0065ba72792938879913b63cc07937ed0064215772074201a3ee9da1296c9c64295f96c4c2fc147c403272f71eb)
(k 7 12 0x2d2d85ee21cd00b5604c845eed22e884669081c2427685b34bdc0c946693c64b60bdc139a0613b73427a75ae464ac34329a93c279580bdefc7ad7d9a4f114eb2d8832f70485d642066e044875ff10e5f2d3f5b716c643e9680f03074f91227d6191eb0843ff4384cc821878301)))
(k 6 10 0x4e85f29dace09cb427938380101938484e9da16e9e0601ad4f913c02030be41d61bdbc9bf68c1830be58c01b28013192d393805111397b81ba76c580b1397b81b385ee1d602e678903a11eb)))))
(br 168
(k 6 10 0xe91bee0db227a5c030328a6e1610a0c095bec8fa824d18198aa3265073a6e5e676438439ba28c85e64221f642545096d20ca12f9ec87edd9b70430f326628c1d617e74bce15b2453fd)
(br 84
(k 6 9 0xc86f6e21ede6406db81a324e001af9c8052f375c51d4036707ed930b464e7fa0ca190e8f8e282f3279933)
(k 7 15 0x1202108193e42ff03a02032709d3e60c2880c7fce617b8fb80a00a17643884a055f9449c8647fc0527cb9e2817c5f2d23fe7a1081d181da852798bfc0ed0193821032f309d3e41f16ba141da0f8a1765fcc07c5a49c0693a7cb9c19b273075807468a7fa004162b9fe87faa35b8060b1f1212707c4b738b9a283fd170270a9d00db23e24e01a8d144293801271f11ff2f36d67))))))
(br 84
(br 196
(br 82
(br 62
(k 5 7 0x6c041b0290e1b010647d4ac012b8edec44c883e689ab072925b1f50845f9450129)
(br 26
(k 7 10 0x2e03e422521700111293fba705c5f629c025211ca45cfedb4668b85efa72900ed4b170442e52da722e69dbe24bd8023f7888a987009fd8021f5c5293b0ae3b010cd39174b0cd5ef075567d67de2381e9d6420f929ad)
(br 44
(k 7 10 0x1f5cd07d52c66a28db4e021c93fdbe0f51b69cac4b07aa25ec69429578a00c7cc160a3351cbe29e8dbecdf24883356dff0e0b6af873f706d0a0dc3b147cc450669c178d9fbafc8094818c7ef9a1de66c3c08320768d0272960e84ec181c508a4d8ed09a720b37f340c1cd769f44509e1dbfc1f53fd1f30ac54fd5f96d17)
(k 6 9 0x44ab4485cab1f694bf7853020bf49a7ed2fe8fb857818046a4e0197c00cbf45e9c7dd3f5b40d0353fc078095e52ae0b82f95d856c8570327930392b1707c4ae5f291bc5))))
(br 194
(br 171
(k 6 9 0x3902587171ab28923316c0dfc7d0c856037f00afe1f529064362c5fc143a96df47d4be47f4064d4140e4d4861c5b1f5bd0422d2946d24bf28c3692fa248b56c2d6db0442071901)
(k 7 15 0x124320f1c4490b0306a07dc926c5aa5e00af401ab0bc14196ff0325255b7f4cec2f7a706c06d24fdf6200d58365e248bc6adfebe0320b0a00d5d38f6429485fa677b65186c55d1a069cc53174ced3bc440f05fbf193fd1480ebc2f715c1da24dd524bd5b3fd0c61da17ad90aa5058bd246c5703c497d12892ea360701c9))
(br 152
(k 5 9 0x5715c1fea3af9d18523fd8100c9fe8192ea7783ad2c3bdc43557c1)
(br 222
(k 7 12 0x518fa874844ed228c802d9578011b8506dfc3ea11464434e6097fa7f9c211d8c9da32007463ea06bf908c17f254954ff852f5f075d58103ea423e22f85e8f0a23811814ef12a363e28a058deb829da13476f6068d20d6f507c8c8858e1c5c94e224ba312e042d1941b4fd176d224ca2e4aef42e25c09fd81fd9feb184d224edec3fd2f1b2f535)
(k 7 11 0x962e05cfac3de158bcf7725792c768c8502e7d619c56d07b0c8f7824af9592ee68c0b8d8641b7b6d5fb063850fad1e59463ff0ca61c513b42f85a31b02f4612e8d7ad8c3fd258fec7617cac3e210b193bc630ed1b0423ea3703b4108778f88da76b7e8211f500a211f5370be47853fd93d3)))))
(br 204
(br 176
(br 82
(k 7 11 0x2f41d05d581a5f038be3ef24a949cc9124359a420272158422b1700692fe1bbdba97a08a4893b63f707b7a093d968009fd948ead8be0f11f4847f108b64f8a1f5b4bf600c853b013fb02e725bd31f791)
(br 194
(k 6 8 0x1f45fa5592946992b1f4992b0ec075725195d5ec62d581f622fd195d40f3e958e82503caceafa3a858816299806c207958b67d750149)
(k 7 11 0x12b004940968c0c921d406646f90ed211f11ec5e928fe012b09850010913b487140e927140b8789ec1d3fba32b03a427b750ac03b404847475004243a8090a48217f37bd32f90240fc92bd8210ef1a82b354ed2c4f61284812214ed1f1a309425090fb40b752104af71df0212afaf617cac5f2509851f7)))
(br 126
(k 6 10 0x1a9ff87fee92947fe0420f2b01877f3d300f5d04968dc16339ff9a62e89de43d2df6e01b0e420763)
(br 146
(k 7 13 0x3d8845f2249ffc1933c7c82f75fb1fd99c02bd8123bd2dfe16cf4bfa128ec3f30e0bb3c7584a0c92203290bb3d18124aba44ff5ff1f907a42124040a4abe3a9de2876244b40b4a2480c840e8ac2f620bb3d197c85b0c86834ad976828b613824e1d4447a4881772174d0140b8f435f405064f485ffc038b819913d1f963)
(br 86
(k 7 10 0xad9901b0ec64c81a3ff632f9084de4ed1f70241ea4928b62deb82f57f1e84868e9810523a49c501271d40d272f7264c63197c87ff12b18fb863348480fd81bd92494559466582024ebfa03ee2f7a519a5ee2e9da008be4111a51f2030200e09380084c38872501d56510127995f1)
(br 76
(k 6 10 0x6812be1fb006564280ca41bad8122703112dd520db9050bd41f7373516c559bb080bab4881606527a12809a50d09cd4092b6750d2b85bc93e84972030727015f1)
(k 7 11 0x1087a1ea1edf64158681112858185f0d2555c5b3d8645da0a5881f72030716c0612024e0645a1a1b9a8327b0bdcbb46697bdf82817030bdc32527a9da0049c12856024ef63a47a4a6981e6a0210812bf0e33ba5bc870ebb799))))))
(br 212
(br 82
(br 176
(k 7 13 0x2c7dbd16f5c7d0107e4974d16d2e763ee21592952a4028f52f7abcbe764574536c472ffa45b6bea247355c3b41d88922922d992f0537a5e97d856bf0ac7f415baef8723ae696ef76c3e9c852b63a00d6c5f717ca65d4b5741c4a75c66baa477cdb33414cd1f5bd092afcd3e83f716bfd8293f7db390121)
(k 7 10 0xbe21ff0b47dc34072b87fc2d1e8fb80939923706807014987fc3ae641b875a284966ca9b401ef83d2e7b37029115c828f42d949ec7d43413868ae1f781cae8a02be2760841f7a334aece15d9c3b74c2ad9ca467368bf48294f501e2fd290be982ddeaaca401058b8fa14afc3defa664bd3d81721d3634b))
(br 194
(br 146
(k 7 13 0x7e4390c80982fe0c9e81a071d4ec2d9f524ca008ca4c03071f90060e085d57e1abf2a1d8eabe0701e4c2deb8ea021a5a1d4ec51144ec3ee1eb1bff87a3f28a17856ce16ccf46fee16dfc023dc557)
(k 6 10 0x5888f89d8e23d330650e2f828f45b00a56320faaf89d8930fbc7a82d5b07fc675c17ca058240b04bce3d42f940b075d7c4cc34570ff85a3d1f715cec990b40e575f101cae2f87d5323fe1f71f13301))
(k 7 11 0x423ea02cbe07be8d87d4ac0b9ec6dd66412d7a753d190bec3fd0eb3f8364b0ef21630845651a050aea0f8a1d3b458b24ff41b0f4ec108ef55ffc7c514330680a0d4b05c7a7fa06c0d0dbff829340d02cfa363f2f603e46c1b8701f258bd8d8dc1406a5819913fd3d3f90b18fb866068ea0f33992f7)))
(br 194
(br 176
(br 222
(k 6 8 0x2f929d41e9d44b021284a7a0182a1e8c7c405819a63a3697eda7236e325ffc0f1f9094092b0acbd56fa6589ff4a3c97d32475d35f85)
(br 270
(k 6 9 0xea251240847c6c45ff99c92675c01035f4be17e063bc013e8eabf33aa3fe0b149c51243b46560e27db11d754ef)
(k 7 11 0xf425aa32af692a078fc97d6257bf1941f720bc03629224b5c24affafc7e407eb848013b2fd7f547fc008011f91232aaefa9203f362fa3a9de07b8a5f20487a5f22c4bc4b149c92675cc917f80264be97ebe3e22f8bf031dfaa3fe0d68c75811d4992fb14a0206bec8985240d50f461f65716ac291755c3d1f9b11d4ef8eb)))
(br 146
(br 46
(k 5 7 0xcb240081b2424036e4ec0e81afd7c143b0fac92be4a1f58ca3a4957)
(k 7 14 0xd648be6a2f9f895e0b8ff8210d352f905d051fb03242a90d05ea9de3f1c9c13241f69485d9c3a868455e6a489d54e068fcc3c080b828d4351f88f884a64be912bf0b4605d1d3d97da4ea0a178a28f6492507a3f15f0340d4ef211f10be4b0b02fee0f4a42e2e8b60a0896cf4d46fd58c38bf3e97c1464b092c28426485e190d05c11f7))
(k 7 11 0x9925264c904e08081a6c81a0a17c6424042d83dd903250fa3ea050d3b01b020fc47d58200a8eb01124ca1bd3025e606a04bd4c903ea3d210f57c497d0d004490d608011e86af9f8802af005f4015fd9c5331f1)))
(br 82
(br 176
(k 7 12 0x2d9483f6372fb1d4562f893be6425af895e018f88fb93bd14c516c5b3fb4b1fbdb01f2520feca56c742fb02e5e1b909ecfec3345c0f4e461c07c94892212fb1f4af6690842df6579fb81f5cd2b1743ea060b83ac5b3fb4bdb0fbc5b5d1d05e5fa2d9f79ae09cd910ed)
(k 7 9 0x64a8a05cf7645c80e661c669087ec1f5d907f60eb1f507d43f65f87990051e949280b02888f4dd14992287d57c4ec0322ece277c3e98293dc482f390c8b9fd85b8701652176703eb7a2dbd87581e3516e1c211f53fb994b))
(br 222
(k 7 10 0x16920321016423ea3e20957e1404af84a0117c0c845f850be4a01bac0876832077a1c14761b06c3ac0dc88170543b4b683fd0b0ff44b6247b97d44a360f4ff57ce8c3b0db03751b0ec011b0ed8145)
(k 7 11 0x258963625e0952175b692f645f30bac3f63e28514a5d60421d6663ea0692c330907c496420bcccc7ee1e641fe87fabe7461d92e6433cc876a283ff670750eb12c1a5e6663ea0fa0b05f0fdb672b066baeb32851b2f9d3)))))))
(br 76
(br 196
(br 82
(k 7 12 0x34c7f601d6d34ed788dc28366f9428275d3a882893808ee290b960581c00c28d89f4d7ade4270370eb0eaba273fb85042854ef07689e1cdf0a477153c559b57a893fb1105401f965f26ef648aaca47ef1fd93ac627016061da5f61d6842ff07697d80d1dd35eb1f59303fc1d4f1be1d4f09c4d0ee983fc0693afc8cc04272257c93211f52904f13fb698663a9e139bfa633017bad)
(br 86
(k 7 12 0xdad018040f276a4c9e1563de3d66a408023de92008029a2acd49e011ef006b4a113c98cb0942068bae7453ab674871a9263eb423e2498bac2eb1f70d49e042ff0143faad874e89f0408e0b3a0291cd9072eb0d83275874f1a80d931f5637b0ab1fd210bcf23610c98321ef1ec3de930dc2103ad62a1ec44a9e08e1b0ef07f7147ac2b87789eb404630657c6dd68721993211f529)
(br 80
(br 168
(k 6 9 0x14975d0a941313c280b630769234227871100c7fa0141db3b024eb180b6318e844f0e09e21d6819d13c2a782a3d9d68403271f5)
(k 7 11 0xc62d9620f5371fe8fb82f3524d080f92d818934201e0e024ee64183d41759b804d50af22541c63470068e4ed1f713c40363a1007420093b98639d13bc8a89daa13049d0a1f500ac64480a5a1f51f715c93421de2b93b50af2523187dc3505fe4ed2f94f16d015354f106a2ac7420a105634f0080097ca788f74609c54f7426a85795eb))
(k 6 12 0x4e16c1e2208de8238caf7c4d1a85ec2a01f16897b30854da5ea3d62f42adeea104c3a0e8682a6e04e3b7a0da480e28272fcb746a17b3fb156f6153693a278f32f579))))
(br 212
(br 82
(br 48
(k 6 11 0x374f0df2d275a480bd81f53707d43416868084903eb27aedf3707d43a1e96868f8847010b4357c4a4629329e25207f405eccc579b83ea2d13eccc34450321a4e020353caf125bcc321f7017bd3)
(br 72
(k 5 8 0xf16867491503e40fa8e8b4340793809481fba7ae299802a142863d3005be43d4f5c597)
(br 60
(br 26
(k 6 9 0x99b8e8a80da789e5adf2bbd00f117b0b4552401002bf21b8f982dbec013f702a3ea1f31d0340106b984e455f12d29)
(br 32
(k 6 9 0x34484b1bc48a89fe09c2874275df69be4b4275809fb81f34ff518a80f488753fc1d3f7df2924403a31fb9462a0b40dec3f70dcab1b06e16441517202520f2d5149)
(br 80
(k 7 11 0x69be0202d3d44010047ea4f12b6f94801990dc3aeb99a265a1f58309c449bc1bc84597da75a8dcc543d0045600a4bd89e2a12918c4b8307d44e3fe0187dc7dee62adf6005ec8b29095030dc32fd60597ded803222d156f9)
(k 7 11 0x1ccd92d03ff0a0ed8317a5b3216e080fbd0054437cdc0316bd1507d40f8ab86c2f991ff0040bb979294f5144be2254576c2ea141db0641e0a78a8411c7d60c7fc150a53ac1f55d736fb0224929244bd2d5118c540fea88022ac58f96f9))))
(k 7 11 0x75a7889e2278c2e9a846d6f803565fb4e153d40074ea215bd0565c1b13acb42d8d9fb94807a92406ac491ec1bbd51a72fbe913c58a25b153d414868a2c5399b92fa40fa948cb2493c47c44503a9ee6df64f53701ef69742288dc21032f892c138faa7a8a254818dc994be92fb93))))
(br 80
(br 168
(k 5 7 0xdd0e108bb0b322289f0e3a8fa8221f50d25d08190d27)
(br 60
(k 7 10 0x138083e80aa9192b0d07c40f02d4684054289ec627ccce9b80719017b16c178592ea4cd0c8680a85076644aba8658c276d181ed1bab18fb8193aa4832a3426e26684192701150fb41f1508173a6e09cbd5121f50d1422f5270129)
(k 6 9 0x44dc1a0100614012f07a82b370081f5371af0e1f50d23ec1ea02e6034fd41eaf2520f69e1137548047b0681b721fa8884e02f21784ed4f089b8340f5017315)))
(br 86
(k 7 10 0xe0cd4a59d214c7d8a21ea1a148bcf6148788d89a0303719ab01b089517a4464a4f4c10d85732628eb5a308a43c4c53abc93808421904e004e4852432520fea4dec7d4018ac267ea57a9d021ea15ead193f5292bc961b80e960f50664c75ec6f7508190701c98067500e4e9901ad514f)
(k 7 11 0x2f9b8c834a91c836608ffb389dabf90f12f06419071afb62d0d09cbe945b0326e0194ef86e035103dcccea7885e06565583b4ab5b12d1c05bd8bc0c44cd0c8bc470f8942975225a3ec4ed0f50d0a26329158ddc8287943cc80f0a00d245e0562c5b514fb21451075a8664fb6fc5f3408c8059fed580d8cf4270a2725ec50e41e0f1138bc0f491f5ecacc122902c1271901))))
(br 228
(br 176
(k 7 11 0x5fce87de14108fb93ccab2f90be4041f72b352858a0fbc099805850420a3e2002a3437e42958a10ff0acbd4d46ff09f1a7516f90b45114b7c8758bd150a202034928c210dc744ff51edb7580209c89fb94f48f6488ae9dbb3849c5158a11f102b8a4f3a97c804174139dc50ff2b350b65d144562913850fa2b09d9043226c8bb0a5b1ee02a5f61fe334142101e90047291d31f7b75eb)
(k 7 13 0x548d25a3e2108ff43b4108f8975809870a9210f574143ee4b99a9717884e080a8f501413630b3a2f8842e8dd3f042fc2c98025f1572ff830cba137787dc1412001ac4dd3c1e543fd1086e3fd4f0909de27978816b12ae5efc2103371f4665f85d4808ca8f6fc658cdc9fe82ce80593bc091f1372590c3b183e2a94ed))
(br 260
(br 167
(k 6 8 0x40185d7174a56bafc4cbac21575ec8503a566a00db848159a9122899a797880f37bf131b0f4334f014190d0f69e6e6a0f47e41304a7c2826190489e3d3fd4f363)
(k 7 10 0x1be6e3193b46454833193b5ec0d0898a854f1a4634c9b834d4053193b5d7044baa45a264282d868f8c38bfd7417404b45d04ce8020d879903f20f1e898168515cbfc1e836947dd7435091b1fb0cc3306edfa441a64047bcb0130600cc8bfc2d0fb81febd6148788ddbc28249ed580466024bfcc62444c6edf145f100d2ea484f146c1b09de1ac600ccce90a631f7357d))
(br 36
(br 80
(k 7 11 0x24aa46d1980c34870922b4f124440f359d371fe902c116e64996093808021eee6c41ea198fe84450cc9021fd2103399a113975c399c0b17c87de14a4070b47dc10bd86a85278a644db40cb187dc4e5ea005240b35a115)
(br 86
(k 6 9 0x361ab13b49e1b9a8f4351ecb8a44ca70167a01ab00cab01971567a0f9aac9fe3f70129490bde4fb25c08ab05b9204040b558d42b011fd7b)
(br 88
(k 7 10 0x2ac7bc1b1258e744e3d84c2eb266743ef1d6da0f980424cc98c5a9f655c75d085d61b07bf14da0d92af6055268cda3ee02a938a8127e909c3ee0544f140022316bd7ba3509fd8c113acb63eea1372743627012f5)
(k 6 11 0x1b1fe9fb8fb4bd4138b15dc899690687ec608680e363fda504c4ec1afc6414441f715240c67fa0c9bd5a683269493f71262cf48501a099dc10d8926d50cc819c52701))))
(k 6 8 0x1165ea27889d636f74089de1f72f50deec61bdd8d3be872c7b0fe9321f7511343fadee28d08289fea7806b4290f133))))))
(k 0 0 0x0))))))
(br 82
(br 202
(br 126
(br 180
(br 84
(k 7 11 0x1a5be040ffb78bff17a49529cfbc33f0a28cfcfa615da401de43e025fe450eb03c80b4968176ea8f242020e0d2f2026e03afa40a87e9815d30521f4607e407157ac1f97f500a6fc28a0fc754d3cefe6348bf0f0c95a00ca59dbc7e24f30503e390b1a502b60347f5be322ee52f7)
(br 60
(br 111
(k 6 10 0x32cdd3c0aa09966e2f050f0147e028a80ef01ec6d22d05e705d742c034553c15050bad82e0b4542eb6124078b150f01)
(k 7 10 0x5c1713110442103565357bc0c96c5d00af7a68321bad8b6bde2a0080217ad11950443daf414022780485344f7285703e593cc1403c7882d6fd71581de8a022a1e1ec2a321497a7e150f0556c372d8f6329e03f282d22d3ec54040a97b8b457451a47de212cd768bf20f99cf488fd5c8c804015bcb171d))
(br 132
(k 5 8 0x2785c0c03390b17cde0497f93cc171780b578a85190142ff279a1451c53901)
(br 100
(k 7 14 0x3cb0110b0365d18a2030ff0374f05e2eb619728e806ab510069e02af89efea235a1f894abe22ff7381edda0bb4c66cb208e5bd35c543fc2f37a95a0ff1d2ff32cd33fad6905bce502f387782e4f02a7ea728e97f85bbd559cabe22f475fedbf140700f077b559b8ae69e74f32fb2ace5bd019caab01d6822e541bb)
(k 6 9 0x17bc7b32d162a1e17ea73f507e57d4042da79a9c0780af8029a0aa20880baf5afa8d68ab01638b6e5bd0bea20315bb)))))
(br 196
(br 182
(br 84
(k 7 11 0xabe9568060cb7f852bd60fd743ac39d33fb2b42b97880cfecbdc3bc17891c05d58759fd9a8191bd7c51e1c17c3be540c979a5c4010c83f2ba1becedbc7fe8e1c9ffcbd6348ba21011f9071574a72ef8d38e7157c5)
(k 6 9 0x1f49de2817abad85703a78143cbb288a27f60b97ba08110e8b80ea2761de0158a024f8055117ad08e5e690c89e0382879f98a028bd78a018a2a37be914546873fbad3b73))
(k 6 10 0x52b8343bce602b2c2d2ff7900b5eb628bfd76f202ed2e205aba5fe1fd8ce755c1a73ad3b0041bf61dce320a0d25d3fb030b59))
(br 190
(br 204
(k 6 7 0x3efcd01f929e66697dc6ede0580b05ab05b5d4f69091526682ce8e50913cb4ffc72976a55bc34370142c051f909d0ef3797d86ed13f4f07)
(k 7 13 0x1db27ee95090340e03bf99bd40681cfff65740f0379c843f109e6123947405512102e0bd1b14feccd1af3da2e8b9fd83fdbb47280afe643a6ce1de0280a0907739d10e954e9ce1ed3c240ad2053b643bd82d58c805690b590b21de1fe481982d581fbb98fc4154ad28e086bf43716c49ec34210cccb670789d80f0531076f))
(br 184
(br 132
(k 5 8 0x18686612050100a39030b014049ff53c7b7382b481d0d0110e33b9d0ef6db05ab19)
(br 100
(k 6 12 0x180b050f0332a72af887dc2117c5774cab0eb7f367015cc0f8908324a90e983ac05736f00fbd0181e0185d5d68051915c2d050f72b38778e52f12ac2c72ab97f9ca056f79)
(k 7 10 0x85755c950d00f4f127a8a9160b37d85f2c890c912f6018bf48ff8d2349fbb982e5702e661a05cfdc66e75a00a2e028597d80ed01005ca17572ff05cbd62ff6281776fda6280d62f497d8891500c5c028a87580217cb676f79)))
(br 182
(br 212
(k 7 13 0x2de28fc41de4fd0d34a37e97f40f5f7050143bd9c0ea7889289e90f63a09e20e3a7eee61ec07d204c7e21ecfddcd3c506b41e27607589ea002f6150ebe917c5c215d30010ebe91a5ca15c54074d7b40a8874c290eb4fd6709a0e07de1daba6890ab87780e1a47e4bd01e6a39caaf8a8731)
(k 7 12 0x16c09038b62f4a006bd0fad16c5d0f674f0641a45eb42547cc559d6c039fb80e7de950f050322695c540c8b90e9829050d53d43ac4f502e421915c2abe210877a1f4e8c6b8d50e0ef210c8bc391ec3c3ac17208e7176743e99fd92a1f7a55c4e505c1d65eb37d9d838422f57c5e1))
(br 132
(k 5 7 0xa16c3806511a42d7b051a86e3a0200da469390b)
(br 100
(k 5 7 0x1a47de12ce7fe01603f2b3bc8e50702b9ce94a1f52f82cbde5067074f3246e5d050f6f)
(br 84
(k 7 10 0x3fb0759a67fe0842167d328c5b0eb4f50ba3ea1bc39fd8072f2fd0423ead3c23d869e10a8874ef0e406bda43a609de429fd3ad0fc40a8e4b6025a0dc3cb63a0087d5a43ac3ef0a8bda43a7790815010faa1c3ac4f541a36f)
(k 6 10 0x2f79561e0300c2b7a1b8b42dbf005a5ec16af792a062e1bfa4030a86e055f9a5ec0317672fb0b62e1e20920e8b82d0e8a87585f796ce17d87881e288becfdc853f1ad6f3b)))))))))
(br 146
(br 102
(br 84
(k 6 12 0x5b57064675b050954d0fc97c43fe1a2dabb785b0d0bdeb639090e42f7a7d8556c15e401d34391f92bb7819d7067278514392dcc8b617b881cae00864392e8643bc193f1451f)
(k 7 12 0x2f1c92556c345f5090bf41fe2f10e40c155b054c83f22f93cc141200e3c188a1a5749c009f889ae75a03bc8fa081f730095b270660de40a83d46413833078af2820778320249d32b6f21fe1fb8beb4a0641506999d01eb5e7f51f1bc05228f9f8807ad7822af7f54511233061de05932b61081b0632f35a23fcff6ea0cc889e5b03673f))
(br 84
(k 6 10 0x890707d1c66440283463471975079010055c121683f2320a4e02b182f7c7995b0e4155b0b62ace0145ba55f04fb055ba71102c2eb4ad8b8793787ce409029bd321f5b0103)
(br 72
(k 4 6 0x9f886f044bde51411579)
(br 60
(br 204
(k 6 8 0x1de4117014022daf785b0116c7e0aa21b9bc193f1d1502d695b0142c0b830fc7dc015a56c070b6303)
(k 7 10 0x95178a8d34f4398d062604c9c1304e643ac7fc030a8c5088a545bec0308e16bf7b9c0c0416cb4296903a513c03011ff6f5313c0e8c8dd3402ca9bc458753c630322e8a0a1de2a2e80b2ae71752b0613d758c0b09ae605c18290645e9807c8ffc18dfed373534f9d0234a176b4cd3534f6f033f))
(k 7 15 0x32034edc53c0bb1c646e0c8dced34268b82e450758c42a79f882e0bb9d1405f1514fc47c7b1480d510e8bbc9d89e0240af30aa626058b622058b94a3f10850b3a0ef069896c9d41f2ba216f30fb8b60b2ed03eeba2715f8a79211f4f1129e3f14289e03fb8a9fd2009f8b78896ce2803e63fa9ebd607f53fa715cc7c2f9129f8af2a60083f50b174103)))))
(br 86
(br 72
(k 6 10 0xfe32da667e2bfa08ec9503ea7de9529590b501f73921cf7f4116a1e760c8e4079398b9e52b20202ff2111d3ef3d0476b537)
(br 48
(br 111
(br 132
(k 5 7 0x679b94801291f507da1d290169ab57b1103fbefe17)
(br 68
(k 5 8 0xa227b837cf06c7886e0d0feeba798e53f0bec82e7f21)
(br 92
(k 6 10 0x5c501a4e017143eb06238426e1086b1b784266c18f8636f0f9f881fa8fe9b255c493ec7cf15e431b7693cc1dc5cf)
(k 7 14 0x1b21fe773c02c093cccf68812cd0d892543e40d4fb9c40a68c187c0ed730173c844499a423e34cff9fce19a10a7e78fe2bfa83fa2ed20c9e6c59d12ade9dcf4f51125e244b64cd8f12d75c7d2a1788fe5da95633441a3eef27e0741f3370a47e3ea2d81f21a2e3c80c7684f318779bcf32a077a41f30fd47f45c791f880842731f51f3b))))
(br 161
(k 6 10 0x9e3a2c8880f3f2bc3b1f8794826af7b4d03e4020f3fd8029e2bcdda0ef5d05bda883aacef899730052f8f393cdcf3c07f9f3dfd4d7793f7f)
(k 7 11 0x4f088322e2885ebc3347cc194d170eb9a0cae88ac80ca08b8b60ca263c2107ca79fbf8a2577ba86b88d58c8b503c788bbae205ec529a1263c459d7110f5799e578641eb22896d05fc04510521aff60b8f98531d898a63b511dd1)))
(br 102
(br 132
(k 7 12 0x176a3cc9ea148f67ea9fa478a58a3d808bad394a7ed18d22fb18d3f4018f78a2df6057290d2731a7ee2e58cd830ddc447c7d91eae9e20e93d43fdd3a788221c958dc1cc189c0411034fd3769fa8cd045d4e73983318cd831f02372018e625bb4512fb1f3006d3c7687f53c4030023fa11756697da487f873c198a0ffcf010f226c1b3d9a2f390c86879cf3741)
(k 7 10 0x13b8a4f587fe78890d0373c790341ef249be7d184586b453ca307c8c6733c908188f03e53c344897fb9cdf3c3fcfc1b8040c868dea028b0eaf26e9f61e4ff61ca6944dc131c868755117bc3e649390121cf41))
(k 4 5 0x88dc473d84404cb208162e3f03))))
(br 76
(br 141
(k 6 9 0x1f2bd4c0c7b0745c4c11038355ea35a024aef2454c88a3e211c1cae0d17b8f9880f9292bef44709c34793781a1df3a1f13ef67)
(br 151
(br 132
(k 6 9 0x11c7ee04af883f77319c7df9e0c438790e078fddcc7d664a54a8340bf4a4fdc0fa94ab8786453aece464d58c849389a0cbd8322e510210c9496dd82e5f607dc7d43257271f)
(br 135
(k 0 0 0x0)
(br 129
(k 6 11 0x3c4670fdc3c5cc570551c0f63fa8ee75b0632442ae37ab5d920e4ede0dd5c2705053052707795a8379ab81de42394822f651ad0ae4e87311f)
(k 7 11 0x2d9447c2d8e956a2f204f2db798e8fbc272f8cab7b38511f7a55bd6a1e2115bdce17fc64b6028194745871f310dd9a1bba81f3532ff7ccd07cc445d6c108b62a3e07ed44e4189e3cde4cd2dd6dd83aa784eb66f309c2d5f1956f6705b2d22b7b9c3718a5d4ef076da89c47871f3103))))
(br 161
(br 109
(k 6 10 0x5103e019d60de43a83e0d66ec3d9444c1e03d43fccd2758447cdbe16ca4740eb46300c1e0781e7de319063e32a2ade4a83c075c58a9f9ce2f569a65659c01fb25b8b150f1)
(br 81
(k 7 12 0x19bc048fc0eb40ef37b1a64ad0567ca60a82a17b818b5623e64c8fa8df7516431a76f81859480331078cb828a634d9cad2b58c3bc3e244855cdbc3d916b47c448a81a5299598718c48a880dccb51fa5)
(k 7 10 0x1eb5790150f8359bb3345113ad0a22a622893e2a1e2268fcb103c1c950b151522b96349bcc7ee95164991f3b104c2a3cb1a64b42e81a542ca59c11c54018a9fb38cd03ad03bc0ef03c5cdbd8c0555a0f10f73991f5)))
(br 171
(k 7 13 0xb45eb62de68950f1188c831396685a046ac746564144b40a322b45f344c0b8cd78055593c643ae685a074a49e0a32b205f3405c757e4bb33c18c898a35e562781f234ad8ea14f6c742f9b5a07c9642257a787d6ec09f4cfcb20b77ae61ff16cfcaf59334b6de609cfcb23ef1da2db345b1f116d7c6559c17ad83e63cd3103)
(br 196
(k 7 12 0x35c03a289d3c3ea5a84405b4816ae074f790bd67ef293145f61fe5fb59bb33426af0163facd5782d1fddf334753ccd00b9aaf510e8e22d9f69223f50f9e68fe8b80aa327d94aab0bc48ea4703ec96444731f5ad02fd8fe859cf9a2e5a8fa8ab2d8f994e5f627d8becfde6fd6afd8fde6ff3fb1131)
(k 6 9 0x6689857830b2d80996d9a3f16f19a0af35aa6334b62e5d99a1f5088b62f5a6699a2a0f92bd659e7408838bacd051f195))))))
(br 56
(br 196
(br 132
(k 7 10 0x1745f2c4b42dd96fd17cb12d3987dcbe45708eea917f0182d47012ff73801429fec4015f02c03428026f12fbfd882852af90a1bb47fdfec4dc910188e025a5fe02cbf65eb56818030a58a3cd547afe8145affcf9e57829050b01606ae09e3f7f190d27)
(k 7 11 0x27b940a00a1de85cfe7145ca110153f14211f88fa8180f922489dfcd06f12b606d17f3f0a22a2ac540c3ab444903a709f62b3e1240c7268cfbc83a8e444dc0380e5fee7390104cb63f124e40f3dfc016887e7f03ad41))
(br 206
(br 180
(br 151
(k 6 9 0x7f0649c8fbbf976ad034114466b798bb6143f10fc9749ee0fc57ec7ddfd6464cfb82ed5fd0fda779aa473484effa5f2f903eefe47cfb8fe2ed5d9d05a2a0a9fb83f23ee07c85415692ed0ef67)
(k 7 13 0xa2b2150163f02c559c0c0a8e944bb0445ace069e244ff60a3542d2e27ba7dec76c751d4ac062491c56036700cfc3bc4f2251e2d3f71c5b6051f7737f00c5d2ac0c56ce6688852289580f93f5d85ace069e5f87e40adb4e813c2168778122d2741419db0b43bc158486e1df5f63ee1741405e14f708f16b3964a4fbdfc343f01f2a20367d1))
(k 6 10 0x1a24ee6022ce6e2240f95d2bc86b468909a2035d67630ef05d09010ba0145a9efe321a06fd1f90d1f736d7c44711d7c5fb60c4705da1de1ac6b2068fe3ee106b41fbbf87ee2edad630efb5))
(br 216
(br 100
(k 5 8 0x16c1fd41a78bb45b176d48182ed0300c320187eefeea226e01cfdc672edd1)
(k 7 12 0x3707e405a2a21fb87ddfccd0fb8bb40c0ba3a032910632cd06532dfa0c93ac6831f77f0d0fe8ff448484f1f5991741f92e824649c040263fd3cfe0facc9bac8be0057c0b1e004fdc152ed0707dc032edb10dda29e616cbb43ee0a80b449c1f903f21de02088045dd13f7004bb5141b804bdd1510a711229b805fc138fb82a5da06820042489288bf1eb1371fd62088b40919012759cf))
(k 7 11 0x322a0a7f1fd066e33872fe061b8bfc192d938080dd3c3ea1de0893de40c0779e40dfc138164505abac61de01d8de40d9cfc1317482a218c0de576144543c6d42e9b6149fe260c08a7938086e1066e5213a780ab806152ec2a36c7fcffe0ccd032ff12db6302d0119270d59))))
(br 46
(br 196
(br 84
(br 164
(k 7 13 0xf0ea8515005fc428a80a034dd7adfc1edfa321bd40cbdc0d14875cd0a83c0406e68040c84008787f6e1035d0694ef1fb47c4140ad2807aaaef20087e41e03804012f004845ee07b201464032f0042ff004fac0c840f01806a35eb699fd81a052380223819787f07808720f08e720fcd03214fd01e422f351ff)
(k 7 11 0x4a8380a00807d21a3f2389a2e7016f45b010d5f0063fa01868062aae6c80307238a80ca38aaf8031fd0aab8ea0651c05a20155c8e17842d2757103cd4502a02748bd40c07e404542f5034ef19ae917a8182f5033ebe101606018be57c4081ab9397601c01949b8097a82b150eb2ff1c22103079c3d2d3e709fae9032f7cf))
(br 48
(k 7 13 0x44dc7fd103f5df8913c4eb0feef87a807cf5a8574ac48849de4af3f81fddf0f50f9afd818fe01688511448414108bbf81a08d10f066ae8694b444c0511c0e07c82a2807cae8148e5f25f183114fc4448868c2105793644213c7cebc11a303e4173c0d4c370440405dfc3a520b88e9803175fb59)
(br 102
(k 6 9 0x1ea0238b3c0c01419a9a22d83fbbea30303e61e5b16d9a9fe0796dfbf2cfc0157400af86939a22e81a280a3541bc815159b8cd390783d42202085c40127054929ee668b4e7378303cf41)
(k 7 11 0x681e580bd60ca5bec15edf4f0fac4af40cfc2904f450b61a4e07d20340c02a0a064fd2f203a2a6e010440fe8a8094e7eb4f0302a11054041f302abd3c0fa73d4c370087e2f405e415088b61501cf0341bb))))
(br 206
(br 141
(k 5 7 0xd13a98c5c2b50627ee3ef05703b10563acd0953cf)
(br 151
(k 7 12 0x2bc108184e4515670ae8a62de0695c730907de8e0d01adee706b21883bd076a20869411f90c43bc16e695cfc40f28806b33a20869191b8b5bc419d4f505c8203c0f2d9c20b38ce5903c5604a494506747e29ee20976b207989fb86e4f30dc13121c90abc311083e43c1d19a9de0497c84f3a28b7b38d53f1311553cf)
(br 161
(k 7 10 0x1ffb847f6b9740280b5aa6e6de13cfc0902575bcc0a989fb8ba7de1de00a3ff31b50a6dee617522dbb50c4fdc3bd8c1bc35640142781d6a9b789e029fbacb9c18d29127b8ce0af35cc578515f6dbcc7de1fdd5221b65fa5e2561125cde0aa445a70a7bb79862ad0883e6cea6060a488ce32d9dbccad53034fcf)
(k 7 11 0x5727b8476f70a9805c673ed416dbce4734015bcf3d3dc0778bf4cd57cf3ef2b4a231531643f25703e59ac68305fb9ade619ade79e9ee07c84e3f1338c5bdc22edb69e07c82e7a981817751139f221907c9bf45919ade79e9ee006dece0140d779e31532b0d))))
(br 92
(br 48
(k 6 9 0x211ba7818295d34544491247e423a298f3416909d3129e06de106061a31848032105790741e00401cd2968a880f24f487ea495f0821f34fb07c803139a1095e3f1894f03cf)
(br 78
(k 7 11 0x13a4109e13d747cc0c1d156f01527054fd7e40a87a0e982a3f054d2d16f7ef015276f6fb13c15689048bc21049de57ac68a882a7eb0382722af59bb624cd1157ac4f6ed1f32f42a820a9fec0e8aa389f1da4483a2a4e0549de3f10145e903cf)
(k 7 12 0x899e678880b443c370034e2ee694b454406938094f0296306279d0cd6341805275eb09f4de5c2821079a2a169c4012ea3a485dcd1f30d14f887cc7e4845e27aeb768a70389282ff62793e9b78495f5382a224052468a759747cf342fc8fe82f1666a0e9844a79fa89e3e6dda028dccd2797c04d12713c9de37455ebcf03)))
(br 53
(k 5 7 0x1f8b2561d57c75cd1101e2e84a0ccb078e7ac808073fd1)
(k 7 10 0x104c6b227434fc018294a00da5fcdc2f11b8242d9688e6ede33a280e7832cd334dc4ff33ccfcd2b010dc49470b67ecfcd05bcf41144ffa40c7e407c9580c2d819f82b6f516cbf73c090d60c4485c8b1567cf0108e10b180e6f453f0062a1125adeb2019fe79ba7807f53d8c0c1f9085bc051d41e9ec66e07e030d4f596fd)))))
(br 141
(k 4 4 0x854c4569881701417f)
(br 151
(k 6 10 0x27c4576045eccd0894988a6518525ea55814568f0eb3115578bf253842734610a7eb4a72d84d07a909ca0bf81f58b5589b721d09efe1ba687a88e2207a88e222fb3fb21c32573159)
(k 7 9 0x66845640ed07d5744eb419075964c4af17e4c5fc410c47f18dcbf887f41054c524b50ed2b01f5a078553c3ea28d5a62fe208629218882fe5e256188827de01cfbd3e1e1fd898fe2d43acc4543fb0ff5ae7cf591137)))))))))
(br 162
(br 180
(br 126
(k 7 11 0x851702d70f38f2e73f4f00ef2d70f3828bc3c2a5745f4a1f706c0e2f0363f05ab850690302ecf560bce1639ce7ab050140dc2806f22e5e0bfde5ced2b603a4f979428382fc5f3829ce326141c64f382914e42ff381f7429ff90bce5a455b01)
(br 176
(br 91
(k 7 10 0x18a851cf8a0162a1ff0a1e27381100c5db5770a055b4488e405471448a482c264a82c85cd397f411fc2617805d5b61c8939b220985448c58262e497fd31257a2899a0b05290fdf8a4f122c93a6fe1fe246940b2d02691224761734bd59c0b5780c912461416397f31)
(br 111
(k 6 8 0x8504485170025b760b6143916dd81f22fe6f3bfa081febb002110ffa13f09de1f7790779fc818531)
(k 7 12 0xb944e55e57b7c2204fb316d055b03d4229e8f1509ccd3cf3a3bc2d89a73a70a0b9225b1ca0b4c910ff673345da953f18bf8e7c52ae1473e28030a1fe04c742d0145f2daa21b4041f2fe4fd15e0225454db75004165fa0a214fde42b7de293c5fc3fc02cfb49c00bf975e4575281d15a3852f5671421feaf3f06de917a80a9f697150f20f1c57f3129)))
(br 151
(br 86
(k 5 6 0x142f8797f98a0297f5e43ee4e01ded25a0778280a0f94f9e7)
(br 206
(k 7 10 0x27eba4c417e915cc168bff54fc54c270e45c0efe91d2d30f531149fb96ce2841de7f3f069290f03e49c2d8947b387f8a916a3fc1df9a07dc1754548b40b9a09c145bab8a9f235cb416ea85a1de299f887e20bf43d9ade603ec54f1415c575459b10ff0585)
(br 216
(br 46
(k 7 12 0x5b05a1e474f117340f1441ede67ee6582d0397f815051c8a2150f2722a08072ff03c9c5f14504e455109c8a2b96ceda085120f90fd42d2289c272f94f6d0fd49209fa53eec83039144f420601e24452107c878055b669961d11516cea10f1553)
(k 6 10 0x27c5b1cdd9681cbfc174156c2f82a7c3c9c09fa41393e43d9c7dd140841f21e5233544228147dc3c5417fb6bf8a20783bd0a2a27db5fd041503ca564850bf40e5fe0796c9c8ef453f0ff))
(k 0 0 0x0))))
(k 6 10 0x4e53690277f6917b98d3ce099fccc14f9f141893b9dfc070b93c0717b9cb61442b9c2f6c1cda49e948509ccccd045cd416d03e4cd6d50a9b98113fb9dd80f9850b816cd05e7a903))))
(br 132
(br 176
(br 214
(k 7 11 0x19af26d8cd2b0f4a647245d439aa1f5fb6c5e4b416899b6bb4a0881d792f03fc9f24e07f9f84e2a00505ee8c0b53d744e4189d7c4334ac5c0105ade25f5f700694a4e400d2b34bde1f102767078e29b4bf69e2212c626d417b2f902c171389ef60202c541057ec2d0e9fdb68b8199a66c880601898bcb409beb34744915011416d28cc47d05802de207677b2bd3)
(br 200
(br 103
(k 6 9 0x56088b924116f1096525ea2789e02378e981327e985abf6da4485c175fb19d087d6f17397d9d80bd09b4755f9dafd8bd40bd331)
(br 99
(k 5 8 0x8f3645a9e418137ea55f113c020b81f29e011f309257a7aa3345c9101a9334030b11)
(br 95
(k 7 12 0x6693c1d8f0779a9952af881d1303a27a7aa0089a1375a91d6040117e9d649751119b222889222ea52932a52967ff4c7d66959cb789225fb00d392d8ff1227eacd2fc744c97e97daf88beebfdb5f0ec6ed17ab38c46718817a59c8ab3f7113fb6ff89)
(k 7 11 0x11d4020899dbc53c1739a3a0e95b680e9fba2d345eace018fdc752d0e9d87a1fb808ab3a9fd97ec44c42ff9699aa91c9086ab7aed99b225896afb8032da54ef0311fdafc8cce41c808f98760f100c9a7f63311a329))))
(br 46
(k 7 10 0x36c846f517e97f8cd750599a91011aaea3a8097fbc8012fd0cc2a0088d88020b792702a2047242a2020597c4725294a5fa0f8d8888bee3e8f98e40109d7dc453bca427a894abe22e8622897d8f9b4f54513917444af9c0c4ac31db1703a5d2b4f09c392f01d9)
(br 60
(br 91
(k 6 9 0xcd117720a0ea79486d31088b8497b0441f71d36c3a1da0e938cd27c9899a3bce2fa604d390102bd9a613088ba08921c9523905290ff)
(k 7 12 0xaa242e0ff1274c13b4c28a0f38bb687b911107b390ed73a58269e89f263b62d0cd910ed6cc7b94a210f88a2fea1447cc229f3ce4b1221da2705a3e627e8fabfb6ff11e76d174910ebb6915f70e60ef052f0ed2e5764e279bff64bd4010f8922011fedb60a1da02f3b647d09cf44887689c147fc4882804bb279d0ff29))
(br 228
(br 198
(k 5 6 0x3ba10b552620fb84694cd1ece4041485cb15fba117472113fb4f)
(k 7 12 0x5f588a510b7a8bf4bfc2f968019fa919a0217a8fed3c840f403aa549b6439a00d2b7a8eaae5fe2c4b4be58908161c80d28fbbc8dde13d5c0f96682ae8be47dfca8cd1edb62e0a66808da369da790849db25d48768476699b720a66808da3b4f021cd17df55bd401570bf011f1b12d13c3ef6f317c6fcbfa208098a5b542dea573fb4f9a5e7))
(k 5 9 0x911f9e8043fe741987880214734293d1f102b1fe09006947dc3d28a7787fbc81fe0f1d9))))))
(br 194
(k 6 9 0x15ccbca505a143d0b8444e9cf161c9d1ce8e16a40c02978172f3907c868324e434ae5a39ca573390cdce48ac43f10bf63ff55cc3c1453844e49d0bf4a25730f0701)
(k 7 9 0x4b398be2fc2bcce89a21068022ff9f01f21a0e7620a2d013b0f60b9782897e96809c82d2e1c21485992b809682ec296d481f7005630a005cf64b4ffc16868020d5f10040fb8021da720a0b4b8783)))
(br 204
(br 84
(br 176
(br 102
(k 6 8 0x3de99588032d34c756c1f534be5a0fbd4667d31d0bcfdce4210480133e997ef9c125f404115bc591)
(k 7 11 0x91cd0ed56164791e22138ef54f617877aa024fec44a43d3fd5b00d2d05fe0fbeb978ead852b92f444cd178b9ca5810d28fb83ee0fbb6a7e87bb9004442ea903ef034a0080275cd210ef0720217ad80496a45b45db9b0a66816cd170ea16cd05a16cd7ef0ea163ae69fd8885896a94e4115b0bb3921cd018703))
(k 7 12 0x1e8a834150695c4ef27c97b414040082d7f410afe9d9fc4f90bfdb4a78a060144ab616c2434a4784a55fd16f1416e947de1c140cad0bdb5a0f15fb17a8bf8afe7fa0361c0581f3812ba859fec980796808ec0901e5e2fd3bc5f1f1012d05a58d34b3ff99))
(br 100
(br 194
(k 7 9 0x2c5b0b49e8f3d01025073140ae2dd876ce0a021e0840be75dd68b60b5dbfb82d5b0942c1e0943d420b56c160fad53c5031124fd5b23c1b9103fc36226b80a029f88bfd3f4cc0402be8050b3eba806ea9f5805ad115b3fd16c1e2ed037f)
(k 6 10 0xb166908280a3ee850044f4b2ff034828043d2c337f00e020082d2e16640bc74a2b62d84542bb044ff4962a048f4af5877d08b776060ff406820bd0ba6a9677f1b))
(br 92
(k 7 11 0x18aa9031fe80f2140c944282808ff60c50ab406642d8985407f481a8400f3dd81a6f8ae021e13ccc3387073a505c503ad0340f0100714153fd6700d8733355b22ffc5274876c8bff147facf069f216c2d8b9fe8985b011502d8b805b6143f52760d26bb022cd17adc50341)
(br 68
(br 176
(k 7 9 0x16c5ace7fa01dada2e5616c5c56044f6b6022a0bd6c3d828076b6978b9ca581c952bd62edabb05a91175dc2819b60f6034f221c8ff4131c9582e065a53a44115b05e3f25f2469ce43c405f2272c5369fe849392b677f)
(k 7 15 0x49adbf998057b017d3a5f29e24f9050f1503e8b4d25f2e619ce82bf8085db7985b176dc503c49e99989f3ce00b9bf8195a0b6da0615c50115b156714a0a2480c84014e57af842ff6aa4d3e5fcff49c3fd0011f10317b8ff4bfc3fd00c695d07fad291130fba1416760c648052c030033e1fe337f428354b3ff99))
(br 228
(k 6 10 0x2d8ef03b4a91fe8f88fa1a2ff1f42f11f7005b70a3fd05d4b1fea14142e760c0eaecda5236958752d19c798170e958752d0e94b383ee13c39548baf5b6818cd1d1d47b5b2d151b)
(k 7 9 0xe948da561ec7985a1d0047e4013d1507dc0f894a3ef0e2e51e65b0ada0600a1f8a548ff4370ed903600abe297f8051307b2d038f30142d17eae85a16aec79dd836818295eb6160c0dc2836018799))))))
(br 100
(br 236
(k 7 11 0xfec2da5b380507a15ce641746cbfc5d174147dc2f8779cc07c8778e22fd731d2a47f07b393f4b173db01552f62f7858300b3fd6709e6fd03d4c0c1507d080f3b014ad0f5320dd82a014043d9c1c40c1e0a2503d5ece09404015307ee0283770a27b9c5b4fd1f4220203da7d508e29fe8b60f037f7327)
(br 184
(k 6 10 0x3e908fa3e828bad53d01f2babe28a2399a365fe0ce02731d805b387a5a289625b38d87680891dcd141a5799cff4671bd907dc12d9c6c5feba2f785)
(br 182
(k 7 12 0x241f202afe83d2bab4cf4a9f20167fa01bf00695528e294ff43487a5ea8be0785a3add6bf03e4841bad3e76c5ef4aba0ec040f4027f6623617dd4a5ed0ae7de3dad5b354f6508fecc43d2c3b40b4bfabebee0bb40c02aea59083ef02a78971f236cd2916f31a5bbc01c88961e5a9de1a6b42894b3806febe225876d2b980c4ec5404153fd05e113daa47fb5a5687742c53103d9)
(k 6 11 0x1f403622f8a1457aba14af3b1b6ba7f66225b3d28fa2585909aa5f55f84b67334c48414ed92ea43b4032a6ecce1427f606af31d9))))
(br 92
(k 6 8 0x5e9562a133145b16eee4c6942b14c40c1796e842bf16864c3482e3a26124fbc559caf16c9c5ff6dec989fe9764103fd73130ab387d2da0c99ce3fd310d)
(br 126
(k 6 9 0x850e3d8d494db2b842d3ce1e1785e215f7294be1de69f380305873907b3345ce443cff97d47eeb7b61edf59a2ff245d4397d6556c746cc9528842f9cae8d50a16c745bdb8799)
(br 146
(k 6 9 0x2f9482888b622b89b71da2db68b8183d248695b113ef478a8390fbd3bc4f937ec89391e27e70e7140e644392b07da4e53a6ce11eea39272f57f)
(k 7 10 0x4ed3ce1d5a4270f3b08a99db09c2102c9f9da40c139d80ea44149f9c3440e682e3b3347cc0b3356c4454a30ebb6578ea4715fc668a8721d0e59b22fe56124442e876a1d762942ca510e6f3ed94acd910b6bacd1d031b))))))))
(br 178
(br 180
(br 126
(k 7 11 0xb467e101c7e2c60c41dc30a3941c0559ca73f4f7288f2f107e69c04dd3cc32cde733f395c27306f5adf1f29e605856d2e517ce602ce008d7016883c2ce8024f317d5347297d9f89a27e9f8074d318505c9e1683c0416b64057c4f02a1e020e07f2b39ff8d202c3ad5e27319cbedbc17ed76f3470111d5cbf346a4d1d707851f5)
(br 86
(k 6 8 0xd6bd8ea2e709ccde024dd8dfc730221e030fad68a3069cd8dfcfca118c5f75a0995aa1035fd06f39d681bb781d0afef486889ce9cc4f300c1f3a07f084f30373a11f553)
(br 66
(br 216
(k 7 11 0x268186e221705a6f3aad80672075878085fb07f9bfd3cc0f09d3e1fe0bed3c6f96fe05fe020e0ff465fe6f0ab21a53c525280e9e1a0574e28a6bf883754f371bc019c83cb6589772c2ed38ac3fcbfc041ff81d510a97f808071ff9bc04510a9ba7875b381097e96c6e1502a0e1e0201206150113cc0785374f53)
(k 5 9 0xb21b9a59c371bd22061bac996cefe2980e2b8bf49ede01bc83ad9f946493cdc57d185))
(k 7 11 0xa4b60203d1e023f21b85b1d158097f85615051012d0a20222b2168dc3783529fa780f0103f3522d3709ea3a2688f21f9145741e02548565a6ede67ee00e1e022e86e0ea9c56021e529743ea065fe018672b01808fc8a228a2c062a09c9429091bac81f22fb5085ee039383ac1493b1b39fa79769467f01f21e0d07d4dc7e07d4dd64a44fd13ef))))
(br 132
(br 76
(br 158
(k 5 6 0x28a79f416135ec160fbf246f03b61e5404e46bb244e5d010f)
(br 200
(k 7 11 0x1720a5785a069e2759240d5f12bd3406022acbc0f0fde4404442b02c0c9612d340f2b05088bfe07be9a40f250920611025353c05ec012bc3fb116ff0fa25017b22d3d4416a78440287808017b08b7e8f607889f780f4f95150345e3480a72160f91f42d390117)
(br 214
(k 7 14 0x41ad07fcf24ebf79fd856511882a6d0e4c53d43ac170ddae05290023e67b0dc540f91703652173f7db054b4010dc8b7c84f5127c5d5a0046cc4010f15fb02a0ac582652314f50021e2bf69de1e83e6490743c1fd989fb99c04489fd9567b0ab7c81e2bf6234609a44371d0a91d9d6f13a024e3383c439311bd3)
(k 7 10 0x4562c378081e9d632900b1ee6fa758c5c088a82b164909d1ee63290ff0e64e07c8dc13a753bc05bc0781402df1ee03dcc07b9b7b1e98154f5002a29e2088fdc5a0f981f36fd32788e948a2156982adf31607f82ba64f1490eb0df23fe31ce82e150df7c02005ccbec57b98bed3c4af6f96fcb))))
(br 66
(br 126
(k 6 8 0xd22e208d396061605f0a0e8768d95a1f1279801df6737c7b158bb4e030ade0582d4d2f05c56a7018739)
(br 176
(k 6 9 0x144044262f1752d04474a41b87427b996ba90a3fa08c4e67c089fd90416006140d09c387f6624139c7)
(br 216
(k 7 10 0x1c864d39c8fe7b244b40a1e07f9348b11c7cc2ea24488a780822b935d1c1f32ae24242d2509e3a1a52278292d0f0b6c4210f49cbf40f05cbf54265a7928292fd0d03324429f27d4421075a24a4852261c1e241c737)
(k 7 14 0x488811648392f13541939a61ff6f36e1cb4c916b842fd0065af30e4a0d10e426e0a202f61e41dade0b45e29d6b9076863a70e521d605ed2d7f010725a0d6f00416889bc380f2d068dc7fc273f19f1445611c6f2203e43474a41e5a4942137039d))))
(br 176
(br 185
(k 5 7 0x18f4041ec0c525e02b4c56027235c4c3cbfcf8fadf6bae8844f9589a57292f75)
(k 7 14 0xbce4011105e720f9290a217248181739112fb0ac2201a2fd2e88be8dd5e52045f46e0f94f05da062602e92627f09a03490a444040a524229a5e04404066e73b618a7ac1e8789fc3fca503013491cbe9581214a4811c7a50120cdb09109bc888f254bf4bc42f0ed3a8043904e7de027a1f781f2ba8f091b2132eb38fe9f95013db3921371d))
(br 56
(k 7 10 0x6ae838426e008482d6a85a22024e3cb64290193f0800ec8ffb840b4041a3fe4f064b024093ee48844b0ed0240aa963004c6004c73aba3ea03a1a520ba123d4f04f11070f0101e5da064e0baead9370dca1910446e1f50f01c03d50fa85dab3488d38150eb28cbafe2fb2b012ff73)
(k 6 8 0xb40c1768bb48580383a1af6fa1b85d17d31358e0ea8d38ba56020b98e3f24d05d8e4d872f39)))))
(br 204
(br 84
(br 126
(k 7 12 0x17cb608405ca14e3e24f36d0043ad3f4729a4b4e5372f4728e8b8394e0eb17a868bdaba7793cd3f59c5f1f4146e179741e15bc4ef27982779697ba29face1796dcb0a1caacd46c728489fa6a7fe0b6f44907822b6f6078160053bf4c5672423e82c09015f87)
(br 176
(k 6 12 0x1f6f4341bbab94075f117c00848ed7c4442f108e52b3463d47f45b277ef85e21010852e2b09d51ca422b83bd8a84217884bb40c2f50bd53bc2f5c77f)
(k 7 11 0x6a021ed1394d327eb3819a22e806d34fd6742b78b90f01e1b8fc90811375f0387033e98fed3ac3c370af7c543ac1fd83705e91521c3e7cd10bd4e54998f4d9c0701c34e52e9bb78089b8780e1ce5277a1d7c4ec5b02c6eea17ce40500824bab62e45f11050dc05d40c1116c5c7213ac3fa9a14afd694e1e2338de825f6c77f3fd)))
(br 100
(br 102
(k 6 10 0x88079398e540c090441c03271f40e7fee617d8211f33d95a22ea32422fa08afadb1cff4a307a1a06c7881baf5a661b)
(br 60
(k 7 10 0x1ec5e8883fa69889d879a2688ff74ce507bd33b214ef0f6761d4ff4475c54210bd2d1b0b4ff4bb4a61caa7270ff02c53afad9febfb816751d84227a917a65da10ca87fb18181d0060188aeafad8690501c042f08575bc2f049ff878171de54b)
(k 6 9 0x370f88ff4a100746a14fd4b03c728ff45c0d424e1d8cc2f8881807422d89fa1e9668822660ad080f395fb42f2f10475cbed2dbb53cc0be4eb79d8785d1fd09e0e5f1103ad85)))
(br 68
(br 197
(k 7 15 0x233a7f64f70ff4de05444a60ab7fa79f482a6f4e93b470a0bf69d73a6a728029d259aaf582716e7c464c4f37497d8249fea984400c44de0eb4eb686c110aa5de803378073ada04e2c6d034b1767015d3d513e2a1ef03e5c443c40f00a2e063445c4eb45b035a2a30300cb6de0e422073a0e6743fc7488b2c5f51b45f63de6484cfd4e4ff42f9c702ab668ce93a1fe1b9f7f)
(br 175
(k 6 12 0xb60681802d109c02c19081b78ffc0368ce9a2030fe1501018f887f8de85569d826033f998f62547ccf62a030f73efe3601e0fae029087b6d018d80a0f16f4b)
(br 219
(k 7 11 0x50ac540631bf8035b0b46e27b6479d4131f68dcbf8f0b1af1e021b9ae021e0e06af600a8a586a1acb8982b7b0ff4f7960ac4c9119869cbfbe8130788da3dc01016f604d9ce46c376f2f903d1f63ef01e0787fbf883637490dc0f841b8db983fd3d3e82c00df924066ede9e60dcf4391bd40a370f019d21)
(br 241
(k 7 11 0x7b510e4f6c77f010f6ff22fa0b80c3e8fe8e422feea0cc4c67030027ea4900c0313397f210fbcda09ed9020043dec4b0dc4b013ef06a264b6d39210dc3d0d078017b4b1241c86f4bfbea684f36d1be174f9380f3ea79b7d6896ad853b)
(k 6 9 0x6e1e1eccc2e82b4858350f0102c7f390f6021e421e92c37008784eb2f12496dfdf4030f454370347f506017f7502e728ab68037b0bd682e013e80613ad853b)))))
(br 92
(br 260
(k 6 10 0x144b627a83e61168f4818060ace806023fd5eb0fec3ac4389ba71c0b8980c031a44dffc3444c2103df042062e9e2140d5eb4876c93ccd10eb004ec68899d206663fda1)
(br 146
(k 6 10 0x174eb2da1436a78b62ece10ab413c45b4279bd6bfb8be6d8501a694f13dfbc0090e98ff71ee6367030b6016715)
(k 7 12 0x1c3c05a24e5c85a37032104cb60b46f55f19d5c4c0d74130eb00fa256a1c01908ce269e609c29bce94e108289e0e038680796c4d3c2f9d9006429e66ee6428bec5b0dc0c079bb9f483ac1ba7ad097a68a8849d301cbc49de0613cdda2275a7600e84510184eb3713ad33)))
(br 260
(k 7 10 0x5d2d842063e210a79b68084c69e6ee75ade0781e1600d68020b7b03db90b8992ce40f03c5244b5b7d8716dca2893c57e030713a0ebd60bc3cba2eaf88177d15c9e0faa37c8fec443c40dc4df45107ad85)
(br 214
(k 6 8 0x5d09e60ef617b7a41f8f4d182f130ae9c7987b1c838010f01c5e26face02a3a0f2d31813672fd888789a2031eda23fd13ad)
(br 60
(br 62
(k 4 5 0x10616262e8497b370497b4ef010f)
(br 80
(k 5 7 0x54e5031b42a26098547cc688ac262e29390d28f72fb23dd3c4016f97b)
(k 7 11 0xbd2b225162a16dca3a2e03c8427bd82604c84bdb2de67ee05ce468826de60ab490bd9f7c7b83e601ea80f6f97b6302b7a728546d00c145b1d1f3026727ea2e04d741e03cfbc7ef1ee6883d8ca40b0d802693f52f4694f3277afaa4f485d6f316c152fd0022b1df3a0dc3c06b6a540c7c403254553bc054fbdee3dcd163d3)))
(k 7 10 0x23e40b2f9042063fe3e204cfdc0eb9104c1edfe144e63e53cc0f930424f30881310a79c79a597d81bb98780c113bef66e0596cff44eb4008dc3c160782dec279b68b90b89d69c8b62482cb626004dc3df40ed04c169f4f30955d1117542ad391f15f87))))))))
(br 212
(br 84
(br 176
(k 7 10 0xf89fd0e008967f9f6ef0fa391f9648390195213442127e97c9a25fa1d4fbcfbbe2b80d5e43869a2a37aba39405ca9a21a92420bfc449225c7978962fb16cfbb63e96c74bd2f6e8ae87682e2f0b62b3e0bc54067600806ba3245abda5ecfb225a1cfe1b84ef3ef396fc3449c9210feea7d2f1ff)
(br 126
(br 187
(k 6 9 0x1255c4485c7fd7c0f1c8041737c97a80705876e9af681f94ef11e23e20fca778ff81e2e9fb8ba7de07ec80e1dabdbd20be784d10788ff8fa811cbef43d1b809c889010f87)
(k 7 12 0x7bf59525edd508e020503c28030e0111fd7d5b008021e4283b0f3edde10e7a72068f5f4169788ce87454703c1cbc1ffcfbc7ff0fcc482e293d673942d010281d5e60fca8c28014fb79c390a7e208abda765297c2485d5cbe9fa004ae8abdace0fbf843d1f797c8fa9b70e1da0de140d17ec38293917afa5f5b67d95d))
(k 7 11 0x2b8fbcfba224c3fe1e2eef9b82a394ac063fa0a80ef43403c043b42717b92a9fa075b38bd0d075a7fa47fdb402c5c5b1b808f4540b2da940b170dc04392d9e82e9b8081c90c49e829d9a58f705f7b2c6060bab4110f116c41012fb052df64fdc77f3fd)))
(br 92
(br 60
(k 6 9 0x3d30dc372fb9d09e2208878541a0fc80d031b206ba3a89a79bb9815d30eb0dcb6630750121178ff8b72617d6c5403a3dca75f7318b8db754f133fd)
(k 7 13 0x2ac721c0743cdc0b3fd7f7a104f451d8dda21b88878b14f0286e3f217f89e0a0b8047e57422a785a3f24e0de1d8c2e998fa81837df07b1c0d368b67fafee13cde1c1f9278fa8981e3683ea662384411853fd033447fa267e22881a3302d0a7fa26068d90b3fd0393ad))
(br 100
(br 60
(k 7 10 0xc344937053b657d29fe8763fd6301e422f0e5171d01aea580308806c67fa00a1e9a1f94b410542ed030d8060f3b09e060554e1e033b7f70a32e87a680a02878fc8d1210d29de0281c3b5753d2f4c57854ec0f0aa587586e518f88034f3fa3dcff4e5078bd2c0797b89c4a818f884ee60a916067fa2779525e97a607a7fa127a49e2a2764b0eb1ff)
(k 6 12 0x25943d22e8dde9e63fd4293e699d84e7f3fd1fcce744b1924503815740335544844e76258fa273247a427625b76a798e94f6380d9d337f73ad))
(br 72
(k 7 11 0x3a2e068bf69de9e2585404098b946b40b008021faa0b806a40ab7d6c02005f43c44008baa4172789be47cc1322c00aa62cfbc0131ca8ae9b380f5fb054260a81ece0bafd888a35ade604c7e4bb530a3440f271ff03c0f5d731f5)
(br 48
(br 240
(k 6 10 0x64b0062e07948c6a3aaaf05d8ed6f33681317af11a5a24f80835cd3c4b0f4ff5fdc0f24a798579a227a73a4b85)
(k 7 12 0x11601a48cc088e54f17a85e663a962d8b6dfa6d031703c1f537e8bf6da064183c4ca468806f427998eaac0e808031f29d61241ad1e901e0a7f743a585e23eabaa22489aa30069ed500c474cbf652018b89e1f11fe97ec2e97fa15054455a89ca015742c5d2c1ca3a11174b9f93))
(br 60
(br 168
(k 7 12 0xa9ec0b728b89205b945fa415cb0922e0ff49c0f5d110a44915144062faa01c1a376f303da42eb799a52c9514406ba3e2f60187cc06a880def2c429b8bae60780c7c47fba6fee2581e425d0a2f615130eb)
(br 216
(k 7 13 0x8de8922a1703b5b22f0bcf4a40f983eac98901e7de920f4dc03162a1e85b1fa3f51703db22f0bcf4a41b8bcbf014700764113d8f94eb0bcd1151a3be831306e3a3f222c54f41fd0dc265b6fd09ffd2da071f60a4dc07d101a260983e6da0796098176d03d3007cc183ca44c3ac0f018fa8497b0145d2d740300803170f79242ab60a4dc15010fa3)
(k 7 11 0x12c348ac54bfc0eb2546c7fa9e61352ce5150dc3c95031f12a41bbf11d7c4c95069388e69aa6743fd2f45fafa5e270041a4a8d8727fa0583d2c861c7b0343b40d130041a4e4b07472113fd1921e0ed086547c5bf40543cdc5e688683795649a21b3a3fd2f7)))
(k 6 8 0x214f81e96578ba4b0f8709cba038885d4b51b4dee141081e9e6962f4160f4b872fb2bc059fe92c7f44f5df1ec224b0fa1)))))))
(br 220
(br 84
(br 126
(k 6 12 0x786c1c0f0e4d514816b894548b97e881bd85344d43e81e1407051f78faae9ca3d05d3f4bda078e4d4729a8d8d18f71f5210ed01e5b1d03cb7b70e06e070f2ded82e0eb1dd9)
(k 7 11 0x370dc3da2394d1672743818af0d364dc0193e885d1f56c9a2032700c4ef6c9bc3aff81f500c1e4e277c3b4b44fd42e8faa1469018361d7c4ec0891f725b248a891271ae9de5f66717abf81c90c384517d917491a52714bb31ee067fa579af1ee2fb07dfb65fe1ae1201ae8fc8fa5ebe23e8fa37214ef344e5c71a25b17ee3a7793a14108a9fc47c8958c921d10ba211f5030ed1b))
(k 5 9 0x4481c820d4ff6841d8cc1e7eda19300d26018540b2785c138dd6c168f7036fb3fd67))
(br 216
(k 7 12 0xcd42509383fd410116341a78234e1fe09e4ebf600d340700e253c3fc376a799d6bf868888380e960d807ad0ff7f850a917faebe854ae97f9082a015747d09176a47dc9174852c3b47d1f48fb6b9741c3fc2e83b4cec9c0503cf43ee983acec472ff97dc09649747a7de5301e0e757d7ff01e96031f911c0f935cba5da2eabac3d6bc7f9f794d7fc757d4f6367)
(k 6 8 0x48479fb4f6b181f5331fe9384e2f8bdc4e4ef8505b5ff324bba2361da2386e5ee0ed0350a3ff271ff67)))))))
(br 146
(br 100
(br 102
(br 182
(k 6 9 0xae5ed0551caf33ae94a07aa941983d700d5e675d7315ec541006e6afad0c41157d6bfa8f8e6d303d41e87a83bd3c11d37f51350413f4c54d303676f)
(k 7 12 0x474c1c115f790057501464750cb7b9810ba86bc812044d7150ef065cd1c0c8a8ea23a70b0611e3e682458098309e7b190882b9d689101e9b38e25f3e9920e73188f85a831fd4c4573f1208b62d82c0d9dbc1507a833224880d3ff6a80622beb60391e5f505494421a1b757927))
(br 126
(k 6 8 0xd942c183d0e87793f51428d281402b19e85d580dd900b56069a51c055f6307c510240c3bc7337a7e8d925464035d0ef67455b)
(br 99
(k 7 11 0x58175b05968b621049b83d3ed24849d57f90f40205a920c1d1e87fdbcf2a67d607591649d306e3a3e62dd49d81da32093bc1917fab60b6318c6c1983d7019830ef451103d42f78447cca2067a47f7145f6224fec170fb5274d9c170b67692114113d893fba311fb247a28145b3d0eb31)
(k 7 13 0xa094f064744f13d9d446217d6c4faf13a79c505ef7b04a789f8ac60853e0c34010581f3050bf712bde3f5224fb53c7f4365129eea2f8895f2717d156c444f2d83701a5a2f75bd94eb0a6e237af0f4020b4477eb0b47cd4c1fe9e27858fe88917b8bdd444b19b26f45112be2f7275b116715e5206817d503d6047f402d397c456c110b3103))))
(br 92
(br 111
(br 60
(k 7 11 0x165b272942db99ea4c5b2f70e87173db4536c07c8f985cdb0b6fb0162e830600d2701210392663310dc2dd38ba0bc895038849c00f48afa607203424f01c8e8ef1f9730ba9f268a05a9d6a373630162e2381f3b62d1e40bdb0a695a53c4701836f)
(br 214
(k 6 8 0x831f3c82d208ba9eade177a47e4c23b18db839309c0523b989e02c1c5e4c7c02c981306f35a16c7c179c96c9c5f6331)
(br 32
(br 196
(k 7 9 0xda31086b46902d4e0f8af82888e2470fd45fa1fab4d28314505171e4796d07ea2f5a9e08ee68a3108fcf26bfa139e4279301c5b73a100411171fa8ae3e60fd45cb90feefa7d6857450b62e119331c5)
(k 7 12 0x752dd08b72616c9cc40f98840b27c50b44713c1802084b43d694f11c7e5145707ad28a7e21e87ea0feefa7c9d685b2713bd4e1f92ba298b785b2d16c34d28b65b4e004b40503d28893801d98379))
(k 7 13 0xea008f83fb630fbc827208f841277903e7f63844f2fbd91bd153d64db41f32f8ea01a10cc3f51703d456916efa780195318ae34a7a29f883f501f29ffbe9f2636dc4018904c34aeedb7a803b216c03421c48e2e07aef81fddf7ef37da7b98476fa7c98f80217b97d6c170b79ad16c1385145e10fb7d8de634f5a101f2520b08e3eb69fe5731))))
(br 99
(k 7 10 0x3708e3f23e6290b06f2065969e11c15448504f0a42bc82ca8455b3d9300a83228c8471f91f00ec61f17afa5e495028b67a2783e0a95364de7bd327420b60aa205857455b3d07a42070131f94ff02c32be82f20665457851453c23c183f28a022282c2622ad9eb7b382e08faa2e0a59c1d63ab6af31)
(br 117
(br 60
(k 5 8 0x1e82b6fb0daea2b6f4f00d8349df96c5b2fcb682f2106da9d65b18d0693476f17)
(k 7 12 0x1d7902eba16eacf64ca50282e3a34927567bd207ea2e8205f91f9538f984e45a1e909c3fbc542a78f8055b6281a4f83796d022a39bee845cd30ba78a51727845173de90d25a27229f882e27a88f64c24c9823b6b988e2388ea23891c75cc5c7e4015d51c055b00573498b8015cdb45d3f1423815cc0583c9c2ae8f8f60ea3f49d65b1779ad))
(k 2 3 0x4fb951))))
(br 84
(br 196
(k 7 12 0xb8c8a4038b8bd4705cbe0ba68d8044769392da58238c8690509c056c745ef482df48882820e997a8b7d223c380ef91e0b11c7fe03fb0e013bd511cb622322e2a02cb62e05817695b1116c2937010307d62a238fac063fa07a8af009394b7d81f5afc912022a9fa2d86417d88d3abcc9089ca095e79ad7f)
(br 204
(k 7 14 0x2141081ec80e044640e32465d45417c3c57ec5b2f507e4bf8afe2d8180e00465d4963a81ec8d89147dc867d331505242f72fad872750231e14ebf61a7372056c917da08d2c9d3390a4beb225692682ea9217c3415292b4456dfc124845e72348bdcbeb63a8581938b62dbdaf45b05c170575150eab60b0363)
(br 212
(br 102
(k 7 10 0x6c2f52bd9c1c97aab48f23cbd59c2f5569260e47dcbd59dffd34649c8fc852ae8a1c9925b17dc42b2f8b6cf265a17a95ece1ea687a3f28a0ce3ff4e1f5a6842be388f55ebae29d7e212957c3406540b0032a5ef5b5727)
(k 7 11 0x2286c695e91c0d63021172f1b392da585b1d0eba7be2f464b611c66140d064b60b47871725419d90f64d1edffc64573745138082280c896cf4540b2d8162386d6c44349c8ae2ea3ad9e872294e4b6362281a725b270103))
(k 7 11 0x913d5780f64366a825b8978327bb611e677fbf2445e6949c905f119058d87f19931eeb9ae578487a43ce2587a2a0b8f40f65145f8c90e05244b67a2a1c8ac2208c88723f1c529cbec07f644561f694e9b385b150b7ae16c7dc2434bd5fc25e9c520a073651439210327))))
(br 76
(br 196
(k 7 11 0x1b6280e34c5c6c428dc1b680ec501c5b1b6d1501d2c238750e0e8a4951502ee21151c5a10849a2da58171ed3c7e52a2adb260b8dc4f5122c1477c331d4f08bd8a44738802877a3a4d44711b41f21de28c647e47434e2a1402a28779e489935d1713022098e8b80e01514bad)
(br 204
(k 7 11 0x3e611970727a55ae444a40dc74198ed69b53c5b117b014166907a1edf8c908d91b2fc921afa5f93ac1c5c42c187b1905b1a58a23d01b8ebad7d8fb80a3a804b63a16c44f4fbc013a8de0675c3f2517f1b91061f88378b4ebd919bf06d6db4493d97e2241c880a01058ddd4275b9515)
(br 72
(k 5 8 0xf4a42f35ca40daeba8b63a2eaf2f52c4ae29bec015487ccbd413fc46545b3dd315)
(br 60
(k 7 11 0xafb87c75c00afbec8274a3884d8c04d3bd7e1f145054238e8d27a26c70e0d2268e03e44d741528a54172889b1a160cd90830d13271ff03d0bec5eaa207c8e8b847171ea0ca44c065a6da2d8e9445c514f069455b3d1593)
(k 7 12 0x2fc64160450e320b170753c5b3d1511641152597d84904ca2fde2489e2edf68a0a8a2678a0344c16af87a109ea20b844071f8a4d452c751d4b485830a403eb83d6d6917450d23496b184f1eb4a29f881120cbfd1fa3a05d75ec3d290b94f79fa924b9a1084bfc5c334f519313ad)))))
(br 68
(br 204
(br 197
(k 6 10 0x2681cb801a90323d02d5b7c445404833270600a367206eea09832f985196019fe69f542217fc7bc011d4565e25b0340cfd42bc739277f)
(br 87
(k 6 9 0x1a2e0a9e906937f01a2e3d16c72fe6c82fd2ad0559cfedfedea07e6ad220123f2263dd5858047f02484e41434b7c5c062d8b72a2a0d86e0b937f75)
(br 65
(k 7 10 0x68b92c0bb699c0c0fe8441401c1f382481e9842f60fe80ce4224efe0420717130b62e060bf43e368301b07ce1d5aa3e67b092bfec739277f1f900e2e01c5d2c9301c562f58ad7de14693a8049dfc5b032ff)
(k 7 10 0x41c9093848eb263f8320e7507a2a03025fc9c03d91b0832f7b68b8016d1e8a802061d5a63683013193ec1f38215f50b442ea05277f0541591106261503e26153eb054a2962e0a9fe3c7f37e91f9))))
(br 168
(k 6 9 0x63946b4220fd4a21f580d344d9dad02a325b6d1700fe93b4ad80a0469c157f77507f41c41bfb9381717e44144769e7197f)
(k 7 10 0x16c5415350e24e0fba28bb680e415749c0fc87c41c8e57aea2bf8017b00503c518e145c7503e414392e97c80e57017395e8afe3d80624544063f242a68b8d74500ac92722af5bfb98131f92f95eae0184d1db209a02f67f0269fe4d2b8264d7f517450054d17630efad)))
(k 0 0 0x0))))))
(br 194
(br 111
(br 196
(br 168
(k 7 13 0x4f13dbd624d12102a17760599813f3c2a16e5e902dca089cb9edea21ad016227f6daa62f87ea3fa11046ecd10869d96fe3f998110f00e2e16e56d4101c42039a24202eec1f3d23f20282a5f16f01e14951097faf8420843c555c5302c440b2d8b8afcada625581a62729cc220d6d0e2e605888ae055d89b7a8e52b16c177605b94c454e5213b)
(br 180
(br 84
(k 6 9 0x37681c51cb7a578a9ca52176d17d4e72d7842b6d393be057ec1cb122a72949ca2f8a5ea09dfab126d2f7)
(br 132
(k 6 8 0x85cfe1f533ad01f22601cbc3c14a78df09a7c287d42c3fc0787f82e058fad080e07bf82e51c56dcb)
(br 92
(k 7 12 0x31a8e240093e249f6058add80701cbe4c6cb51956696f58901fde90be11149eecb15a11471237dd24fb2ae242e84cc2785714bd602abd78a820ae2f462782822c5e8ce705c542d75d68e7294be7844f2ff01afee3ee72c18be1c5a514690773e96d)
(k 7 10 0x1120b87c815f1454042ba442a0a3169cfd45db402e581f34e578980701179c88b4d0badbf849395e8162b7613c331ef51946deb122f93c3e46287c81fe2a1ba118a4887fad81f2150f7f00b89e922c16821bbb3f))))
(br 171
(k 5 10 0x25564422c886ecb54a5d9784c0f97105a2f05b76a7015f5b)
(k 7 12 0x1fd0074ef6f51107c8050fa858e2b62bdc6f42fad808af712b82205d7683879881e1500abd6405a976c038781e162af20380eda3fe80bb6136f507c8bd228155f20e07cb8b980a03888d226f20d8056f50dd08be710386c44e5af310260a0157acae85f1b00ef20daca778be6f5039c5cc03b77c2c540287f0fa579132f))))
(br 176
(br 180
(k 7 11 0x5bfa1405b88012db9b7d85faa515dc6441585dc4747087fb4ce76d2f4bb7459c05bf58b722d10e3223372871dbe76d1ccfd61c96e44748015f4f739337f1fada376822ed04a10ff3a4d11165da1f773d30052ed733c87fb39f80e1ff07dde4728ea44d197e131)
(k 7 11 0x3ad10879c715288457b88eb4438af886447dc68a474c72aecbb43ee729a64f342b8af5b99f9222fb0bed221be47de7acbd40bd30e22fbdb0e9fd82fd05a487ae20cc2d76740e76c3afe17e85faffcefea17e962e21fdc6ec7fd6419b4494e5210242fd477810b7a97fa7c80d2849528082c27e98afe8420b72b38d125108174affce05817b61dbb79))
(br 86
(br 132
(k 6 8 0xf90521e1d9c83e4572f81c2c940f91c4712fd0385d481769f2c2f115a9d0476720a45a055719efe7b070f01)
(br 100
(k 7 10 0xf205e784fd1cdce088853f7a5e4e96c83e73e84069281f2a07b1da2ed7f01ca78ae616c340f168140d573f16f34c02a557dca5e23f7a54e513c47a41fd7fd7790aec53a44f4f12f915e8e25b20f9cfad)
(br 76
(k 5 9 0x7f45c05f155c5b0d035cc02ea93c69a9a5714fc4d1936fad)
(k 7 10 0x1a2e76f4993e23fd93ed471e2518f7e79d228e249f668b179c6947887b1f5a75fd0a7290445e8fa73e842ff02e1a9e57034573141c0105790b40a27ab9f89a326de2ad7f400bd93e249f61cfaa4fe96dcfad3a4e91700179e90fd4051fae780a1faf4bc8bd68220697884c01170364c2503e5521602db41f2260bd3ec016d39cf7f41))))
(br 76
(br 132
(k 5 8 0x49c83c15cb6a42c0387806d2968e60e096d0240f9d9501)
(br 212
(k 7 13 0x16adb445b05926a105adea6a8ea7ea1d756fbcae7ad939486b54c17eeb5be40ac9d78815410f9f483e64145dd817ceda0597ab72b520394a0f2d8294a0506821530b9341c2b838b60f05790ae5a0531514fc6b45b07cd4e0f1140fa603dbe72db41082bc80a3fece2b82105e73101)
(br 204
(k 7 11 0x37dec3f5044145ce524cea5f55ff278b682b76479801a707b957ac02c145eb4df53dde2821728fb816feebb01c420fea8408d18420b5aa60a83e31e6a103c078388d6cae292a01e543fc210fb8432ba6ce7e1cb941a326422e928161680f384abe2da03cf40b00af8caaff80ad11b27a7283928341506af881601e73f531)
(k 5 7 0x1ffd3672845b07d682203ddc299dccd1518bec0fa120811a96883421e731e1))))
(br 56
(br 132
(k 6 9 0x7bf85d7eb0f6440f1d00f01418ff80195255fde4b47c44d0053c256fd07a023ee03c04bb4010794402404b4a5b5cc290483e4163de7)
(k 7 11 0x923f57f568e52b0dbbe2a7f6719c0700ace5dae61087dc01d8c5b05672ed03c632b96cabc9f81602eec1c29e501c3ee1493ec2d83f2c54bb45b13c95520380b6b980b00af8afcbce09b4efe36944176dd802da2a29db5fdcc0b0b61a015f17bf3a0802b3a84bb416b483ce21f700acea12ed733fcf))
(br 66
(br 132
(k 6 9 0x955202475221443fb659484968f881f38b0b94a17b883ca5048bcb72c2fb2a4742fd2d3fb03c2d7b05a2f391741730021207c868120b3de7)
(br 84
(k 7 11 0x11f684a1f711728b64eb394545f11670bdc430e0fc9caae7290a3e4088bd1e281ad148f08ae0395c0457a90b65a1ade014841ef499b60a0782c0b728b8161080efa071407b945402c957c459de4069680234ba8841421576f0142d3a8081257e5cfe7)
(br 180
(br 68
(k 5 7 0x12215d76cfca488b4017505cbdf9c5b548444d7f16c722e3480e720f0173)
(k 7 11 0xf6905cbc07bce69c1e0205abe02e5e709e0f690142e5e0883c040b72ce802e5e7ad04f73c52f5e58010fc8529f12088f982f72500d38e56f946244f17e70b60380b99ca5ebe715cd1005cdce9f5a0788abb013979fa54c14eec1c0addf28718b0054ca53883e69f6fee0957c7ddcc5729d16be3497bf3e981d148154fd37cc594e4f510a74fd37cc589ea31f38aa3cb67))
(br 68
(k 7 11 0x147c5ce1528ab6e6ce17c02afb3b981b26de03c441308bd8a73f5172ac954ff03d5c540885c025ae505f255b07805cc0b014079fa4df4b82d4ff2b8a81605828fd45f1407f69cac9a02813a73f5177f79)
(k 7 10 0x1a21ff398e7e9394092ff05dbe9e0743d5eb472814572d211a29e0aab83b3bc8737381a733950a05e793e90b40a871a53a3fe06c98450281c05cd9c1686811a1278295c050152b3a7e206c984f13c44070f0173ad6f)))))
(br 206
(k 7 10 0x21008e342084fcb29e125a47e40b00ab87e06acb7e8166f319f3c2bb799bf5653dc2f708412af99e5eeb6d215e881e2b815bc57084240aaf88415e404f284f5702aa1569ff9a20f57835fcf0153)
(br 92
(br 54
(k 6 9 0x1dc272b79122ae8e9dbe4114f405a2e16fb14e519fd947d20781e7f73a7ebd637c9ca02f49be405279be53e5e405277a8dbeb42e8481d52d10340e9de2242baa5efa3cf)
(k 7 10 0xa4a1e808b61a074053fc06dca241f3275c0a781a28c0444d11303442111a44dbae9cd32fc9241f34ff5383e60a625750a9e092ea9fea74103adf607905e4d13cc99a227c49561d15cfe9bb00401127a47e42e57e4051780af2cfe93f524af802d903d48401894fad))
(k 5 8 0x2d008034252879411ff48d3423f20087a3492834fc00e585aa13fb594f04a0d596fd)))))))))
(br 141
(br 75
(k 7 10 0x288010ff0f7f1144bc59c151422b720a82adb76a60f60e00ea87d5bca104eb47cecaf0857b415b915dc2cfbb2b457c52b58b723e5e91e47e2aedfc21151b0022a76622f43caf07f8ed447b7f01a09010340f50721153f)
(k 7 12 0x14d5a67b68762e8f5fc47b2bee57a5e2189f8a63b33eec3bad2bcc57f7a407144047d42f6ec3c98b3f9db4cf1f87f815895e9db384f054a12ff27bd8387b7f07b0704ef8a8086204b5c1afe5daf3f500401278ec342bcc5fc0f913572908f6c8a9f47f5701051d77b35c27eb83f2d9019f0763e697df15070c40e71af5f5))
(br 151
(br 132
(br 129
(k 6 8 0x2442b0aa44b4152c4a4155c2d10816aeb980ed52e48f8286cd3bd854947f0aae57e3fcf07)
(br 125
(k 7 12 0x6c9762249011b16c87687e7246c8768a37ea51452654bb268382f495389529192529b76121ecc45dafc929b2a1342b111712462f6ba248a52b14a56bb4ff2ede57c114f294275b68cde43a20974469c0e9765ada188d996669afe1a168b91106d245e22946d3bf4c11639442d29bb2940e09a73d)
(k 7 10 0x168a511168264406cba222d5106d2403524c424878a8c8be92a05014d5211aa22be360a9aea20eaf152050457c6c1d0a76c490f4a57c241705624d75107ab190ba1a91244242d4a823227a194f)))
(br 135
(k 0 0 0x0)
(br 99
(br 180
(k 6 9 0xc82d5b2b8e6122556d1e0f87e4d595191b5f0651e0bec945eab987c3c1c0f0676d5b5ef03e2c1f4f45)
(br 196
(k 6 8 0x1f8380b6ed7d6c9fa1a15cd51b01ea60abe211761e0ef232464070f16c1e9f62ff8eb0e2fad8ae070f3b31)
(k 7 12 0x4fd13ec3de07147a676ce14c0ed2d8880d8149405a5113f01457048179c976a8d946d53b315f1aa3202466441e4204a7ad7194781fe208c4e6da12814ec3c1de41f90a68a7a02f38b616c1ecea625464050387b9cc5b4070e68a073d0c4055f22ad8ae070f3b6f)))
(br 102
(br 84
(k 6 9 0x4be9bd9e0721a420fc82b028681d7caf8a3e1d76c3a2e4921e2119100ef39e6483fa5e294e4322b148681ffa3111f1b)
(br 100
(k 5 8 0x23dd42486c88c923c4f752d86bc8320fcf330f6b60f1e40ffcf134494fad7511)
(k 7 14 0x19264847a6af586b98bf0483e36728f024af220de1b1e246fc3c1c8f07c3d14490b4d2070d9c8371e0b8456dd73c06c9705170da0f3f563959c99e118f0fd4bea2d93ec360b2229e44158cc240f11b397d0b90f7f107d761da0e0785f0f139210b639690beabe47b4828b1510729c336dca89b6236eaf21c82e9d61c958da52a751de360486d146d07cf67)))
(k 7 11 0xa51353e3f9e13463924209ee631453d33c926783c4a4379d821c9678f98852ab15ddab80882b9891c931c3c4226cab85f1113c33518b3d92bc805330853fc913d5cedbc053d935b6028881da529fe48f97227a5efc333fcf07)))))
(br 176
(br 91
(br 196
(k 6 9 0x1ae70477db4851c44f197f0ff21d8a1cdd8becec7f1fd0419059dbc8197f1fd073c0be285fb0e0c8aabc7d37c640d0a5e70d7d397f31)
(k 7 10 0x555e0c8322aaf91011757d15efee215efee204ce5f6448f045d40f9711a60287fc778c8e80f1171221fefe66b204c7f757d11deb23102a6322321fd642de419e2a1419089229e05bf87f822098b8199104c7266fe822ba140f90c8e81f3b6ce57819917f31cf))
(br 101
(br 132
(k 7 14 0x1f41f21f45e7de0f6ac0a04ceb3d7475710bc677f1fdcd9e1d4f4626b825fc7fdbec7507c9fbed811ab178b117ec778c83e47483124e45eaf2e4bd47d5787fc88163f8febf3ce0a834bb065785db12fdf1f314af7f1d8513f8a7e83d514f50f133)
(k 6 10 0xa200abe32621cd142f5339342f515eaf8a9de24424af6b8fdebf2095fba3317f03a2d8bd644210edd5e4c4228329f602c44ecc47c19228195f2298e78a85fcf13))
(k 5 7 0x2601f3dfc760339efe7e0823b17130327a224791e39417f59)))
(br 171
(br 86
(k 7 12 0x9e51294320cdf8329d60b75c12b64124c0e8bd683c4ec4c930641f39e1245e721e8bc526b6f2064b67f50f8b62da691ebe4fda7ce85f9d4fd731123d5b790673cfdfc2fcd5723a1706d7b3501f29d649175d1e9ae1edc81987174d064750c9e888320bc32eaaf290745e25534663c493d84dbf02525f4092f397f59)
(br 91
(k 6 9 0xa1fd31124e27b7f11e3a7f1304452170aed71f5130931f4118bf80a7f2f752540e05dd4b411015d51e4f15031a726babf82dd704f2f12f696c1898c8594faf)
(k 7 12 0x1f4a606ab2fe9e07c9f4a6be3f8ea5b57af80f9131e862597f57e717c47f5f914c7f06bd00f9317f0c41f53f876d7aaf426d69fe0f4c7c07c9cc17d3658bdd9c1916c554c0c8a98922048e84d0f8c96acb68af17be783ea2f134641f2b20af674d593f0ff02d751917d6c751783a2d19590645a09133b)))
(br 26
(k 6 8 0x7abc691303d5e1e898ff8220f0f43d1ff1507c4cecaf3f8443d154f15e579f88266657b48482f13715f01e21e22d780f5f228b65ee2a03e57c8a7d1357)
(br 58
(k 6 12 0x693d730f43e3ce03cd2e73de0554cb2316d1725313330f4bfc0f5787a274e2bc2f4a9f88bad2099984af82f0f0f44c3d153b2bcaf312bdfc07af914752f7152bc450f1357)
(k 7 11 0x7f0784d5e01484d24a83dc495349e8ff95e112bccefe1e8aa781e2110787a2a0f899d88a7f19e5ee2a3e89ab83cf4ab47d9e3c8f2cfe701fd23e62044fdc5ab203e45a2f7cf1f83ea7d0442abfe2b8f8b5643fc592881a87facb69982f112f43c438f89808bc988ae3e59153b6ff))))))))
(br 176
(br 84
(br 141
(k 6 7 0x35c0f9c91e4c97b1ec06ae2bf84f24a1258857aebd5d00f94fb07e4ae82f63c8199a1514434df0f9bd21)
(br 196
(br 200
(br 44
(k 6 10 0xfa0c80ca99a6690c7b812af91cfaba0e5aabe473e9788e7d001175ee9c28c95e03216fd039cd210b6963345d7a1f7d32f0542f5f73e82a4bbf164524b5ff191ff)
(k 7 9 0x547abc5203017190d34cbd2c5fb5080c2f550a585eba6df6368bec0c81404562a2d82c21cd033b12c5da117d8020cd499a0a5ea668163dc4b2fd81cb68097d8965fba10ecbd5bf436b4c546d29159422f54b1ff5eb))
(br 88
(k 4 5 0x3ac5ea111d22ada03aac6d1fd9c82f3fb5b4b)
(br 24
(k 7 13 0x2f54092a0a032da2a033c808560305666818b819cd110507275cd33454067b054641966908087785e80f3444031ecfecbf62fd97a7f7023352c065ea2e018fa477b07f62f51519018502229150fec0c0ae9a58fa806d37f)
(k 6 11 0x7ea06e10fbc020647fcbe064445b6f30a49610819ce683e4143bc6683e5749519074bc5d07c80617deca828158a80cbc2f51fd8c80c28fa3a82cfaba190322a03211f50722d818722b5eb417f))))
(br 119
(k 6 10 0x7d6699a05478a85ea117f1b4cd2f50459abf6028fec4fb17fcfee841f69d97a8aabc548e4bd41f697ab3bf9481f7351e131fab90cd595fb492b0028ecd03)
(br 75
(k 7 10 0x39449ec642fb111ec110eb508af0eb50ed9482da3b34bd46fb74d0818df190b62a221ca3cac0bb7f34b607a60e4a45b15334b606763db342906b1ef6fa014bc111faf4f6fab601dec0717c796c29ab194b)
(br 207
(k 7 11 0xfa2f4034975cd0afab2915e125d030b02c3da297852b2334adfc10e682c0ce41f416923e94ba8f6334adfc010305203215c99a56b2720525e962e81adb7d8173d9c8bd390bdd55e520a808ea7d334e4acfdc0aa487da0b9c8162266a4818cd392b2fb)
(k 6 10 0x2e5e839c8d72f5b084177557854041c909ae013a92a1f52bded3fcaf7fb055e82221048a9482a24854ec39016ac92478a9fc44111d4725bbd0448ecd1719a0b9549032fb))))))
(br 132
(br 111
(k 5 7 0x3f82c0202404165fa9204a22720f90ac1fd71ec142d743fef9d4020522615750b47)
(br 91
(k 7 11 0x98c89a13cd08b685fb13db4a42a66a9d5e6699a0272fe1fe07f9aa009d735b4172fb3b05f9b221fcbec760f1122397f0ff3304492026521c8445db41c9d575ff376c5d1d4a92f03e4eaba05d7402aeed90e68958ff05ea400ca9c844677b191d)
(br 101
(br 234
(k 6 9 0x72bde7f0f6428ef1d1f43de4aa55cc621910c666908e810d887fbfed82fd9d89e1ff76334bc0f95d7f1f)
(br 250
(k 7 12 0x992dec09909c8441bfc7dcfec4f10afd9d8221feda0223edb0ffbb1620a36aec7b019585003762457ec3c47d42f004742f00eda4448eb97c4f63907bb6916f904cd73f748b69fd80202a89b4089e9b76c011d0eb67)
(br 10
(k 6 9 0x4d6d07d6ec3fc1aa2e260b888191d4d6d3fb09a7f62fddd9d8026d3f8b141805d417ae9ced8ae3a9167)
(k 7 12 0x1b26301f2ba4207c8175c3d829ae0f987fb68134f537d9b5764fd0eb03e4193680a1d752638ef1d2ec0207c848ea393d05e1fefe07c8727a03e48411a90279baeda7f3f70feeadf62a5ae7f607c8fb48e07ce697a81f21d63bb61087f66bb768bd59c2f51f69fec855fb0f119baedb2217ecec010fa87f81f217414df6b97e6bf81c84405853fbcd6d1f))))
(k 7 11 0x2e720a8482e51278fe724217d89d67605e14152563bc3d4740a87a90e763e3f998c8177513e451c1503c44eb510a9d8fe669205d76720914e2e029c80b563202a45ec44028c81d191500a2e0ce322f1e028056d0eafc895be7b392f07a0519ab4b))))
(br 204
(br 100
(k 6 9 0x1f48967f61df420fa16ec7f17d8b6258c8e807221ec87447f17d874039100f443fc03728ab4b3fbe9a28902dcaf64306ce0a9a2fe729f45b054b5eb)
(br 76
(k 6 9 0x40b959ca05277948ea17ca647342913cac244c02909220cb3414071ef0119b2256d115084e743d08221fbb0bacd1d33645a210a1c5ead36f6703)
(k 7 14 0x192258e54b5eb064021e20e19a060b8ab692c14d081d394b5eb0970a1e2be3451dedda350a91d0f1854f5b5004018097d80600eaac42ed09d10543340454fe566681c886681c8807a239c0cbec12232022a4b02e26154eb344e54b5b0849606da0087eee3cc6d2441eafe0a7d5197f06d01153fc8958a200bfe8815e502a5af580cbf82a0322330f141)))
(br 72
(k 6 10 0x1f4528709e22b2f50af4ce62a1b762c6334ac030a6f18c0993cf6e14850547d57b4318fab7a7a800af8fa9fc7f9d7f312c9d657238151f54f51ffb5)
(br 60
(br 100
(br 212
(k 6 9 0xdfa298c3dd8b540597c8fa9083acd7319a243a60bec0c8f99eb00d56960bec45041d6559fc0623dec574e0c0bfa6240190ed9b6dd631c7f87d192e8322fbf0bd7d491688fbb64362d973)
(k 7 10 0xcd0507444fe3341a0b978e80b5ef0f417b60886476ad2c66ba9b65f61147f60be9ad8ea440c2bae806448a90e883f909f7832910876c146385344d10c9a2baff625806153fb278c480b211fcd1035ddb0ff0225f62440cbd4b3fb07fb1d4b0eb096668140c84d15dd37f32143aaec7f922109768fbc2e9097c9225d85b11b71f231c7d974078509739d))
(k 7 11 0x7421031fb9760562c2fa60eb6d08426d13ef00c030597b4861c6699a4d5d035ec0ccd6aaa4320cb552af62a5485f7aa27060197f4952100b1934c5f62397caf48454210301a2254e689c18ff8260300cb16cc7ca7587a0e97bcfbc0eb6d0980e3ec035d73))
(k 6 11 0x8a9b69107f8183dafa805ce061f68bc327b11d9adde2ff15f7c2e2ada12ca17b077764ba9096823fb9d3f73))))))
(br 184
(br 126
(k 7 15 0x22a8857e5170efb50e5570582a1e8845c140b028ae0c82d48ff8692e82b9b387be500a02dbc40b1e22e2f505f20a66239a40ae6de1fad0092ff0ef15c211a59c15bde4ec5eb0240a45ad4285fe02c3d14213e87d092ff7900b0f05422320adece7e08f69190905d0139022ba2e8f43bc34ae8150ff35e70f412018719050de0a098a85713030b59)
(br 196
(k 5 7 0x845eeaf523340c3f6f164597fe701606018068eb30e0ab5)
(br 216
(k 6 10 0x4700f840ba5f1470105d47010ef3b6f4508421b1228fa33a28bfc2e97f9d8ccfc224bc5620239db40d64240ec04fc8f523ec4f95d59e73341d8c8198cebc7d974343483d4695d3b016f05)
(br 206
(k 7 10 0x19a068201e06ce338160d3b6f930cc15ebacc7620285ed8d24703e45d0bdb10ebb52060af4f92f1588499a47050159104ae2b858e5572c52e1a331fc210300a087f213e9f802b2120c96466809081a917d0579)
(k 7 12 0x4145fe34c9f2ce20a1de406b459dbd4cb10bab6d41051212020b8a4956450ab4821de06db380a28779f85fef20a76c02b50ffc1ff2ffa9590ff1e5263fd6809012d49564cc17088210f475b7779a5a9642ced8192804c64ba0ade0ba0adece05ef1ee17bc77bcc38681ba2761e49f26f530256454ac87f9520056424cc05eecedf5237a28de59873b5f1)))))
(br 190
(br 126
(br 171
(k 5 6 0x3941f3c8c838e5b50fa9ee579090f6b61bd47a156f1905)
(k 7 11 0x3e96225066a4f43d87e5f5b0f4e5f437a38c86f3d0b0121604cf4439a060a378946f02896c4196b80a5d1287d28f63d9c82c3d878cca87fe27ce80b3ff595a89ef2120e568ad3f0135ab2bfa15a3e795fde902c7e0641405a96f005e69082bcb385283ca94a3d090de7a95050ef0420779031e7051f3569))
(br 111
(br 76
(k 6 10 0xf8fa85a848ed4a80ae71f11da61cc7e40a5e26db475c7d4028fb35a30b5a1d46f950423ea3f9a0f859880b8ed1bc0b9d9567)
(k 7 14 0x12682592fb07e9fb4201f37e668280f95d049f881dee64f5335e4fc2685ac86fe68b67b2fb6ed0227fa601affa6f2823793cccd058faa9d6998213340a0b3fb0ef3c8210ef085e5fd6a112baa24f50e6792502e54124e8140fb77b999af2427e0f8223f50f99f8fef2835a12aba210ef3cb38d27300ebdb6a790db2f8779e42ea4471f590ff))
(k 7 10 0x479fb8fcf20789b7cf6a04da4ec59165e45fb53307d46482b491c5fb51f0c4fe5a8fc3fc5a899d8098e505fc1f5a87f837b3899d9589314c823bad078898b51d4b6f28207f8099d0779e6b4fdfccc347f0f206daf387f25238f87f87f3f330423a0859c3e2a0d3bd1)))
(br 182
(br 164
(k 7 12 0x65f8a2150eb4fd2085f1e95d7e02d1310ad3fb010ff344ec15f44c41fe6a0518915e022e00a0877d685d010f10bdadde2f715c015ed1aae988fe0f1224821de1fe0043bcef9c313768513fa8b8c71d0bd5d6f100f5115b1c828b9fd807511a2cd0eb7899a0a2e763445d1ea5ef1a754071eafbafcd157310ef4b)
(br 212
(br 76
(k 6 11 0x3487402e682f9c05fa5a4ae5580f1203bd8fc47b1d0bea8e0c8395f6d74295cc3bea52c17ebb7ab61e81ce410b9832620f1150d36d731d47291ad042726206022fa8040357d1)
(k 7 13 0x3385fe68f40e570115f443483bc1eda7a415d367010f47b57d1e731295b217c4f62ebda34b54192eafa83ef5d5702ebfe0bdf82edf6d1085a53f410f387aba3f582abde3d9080af6b38ae1a2f6ae7f55ed0ef0f61c0849a0bab0a41d6d30f15c5d5ed0ef1a4bea2173673f4b))
(br 220
(k 7 11 0xd5a43c17c2acd67695481b440ced24a06d13b03cf60790864030151e2a478320a2e7a17dc3c0594af42e42ae22454211707294bee950a905213d084217ff071a25ed21570ef09eb420b9fd9aa594a73e68ec0ab48ec338ce623b69032553)
(k 7 10 0x1d8511d398febce4797edfc050f8b9c7f75a6d80e3a3483adccb147f3b382a76021259c0f76c05690eb38c4640bd081d090755c5f82b4d68ae2b8e8beed2ceb600e3a02b497f4e9ed6727b45083afa4013fb5ed310f4b))))
(br 168
(br 196
(k 7 11 0x152e7e94280a0d02e0a0b038701652d1d304c0b63eb42261a03ea5f75a0666368197f33152dba20359a6f053d8840bd68b6cd7f33034101dce1f7b9c3bd0a14816070e2483ea0547d494a5a3a66204c140175f919668289868108a83e88bb0b0110f6908734160a0299a426c886ec02ae805cd21311f5033b)
(k 5 8 0xc43100b9a6d859d8d2212503066de02b9cc402bc9bcec3412f388e216fd9))
(br 196
(k 7 12 0x4b01ae8173fb1311c03951283ef07cb7e88e0f98f70585334cd03689a20280adfa0282fe17c944a9c34abe07051a81a0af569c034a8145ee17ad02f15f0387f9fbfbc80a8281f4d1f22ff00380e99285d5f23815a54a8382b7e8ae528297b82d83d7dcaba0a8946403ac574d3f47d4390fbc295f92f556bf82e4fd3531)
(k 6 10 0x120be1de0217dd9a5b47c87786cab24429bd1c009883c401391c22f95f23adcaa585f64ab8a94f947e7))))))))))))
(br 162
(br 180
(br 151
(br 176
(br 214
(br 78
(k 6 9 0x251253c563f07e07022f516de60a83bc8b24cecae287e22dbcd2b8a5f97aa7782a0ab688e2d4f12f90627e2d19ade695610b4bc5b5f8ac74bf49a3)
(k 7 14 0x1a615e285b466203d3a1fe6f71a61e0ff670fd5e129e40cc401e9cbc086222f142b27a3d160ac9e3fa8b1b752279d3254bc25e612715043c42da5714c4416dd3073520eb7585aaf176afc85db726d03b9a570f103a790f131a37f))
(k 7 11 0x1763f219eede47f3685f61d00cb6ef9c186ec7e436988b776f206241d37f336ec159883b76dbce19af227bb09cccbe7145d8fc83fbb04baaa57f0fbbc85a355e466d88e82b2ed617f0fc4b77ce03cce1f7790e74a4e5f34617dc3f27e4b9a62fb3f17d63bde42c56c0c0fb9cd7f4a278e67f621e39cfe9392e00f2d6f31769f8b10f255f3e781))
(br 167
(k 7 12 0x3052223c78222d649c9929f10a5b33ba0b45d6f21293827c9c10852eb1ff9680bb4fcbad2d3ac15f990be2f14e9ccbfc5f2eb428bf0e97f8baf04bf10d927e4faa42884410fd2ce61f93b057c60a190ac14bc9b10f)
(br 182
(k 6 9 0x1c2da1ea313e5c205f73ff70b4e48970f1927e2e15f507e1ebee0abe7ce056a601dd8b1a523d51c7e417478ba5f072d34b620abe66e882cb1f8da9153030294d1b53d4cd33f0f8173)
(br 185
(br 206
(k 7 10 0xbf4cd2457fe1e425f70bf4beb92be616eff042fa9ff84f66e0df8d55f78547072488781de0307afb829a787afaaf98d214c3d7d4bb3fa94cfc41c9621e423f8821f3e6a90cf60f150efc11646ad18a8d55f56d8505)
(br 194
(k 4 6 0xbfa067f0ffd0c257300f2fd7305)
(k 7 11 0xc90fc4cc5f8778fc48e961759d8af203bd0e140181e57622f9ae8ba8e1b5fe6413ef8b625f21fc573eebe6f201ea6da5fa3c2b988e990db32fe5317dd7e1f74cbc8beabf6a94e4d1349fa7330a7fe2591eae603c3bc331f8a18ea12c3bf2c155373050542c6ecda050314c3f1432c3d9c036e83f152de405db72c49196b6dda33f5d8dabb43852eb)))
(br 179
(br 206
(k 7 13 0xd507793e5c202f6297cd0836220917032e1e1aa2e9758e48970f5f5f703c0fb10be1f2e2fc7afaaf999a4705fbaab1c9850627ee610c4a7027f03ccc9725eecfe668a61e663a4b873767f03bccd04319f0c4472c51f9b7607844970219aa20f3f1332fb2ec2f878579ade666976a7899200c3cac8f2682a82eabfa3c1)
(k 7 11 0x81790861099e69929a247347f00ccc3cac5db2d2c8627d90c473eb3d99a788eeb826baa4c965aed0c58e4a5c299a2956d2c5f5162d34ae60183c5f0ef0ac474f4b23d1fe479025da6f3cb29b985133238661e87822952cbb36a1c2975817ef0a19cc018fe745fe0a18ab2fd735f0ac5e23fc90bbc92fe9994ae67217ebe5d735b27))
(k 0 0 0x0))))))
(br 116
(br 202
(k 7 11 0x18a7c66648245a55946d21616b3418b485eef3816039a5ce5fa2f8dea5a288b4bfce14484be2d2eb0ef01f37618882317f5d97cb9c17cbc5760e5fe059761987782975f08cb9f00b9a27dcbeed23a97ae5bf826b4baaac05cd07cdd95613da41f24e6d87de5e20e0fbd5c5fac90905f59354842d9a0f905339d5d)
(br 214
(br 78
(k 7 11 0x2cdbd715d9b523349e167fe02ea4cd179697595e0ac4a9e164e39b846c168a67dadf5d016cd75a913c6c29858178aba96975b693a278d820afc9f78825631d32f517dcba09ea4fc405a0ed99a752d104414d2480f161ff89cfc449374ca83b607feea16cd2dd3066bf5d48285d6f8fdd475cd1796975a7881f2158923f2a70b0143637454c492224363a2d2bcda3)
(k 7 11 0x142a44c4b178a275743626e997a82f227355e560b436a92f491862e8c05b35d42d5d274ba5eb960826f92f549e9875cd57a4e8cc5fc511d49ea9a05a9e755d1ec2be6bad487517a303e4baf2c129783ed4100a2e23afc54faf34c411cfb55212975e297e25a3536d))
(br 194
(k 7 12 0x2fc03a5731ff858750b15d635e016cb7641d30ffd3a15f0a7899867e115f763a8fff2d3c5fc029d5577e7fd14c06bb3ed6fb68735f85d497619aedcc6c0b01e52af785826bf54d7ae8059899aecbb731ba3)
(br 206
(k 7 11 0x75cb1a4c43f03e5443f0540f9516f33f72995ecb76129aebea0b94d960957dae5e3726584aa61f5988181d03e4fac3eb2f102e6825510bbb6d0015b4baf34179624ab43680c54ca820a282167e082cd7507ca897d805cd0ea82165d7769e218996310b0cb334542e066204da54db42e5a457af85a081de93317f1d4710f907d656490bbba3)
(k 5 6 0x86ec3f336ec7e42fae6d4871af15e3f205cd5d5f3)))))
(br 176
(br 214
(k 7 12 0x5e6201f2cd051239a2e62da6e806dee1782d2cd307fb3803d3970cd08818a4142f07c8079a2e6302006293f158280e0f94fbb062525f962bf952b1aa4f151b4628b278818cd1745994b948ca82f0bd165e61e29e257a601f2c217ed958c23095b7430a0aedba309593916589aa7efb607cb0afcce805c5818172d6d95b75804a83b716060bf6c0f966b085e5a5629b9a37f)
(k 7 11 0xcd1f8fcbf9e40b03c5769e6682f380bade6563f2fe07cbc81f23695f769e0c5b4560bce033cda57909f7613d3c452f09cf4ccc9cbe71407c99a0bce07e671f7790160aa5272f9a30cd4779f94a1102ca49ccde70500cbee2703e79c314b84f1dfb607cd28b83cb3cb8cc7339d7ccd34f13f4f81))
(br 126
(br 133
(k 5 8 0x27df975560a22860dda04fd3cc9608172d64f385d6e75d05690144508a7e0a2e252f)
(k 7 13 0x9a175b042eb5d042c95f31968167c1e7050cd961ee04667e9e022a69487e694be0a0972d0a05392f22c2a2f0a5792eb42856ab5d0822f88818cf57ce0a175960179cbcc7e069e2fd5225094541c15018e41b49d6bf13c0ccd96ba26d24294a85252f01f7176d18bae76d31ab170b))
(br 121
(k 7 12 0x175d8db2ff1746a85d4c294605c293bf89e1041ff02bb3f03c45190a09460f15d87f9aa17f914842d8baed9db5fdcc9905a094f0eafe09557b6a51709d82018bf4fd3c2d9aba4c82fd3f85ed8ab22c0c2d9b4b526602eb03690b428ae691d4d3aa153b6d2c1217f02cbb3686d5f3812ec3f33c1694fe7)
(br 181
(k 7 10 0x1ce9939f6c73a08c4da18924078ba3851ce05b35b614058b56f6c5c5f34c86d4085ed857e701db6153c9905abe62eb13916172f73a503c0f2f1985ecd09c2c1c979d4b45c7528c6662fe0ab3473e28070299694f29)
(k 7 11 0x1399a81055021a54db42c4ee62142f9c277399845a0534be16cd02d9b4a221d4f227411464e660ea3f25f0b217340b669fb98cd07cc2f3bf82b39da4330a8132b6d91cd0da4d691b6d272ab0b17)))))))
(br 204
(br 178
(br 176
(br 100
(k 6 9 0xc53e7f0064b3997d9fccc189057cc9de1fd57cc00abc963b3ace0b24bc92fcec281d3fb0fed2f4233a080f1d018019d2fb4f14f381)
(br 84
(k 7 11 0x2e0bb6a14750565e0065b0ef6da328bd5d2663e21a87d615b4dedb4665f22bc2439211ec7b7ff4d02b09108f8ab83ab69af08da0f88bd5fc0f8d1c2bf9a086d1f12778069105a5e211f10063e24efbf3ed16c944fb019b466eb4213bd7e3fad97a81f1876d9f)
(br 76
(k 6 8 0x42819c8567ed2087815a0879a90a412bc826b02269bdc1e2008d6842f00a1db67c8703987030744c7acaf0f133)
(k 7 12 0x44a2cf0207a7cdd5092e047b0083a56133ab69a856128fa567215bd806010ace44d110d44d0300b031eb13a5f3034f72b6ff6d0579235c241580c1484217ed1f102175018ba56fee9de248ac2209256f622e9c5672fe20fc97f557ce8dfc0ddb3a732fb4f33341))))
(br 236
(br 173
(k 6 8 0xc9053746927b7725741e9fd6c7f158fe7e2490f127b4fd71086806d72f80634b6806669e0b606be3f7f25)
(k 7 12 0x2588401ee8957c5b1786633b48580b8301e7e69c95f711fae04fb10f217d0414fd890af807cf978837790a7c3ec7240419ae8fa3dd711eb6279ca4467921a05426764f01e1601019091e3304d875c9f09af928281987808b1013d01e0203c04019f0992af8ba3dd707))
(br 200
(k 7 10 0xc41a0bcf618cf968080616978ba1ee053e121a760b4043559003421960743020685a033e76e60f880103a101f12d01530040d0083cca3e202eb496808f899684c4cc0b05a029e0b4bcfb40097a80b2eb6d9f00416b21f680b9f2b314b)
(br 224
(k 6 9 0x1aa7ca37f0b412da049981284eb87f012d7305a3484eda581235198352d0245bb696620b5cc013353)
(br 185
(k 7 10 0x258da8ff730fc332b1f1214f878a6850305ea20be140c2f6e8b685031f9214130187e4be829f0f250bc062bcc5e1e018596d2c5b1f53cbc43f685e174ba31fccbe6db0a1a44f7b0ccac3c8503015d)
(k 7 11 0x1ffc3f24a0bd2cb1735da503f24a6ef16c16bbae2ac2c0411f15fb10f1621efa0200ce49f19878fb620bce45d07948592908281f8f897404210b00b5d00a58064f73a509e1e0300807b6cf84d7c2fa52507))))))
(br 184
(br 92
(k 7 11 0x87bb21c2ff0361e8cccb106aa40f4bdcd24a012ff0361db4257301401504178a51c29d81f14283ef427702128341600c0313c52c40189e2d187dc00d6e08299816079ec260141e3e20289a140c941adb3a42813c533014cec101614854f3813fd)
(br 100
(k 7 14 0x1d46c006c47fa0a0b101bb19e6833cda92ed425daf9ea87f30ed02f42671f1811b0a933246046d2400c16743601994cc05608bfc6e83c046eec0b1623e2c1d3355822ffa37f4121002077d1b04cc4105fec1a3337f10a0a4f30bec5b279d081e4b671b817b0421f760828bfcbb1b9f)
(br 68
(br 236
(k 7 10 0xda9707c4da66bb084aeb17f0217d2155cac4a12858697f3fd5f1d47fb10083e209c2e68ea160f9a900dae1fe8957c01b4806c2ba5d99a3fd00bf881c99e68f40c84a300e047dc01b0a445d7b850bed2cdc105)
(k 7 12 0x14651998ff4b1548810f88db0a0a7fa9e60be4a5ee1e8fa3ddd0096834c996b98ff4bfc750ce35810aeec48e2a04cc05eabf8982ffa317651bf959d57cc1c88fb0fd52b3a839b111f657aa0a6a80763b63e2421aa043505856026607c50b46fef617f8d96280af987f011f19f1b))
(br 132
(k 5 8 0x1624b2d0b12d1f1871bdcda27924d3134f822a14f87fdd8a31f7146c52f93b331b)
(br 260
(br 48
(k 6 11 0xbdd5e128784c17b8285a1aa26101405c163e25ee7b6f31ecbb469a781a0147c4945c4c010f3301417139f)
(br 0
(k 6 9 0x15c00a84bb41e4b5d1a60bed3e76ec6996b69a65199b64692ffa11327481a136bd94260a86ecdb6d9f)
(k 7 11 0x171a815a19f09e4204f1674351c83f3530e3571764008d82dd554ab97f8a31312cbde1583763a9f4020b016668aba93e03aa006eb9a2ff0ea270b520082dedb4317050a0a3db680a05a484f1b184144eec0e8b44c010840c1b13bb036a782cea597c80642dd8175b058bd05cd4b2f73347b4b02e82c3e681abc2f757ec83d572ffa11eb)))
(br 36
(k 7 10 0x6c0da49ee745ee1e16897cd1b02c362149204daf628c9e6c5509990b765ee06014e41e06a480b172f716c051687bda58f6810bed462783da30974c5eb407c45e8e84cc43e9867465184a1bd3610d29e32f763d8527b35158cd2d334bdc5b69176d13)
(k 7 14 0x87067420942eec3ee859d007a580674145a3e9b44087b38d8031b016060d87aea48a90b4347c45fe069fe9520963fd60cbb4976c21e9982ce84f812fc6d4fbb198d8986902c7c4758513b9746da0b53cd30213c041666f617f87c41f16080a173a2ac4cc5151b9f0ef)))))))
(br 168
(k 7 13 0x3069d4b4334844ba10fb8f59521de0a0ac24669f45c8405a10b4423ee6217414051686a985f5a90357e5a034b4a90682c0c7780a2d850a9579d3980b032980a761687fd2ddd084761ae63f9fe8156705f1405bb0420606b9bfd197c9394a094240905c876c21871f11cf769f27883f266aec0f6d7ccbb85d9)
(br 194
(br 202
(k 7 10 0x7ff522981e57310100216c041a0b8a36cafba2d868aed5034254682fe0483487808280281673b9d0d25a52884240d0a569278a64f9d97e87875415b01057319c2d8289e138a1881214c0c1e23105c5331922f10bf76c24cb02cb682310be82318eb057f3fd)
(br 250
(br 58
(br 102
(k 5 7 0x310020a084340f533a08b11dbb3f73002660141a664217dc14d521419d)
(k 7 12 0xf7f115671943615e587fa0153c506cd409162a50d0fc2fd1d01050020a02b3ce8221899c1fe563383bd27e377616574063d0363a90d5aff86501813d53b0f4a74e0a35412b13d210033fd050bf46e94fd40f0895a31174f914d5a1b0d50552884347fa1bc50ec3fd00824367ebfbd20f434bfa1b3533))
(k 6 11 0x3556d7dc01210ff4695f72a484240667eb61a3e808ca7f194ccff43e809082d868bb2f4f80b98b62099862fe7fb4a0a2aea453004a64204d4ceab94a13e944410ba83f26f53fa91b))
(k 7 12 0x128ea18aa40c3f01abc04140082801375d4ab8060db8a0619a7ca9802824b3a006020a2d8f61e62818bd0080fa466671945b27980f6dc5031eb5303c0127981a092b98e10081da1baa58ab9624a0fdec0fb93bcfc344efb1a51b)))
(br 214
(br 58
(k 6 9 0x3355c2e9ff241d6da46a45f07797cd62056ff1efaa5a5e0884a54959a83ea24925682fe123e8012b6d1060418c09f841b93509fa620b40f912b417f7b)
(br 250
(k 5 7 0x36ea43f1c97e3fa94f1044725fbd82600e769ef74a1a81d16899d8017b31a96d)
(br 234
(k 5 8 0x5495aba0809958bd506ec589621f72d276a43d8fbd2e9882312f581)
(k 7 12 0x2e04b0928f6eafe6129d47dc319705e7b1f737b83d696668449ace0127ee7ef024fedfccc4fc0ac3c2676316d0c4110bcc49a184bd62c248bf17aa05d2b9d5fa908e2a0bf8614fb1f8563f4f100aac4bc123e2fda00af53e4be78a07797cc010037a00a4979682609610e42f2f9e48ff7523afe63087e25a90fe5e01c99dbb))))
(br 250
(br 58
(k 6 8 0x16aa41201df9a0187e1f620200673620a425f8b43d9a804846f3174fd7f4a5fe0d40043bccce4b17b21000998778f66a5607b210ef333fa51f7)
(k 7 11 0x3b043220442e1de672d311ab687b2ec66093341f6272422c484b12fb9c8356d284da66f65a1b6427523efd040099eecfea4cd13eec5fe54afb84f2113c5f74abfe294bee5fe5abe69e21685fe421b25fe5aa59f0bb4a8ff6d813334f89f1509a788ea6509b6ec821b1026ff6ae3e3522c6a403ec4b5537ea511c5))
(br 238
(br 193
(k 6 11 0x1039f80e9e27c04940f63ef02bb4f9f894becd30af17a97fa0bf8033e0857c62a0b4f9e0412a08209f90f387de8d840fb81e3f21012d0ac3d87e47dcfc108250417f958c47e09a37f91)
(br 205
(k 5 8 0x2f00b3724211e816bdc23ff340552c95ff0ec7a056102b0f019769f3dec8212ffd5012d)
(br 211
(k 6 9 0x9edd5614899a6148e4812e6876d499a5a3ab64121d7767cf466908ff3e01e83aa35d779ac92f3d8414f19f3f01)
(k 7 12 0x33e983e87e9dd9f8061d308b4ec15e681ce69f6c42b3aea9681480e05539a278290f3fd5610fc2d3ebfc88280edda7c0be3ee7e3b021597fc5a72a9cd1925fcd1d40ed3778eaffa441f93c3cb6c4cd104fe20dd879d41fe876a78facd05b3e20bff879fea80854ea93fb21c83cbec0408755b202c2354147f01962d90f012d25))))
(br 262
(k 7 11 0x682fe1ec13b69100cf6130496b69624f8bfb1110121fab9217962091103cbfaa5a1bd76c3d25a9c507fdb1767e411dc9355b65f8ed48079ff54bfb12f03424b40768821faa6aafa8b1d5bf2fea409354d5975f55f969aa095892e9a789aa64ab85b7e250344c0d00ec424708129e64efc91ec4b521da649624a2787ef62787f3fe1ab1a51f781)
(br 58
(k 7 12 0xb2150780c1f901b7583bc1f25fd881e1517dff541f83c066db75902a937a8bf43bf342bbf8652443cac520a3f83c9d1d116fe8203aa03bc1703cd017cd033f9c839018a4147f1f8087d8908c902d92570fc140243aa6487dc7d0d4fe1e4362f61880c2095a1cd45e8447392a93d0941ecce74fc216497efda6a95f525e23d417f09)
(br 70
(k 7 12 0x941de64b7583e4bfb1001175907ea80f0bf40c3f00a62061de36c0dbaf340fb674821e65d51f4caaf0a43c2507e2e1fa7e681d8908009681f9225b10ca43aaf600a4103cd0bc43b05d5132fc6a5e9e83530a3e461d33b17667d33f4f09)
(br 46
(k 7 11 0x19a07d899a3a0ac046a32b682e667f2f06a5e188ff341d16d8cf81e27c3f240917968fe189967c1695b68f985a214ef0614917e2d042b0be2c9376188fda822fb2674cc319fd3d5014021855e6531330247e2c4bcb12104a0bf805969239a56016d33416019fa905e09411993e0101e5e092b2fe3e5b4009884c0ef079797a9109d311)
(k 7 13 0xf11897a81945da5eb1881e9a080f13ed00c7da625eafe3f8fe4212bd86216a763e4a43b05a1de6206da0a407766d3f8da3243d53767f1b46493ede63e6a91cdd9fcfdf6c1dd09fc410069e20959ddd8392b192561eda3a076840ac3c0407760acec6ada7f2d076da7f093ba37755526e892567efb6104ce7e24958e806209596dd8077d09d8067e4133d34f1))))))))))))
(br 100
(br 228
(br 184
(k 7 14 0xf6593a6603ef44501811baea5480bf87fa02ceb82d927e9997b803c0407a6a34105896a3af997f8b140aa43759d07546c7c4008d9fc22952369e23e22f9c087688a1f119ec8a902ce8bff048442b2dfc0f8d181782662288e07be876807c82cee08360f985817b0028e1db4d14052ec6c7c43b1ec6d8bb20160a960dc19f)
(br 182
(br 58
(k 6 9 0x5802bf10ae843aa03c2f7bb3f90af98be3285e4103a51940642268bdeec45802ce82fe2f9762f707b0f6741211f173)
(br 34
(k 7 12 0x56a0b2c258b62a77427f0dd09364b4458ad5c0aba2fcbeea35a06c7437590f3842e7aa1e9ba826c979bb3f523e2107543efa503f3aabee1f79aa420b76d7df4ca522c57aa32b76a4a56a95f53a6e656aa7657ceec029ba012103f242be7ce00b7417037302e0ed738bac0cce822f781)
(k 6 12 0x7ce943e2e6810fe20dd93e17bddaf98115f0f88ec00c134a0790a08bdc22d04847c6edcf14b12c442bf5d2bf545890af985f70bc84278185e037e3e21da09241010f7381d3)))
(k 7 12 0x1aa5f9f403620033e0a3ef004e9a8d9d0616940fc81f21fd053e1fa7aa02e8dec1243c017ba13750604028fbc1687d8ea8f89082f810bd7d48528606fc6add8032c9fc6eeadda788f89622fa9f78facd050050f5f5f8066e80a1fa69e23e302422ec7c50a014095f710ed8faf703521da1053c4660b49ea94f1bbd9)))
(br 184
(k 7 12 0x1fe9ed821d93b3836015a41eb7a8bf7540d0780afa71b1034d201e023762924e5d8910f81355622ff0170714991af33029e6355624e51cc81782fe4235c07a5b382501858114666fef6105978a7f9f7327c2d0d80527cb993a7eec458104e0f5c53359)
(br 176
(k 7 11 0xa309eec3368dfca30d50f27d3bb6727d0a5d8bef649f07689dfd422b67150a05f77a64fb9c4f8afeae608527d33fadd85e1f734f9e04669f2b20921fe13422ce089ec014985d3198ce33bb5908285bb2a4bfe8503db691279a16c410a784c0b98bb59084bba3408a37f2f44a41bb8573279d)
(br 178
(k 6 9 0x102b203e04fe02897027f5d3749612f4e144b333feb80325999fea4850285e205210667b0b033430b3ba9c19d)
(br 182
(k 4 5 0x7fa3411d45f34f151dd801812074c81a359)
(br 236
(k 7 14 0x1ea7c7faa92f903d03ad2c8b60597826ecfe9f00c86008128629b3dd9fe8d02bee16c3404a7eed0c816702c12ff822a403762ed7ddfe1407ea83dd50497eac432a18122fd58dd81d33a0aedfe8d824217fc09618525)
(k 6 10 0x146666294666fe1bd4b42fd0505fa0a6a8bf5624346c1013470b7613c1429a85ffc9edea53d18d351ddc2a7c860e99a6a385074766ff48010f58ffe5e2dd8c1c53359)))))))
(br 92
(br 220
(br 84
(k 7 10 0x9c5f62bc1da8a16c0c9cff40306804628bed464e8776738ff4910ff50469a1090df250f1fe978246149c0f5f80d168c1fe805144f020090e65edb40101b56ca1fbda782097a58b0210e1d8b46069310e25a19933)
(k 7 12 0x45096641c8b8345b1c9fe99a1503a2a1e0282538e50a29041270528d1404c109e0c36ec0144e0c0fbb0ff42d9f7b34541eda0140e020e4b67fa0d1329d686262149c07dca1802822a0084e040d0084f0a80b688a8776e6ce029766d7ed0245b16d3deccdbb03144ce83198f65b6d3fd01c0f9050d93))
(k 7 11 0x990034600c2801853ff272661c0eb9ab46200c3f21f17343d181e0483a0a5fa229ffa8c0b51c293a7c90a1284c429287938ba43d58be5d0f999d2840f8a16761c0781f4c39a1e868d1402b9a744a02a1c0413014ba25ab0b27bb1cda639d18011742e7704a951c98098769cc0f6d9d9933))
(br 116
(br 178
(br 86
(k 6 10 0x10e304a327ac398e981742c130e2f90bed468263c202c5e2058287b0b87930f762870170425038ba250525b042e85c3eb8751f926825ad3ba9739d)
(k 7 11 0xd556160f00b4ea6d68d4e11d4690f8703f04c67c55804150f876c82eb0ed4385d6d90a545e141733521c12949ec17f8425d70f3e3fe328facf62f90ea2ea7587681e06820167f6d9b99fe1310052eb22bfaa1cd927ba7c7fc07ca7822ea058762ea3879dcb6d09a0950e3f3ae6090b982f5c10361c7fc6baa5cc936d146e7826087d7bd752f0a080045ff8283c2a3317f))
(br 194
(br 202
(k 7 11 0xa9024bc40202b98a905048021a027240d00809330241b7606bf953ff0fee2092c4840b0096b98ff809c90cc2fd6da16ec593f81376072a0011d255a6ed9c2fb1d8020dbb19acc38e20f1c5bd404ae83cbf442e73a5d88417eafc82059d9981f376b207884012778023fe049a442e776ce03c045d0b31e1)
(br 214
(br 78
(k 7 11 0x1c47414360ff968825d62f503a5200ea4541d1fa8a425158b0822a0e949880ff209fb8b4af0090474ac0b00a4e981ff2d01692209f88019ddb0763fe5ba60942c130512ad51ff2d2eb4f102ce6439cea4020fc4fdc04a56fc778405ca82baf0ac4a7d8b570df66a49a74f9026049fb8a909388e958950b499da3)
(k 7 10 0x1f320df80fbfa373017c2b2168ffc0e8bd18e23ff2f69758ba38ba896772c15438faf62b8faf603efc4a129f2014bad23c26218a0ae69d012c5e2e98ce7349d185a053174c93a34f90978504374755ce1410838a5ea1f5d495bf1284afe62bd5d3e46a80b2a02a91ffa3317f))
(br 58
(k 7 13 0x5c0b47fcffc07b487ff84c404ccb7f8a6a0184c276b44c062e07b0831164638b7e384c4ad94cc2d00a63c2275c28217784c715fc05ce8362fd0d20a03c145b7e6aa4d624202804365fa3fe07fe9d3e402cad7dc0d219d730af57a93ff02ab26a9fbc756fb310ac736967e1bb)
(br 66
(k 6 10 0x1ff9761ff988e63ff354f917b42d348bf407828b6fcdd02f96e2169f47cc85cc0072cb4ffc7fc1f88a9510b976beee60a02803a973219d05fa45d500f05d51f31fd763a8d252173171e1)
(br 86
(k 6 9 0x2c0c0b01abcc45c189f58415917c7d57312b65036160161285961fdcc7ad5a28995653c419443aa6a98f085f97969ff85f3f51d8219dad73d3)
(k 7 12 0x1720a9f68dd07f0a08eb9665a7893a27c8060f1ff32e75cc0b3ff1a78400b037318b2959960e8ffef41ff98b2a882d1f313e53b522a5f6548c5160777c4f8b2903c6a9fb8fbc54ca920e89edfa07f904627ee7d10594af4eec0047fe3ff961fa94ecead00ec5ddf09882f90ce8ffc67e141d37f))))))
(br 176
(br 214
(k 5 7 0x6a4382a127b09f20ed2f9356d0ba093683b505fc6c97c8154f141bb)
(br 58
(k 6 9 0xf63f2fe50dd8091f7bfaec7c464afaafc650e9085f75f84886a4bf048882b097b87062bba101defe820243ee6aa7c98842d50ef1f1e7)
(br 46
(k 7 9 0xfbc73369765f7ce2ecbef64d91f16983f2178bf319f2f8c38fe2fb0623b9f6d0f8f38da331b45ea35054ee7c17daf9eaec8f98fe69dd87c4bb27ba843a98cfc38da20dd8da3e22ecbde5dc5877976e60f8865bf0ef2ec7535736d2f9d9a9)
(k 6 9 0xec5ea7f0f7ce873f8d5b4bb3fa444f92d2ef4c27c83bf547f7b17df38750ef488768a9bb3f82bbb3fe9859333540efa9bb0ed153765de9c38b20876cd52d0efe71f14f1))))
(br 182
(br 58
(k 7 12 0xa9ecc46a249942115bba10d400877bfa085d2a504bee588fbc2f11f92119abb7e1de0f7920ef1b5920ef410fb9899f847c4170265e2753507535328763515a1bb024b3a4dc23e8778fc97d05fc0f3683a877b6e580f4fbc54ca659ad0dd82fa48be0a2e91ef61283bea47e505fc7c5cc179ed963a9ab69fc1f69940115a1bb87)
(br 46
(br 250
(k 4 6 0x5aba712bc137505a277f521dee1)
(k 7 10 0xd302a92510562eb734122c01490ca82560147ce1f4eec092dfe459274d05cd0efe1d87f65ccf904c441351cc27c3bd46b63e43e828a91ff988d53e5c25d6da13c42f917a682e6fe1a9442892456e62eb41194fe6195162a3aa48e15f2b41d3bb0ffc013f127c35410ef13e41311aec876209ab985d713876405dc47e4cb5ccfb9c7c8e6e12eb6d5f3))
(br 34
(k 7 10 0x779cc76cb1d41043bf9cd4175877e5b682564f08a35a739fd4674f90bcccfc27fe05aba1de39f0ea816f38778db33a7c85a16afb877b9d4dd9526f9fd43bc5e66765bf8077b69a9fc3394994df616cf906ec65b6aecbac3b65826cb0825e26ada194df7420a8ca568227c97581567065412b0ef007874eec9f7f735f3)
(k 5 8 0x761ec1debda0fba1c0fd9bf024f6077b87640c2f103efcd401b981eb0307f9b287bf0efcb6d))))
(k 6 10 0x2a4c97b0b04f3414b12468466d18fb8515d4f92d17421014bea212b0334f9a1bfa9091f107fcbb9d8505a876d5d8cc152da5f38a851ffd9)))))
(br 132
(br 86
(k 7 13 0x1ce8717c8b82e15c38be714588fb674751f70f6b103bc7c74c3b403d62e77a7cf02044c27b188ec7c68c1b708872d2046c0a26304b41f18707c4e60ed1b2104a104e4050f2b0100511030b7b8307d3aafc34020edcc6c5c0161002562fd44062e0fa352b0d654f10047fe3e8a4ca1b73d302b290058714009ff9ccd68c110345c050115e1a01350bc050187c127)
(br 78
(br 176
(k 7 10 0x1e17a7f34012d1aa9e2fb2f4065a278ea88dd010753c15a791603aa47806a40087888a892519280a7da5187daa12f4f94693b6004393b4f1d07c546852d29022410137a27c5e98011f12f5c50023e28509e1da872f517dc088a874281d8527a361)
(br 194
(k 6 10 0x17e828082a1a054340501a300f0105048061b8207d1d01050c3464b0a1460b0a12e28220fdd2a1e07010950e1676029442513c74a5b6740d014cf3ae109f2e10585e7)
(k 7 11 0xf08021ded94389ee4143a58126d1a69e0ffd3c02ae3d4f107a1cf08021de9e2be600586079c01048a27a27c01413b175af9815005850425078a84823e38a054c343460058605cc0081642920589a7c1043b5144557068f8841131ba0141214f93e7fe004b4a9712ff7383)))
(br 70
(k 7 10 0xcc23db69c2873b0764b05cda4ba1879900285368825f7ce2fc3bc3b43dba87b3eda11d47de1c6c9d072760125c395217924f6028b963d9d46d17a1ffc2288ba2e77ba0028bc250c3cc85add259ba82a18335)
(br 66
(br 84
(k 6 11 0x19c3b5c25f8f63db4a443b43bd0e006421de0243bc7c50f8aa30d3a31f124400bd93f8a3e3ce07fe443b451bdc28d8258bac3b7843eb214ea690f8bda841ff9f879901b7b8527)
(k 7 13 0x7507bee534a475098b906870e66411c52b3a41fe5fb789d2bf07fae81fe3de7483fc01105cd7cd3c4bf1cd7cc5f38a0a57cd0f4607686ba978515cca1879905fee60fa3e62e3a0b8981a238092dee0c2149e200dfe2b9b9c9cd427f143e23dd19fb5cd0e05d0473af987a3e2023494672961de4e86a7f54513d3e50a7c7fc2b0962e5f73b0f3201f9730d2f904a011ff8527cb))
(k 7 10 0xa650e8a8310a50ccc380b87c13121c8745cb09a150102a9e75290541eb2bc50021f1870562a5688e2e98458a934a44c84e2dc14d012f502b738de2807a8d98276025ea0ac6cbecc40a80b14012fbcb9f)))))
(br 194
(br 206
(k 5 5 0xd234808012127bc331f705c107a120f4274c257f385)
(br 146
(k 7 9 0x2e87fc651a87fe8c2e8b60a5d601c8c283297ce285d0532e09981e90814bcc1cbf9a08d76497ebe1c8fce9c285f2be2816034845b058eb2f5c17f03d85438755d7f717715940fcc3a1402ae8d30e857f70be575dc50381)
(k 7 11 0x5c697f95204948100c0f82021ee8cbd375955e2fe554ab143818ea019ea1e7f6043d90457c50ee041dbb0fbd184f9a301f93eb2bc512a07020e9aac37600dd4da3ee00dd4dabb0edd3851b)))
(br 178
(k 7 10 0x7e76d23b2178816a1038700c1a27f649443b68be57c4ec05b2f51d6dcfc388217c504be6da7f0ed1b05cf6411ec0b97a0b68d401c0aba3ffa3c1106144f95c3a58052eb6cb04fe0f892c16090050369a18733)
(br 182
(br 70
(k 6 10 0x1623a01a8c7fa8207dca43d030900c02f6077962bb4fe9769fd0917d0803329fea08ea2f51d8f6650be1de06da007a67f47dc3b40147783cca0099410a7781d0836011f787)
(k 7 11 0xd25ea0087bbf1eda52c1105c03d206da079b412122fee2d7077908049ffeb89f5de9e48bfdb0ef1f10ff576a1024952f893bc6e7e1c9115c4a011f127cbd47fbb38a324e4dd01aec417f09004967f7b3247f50904247f6b83bc857cc3fd00d764ba1002064b1f787a3))
(br 168
(k 4 4 0x4834213fd021c517d9)
(k 7 13 0x12a216500db47c50a3ac087b108f8858d18093dca87793bc7c6fe84952c45fbb6158bd474df33e174843d8175c09c90e4f681210f7ae04e4a147f19878e9cf7881095f10ba420f64bae04e484181004e40f97b21002425f3d39efa10c9b11f11f70db077e29b47c67f9c2f500d22da36c2892250f4fb40375042ea3d8bc01212fb5c947dc5d0480a423541810ed)))))))))))
(br 146
(br 102
(br 84
(br 42
(k 6 11 0x751953ac0c96d3ec34a70bcd7c442bad82c02f080af2122b8213bcde5e6384dece2f37f70fda4ef07da42269785f25094f3791bdc02de378bef29ea822f799)
(br 26
(br 202
(k 7 10 0x17c441e2588bc1e267151929a3a8fc83c5040245f93c2fe616f24b10bda4fbc79078844092b81f277419d7c0b2dabe28b61163abe0596d5f145b4f52f515039c97f50f81bc20687c7dc06437840087c655bc3e3fe6481c1a09792127)
(br 94
(k 7 11 0x48af97bc91e47808322f3913f99c2821da363787c6f0fd89925e0bcc823ebd61229d7d20053acfe65ea11e3fa112f13464bcc1957a0f0a2853d6bc81fb8ef497ce1571bcf23d6065e6b5042f158dd2f6917aefc00eea440d394eb0956cbd447838841d1f19207034845c198f1345e1d8be12f327)
(k 7 13 0xf27f31b7395eb117a283ebad384b11f10127e30b523ff2702a7d60ea7d6df0f51d0174eb3eb41e90fe636e71cfc217c8fc47d1412afe9721caff8fd47fc7907483c21f3f103e451093fd25161bcfc5c2825f2384fc40558a54123ff0a4ebe1743fce0f9bd5a3241a1fde13787ea40789f892a3fe7fe4e379ce3e05eea5783d45e3ade06f087c9cbe40ffb7b843e1b8557c5)))
(br 50
(br 152
(k 3 4 0x10a2de3938695b99)
(br 68
(k 7 11 0x7b184dd89db23c355e4c97f8af1ce3d3857d4856738e9a37884360fe8b7ae4e138bfc27712be28f3329de1bc6fc7450fc46f79996ff324dfa791e5bc26a94dd01c90f9aec9e1450b7922778687c6ba778fc5bc5b7927c1)
(k 7 12 0x1f3034e43b46c1f09d61da17dff0a2e3b041ef4483e850f9e285f8e03b52390123ff0b8a0e6241eb8fd202aaf190721ea3b8f4e2bc3d60e485bef1d34e10f95c7b9917e1ea5f8394eb5f96ec4771d3bc5ed01bc37e077140c068e83e6f755bc127)))
(k 7 10 0x2484efe149e28afe10f83d4bcc1d608fb85b992f7384be6129f47c4210ad7ccaede0f9c27e22e85d5f5f30ef49f386f72bc7c2f70a4dbd171c0276c6d85eb8e209c9e10f83f1076e4b7e08c93f103acdee0f57ec7f5263257ecdee7e2de05f2215b08223087c5fcc6cdebf60eb799941))))
(br 100
(br 86
(k 7 9 0x1f0ff179857b1049962f32f9c52702102ceb9857849fb8092f0ff16c1682f20240b3a0778431db62192ea161eb078200a830eb1bb505cc17b905cc7e2de0055e17c4beeb43ac12afa9c9c5f13a57cc4d6ed417999)
(br 80
(k 7 11 0xdb06706740250b3b8a9fb061245f64e0ef0f9621d61d7048a0247fcc91f014089fb84ce93e28992fb5eb07fb17d87c9c7fc2f9428cb8245014af090f8428302ce93e2a7eb98e70d0becc702a0d2f91eb4f10bed0416f1c5f60f9a78a7f82a2fba705f21229c062c1d2e4bc090f54ff1ebc52703e6c14f113bcbec1d6419979)
(br 68
(br 60
(k 7 10 0x1e43ccc80ab7b95c1e083ed490f3325dabf601af20342a1de04bce0c182a2fb9a2e28922ed0758921dc5d301a0503bcf3b616dcc0d6f00ab6f24f823758203a3ac9dccdd47b78568f1d524038b79992fb)
(br 204
(k 7 9 0x738681ea0eb134bedda374448b3744674de5f73226b1404e08238ac7d304d4ef992fb27007a8ee99165f64e2257ec5f73207c40902e0b1c9c1fa8fb165f732fe64c8245fb3768bec7f40917d8a8754d0d835eb)
(k 7 10 0x6e9fac0f503d74d247189014360be3ba64e0bedfe8a1de1157c7e2c895fb0993eb29cbe7eb165f60fcb4c4e374844f322291217dc5af58f9ae6090812048fe899691139d821b0620c1105d30ba8eb992fb279d03d0527379a6045cfa62fb271f3f1009d72f5b9b4c2fb22f6c1a0346412859d830efad)))
(k 4 6 0x543ee0aa64c1839d1eb0facdfed3ad))))
(br 116
(br 68
(br 168
(k 5 8 0x37a2802f392a37cba81e147c125bc711fc563938c82617e74756f270b)
(k 7 12 0x29c424b7fb4c7e4e10faf81de2a57dcc7c43f12f915a1de0f597adcf1c16322755f1912a2ac901c1064b1d36748a1763d45d2a484bf41e9097405bdce64190c51fd4ef6931474072b8be41901739bc3d67e227f82fb5fc10245ea1f14cb7c95a1eb0a226dd6d01d5f3f5d3c7009c12c6a5d23f206825827117f9447d67a72b43e99e2f4c19f4cbe5c41fc15fc57327))
(k 7 14 0xe629eb5fd5329324469dd1140c9a674693f1271304cbcc5388bdf53a28987fb68da1f7042c19d22826d88c92f10769fa94e1ea3fe09fe0b8b3a289ae9fe17d9b69c3e1821f305c501a9fe5eb3a9fa03f0ada6397aaf593b986483af06746087dc3bd140c8ff9824f93047fe1c192c5a402bfc8fa3e73a26a7cb993b389a4386d75270b0f6114ff0ea1689a71993cb))
(br 196
(br 168
(k 5 7 0x2b0a0989c75739bad8055b4be423b48150575e7c517d2a0a9c215c57505415d3078519)
(br 204
(k 5 8 0x4e8be57c7f4390127032db1fd008398e2702e8b6f962c28c51f105f8bc5855eb1b)
(k 7 10 0xc50fa35059d851a70a09813059d04cbff060c49054d41509e08d38e17bfaa29b60289863b4c498f1657bfaa2d682657ca80a9ae28af2f09e3af58b9c50b6d38e63b4cba5f22b81c05ce4e4498f167f51a40f9050725dd32f901c05ce4f5a7e22c515922c5175c14582c74547ad03482ae938098fc839741907d63382c747455eb73)))
(br 178
(br 197
(k 7 11 0x4e09124758b32d6ea832c06749e604af997d83edcb1d595be42b12e3d63a656ff1104c00ce93a9eabe209803050ac0674696f5f3034265f20982bc9056bf60eb1f11a41a1315af9a4b7f9c81217db84845b0842c210ac0e12033a0bc45f33a4e1a42c21016fc1)
(k 7 11 0x5d13ba80b7b04ce4842ebabe8f637a97d6fc2ed27db49722ed750dfe3e6393d958420f98e40bc1690fad723e976ba87d04e945a3e67b1c95a7f81ef330f6095b01976f48fc8af090ac7e42bd85bad23d8e4fb40b1c9590856fa1768ccda0185da5f66f76f92e45b150fb5247d2ed6ff754d))
(br 194
(k 7 12 0x2457d249a6ed09ba65ea17a8921122c7e41288afe98921122c7e405709aa42be1f68adb4be71435d3bcbd4390910ed190e404b65f2da1282ed45afa875c203d5a4565f23f20ace57caf2be9439214dd3c705b010382801c92256c3416c5724052fd09c1)
(k 7 13 0x23dcbd404809f71c0f50449ba604a4cb91586806b900cadbfc05089163f20e9fd57f4c026d2bf26158697c8beb902cac5fd31f1c5e70140b1bba826142687e43400af8be9e6649a4bfc27060c8fb07a9849122d84bd4108c8947d8304abe0af4d7cc3c71c5289b52fa4ef05da4193fe2c7e4038eb16df29a0a97cdaa244ac3c44d03322618b6f913a5f311c55fd3851b)))))))
(br 86
(br 84
(k 7 12 0x7b0bbc9040ef16ded8c6e8e45c392dbd8dabc519585ee1de0bdec45e0ff8f8fbc2579c20a0d2fd0779798f6014bcdd444459799eb28af513085ea117b85e5fa3aeb8b74a02d3ecda1a47fe9c2f5f05111245ee2f173641617bad9e875791d5bc82106646c0e4f4eb0e16c342112784240a57c5270103)
(br 92
(br 48
(br 46
(k 6 9 0x7ae60307a42830b40e00e0c349c1eb7c024e7e213c9b7875830391c27050024e7e26c8064f263e13ac348bad89882a117d87b46ca0379)
(k 7 11 0x99003167e2de3180ae6931f23c413c2d3ac695b1357bc8115785e6360b1d95e42f15d4352109bb7a798d741907b62e4f264f4134c9be01273f14984e02b9a4cc71940611a37f71f2645d61a56c056528c0c9c329bb47632e3a0a853cc08d18b6afc77f779e9))
(k 7 12 0x769e05cf43d848bd944f717d81cca7989e613e286a0184f147c832798078a1a80b03c51f7300b2ed0317d80f50bb41ea5f607324198fa430a8c0d060ea064e5f2042a3b90fc93c0d8f15e47ac2895e0edfea302ccb332674932265cc02938fc47c51a040c639393cc4de7a46a3d618e3fd24f3936d))
(br 100
(k 7 12 0x2da097d879156015f0ef9d1eb0634f39d4fd0b60ab5f27b76ce88a583aa7d82822f14830ef0d02ae8753c04cc8de79273d650751120405ec03e45f6c683813168c3ee7493a1ebce2938e9ba6e88832e293a7884d9d6ed4103ad)
(br 76
(br 117
(k 7 10 0x10e1ef07880f90387a81a7d34c38e85ea551074a1930dd1d1722d46b53c1b0a6441f8a4eb449508788b9e80f1510841f2124824aa2168a2fa3a2e07ccf7420b81a1d45a8d6a78078aa43fa2e160b9c9ebc81d03b5aa29e00f90f507c64e8474ab0f780a2acfd4925f65097aa89ba0f91dad171f)
(k 6 11 0x4f4d05c0149af784f7b0e4b62e3a5580544170057bc004345e17392d8e9564c80a8bc8f61c8b8f6bde178b601178b8e801ad511f4b))
(k 7 13 0x3bcc500ac6830ef9d03bc1da2709f78a0ef9dad0440847e4ae0a0141f845e4c7b00b4d7b06d8408685ec93078b0dc82834b0818080b00818162d81b29e80dc54186c1b2f90358c084153ce640d034b43d051f442374e0f49526008da0cbfc18414693d1b77d0626058052c6e93ac1d06ca058165a063f2578af691fd1f60caf014d1779)))))
(br 94
(br 84
(br 105
(k 5 9 0xfab60bb74da2bcfd44abe57a68c8c62bc9caf4536c1f843d790901b7a5ee0942e72af2f)
(br 99
(br 152
(k 4 5 0x7e5e48a2707b226b84a4e99695b)
(k 7 13 0x2bc8f23dba7d65e2298c2fd19825ea08c984888af8d84a3ff0894ce15f14d35147dc37a397c5f9317c6c4b1293417aa1f857d142697d140eb6f85d8c111b2f9d30daa313acbd69c29b68b65ea9a0bd7841b12ba5e4debe4e3201b2f07a8cc89460eb0b532276917c677413b5d7d6c7417f7c47c10f98c821858653ac378ca3ee8010f9b04642f1e01219d75f5b41))
(k 5 10 0x228c9ba6f934e4bc5c11c5da41f3f478e43999011345ee34802725b1dbd02f7a29af)))
(br 72
(k 6 7 0x698269e24ae58a915911522a7a3053ec56548d82a4e021089e2df2ff0855e9a629aac14f1a717)
(br 48
(k 7 12 0x9c8a415586f2282db40c899ab12b48d20b0c97b6a9819df37c7bc3a0ea7f825108d3aadb4e032db562f4d4117064450f94db43a20852b90527a882e4f4daf04d023f2ac1c8e8ba0a581f17bd2f24e278758793d0144d41bc8ba081d0887591211a32642f2705f327e29313c7e2931f1568319796d5365)
(br 66
(br 92
(k 7 10 0x5e3e1387c7ac115bc664c5b796505c34f493c7c86228ab9913b798a851f09c3e7e23d61a60c993907a17ab5b79130265b411150c470768f809b1515bc271f35c1a4709c8a7a0f876b98f58076c18c96de4228867f60f624223ede9192bc195b1d16c5b3d419315)
(br 68
(k 6 10 0x6faa4130c8f987313174501f3732fe4c549c0b958831311c55a40109f63ed15626d2e60fe9f88b8f5843263e054fdc45aa43e62a021c8745b1507cc7226651779)
(k 7 12 0x450f8168388454710e8df058b131aa9f320fa29fd8348987c9c3fc5f8aa648a07dd145f8a84c9cfec09c58443fc2fc6454261de9fa0190ed12c263ee1de7345004876b98a9021d07f8127e2264e3d60e8111503b5140f9844549c644b2f393)))
(k 6 9 0x2fcb558586955b1946cb451901d0023a7f63d73a0087dc4fda30056f2cfc634e90c011f005e5265584c1c978c6dfa3f1498f84fb01791eb41)))))
(br 66
(br 92
(br 178
(k 7 12 0x2fc0f6ae156c720c98517278d5f46e2f750213705ede8eea19d2682313c8f6deb62a3480917bb488a094f5b17e422f0dc564fe13c9c86e1b8f6f20a11c2c21374f0477b0b1ba1ba8182f36704ee60b4320c9e617ea1827c497e9f89be0b2849fd217eb7cfc6b44f225bdc4f836f85b271ff676f1be7d4f0b806bf3905c7a01c0abe060883aefc2c1b868055f695b7913)
(br 70
(k 6 8 0x86bce7076d09c20e7cf3fb422f7450ca039309e4e8bdc5c4d9e0c179c89e05751d41d1ec3bb63fa1c8e2ea1a061d4b61d4bc0c7ac00a9e165b03671327)
(br 58
(br 214
(k 6 9 0x4a91c0eca02a5454f61163e63fa2ac645e222feac3d6bad8a80503ae8f44c4fb05a160500ba8930b2b032702e2615d6c8eca0d4351ef65002b647151f90f2ca238aca8132b0383)
(br 238
(k 6 8 0xca41c521b9c02b284c1ab2ae8826703831266d87e5cf8400d1cba7e20caba82e63e24c5471498fb81312707b62e01416f45)
(k 7 13 0x2a338a437382d1fd0a52a2d112ac2d32c191f3db1fd017af81cfdc145a22ca254ea320b75d6c54090790b03314ceb60a264e012bae637c983aa3818e69337826f2bbcf0604c626dc9f081f70d4ffc130fb8ffeb4627e23e05fb6ca0c8c43d931507ad2ad136f45)))
(br 214
(br 46
(k 7 11 0x13e7482ca1291cd7951504893ab00a322f750b6be49ba8a84a0902898498f87a0717bf09265d60a3aca8151f07fdbcb40c9c931264fb67d238bdc36c12ba477300a4f5f00d1e4c09792f983)
(k 7 12 0x3d8751fa8541519431f0bdc1784c06048aaf8bdf4c5596c7a95110aed75b1509801752781c758008a9683e0a39e9f39388e0911c4c5ee238bdc0aad83b415378051c64136d8b53cbe4278980c47254447da3b15d383))
(br 238
(k 6 9 0x47511973893798302a34898fa28f200cba3cedc1f3ce80b805c2e60a8b606f20f91c07b3060fd42ae61d40f841f924c234a016f4541)
(k 7 11 0x650a8282a42294b1e10051c0979054132707ce0ffc7c01854263d6ad6f042df268a015747a1d6e405d585eea3fbb61d5562fdb110f416016d80b5f418b42f77fd6d88818ea2758e675bf1912ed75f22ad8a87a8316c14121ff03e0a02b9c123d60fd69f88b609791327))))))
(br 84
(br 178
(k 7 10 0x27877b172725b1bb725b151d4393adc96d9406a1da41bbdba81f086f8f98e7646ff1bf4bda4ea103b27853f12f2146fa185dd45b3fadf816d2f616c5cbddbc37502394d10239213abff806651f92f0155f5b194e4240190a44b616f6c2217757b79)
(br 70
(k 6 11 0x2286c3d8768bace79fda117b8269798750c8bddbc6f425014643dfbe70cfe81ff1f37b8615940697811757b0327)
(br 58
(br 214
(k 6 9 0x193c22bb78ae071f650b9dd07048f454af374540c0ad3fc9aca2e47cca711150480ef726439bc0aa0819471f71f0b62a2d818b61965791b)
(k 7 11 0x127ad7e10f60665033a60ca08ab786537406960c8a8778ca393d81547193f108763263e1c87dc0ef6f1b05214b387529430310c7a1e8d40b0ca1d89965e29d53a669bfc8459c54219faac43abc8d4865eca4e1283ef0e1b0ea5ed23ae5943d5c83e8e2a0557d4e4d03455f3))
(k 7 12 0x3288a2a3280965374cb523e600c5c2b657125c365fe9fe0ad9404888aaf87919739c212effe32416f2fc433eb32c6b422f8c8965ee17c64fc47d14378de82fdb750b61a06af374197f900d192d048f9844549cbe44711c641954bc848825e4be5041502a3e820993091070bad7f84576f0327e21ff1f2785c5))))
(br 80
(br 196
(k 7 12 0x5f3a308abd6e632854a2518e82108e5f30a9e2a30a29e2a34fd08515df4f77b9302e0551c661435c50ca1a8a82a2ff26a845e8cc509e147adccf2288bd62a3d8884d5f320e8d8a2f26822144c05714be514f22892c28c7cc4ab7c888c90aa37b15933b)
(br 204
(k 6 10 0xa9262f8a0ed00db20ed5f3026160c2845f149c134be5d69e60229a2ece05e449e6098bcbae166401f745c0d1388220cbee2e3d732261b20ed835f324e145b99153b)
(k 7 12 0x3eebe62f90ef10e3fe1f42ff219d739921412898ff87d9d0ffc385fa2044c8417e828b442061f70be50b8a4294685674f917dc2f940df9230ac918a5f242999d73271ec519d8c8ca04504997b15df0af4f0595e7eaf69a3d8df088a89eca322e104019397ce284f0a995193)))
(br 88
(k 7 11 0x2141941442833a4509d3b3217e2a652703b5141d024322a1de9fa03e41feca214540717b2b986e8a9943bd1427b2cc8f58238c8a8268ba581f31717a8a8dd152fd944b0a906ca2e374545f90feb28ca32a28b9f8a08f581fe4fd054ca05415df0ea5b451c60c745c6508e3f20ed158b5eb41731f)
(k 7 11 0xbd5804174f18507da2b11c5056512da588a229f890a4c9f8a683ee8322836271ff670324cb48b878898369d209a45624d042d84cb4be7141ec9cc8f70a2a147740580774b62a314be4b642a0cbf990b13793b)))))
(br 70
(br 111
(br 84
(br 54
(k 7 14 0x112c4090bb3a1d2fb602c5eade1ef087c4f90f4fb405757901adbc50f50cfc44baf9ba421e9f680243751ff384e10fd886f0fedb485b010d8ef10c4a81c1f21693a8ffcfe9381da27044fb4ea360fb4ea2fb7f709ded2ce34c387a010049e67e21380b69871ff6f07a7f917d8bf0e084a59da4113ed3abccc8866f0f83d217963)
(k 7 11 0x2f24a9c790d98d2c5b06dd43409af0d23a80a4abc6daf88875651d45f2f39074beb61a4e04884108b984ea3f2258355c2d86a682117c75c19922f081a0dc7e484bef2fe63096c22af0b6f2270d9316c02a71257c5b579741))
(br 92
(k 7 10 0xe931a798454c98dbcc51f05a4531ba82f69314e4eade628fb99b62ed05cbec5b418ea4f399e90745f78af23d60b6bf23a491c49224ed8fe82f7505d7e75279c8684f09af17c7a17c5a05752905adf69170fdc0b8b02dbe05c5a758b60b44a2c7cc5b0b544698b4d4f1367)
(k 7 13 0x96c171ec7b635fb28d067f60f8bf73a389bc26afd8fee74fc403a54420bccbfbb15e49c5117cfd428ba916b65da835a374913eb2f22c0be98fee746e8b6e3164d271d023ba2457c9aa282ce37b99c24b3d085b790845e178445ca2ce7f2e2193dc823c8757343a1cb)))
(br 105
(br 84
(br 26
(k 5 10 0x34f42bf1406d080a0d2fd195f901aaf0f52f35e8b8f6a72f57c44af43)
(br 58
(k 6 9 0xfc43fe3e09727842fd5ec383f70e9fd87cd4af4305c97e8c826c4658f897d0843272e5cedee57afc81aaf0941)
(k 7 10 0x21bd80f51d63b434223a064ea1a920b93ac270d2f7044af17eafc85ee5790c2257afc93f395e12821d76c0c979d474af1490c75110505c352905c44861b4208a6404bc83bd32048da080357e412f2c699a11e408868f79c0f5024facbd117f715d4a07c9e5c20a3dc52f61caf43272fb)))
(k 7 10 0xbc1da1658a1cb790732722d0807c836864f2d0c2783f79941cf6a9c45976925046f13dcebd1f1d5cc2d0fee9bd245e2bc93d69f851b7c288f8b53414510d1d4764c03d4163c47a178143e6b95ef032f6751d1eb53))
(br 117
(k 7 11 0x1ed5f4257b380c8e8b8788270f100717012c61df3a27672bcf7425095e1767417910445905447c1ec9a1e583d4ca7983a3a4bec2ea23d9303d2187a8e8f58514f11c5c0eaf875514d296753)
(k 7 12 0x10b0820bcee9f8863f1ba7fa61fa0c583f51698dd3f4d830f2c62101a9507d1d8c1d831907e189c908430602108043c91cc4e40743b4651e391b2f1713a7e074fe0c722f84d9d3c848bdd6ef4310f2631425e3662720fd06020d5b7b1844eb1b9489e29af786a3a5c988246e9a0283ba14f51af))))
(br 58
(br 84
(k 7 11 0x5415a70557c074d024172f09a23b48b80e2a320488e171905f21de7e03ba648f4710fc51c7c691eb79c8030b23c8f1501b1ef6322f87a3c82b48f21ab6c64382e351f8090e43bc82ea120b79c812b732178bf2f391ed6c17e14bc8f07191b)
(br 80
(k 6 10 0xa11707cc540a9e85f00ace1dec606162616c022a008b811008a831af593d4745cede42d935bdc85790073a01bca7e9f8133881c7443033c8f29fa038265b03931f)
(k 7 9 0xfba282c3c81f0ef4501dd10a999d03bc7dd6c2687ce2c922662cbec012485c00c580292deef22282c060858c7999dd07a01495b674113f45f451cc01c743bce6c60bab03bce632856540b6023f1411eb1d1f35)))
(k 6 9 0x5f61eb1259ca2249ba5b671d02a510b0928b01dd02aceb6820f9a8561f87c1e8bc0e16265b15cb0726f2f900a80ee85e73a78217ba70a362d9ec820096c2b39d39931)))))))
(br 178
(br 66
(br 180
(br 116
(br 198
(k 7 11 0xba9e06e063f2239f7ba80f90bf44ea6fc3a8eb725e232d3cea0605dfa7981a06ae46f9034f01606eabe609e5e37203037031f92ff0bc4064fc205ccca60346e9e250262e5111dfcdd72c08ef63eb4f0b5d72dbe46d8b5d47b334f70c405cc5969fa9ea4f708e1d0997f97cf1cbec536ff3ff)
(br 214
(k 7 11 0x1a237570028f51ee05160e18aac0b68ab9f6df847a72501dba548d72ea39685814cbaf7c0352c9377500647098aa2c271b9ae5a9ea810dcbac2eb07fe38072f10557b4e0551c062eb40bd82ad713534f)
(br 194
(k 7 13 0x58ca0fd33943e46d97cffce6e1d705f3ff01dcf2c0b2797f1c3fc69558d25a092f105f56f30083b6c7512af8163a8a7d23f26da7b980fc227a3bc752797cb780f4d175620597ee58be0728dbcc472a79d4e6a6fee02d7ce6348b5bd3b40c058041c2fd3476c0b8cc13cb4fd5f03c1692afe38bf3e7fe0580b9ef03ce6c72f93ff396740b4f36fbf)
(k 7 9 0x732e97899203d74b552d26e8178ef89802526e0985d65e216ea0b88e6fa78a880b47c70b4009788034e7d62040c8e26a60f7be01370d34e039a44cb72d3c15cd352167283f2425f07002132d03e4df13a92ffbf))))
(br 216
(br 92
(k 6 8 0x690b6064a0d1701c1a238340e378bac034f321374f09e5a0909e6426e1b8a8278bac5fe425a3d8224a4f070f01)
(br 60
(k 7 10 0xfd47ac0c39bf2b0065da154d0b6022e268ac37018b1d45e20f9004ac6f805bafe0af745c7e41d77dfc3def94456034e1a4499bbabf8ea2e2d8e53de51014d0121a23808b6753716c020ac053c4740f901cacfac0bcf981a3751134fcb)
(br 132
(k 6 10 0x512688e5d172143c4528bad3cc4f00faf3a270ae8e172c6e8a201606569fe3f20029d65e2470fd4bf61703a72fc091b821379f3034d4109e5ea1eb07acbe45f617ca788f63eb6f9cb7f)
(k 7 11 0xa81e9f62b2172c0426c28cc85215771c5c5b6e81e07d8a14040b6e85bb10d0ac04c705cbb42ed33e91f91442e019587bc0792802a22ac70030a00a88025f509dd4947e4dd174dc851289f6a2025ff4e05b2f1693a9b94a1a158b6dea288e85b3775014d7f))))
(br 126
(k 7 12 0xd9007cb6f0dcb215b7975a79800b498e594f5f30c70131cb29e6e9e6394c45f49a7998e27a79b7975f48160ac2b3eb5f05dca5d6d91ec1700cbb79884137ca8db27fe16cb4bac1d09b7806520ffc00b7975968020e2f96ce0bc8202c5c021585d041c0159c7001170705d042f00ace58128bcffcde8e728d12b17073185)
(br 86
(k 6 10 0xbe5e25d69d06e5d69d5301e022780c02a6bfa175810ec855ab81b1c9f842790aac1680b4b7afef480206e01255f5f14e83d607fa7a93b49c014eb7800af8020f1d6e105e029d6f2f37f)
(k 7 10 0x5f3702d7f41a40c7d61b89a981bbd8740c0b13cb6717c3703875489bafbc952068915f374f31757cdbdfc00de401958a29edece2b82781abb3a9f28a63746e3a1bc88bdc209f8875371d17bd1bf9ba2fc1c9453d1170073f72514f44c9374f85)))))
(br 132
(br 94
(br 199
(k 6 8 0x34d58370f13c2d0c39022724f87a7d807938e8118b1ccfa780826979ca585e20afe93e1303cbe1413178733f0e7f2b)
(br 177
(k 4 6 0x1d1c97a1ed22504c019f4f)
(k 7 13 0x1fe40f79ff7c0f4d6927c2ebd48a78130fe9453c1d173f958d2244fb7a415928ab1f68ac3c16d34e5701e3a134f0bc2f0f01e5606c9d3e9e02bda9d604cac0125b48be09d3929be7f90262e7f2b00ee98ba244d3c0e84f75a53c43ed03c74690902c4c0dab97a7587681a069342d1bab9581a0353c0f1bab9581a7da5fa098269e4a05c74269f69b9)))
(br 84
(k 7 12 0x2a44b2eb13b5bc357906ebcd093ec2d0599641dd69158b8060b45f3a6273eb1d684a4bc65022062fd07d64e01d0929484842975bc81a1f900d361c10dbf4cbe403c5d61dbc274b786af28202c012f1b91d44a0606abc079d88c758169da4e43804360061d2e85ec11ca4caea0054452008440d3c8d8025f8ffa5c382d010ec4614e4290f9f)
(br 80
(br 204
(k 6 11 0x5da4bc34968dc298f113e9c3708958271d34ee8a21b95c88080605c565fba349746e26160082c4392992025a21c84dc05058de743d128020a0b04e4a3f94404b421377375)
(br 212
(k 7 9 0x1d54413170adbdc0ace42b2fda903e4347f44327cdf2fe13a7c17158f59d8f61593c9d9c4f9083d2d271ff072821da0207e51c015d0847fc5d01cbc3b49da20882ce1397a8d22b4f78f90845e3388a0b0ed5d2f9df)
(k 7 11 0x4701542060ffae063aa3a840fcbacfbfa85f117f8bad040bc40a09d75d0becd22eb250563f24d1dd4ce87697e2b0353cfee288f41a8606bf8ddb124592fa21244bf6740d0340c3d024363ac019f1ff271947b4d35cac91329ed7c40b1581d2fd6b8b97d9ae9f0b4844e1585652088029a2b7ba302c561727b8760300802a22b272fb1ff016f62fb0174fb0dd3cbae84759f7ed87)))
(br 88
(br 204
(k 6 11 0x3a2f1d50b3a3747cc0d00889380e7ed02d1617131d75c172bb901c3aa759ed740b969781f1a18700d07d72fce8163e97c941a04809397884a871758768011bc58960117bf)
(k 7 11 0x1f13f10fc4bc49c549782e17c908240403be874d33a2eb0ed05d68e1b6be66baf8978f082f4203d043d6b8960a128485d669a99d0ed034171587aea179163a1fe069789ae0d10e76fe3ac9dcc470be25e200876f081bb850542e65fe02d1f1010e63a1a3fe4f0605f32f51eb9d08ebe64e97f89c7fc9da4e876816948651f3bd5fb08e9f6755ef4d182d5e84ba117e93844eda10eb2eb87))
(k 6 11 0x3c4d2912a4ac29c958162e0721a06bf05da3faaf08a88753eb1f68bb45c6e90821914581a1124534ae5e20ed0ff19416009c83efc178887f4dd0d032b7f)))))
(br 116
(br 220
(k 7 10 0x4fb907f9720ed351164d730060ec759380ed9d13b9a9b38757b05f253a908a725094127cbe203c7bcbbb213a7d7b40be4a12821da9d6195ec06bd81fb24e6bb667ee422bd8be4d9270ebb20ed0ebb20ed7f3410331)
(br 212
(br 84
(k 6 9 0x349d5ec3aec8e505df9d4d2f64e375d4d26a85f87697c93cea4f726826883cab3d9ca4727597a97ecfb4ea258011ff0f699f)
(br 216
(k 7 12 0xb650781e0e076ae40603e4a941211f44d3e5fa03e47b558590df9f689a110fe8047f28904cc204132f91eb37d3ace9a3f8553a0587a8f6ce51a7cb02c0b1502a1bb25533a272fd1353750132154a980b5d0ba266ec954ce8210b6e87f63ae85d77e268205a8a7a0b276916242a503aa98bed8e26bac99d02fd130eae8049c009d8dd01cb9f4f)
(k 7 13 0x2754c7f7b08e0d548a92fd07e4ce89801cb05fb0ea64e638a23e6d517fb22fcbe43b6a45706ea91f96a81a1db3a3647e4af07df97c8dfa94103468a99cb533de63ec938e8d1151949e667f3445d3972cfe5f23fa12c3d44e729d5777d7af61a272d483454ec75cb9f93)))
(br 236
(k 7 10 0x4fcb35c1a42f5c4c2ff211ff042f61d40b0b3f266b80b2f10193cc099b97f90b980493c72ca602f2c091ff87670340505e21b528201485ee4c02be8ea0e04e48757d03d481f23ac7d80aba1d49f5ee575aff8bac2c85cc3b43954c7d871ff00e3a3ebd8e51dc70bae7e4c9ff35ee4255ed04abee17eae8181f7e2f680a5e2fa1759ba1aa9217327)
(br 194
(k 7 10 0x298c434d4c983e87ae7cc47b0ed973f265d685072a7a9c38d943bda7cc41f1278364d7b40893b72cc93d8747b5f80c4c9daa60a8e557276bd8bf1eb9f313ff0b40487c9ba0f010ea5e26bdf859080fd713d3e1fe04c2c010fbf022536749af689e3b365622fd7f703070ea0ff5ed1941e132f17d73)
(k 6 9 0x364ffd0e364be5cc690c7667c0bacbe5cc16a7dcf641d47e4bac310ed19d3dc2ff05d63f3521d72c3b317b9f87211cdb22fdae5f2d93ff13dc319f8709)))))
(br 204
(br 84
(br 110
(k 7 10 0x2eb345bc540adbfd7b43903cec0f587b7fdc872079d81edff7f0e0569d67234454ee1405c1dd25d6175c3868838dc2dcbf4975a1cec695f80f5fd2eb05772688baefe1dbfd2c2daf980f27a97e0f6ff1f103d7ce1c5f3851b)
(br 103
(k 6 10 0x1295c2153acac50a7592be94a3ff0d83500a68032d6baba08e52eb1ad09721a456ce064e0e728ac3ed09c7da2ed3b0fc928160087b48159a87b96fc846575)
(br 173
(k 7 10 0x25038153ed0070e5617cffcbe40302b4e5da0197e8032fd2b2ac5b150a4075ff0325273eb25c960092c2b51de9a8b60aa5dd2063327044ab1280657aa0d65c0f8df80cace46d04ab00abe062ac94e517c447c4fb41cabebfa3e24f3bf055a4150842a1b2f9e92ac0ed2935a1)
(k 7 9 0x4eb671f11759aa009c8d82f96717f46c1ca58bfa3e25d6378371f125975a79df853150d92c051ca3e327d2061597a1e1ab282a36c6d95d4b9018961615c7c42eb252e9681e07c08db0fd507db2e723642158062b4d0061e651f9072f))))
(br 92
(br 68
(k 7 11 0x5a201f443b4d103c04d1054053ace50847c43700b9812733ff0423d371ef46757aefc0168ad80090b4802ea085ccbac5ff2701b8a834864c1690c189a03c6e023f2e60342137059d670ea6e258503)
(br 260
(k 6 10 0x4f31b86e3ff3506e5b7d06e2a02cdefc37032106a42d7079d1a201809081c069a37e3461c0c853c0a93a4f30bcbaefc0087fc9f0e06420bacd41c941b82d1bb9975f4972bf3575a1)
(br 212
(k 7 11 0x54e60104c37736701c0796c54213a818221501828067b070100e3e3a24e688ea2709f0e0af4bd86fa1c0cdc4c7c400c4cdc3d1b85405ce847d2d81c07d1394b916d3dcaf61d574bebf0f40642c913379d)
(k 7 10 0x3c0473671a26abd6005a26a7fe0057f413730025ebbf5c9a8090a84efd727fe17cc04033eb98064f31a2120840c057f47c61e84688981aca34454ca2f1b905f150168ad9ca12aff93c0f890c387290bd874260781dcd9c0c9c752d81216ccd942a0594813c443d0a0e064a09e2a276b83e880600e5c245f81a0642f64b806160713379d))))
(br 76
(br 88
(k 7 13 0x11f8cb85715cb25c6c7b03b2e1e09e0b211cbae0ef6728b8981e2f53972c5674970b8cb7b1ec5c4ccb15a11161e099789382150928d77281e75425e20f8807cb4b97582eb219d0f6bd6174bd0dfbf68131fb8fd4131eb2b04da4174eb17a120acbe41c1a53ac6bf2ce83975802d11b0ed0548b5eaf58162f8797bcb3a178e57b134e4843906e57077b132ebbf41)
(br 80
(k 7 9 0x9cbf4f69f016727d72bf68d20102e720a37011150b0b89cbec7ac0737807d735cbac7ac174100e2b3f0a0a85edee395ee0c133def8070a809382e150d1831339455ec048040c0913271eb67)
(k 7 11 0x1035562db4898244f1593acb6fa1393a2702636009759af3a0040c9c7ad9c098bad06141c0e4161b9ece89c134e47b3a271eb670a3020082616f613a969a3f6a89cc39081fd209ec540f9dc8037e9a16c441113044112eb4b1701f3458797b407bf697f407a7da7981e5d77e4207c4bc41f1bf1a402debf0e06f56015f1ec9509959a213172fcbf7b1507859f)))
(br 197
(k 7 12 0xe0065c037f091fe7c652d80cc73fcf922030910b8fa7aa134dd01cebf8e91713ddfcceb4652758fe0600ad80d876aff24970015fdbf0195a5908ff3e196fda655af69c3526cb83fa7286c7fe1da29436fc7f032b093444ce4d11d49d65e25b0040c214dfee9a37f65cf97a3ed02ab6d24b8361da27436737e032b091a4ea349d6fc755b02e2b7f031311)
(br 175
(k 7 10 0x13b8e0573e3de03cac37756539409075f11f3004ce0bd94d4033e9d5fc9f0dc247cc3abfd69ff956076afc061e5b348261a87804ac1506dbe2e0d8433a1fd7f75d505c032b02e9e6e901a3e634976bf998d200b94ac109bce8fe6796099a4ea0387c4d2750ed0d1d707bf357b)
(br 219
(k 7 14 0xb6fc4e1686f3b960dc5afe665f89f6c1cb28ea2b7f0fe0083fc1b0680535bccac7f1ec4c945eb289d6feea5e2008fb56c1dafa6e8045ad912a0f8afe8be7640f6eeb97883b40be5801276bbf8180fd7bf070012eb3901e03aa3786c3b41bed8070f01bf0dd01cb0dc39017f0321)
(k 7 10 0x20782cfb41b85804ac3705805a4159c81607808768161b9c872037e421fc0d650fe1fe5e256fa0b40a37cb194d46ec19ba3fa1080bfba817883b4adf434d68010f7b1940634a75806267242014cf960a9a82a6583d6667eafeea0fb40780959c806f60d4021c87f97883b5f40184c7bc17888abaa6851bdf48173903b4dbbf7b35a17ff)))))))
(br 212
(br 92
(br 236
(k 5 7 0x51f467070d0672e9383e88e60687fce63a5cb941564a7bd8a947648fc487731337)
(k 7 12 0x9e0f01689bb44f376d683d8180b44c40ed3d80367345b6c90689c740150a833de0ed7b93009b397c90862394540d0a8e84d9c9c7fc7c43496cbc050b054a14f13d0e419059c4c20dd4f40784e853c84dc1bba96c347b1593c692793cc2d13d14a55f3279f488a279088a4f0e13dec2d2f1eb002a697888359c0c27bd8845e1781e822767150173))
(br 84
(k 7 13 0x1a2013a81ff01690bde1c6897cdec6d8195217ba7cec54031be820dc14bdc559d3b4068040d00b7e9390b3e6da5472de8697b8ff82f7e500d7400d74152f0017b548a90a082a688697bb387da2ff3d8bde1c3b47c4748ae0ba6a090e3f1a12f3a4bf34d08d21ccba0bd97e1dc297fb2348bf87211ff9f4b0416743b64bc0eaba1dace412fceb42f66d856752d03e37e871ff9f1b)
(br 80
(k 6 10 0x5404012fb00503df09edee3db2553be02c1ce801150b6dd01032709edf7b11c7a4497e8d3be26018acd25ee00938ffb380513b7dec7b4fc38f69f8593)
(k 7 10 0x1b8e8a95d2eb9d852143c4076a1c3e8b93c7c496271d034379d06e1e5b4b7b9307da69110a527be2e53ce6ad01697269a03c0f25d6b9869258b88e2a1e225c9c384f9d5681513c7da2ede6a90f102b5d4b93859f))))
(br 84
(br 110
(k 3 5 0x25978897730e85)
(br 103
(k 6 9 0x17720ae521d0a41138fa3f51f12b00c87139d82e2eb1940f3ed3f719d0928376fb2ba8010f13821038769)
(k 7 11 0xd903344d14eb018052eb0db3801688d9a87688a08b3a150e1d59c6ad92f93649c6742a1c5f2273eb09625a68caae3e95d3ac3b4b6269143974b64840d041a8f8817350ed0ba3e3b3425e228be4d9270032709cbb47c41500c9c942f900c9cacfac3500f641da0024a4880cac3b46c66820142a351f61c7c40ed1ba109)))
(k 7 10 0x4f1313d940127af689eb63282f7250fb91437209a7816853b748184284e7ee0602354100f010351d7064e009be4ff00aea69054ae9c130f9a681b9b385675344065e63443b40503410159d509799ca17417b93)))))))
(br 42
(br 86
(br 116
(br 84
(k 7 12 0x111ff8bac3b43ff60a1c7fc6f1d97c822af374ca1a04ba63d7022f50ffc76c75ed0461c1a53ac34a729d3f50222af6cf086964abc05b2de4e0fd4acd207c98275abd3d43b45793ad3d767850424bf981fb2365828f727edc811a340a4f081e936fcf)
(br 48
(br 180
(k 6 12 0x3cfc8e7debf070584d5d174355603e5747427040f907bc83b27fe1249f65f87c93b9834ae97c8bf407cae87e4f370f134fe51016f)
(k 7 12 0x1a4be4099d8063ed348692117bfaa085d1fd272fd04f4e288f606765f9d5341d9341c4d1dd489cbe41e9380e272103e4a92ff09e9c9a074fd43de763fa2eb240ed216f72fd01f3525f9081f207ca68841dc9c101a430e1f414871d2709074af4d29c5d4d7ff0944927438fc89fe3b40a7ebce8bda4f301ed2822a4bf50e398938e4e15e9fae2bc840f9132fd0ed9d93))
(k 7 9 0x32c27981482df2607875d210a080396395ed56cb1560f2141c11047ffb39e06b8f9812a3499d411eb28c013981601c1005ba0f927413745ea00e09cc016fcbcf1ec1d60693b0e13b79798bf058143b40f6f41937f)))
(br 180
(br 102
(k 7 11 0x132f1750b17828b79e5821e3c84825c7e57de57c41d145474e5783d4a29a03e6c44a7ee66e3a83e434db38704176af85da0e27790278e84e088ede038841f2dd4100e0979379fce8eadd07c82b6f212fc7d64f17d1d64e5f83d45f825e6315fd01)
(br 158
(k 6 9 0x311077465065dd419d633443441e749cbac2fe93f09c228ee89f6a6e617c966ed11ba6ece8783a414b016f)
(k 7 11 0xf7ca0107d69e241806fc1d28dc8b839d0dfa982500879cc72b2d68251b82dca1e967e0de960f01002f600b08ea2f1074a37249174115e9a08b95940087a59f8f2633f217de40087989cc1703cfd2fa400b780382008022e8207924c43d85c04a6dda0045c005843cc4d153e95fd)))
(br 220
(k 7 13 0x1749ba40b878ba53ccfe07d43c4f2760de4d4c68939042eb3649c1569d69ebd2820382402018280fb927aa1c3ea43424a21c841103045fd5ed257805d4012ca1b0e0fa97c89ea7960a0af895606818411397e9581da41139285e05909e50e27751b31)
(br 204
(br 200
(k 7 11 0x14617cc24210104206a30353d40447ac24029ef3a35c278f584a7ab9d080d02c4c688987883d8f584a5ce869688361a2604885ca0bc5d571e6060061d28909c81d1eb7b4ba103c4de4e76088ca1a0e5090dedaf8939a2094d206021ba131)
(br 102
(br 84
(k 4 5 0x27a86d2664abcbe21b27)
(br 68
(k 7 11 0x3fa7ea07aa682ed0f5128fc8755f303f29e6e605602be73b0618dd25f25f11bc9d8303aa7499eb74af9d1804cec1a7a81f32f0fd43f34e0224a9208822068b05602727eabe0759fec7b4907da3a3e6ae9ee0fc84e9a13af895e6f7135bb6743ed1c87db4e9ef5a0841c0a0ad7cdbc5f12793)
(k 6 10 0xbc1b490257b05074040697cb1d18251f303fa122f88dbd8758922f0bed55f3a34fd012053ed024115f3a307b0d3ed0ebad03e63a3a8ad240e98e74e69fa03d61a06b997c97c68c3ed13a5f25f1a3ad27)))
(br 242
(br 32
(k 5 8 0x30de0622019880dc840dcd4e843f3982e3db48fdbc0090975a08de7327)
(br 4
(k 7 13 0x22af00a1fe96044049c1ec0cfb44fda7ae3ecae3a1d4de6303110fb43e6018887fd084d3f125bdc114f705cff23f4f107a1b5b0a13d05c8414c6af038f30924f5610f1412b4018feabc25132581ea0b4f582649610b878ce81339074518f37ba1344728697f58c9cec651bc0c4f70de06e71e6a607897b482a131)
(k 6 8 0x6583fc01ad03da24ea10035a0b8052c26d692d7c650feb42b1fa5ab88f32ed5cd0a084f7a153)))
(k 5 8 0x96088787a12258094c270eaf6008ba084ea15303a8881abc04129a50463270f31e9))))
(br 212
(br 84
(k 6 10 0x7f37688d90abbf3497b8ff9bb443c273657e5632406afa109c7fda4042f9208bca13b6c83eda11ff1b)
(k 7 13 0x201c06b674fc4032853f49dad730027e2578b73a07cd8b95cdfc4389817b8182e264b4f33f10260f25c3c981d5f91383eb0607a9e687177287d47f40021ea9e6f70bdfa53ccfc42709e1e4eb4508989c0f0d801a9a113c382e28a48fa8789d8029d0dda2e6345ce4c3700a75260186eb6d173ad53))
(k 6 10 0x7b5a7e23940c273d73002ad3f13945ee4900d4fb1128758a73f512d185627fd8895469fa68b742ed0f4413f572a7f9ca055ef0dad737f))))))
(br 126
(br 94
(k 6 9 0x45649ee17a90e7f60ba5cfc39476f42e873a2daf43f2d83c073c870f1026b200e799ebfa8723c2f1343cb)
(br 80
(k 7 11 0x2cb74747e0216e5449b79e8a86f3d0165ebde21e4c41791f90c1f530a2f3c745c0981eb08982886875f50b0e4043f5b0307ea2278bcac95082de7a0580544543ac510fca29a0f44c4901002bde5e2e05c4c924f700d4959a107da2e3f410381)
(br 100
(k 7 13 0x1161259e5e7437a1d181724bc8926fcf0df9e86092563a05c0c495f9113743d6aad805796787c5b385633a48cf161d6823c85e8796de4bac0ffe7b78014907582f8b0bc5cfed2e075a5dbb4178b926846f3ca08a26eb1a58c5b0dc3dbf3d3cc005461f1601e1ebd320c58199e4907f69e27b767c49ff162217ec2ddb0112516175b002d320c59243d359c0ff9cc0fcfc14381)
(k 5 7 0x72499d0733b0e2892456de7619d4241930ff282f24585c7f9410741d1767cf81))))
(br 102
(br 176
(br 84
(k 5 6 0x37e9be417ccae5de4de19c5ea86791925fe790225fa754efe127)
(br 68
(br 204
(k 7 12 0x189a721105715c59347cc158687f4e42f9af8887f800c75249a115f8be4a7da13abedb29c05242ed0bb57cd35d4024bc4060bf60cde73494f327780617c0e940fcbe80af98be24ef0057cc1789bd3cc9de24af9b7f9bb53dc0f0758bd6be217c0c925eb5f3a32b1eb)
(k 6 9 0x210220608ee891376a7b83fcae749d0ad7cc0bc3cad3bdbd64162dfe560f674bfd3fc09524a2ea2e8920ffa32ba714ee1270adbd0c8b4f5803216f3f73))
(k 3 4 0x1160ff3f9d)))
(br 116
(br 84
(k 6 10 0xed0093ff0bfcdfb83c2159a526de8231c8eb6731cbd403dbe59d470e3fe0ac3fe02de06abca7112bdd28eb6700cbd400ba9a53bf849c5f24b85826fcf)
(br 80
(br 180
(k 5 7 0x1f83802be02c9a0ee603e5745e2048084d2773c102c5fa016f)
(k 7 11 0x768ea9d27704129f6938ff97e09858164c1ff35ca93d909340884d3ce8823253677046b8bfc493da68cf4e3fe0f99ec5fe3ea68757d63d3ce93b9805908bd643e934090d128ff939522ff2f8920eba71341d6e63d8bcc1d7263493ec49b913fc49a73ed679d8724c0b02cbe47f4491243b5ba72b0816d25fa2c8273ef73016f))
(k 7 12 0x1fc594e1341f3c8b17f8420897e87d69c3d109f53674730ae1f5071164abf9e7fe0aceab25385669677307dab9072fe7f08692f89678400b8535cc0b02404e60482f873f042ff17fc8b2a4bfc08848169c578488535cc05939d0be1857cfd4bff3a17fe745ff3ff67e10ed29c9da02cac3b48b1f689207df95e785615845bdcaf1fd09ade63ef01730bf4d22b936f41)))
(k 6 12 0x490113ed511d0910905a48bdc7ac4913bc8ea01004473cfc150880c512788eace581d5269cfb4a70029200c5e789a270029a7fef34645916ce45916cef2004448b2bcf3f41)))
(br 94
(k 7 11 0x11811ba3a11074278e97aa882eaf13cb030a8c58443ac0fee759e9a1181ad0ace11784fb0969c5ea1f6d18ae79f58dd2b0123d0f691d31430224f704676040757a4e7f60040795c3a4e9878843873c81e23c848bcbe45ed2c9e41de127311b)
(br 116
(k 7 10 0x29e75944d22c92cb9e179245e87a689a27c581b38171302e26099381a9865089059e2e61cb1247da7502e230e1d447043af09c38224da5bd0403c7d4ffc8f578d70d2eb0fa8af694efe11a5bc9c93cf31)
(br 176
(k 7 11 0x12bc81da085d5428713bc9f8405d9c3daf989d3ec94113ed374db0375790c69f6249f6905bcc42f993bde4de00c762c88bc83b50acb9a7980303a22b33a05c0c75597308b01115797a8b0b81bc84d6f13d92407e98e803f4cc65e8403416f673f)
(k 7 12 0x51e804fc40f14ef6f06e00c19fbc87d41704de40f19724c1759cb8715e1101c5892bf60eb09e1724c982e00cdd25e422c0de4fe5d9c2761d640757b6c070d2740727693ee93a2701793740903808f217bc39293f857c4130184f333819bab27e02c2e00c5cc3421f559cb73)))))))
(br 58
(br 86
(br 84
(br 116
(k 6 10 0x9874984b27ac383d17b797c8af4f50940f91e9befd3f58e0681bc201e9fb56de3ea4e3fe15c1c0d12af98c0709fa06be0dcbac34a7e97fe0f0868818080315b28781e5f3936fcf)
(k 7 12 0x1ca4f500c1e9fa5fd2703cbdc7fc7e20fc7044fd17cfc41a4fc2006243f12eb7086ec62f987b0fc975a5b7e78fea0029fa3e20697f49fa4f52f71ff001a7e8693f081a5fd0344a2c434be58c49a7aa0bc86e0117cc945e1353d4797ef49af8e7bf81b258ff8650d2581a4e3292d2743c202e5617a7aa58be24e1fb45d62feaf9ed8340884b2872bd85c7ac174f54ba17987))
(br 48
(br 180
(k 7 10 0x348840d4fa4610279d6f1758b89d2eb1ca8f79d6f3f11ee5fd6f02dcd4c7d406b743ea6e80ce86eba9f581ef607bdd524fdfc04d384e35c74255c3799f81a01bf3aaf85f6317c9cbac070957c475380f8f717cafb19ff82ed2980b3f27d826ea9fe3f21f781ea6138fc8bfe9dcc753947f4690bc85561e03da2067f016f43)
(br 204
(k 6 8 0x1af60a005aef60e3d87b0d653e848b61fcc345b6897cb19384e0bb94348b89c39d8021425d62703e91a22e0bd3ac3d5b650bce5890bcf41721038753)
(k 7 12 0x2700d7b24b9bf90e3ea1c4fd5592d8c272ff03a07c869fa92c8b250fa12050eafa4e871f917fd381fd031ec74edcd0c06f0e2f110dc7d54c0f096b62e760987f434d387a180695ed079ef2743931fc00d59bb43eaa63b3f16f)))
(br 102
(br 180
(k 7 11 0x1ef7ef9d1e479a7251783a1ef074dd1ef5723c5e3287bc3d5353d42ff0e61b1e7d21d6e40eee818ae1943d45e9a3e617cc5fe9d210777524a71fe4bdebe7ea3d6821bc9da5fe37af982f6f1ff8f597c42f0587d42f9b7b040674bcc0b0fa8046f433042f9ffa75e57c49eb09a1d6514ef61d3f51d5247ac0f51faa7a84e2ffe9733f)
(br 116
(k 4 6 0x169e747ac53cea08de4193)
(br 100
(k 6 10 0x63378ba116483426bd8b63a0a3d01b4e9fa2d93f5bdcc913747cc328f9bd85f31b0f4021292068f63dabf4fc40f99ec921a5f2c64e0be58c028221ff4e08af811a7639d4fd79)
(k 7 11 0x1f883e2de069ff81ee0c755c255f0bf3b8217e757c43ac4d6b84d9d09135ae069cd3a3ff092f96336c0217b7807019d084fda12d283f2023600807019d005bc111b9f30019d58afeaaf980d070293d4de2793))))
(br 54
(k 7 11 0x298fab78298faa1dbc9fae629c9817cc0d4fa439495171eb030d22e261e91ee7ed17c688fe908f58183d6caa70e07ad94098f59d9564b32a3cd04d5e401002060f5305dc23d86903614104e06a7d20ffc6f9d3985373632f907e34afe81f95d9d6f374a6e6be603f2c600c1c9e7453732eb1f5cf)
(k 6 9 0x1db7887260f70e760bba45c85c746ed6535417900f175b78fa865c11ff9bc05a1e3ade7e879e00d2673430079e1f53f4fd)))))
(br 126
(br 100
(br 214
(k 7 11 0x1797cc5d6f20080103ae8d15d3b7b0047954b5c1c246baa4fdcbe749537b872a55e5bdc3f74a8f5ce83d61f8d6b7b2e7c2fbc81d73378bef2ce820b52a021f79952a5f8ff8388e07838fc8020583a6854a381e74de2eb0e54307ce97e8d19dbf57cf)
(br 60
(k 7 11 0x78e9fdc580be98ea48790100c03955b01489010f4d09a24d087fc49cf6f05c1724afc83600ee96e2de4126859ede27e8027fe1b795fb03f9bd975bc9fd98824b9b7ba41e45e857ecec0fff0411458029224c788070102d3916016747fe9e23f52b797f31246b87d38923f200b3a9ef6ed08b150f7f14d7341)
(k 6 10 0x14ae50289de36f205c2a920ba687622de0c43fe3f10627ee6505f5b1f90bf4fbcbaf3dbc1ff1f8e08fa83b003b19bceeb49fa1ee61ff9ca2ebc1394410f6fcf43)))
(br 84
(br 180
(k 6 8 0x17c97cc8601e9caf0a5382e435f3ff05d962bc28170b432eb0bac57851f52140121a14ffc071f57f3)
(br 54
(k 6 9 0x585e5fa2eb2778ffc387dbc21ec3fece2fc7fe1dbc2e8bc9ea4a1485c173fb0bf2d3ec7da0880652149ca92f617816422ece1ed3ec7fe1b05d04175c88f17bf3fb3579)
(k 7 11 0x4b0e0845fa068bf4fb47b69c143f09c210a3fe4ef3987590ac7fe09414bac2f0bd7c45d70a05e5fa562531c3bc87b10b783db4f08bf26bd87fdbca70ae566917796707fc3ffc131a18179eda784c60d8ffc7b1ff8f61ecac6cfecd5e57acbe4016062fd0fc5a707847b108fc5bc2b03a027fe09414bac7f38517acdf21eb1edbdc0a849ff8172b1b357941)))
(br 80
(k 6 10 0x132d86f3d19eb6d22a0f4b62a2f78745cbc1659e9ac219fba2b1d170cf5b951e8a8082e15856c2184545dad2391a4bebba1633ce4043085c6715cf5b03)
(br 88
(k 7 11 0x4af6075ecbc1613585ba0201ebd62743c01a74fd734302abd60f150892bf01c2e0edf9fd97ec7b2fcfecbfe92eb0752b0e3d62481fe3a0e4bad0f2ab23493ac922fc9256008fc8e82a7b02a9f64a2e5ec8b15691f42a652b0f09a116e809725f0f954179)
(k 7 11 0x491eb790935ade12adee004ac4a3d6f22547da2547acade67495015110b839f683d656df0a044e4069f68adbc15875742b95798701ee615c9869112485eb50c2f4750c2f321e783c44d057a43d00c28ab158ea1956449948b1d150b8f5817790f141c7)))))
(br 176
(br 94
(k 6 11 0x27c3c55023280fb9154100095bca0b7b89d0bc27797c6fdccdd15cea0ac8649c89a3e66e8ad65047ef2fe1fd5c9a2bea808c287d43d643c41d0be4bc5913bf84f24e379ba2b794131)
(br 102
(br 84
(k 6 10 0x15af98223e2fde2b87cc2247c856fda6a3d6f2034a7111257ec24afda77f087b0453d6923fe15afe8925fde12778be24ef417927)
(br 88
(k 5 7 0x7a8941103a93baea4fae41d13bcbe6dfe277b7ba48395eb0ff2b)
(br 72
(k 4 5 0x2b571160b95ab8f98564ff11)
(br 204
(k 7 10 0x4895af93ac158f595cbe1a00256be4eb0ea9202644ac34e48b0753445ab916248fc8e8017515a68f58f9849031340ed385f18357268f595bd8ea590027ff751954eb29a0753e092fe8f890abe2004257cc2fe8f8806be65f1595f11)
(k 6 11 0xfee5e33a4ec282b0f6f17c59c2b1249f33f8958fc81501845241d1259c5ef08afd8495d6f72ba70039207a8632f1006fe7bdbb4048fa8467cc1f64435fc5347e384de3f209dfd5c26fa74373)))))
(k 7 12 0x443ea21675bdc08bc87d6841256406221e43c0f578e8f25a9ace3290cd487006ce1f117e15e419c3fede79491e45c32bc9fdd0808c28d5e50457bf8a1c57a18c961689d67bcc917e922ea9dfc23a99c01ba8c24abfa1d4d50ebe24399d3bde49cc40009f88c2879bdcec3b1ad085596c7985153b0f19f)))
(br 76
(br 110
(k 6 10 0x2686054040dc3e143987111eb04c558885c546b4205d6f26f852ad0c2187ac8010f4d0f22e275a344fb42f8bade4940b8982e0f5888ac382213350f1)
(br 100
(k 6 9 0x3d8432733de87b5e87ac8730148844b38087abd34792f89880fc5bcf24f5a1787bd9c273102f1767a103)
(k 7 12 0x8b02f0103290c6f413173740240d7dcd10c50efd858c019482fd0c494a42e5da588434eb2380cbcce03cc426248192bd9426700d4c0b8182ece2c9a84e8662dfe00cb6dd291245e13578b891091343d5e030926a43130c44300c873a7ea0f5bf0074306c2ff2d200d315081abc2600dbcf2c60f2621e130c40c94a40fee84d42f75098bd83103174fb)))
(br 116
(br 102
(br 84
(k 5 11 0xff806dc81a06494fd29d3bf8439474bc46fbf03cc6065ea4e29cbe3c26f410ffc5f393cf)
(br 68
(br 168
(k 4 6 0x214e64ecf0e5033a97e8a7030f6f)
(k 7 13 0x53cf597c42e87b78926f116060697c5247fefe6ce2bc8b7f14f98bfd3fc1fa8ea2c497b22c7d422095ec3e6056ce251f59f322c3de1d7f11f919202272ffa7730de924595e019f34a8bfd3fc890fd474378b0882b01637034945b38947e42d0debac1372ffa70ffc0f1788040be1c10125ff1d00584073af08a9070dd1cffe141587b7ab80d17f8be5c24e00b8704016f5fcf))
(k 3 4 0x24c2f0bcc76743fcf)))
(k 7 13 0x439bdcd453ce82249cfad0be57092af128b031fb38691ffe0a1ce137a08b11f900c5ea2bb385e206dc9fd85ea2fb38ca3d67fe01c38ff81ede4e17c9c7fe93cf310af953752a2f8dc3c745433c3ccf95156f71ca3a0796446b41562aafcf3eb0ac0a8bdbcbd65f20057b4d1b95f9381f9e3a0dee3fbb9e13795e23a4c3f3d04c71c209bdc3d96ad9f))
(br 216
(k 7 12 0x900e7d108faffe9a1f47cc7e6741f4053403594fa3e63f24efe27f2c17fa7f8234e2484f0a088fb49f2bb127cca1d0f54d0e14517fa086309074867409249ba3a4e6afeb20fab2c116fe20097fa7f83f51d0ac469c010021eb163480524329b8067cd3505ff3cad003020233b035b0a678dee6ed417f3f)
(k 7 11 0x1c212f8bf92725381a7f95fd50b1094faf88803008f984f9fa83c57c449c1f424344a04a7c04ffdfc35374060ac04fc4008f981a01110e5aa0957c4675e479830443ea0bc4241112af8011f3004449de44513c19abfac95a7f3f)))))))
(br 116
(br 102
(br 68
(br 202
(k 5 6 0x76acb780634ac8065fb31e10372eda702c1e9ae6078695d0b374a70f01cf)
(k 7 11 0xc4e603b5bc7ff5a1ce75c26f7b294c6090ffc5f36f2d0deb24f9e0787c40f215786897e83c8413af2ff0ac5e602cfa562f32fd1840bdd47eb83d341a624032ed591881a37cfa74ef1279e1585db4e4d730ffc1f90a25da9ae6c6158f69a3f501306c987b21739d01ee607c9b785e01b3f09768dee1310ed6ff))
(k 7 12 0x9d56833b7938173a05e790e67398179e5fe0f6fdf9e9a678b405e78fc87fe0ffb78376fcf5707ccf6058df3d363e41ff09cf6348dc1b0eb204935cc0b02c9ae617eb7c37016fcfc1cb09dc1cf13af61d2f30277b9306ede73cf13a64af9e7e0e5998e51d0757b406a1cbda3fe2a41a3fe4ef6fbf0185a3aaf681f7e37a3cf88e93cf31))
(br 86
(k 7 14 0x7b9d93002de73cf09c6f13b4c0487689e0902eb817133d82ed7b0902b1876c727698067289e0b9ce8177337b041d13c6f4ee0a8875e7d682f3ff709c20d87608af6f2bd3ac064e07c93ac065f30acbfc5f39313f4174f53ff05c7b03e1cf31)
(br 94
(k 7 11 0x1d03ed57412572c541767807dfa7d8637337b48fb50534d365b7b833c577c72de8e87ad04e505c4f2d2c53a889625a7fa9c7403efd3ecaf289f681eab17b4a680ba58e80f42c768d25e9b021727da4f510ebad0bc37bf0a084fb7b3dfd406e2a1f3e3fe27c7fd9ebd77e1a5fe4bd489f681e569d610e2779fe5bc3da46904ad37a913ed4731)
(k 7 10 0x1059e02c4c57961345726590269b5a351ca9659078ea1a4543d7b4d1037c1678a87df81ff871d40f03b4b7a398cf8413d802c24b4d03b3a185361cd55a0ffd0e06e905cfec27580f85044eb2bc1a064e0180f1eb93cf3181))))
(br 180
(k 7 11 0x101a68154d3ef07889fe4d0a4fbd0396c704f15004018b8f5c0e585615809022e27985e5c6710b022e7fe1f5311163a2145d041731c74b05e011ff9bdd341f51ff9bdc741f50f11bc2f00674c6dfe7085ebfa9dc17f1fc01bf03ea1e7f471fc3ea0743c3f87c76b7981e019507d41d7f2ed031e57c41f54b3133)
(br 132
(k 7 11 0x45818390bb47d537749f05d3fa6622053c208f5863a64f10627da4f4ebdd14e3839938dd1d9d03ae79602a9bba03417f0ff001799d0deee6128dc02bfbd200515010f87074130f105e84309053543965098c09d8050b9798e4f0de62cb639c80826374b4d25e098a8c231030b4b)
(br 204
(br 84
(k 7 12 0xd42a5089cbe30240a84256ffa50b3e2f84a81a13967e1c873385cffd2c813d90342051393d90a77cf8277f4f8e52127585eb6032fd00d3ebd1fb8065db7e7da0fc8ec2be06847f41014fe5f370cfb7f9029f63e9928277f13af1c729a23e37f3e56363961c7f3f997f58e4e008970e05ce503871ca17874f56ffa133)
(br 68
(k 6 9 0x86744e8f97f07d4d7f027217fc77308135a13b27d8e2b97c0300cfb44a01959c97e2507ea3d656f6fe36214ed96014e42a2693cc81851ebc74b)
(k 7 11 0xa20f9e58724f0aca20207cc572e741a878ab48704cd68604099ec091d8737b8dee09e089c1789e987883e2e503c42602c4e1e744f5a3d84c7b4d28803d47daf63d63b0e3507b1d13d3a13305c563043c4379ca5a68c22b35c5c4c3dca87ac7ba1117aac10f1159f)))
(br 212
(br 84
(k 7 9 0x31f5694f806008790edfe3447fdb24e688fe1e5ee0bc17e8697b87685ee0f1ff1f13313ec3ed005a5ec5e1792e42823483be9729a269158bdfcfa59027f07889f6410dfe663ac0bd89d6d32fa10350a3b6c8fe3fe3f9d47f2b4eb0fe7da755b9f1b)
(k 7 12 0x2b2881315cb017130f165c080f04c75a6269f897e6993a11b29e61ec3cd19d0349f044f099ec2e07a6e9817879305eec14f33f1ad17dd422721c4c5e1e2662680f27982d7b54c29f88f5826a5c98699387a10740109a6d682605a692a1f11522d5a0aea8d3522a4574d830e0a9527da4f850f19f))
(k 6 10 0x2d8d30227e1c63ad80c9f17e8acea9de4e1f69d5a6a10ed1b0423ea854383ead90961504690847d50f42005a25b879f4b042c11f50be24b03873a50e05d3d5bfe84c72733)))))))))
(br 194
(br 66
(br 94
(br 116
(br 199
(br 132
(k 5 7 0x17a144115f19ab4881917132bcaf8f10a2323f20f4f)
(br 83
(k 6 9 0x2469c9e3201455220f9131a5221b17c3e47d2782641109f69c4d1eaf8280112af8d29a096f4cf014f070f)
(br 48
(k 6 8 0x12b3a255c41a3e01675bc7f9304c06af828be4a1455e1e7f0344a2642e604402250f0344c5e8740a1e0e0e2a27fe1f745cf)
(k 7 12 0x2789e3213094bd64fd4980f19312117a1e6789afb9407e79bc128784a266f6f1578e607fe7bfa798be008a3560aabc27bf8a20a7c15133ed33c33cc6f411ab5f19042e69367a7bfe8fe137d0fa3fe9d15c1ade2987c820b47cd521fe06c4a2613c943c7ac110443fd3f5cc0f06aa64c728aabc110f3102232208781226099ae1e0e06c3ce11945cf4fb))))
(br 232
(k 7 10 0x150d95eba709bc0d04e042200a98beeab10b8d38ba2c8daf8c806b9d681d0d93294e21100aba0dad1c4225e6b29e4e809a7b985d73b5a08826113fb276b5640f27c87fcb21fbc5815e1e93125)
(br 210
(k 7 10 0x4dba7d03d55c054c4b3c203485bc0538514015f500a3f34a03437aa5321a71bda25d0daf8c94e01d1415288281b4a28908c83e398f580a06b9d6836b226229a2152b406ec19b91d4f1742c87ca82a1f690a08abe101509d529d39c2be3214d7cae5e00e1f2e6591325)
(br 221
(k 7 10 0x15c3e47d910fa1f7a37956289fc05234e3883fecf33f846d7c6448bf84c03645fd5e1789908fe135f69074220fd4fac3a9a48abd44e5035444d3c07e466ad5e0a62c11ab14e7d6411c5444131bd0f375fcaf1a43f23d171325)
(br 243
(k 7 14 0xbd098a63a2b87c53de81f567d653aac33e9ef5ba07d5b759574a820a8992822078e81edd410145e0a9289b48a70922c4cd10a95a023a9e2b8150f0993a1f67af8290f3644d5c94128784a26d233d2a3e0467c264a0986a7dc8132788ad23ee10ff810d383ebe4a0781e82054944da48b0067d3dcc57a7d4a4a2adbe822f43e7c1c4f45cf0ff)
(k 7 11 0x14e1315c74cf01f84579483a2abd056ad7c2cd597aab06cbf6be4fb4e32559be2c856ad7c09c0ab8fa55904275a2fd2acffa7d3eba72503c26014f5531657af5561289d6b495e56e995e263eb0b25e6ad1d4f))))))
(br 132
(br 176
(k 6 9 0xa7ab171905e1e19059582f3f706474330f10329d6bb312907a3ef5289f22220681a3a33044112fb19876ac640ce489e220fbe789fc90a73e54cfa5064564fd50f01)
(k 7 12 0x1561ff2f93c3e8fab80929091b145064192787b54c9a50715e32078a784b987c043f838fe1213dc47a13e74017309021a507e541c27ce83fb1f373090ed4f104f950704952ae0093cae5e2094257b53ac02d5c2f071f06a5f3b77ba4397e6a024641f33a02682199a93acbc4008fcdc8bde920dd8037ee6278134f0269efe376bf1f0d))
(br 84
(k 7 11 0xcf1a5e4ab6eb44349480afe8ca0bdde57c61c0162914010701e02dd068bd0d00b78978d2576e835a25ee7280401c5006146907242026a823150b26036e40dbf879f1f00562a51ff41b72034beabeb6158bf622dcaa7c7fc0a8281abfa2f9a20f0a350ed0b1650a978951ff9f1f02a00e28020e00a2f0e787d00b449491688c8bb2ff0e5ca7d872b791b)
(br 92
(k 6 9 0x5d583c0f0c8a8ae26d10a4562f5599e48c199e9d39eb9221226688a869760388807190643de6f3d075161e03d040f1d1f1501)
(br 68
(br 204
(k 6 9 0x19db0b819917f094727a3301e250c8a8071f0e4945b0d8cbf80b441b2fe80780afe876aec135de28bd64f7116ae3d6489943fc8bbb7f2b)
(k 7 10 0xaf0cb992236dd0cc650996f745c16c25cc0f03dcc6c07b481e368a1cb742a1ccbd77e1e0e0207cd52ae34b45c4e53947f4021a1a406b41c81c046e9a9fc5b6e8086b98390d6e9ba2e1281e561a43d140f0701cf3447fdd931f))
(k 6 8 0x65314077f064ab19858d9585e29d13cfe3fba1fcae3e2445b1507f08d8368a0a81fbf0f0701))))))
(br 214
(br 58
(br 116
(k 7 11 0x1b5f03d76cb1d838a7192f685e538bc466ec3abd81804ea85e22be088329fe6eab8ec1c54c4031d9ba19311f4e2018380676055d55f2c5cd127d9ca3f29500e0bab650fa122f0bc415bf190f1d4253a9f58eaf6060ec1c0782d28244d4c130a4fa5f92c8c82aea03e47c6e83c1cbe7d3f705426eafe204df41b5f2f10b356110543c5d13bf35)
(br 180
(k 7 12 0x1d5ba4581a68024587f857594185c2f78b032b15c3c4002b21fe1643fd5cac29568010ff2f3055d2ce9b760b80307010011707670049ab39602e160f9781b4403dcc1c054c5cf28bdc2f72fc12e581838f84f9071b31)
(k 7 13 0x18150940c9f2e6ce1a2b79264f398864afb6c64afb88035300cec1c03a9d69f88055d648060ee6018afbb26028fa0183ca805db57ae85eebb06d6f2526623e0c55c029f8d280e038180654d100a8e9d96eec9b78ae3eb3d864dd3d83619294d15206dd00a0601071ba417f00ab80f7f0ffb69f20887dc7c6cac2d17a5a07dd3559)))
(br 218
(k 7 10 0x4a8ff9bc6f67af884a3f884aa903cf9d0d17f117552079e3e1532ade4a8254fcf9d0be4a04ceea50c3fee78fb893a4a8ffb847b5483c49d14d0cfc41f12a50cc5bc3e03b94e547d81c7c879eae0385f757cf2742196815bc43cf5d01c5a028872a3fecf1f93)
(br 26
(br 70
(k 6 8 0x1d8769a970642f700cfb4037503ebe32521edd401194d3100e914309e0e025eb442f436501d75cf030140ea1b988b436710c7503cf1353)
(br 34
(k 6 10 0x4599f2e338827d63b0871622cec0ca4e3b5045433c659c753b29df01e02098023a9e49ba8cf01194d0098f994a2cec01412bbb)
(k 7 9 0x5f13ecbb403026862b160f99ba2a2ed4d078a5c00ede05150104c1f95ed044de203c1e2c3ef7e8619eff24a45a7827889fa8222aea06a617b803df531ec5467968f7a29ea05ebe221ec0d0cfb45b579947b590040dd4436f88b1f6b7d7d3acd15b1931)))
(br 250
(br 22
(br 14
(k 7 11 0x3506235bd05ee62219ad581b5f8b03e610d7e2f2c6a9e21a87f9789ba0a80b456c37852152fd31002d1534f07638a1e583ea92d8bc02a60098ba818fe4a8285ee07a90d863a2016eb9e1a3b37ad72d00f931f2e8286d0c678386ce10901bf)
(br 46
(k 7 10 0x15ef4018b0351b19ab05a7d66b899261b07e6a63f43100a26a6bd667e88a7510c57accb45a758121b174177c76037e17b9a2de688fad809011fa8cba72b828a6cb18ba916cb4f0be57050c4cba72bba93f7c098293c2f70b4bdd4ec3b1bc47d641313ed03)
(k 6 11 0x33c3e658d402b899eae9e65ba9a2048092e369d64bb2c43350ff2f10be750168ad86233cc4bf41ec054d969e0bdaa951f0d805d40c16ae9c2e609f6227eab88273ccf0e2e5cf1f93e7)))
(br 46
(br 111
(k 7 12 0x380e3f2dea0b8e86718c758711f5eb3b004534f90e23e012fda70242609c7e802dea0b8e916dd6a55716ca9572946f3713455cac2d0e23ea9053455cbf4fb45b0085eedea2569c3ed3f58fed16ae9f24a8b4767ea04a545aa91d0034e009d95c16fc070480a260072c753c16904262f70b12a3e5e0175)
(br 199
(k 6 9 0xb24be785a03e780e051d4b5740c82c1cfb526cb3c6d0c0f92b81f2deba26a8ba0a3d33c7fe10933ce6e11b01)
(br 133
(k 3 3 0x5ee00b7802d11f)
(br 221
(k 7 10 0x4cec17e78041343cb026d7433505faba295bea42d4368812026c8625635364e65fa0faf8da759c21f0467dc008e636b25fa4a9b2e23d15e3b26de1695e0a578e8021b2f15c4d7c752f7bb35cd7591c4135737402ea4aacb78016f0150c3ebe2f7b9)
(k 7 13 0x3a0edc83bbe3500e8601688074300f48fc9c20b50c023ebe01c02a2530577c1b35a71f4535703f5629ab97e9b6688fc80f4e5f193ed1a21f214cfac053c16ae99f522bea50c02ea0ec7cd7a892985701cb01e0282563e92e535733cbf4298f999e1600a09581602a1805d4039fbb4412130ea78d15719e365fa0055c2f009d959a29e3742c1b7175b97f1)))))
(k 7 10 0x4b802d91ff49893cb374d417ab4fc42eb8b98d115933b1f004dd00dd9ba5ee5d9798cb172ecea02839e52aecae27b88ae13f3c1ca52ddd05a9e3d33c1c0414dd8dac82be4c7c49e5c882802c9b984c01c98a968510fc7a4ce0aa0dd80127ba7819d702ac85a7175cbcf43)))
(br 70
(k 6 9 0x860f11ff007a51f00f110501c254a86e60788951fdb579882781838062bf28bdc29a79341ec40c544a60e12a5cf)
(br 46
(br 76
(k 5 7 0x12ab22cce8730717bf081ff956c8d11d936f01683b9ae89f310ffca8ad1d931f)
(br 109
(k 6 8 0x4b856e9bb33e78b90740f2c6a04c3b9628f4ddac8135c801070b9f5e58bd659354312a4fb0704802323442b25071353)
(k 7 11 0x955925c2fd1b038273c3ea187e4c4301e544309498ff8054a838073ea1b464c00e7848be20fd48e40121e78d8411077eec17be795e03e78b87d6a9678a9881d07cfec1d4c4335e91263e3906c12006ec1f3c010041d4e9c7e42b078a5c01c577c153397ec01412bbb19e38dc8b8b2cf5f9d77c012bcb176b26a0047fc0ac0c17651f34b8573cd1935357)))
(br 206
(k 4 6 0x6daba7c8245970b3dcc1f93)
(br 270
(k 6 10 0x32f3c090a79eae4bb2c1f219a87f97881ff398f9a39eb60bdf7c3fe0ff9d95c2f74fb1ca0387ad0cc4fb433cd17baf9072ca78626d8bdec47b957503)
(br 14
(k 7 14 0x3473e74cf1b00ed16ee78f92a0c81d263e04808ff80ed132ca602dd05e66582a627d6df1a8c86a533ed12bba010dbaa7f82fc80c54c44301a98d7a47e4218a420ef8a8437517cb10cd49304c2afd68b53570542617b82aff23ed1ec26168aba819a2431cc3fe0f1099ca2afd600c5df9d816a18947b01cb0b2866a1282a02d1534f)
(k 5 8 0xd19d1bb2a4a9d8fb89a238b94fa3f2667811437d090639e1f1b))))))))))
(br 70
(br 274
(br 180
(k 7 11 0x7ad7c018f5b984f0300afea982eb709885d62fef08750b84a9e0601731c2bfcea7d213d3445511885f5107d6be2f2e6880412afb940d4d9c3aa680f5a69485f2c5f4998826136e43de1e0fb8161287b981ee5e1033845f6ce2747dc7fe00895cc01b9b5403935fd1eb5343)
(br 196
(k 7 9 0xbfa3514c6a7600c5d763bad3f10cc07948042f03530018703002a6350f04ed0f29ad3b731ca6ed53006a70e0a40f531d1ca06f6872601b94027286526475864fed0caf1947b0fdb009a8e517819be0c8bef594c90f8731)
(br 116
(br 220
(k 4 5 0x681899d253bb2541ac931)
(k 7 12 0x3b4beabf254bbc91f10fabf1087a81f621981e0789a992b9800c24d226a6ce0482eb1eb8711d6f6673ff3100d5fd2eb399a2bdb261883106242fea66189abd8cecb0ca423f13515e8a03ee36064262522bd940ed5c89996062e016260087b98348fee1e841a620344d9d4d3e4250947c55a0343ff1ff53670dd67d25032ca0f057300ed653940ccc5200cbcc1ebcb1703c0d0353939d))
(k 5 7 0x8a260997992a7d078b9c0fb42594341a5ec3c7565c931))))
(br 226
(br 116
(k 7 12 0x568781d19c4da413754d08527960784cd4912f68c91ebbb5785e0662326f4278776c0c6713530ce17466fd722616818b86713b6fc2eb48e7ae9d63975cad4edb9130c40b72ae9b65699c4cb40dec9512825c91ff27c85ee639aeeb4af074321eae5932f5723247fc7acc93fb3165)
(br 92
(k 6 8 0xb6131d4261d594264a52d103d603ed8455bc90f0124c1d1eb37c3a3cd0ed82b9bc3e5a021a1cc07e2a1de47ace5671303)
(k 7 11 0x1a8f6e576dd078eacb3d85c0c1905b1713dd1445b5f9d6a41a06de21d4403007270f960f583d61e6a3e765e86dba3d80875291d77594038843400bded81819b285e061a144f7743d81abc05bc0f0cd940f3292342489f5848572de4bdf08bfe2f700252018be28935f1870bd49fae9351f31)))
(br 116
(k 7 13 0x1ace169167d79e00848199e0781de819310944d0ea7862aee517a18b38bc648b255f0f17c121c5d4bc531d030ea03531a8994862048a416e50307f412b4ef8d21226f60d23fadf05e692fd0d77ee44c0b03e44c0c5c1d01f3620d14c3d5ca9e0783e41ea3e8fa9f65e2f54f96fc052bc5d05c3d4141a9e728fc97ae5174365ebe320bc0c8b7b19e7d619bd2565)
(br 180
(k 7 12 0x1bc03e100c5ccc0d8bcb868ce9798023993b53cc7ac05497582ce81979849975a740f00b9818f5e28bfa27c80a3fe01b947dc0107fc0d07c23e1480f3a828181e02e7d2a62fe806e12ec06fee3e0fb8d83fe3ff7086f14c4510062f2e3940d4c288c41797e10fb8d8a203c0f0103537367)
(br 84
(k 6 10 0x1802037917f45f187330eaf601bc8d8060bddbc4af7bbd1cb7a010d05ee2f1b95d80dfdc290c8bdf14005ec11bd0f03594070e3741eafe9351f)
(k 7 12 0x125217b9ec3c061a4ebba0f1a402349d6a4070d2a6745165b981b78098265ea06520a7172c0bc7aca41eb0f351f3b01a4f9004de2573004063fd20f9fd952350d47dc1da0bc0c02de20c3402878080f290080c7dcc17aca1325290084a0083f142d7501f8a0e06f23d60086f1303344050681ceb380d039353))))))
(br 226
(br 22
(br 111
(br 92
(k 7 12 0xe5072affb7c0494109f5a78695d01ebe2105e100b4fb054949e7d686120220d0525338e667e10343fe02b98f97b8278f5b84e51f1ca3fd239a19d87915d0f64fadbe260784a9e0780b94e5437b)
(br 84
(k 7 12 0xcb2f7508faca11da88012f1503e5ee6e835b25e2e014023fe02cf63fede5902c2e054eab60b3d7287d67b0179194695d72f0f48b6dd1ba02d94eb0f40a07b494e7dae107a7da07b4b78a8058a85c527a0f9a9c6f70af8287b690111672a4d92f0fb411513845424e57b43)
(k 6 11 0x3ed458b94e2d86a685e8b8f586903815e526de7602e07bd851a705d5c94eaf2820b8d24f6f05ede1fc53b03c3d008cb522699d3e43d6f09dabd63ee63dc9a182e13c5c34758b59cb)))
(br 199
(br 116
(k 7 11 0x7fa4cfc4190b94ea24d7317e40f0444c2f828be4b163b731562f95d57ac9a84a95394a2657b1942a121a5cc4c1d44c010f7301e3f271fa3283e2a0782b3a123a89af5a988b0fbac8108fb8fc98210902494d72e8293b5cf2c03c822a0553ed94240f13ed94bc27d89f63f24ed657b0fac0f13ed94bc4a894541eb65190bd4728ab381f93e913ec7aded3ac126327e23e1ff5eb31)
(k 6 8 0x1f7311cc028a83cc4188ff9cdbc7f01afee639a9815350347dc3fe623e2783119088b85a917f5901))
(br 133
(k 7 12 0x1e02d10dd688bb2c5426762441e048aaf81e969f689775a28202b745f010043c5385c2f711056eb2b44c43980f3fafb45e50400afb44c78426afa916aecb375a276068aef6a61d8023fe5f0157d4008aab98b79ca530a60ad100e28626eed81e026a3c9cda2dd7f1f)
(br 56
(k 6 10 0xfe078087c04404d401cb5905eb7304caf5101db63d65593503fe178fb9e5a182cefe58bd00bc99c09b5552ff2178ca323e6178344564d4bc4435ed)
(br 221
(k 7 12 0xb5d4321fcbef21f32cfeb24a1d95e6236d116465aca882d0cac83cc4040f1d8bea571db786a3b1f05e9da572f4256774ab3e9968a5f0637a12b5cd23e604d143716bea1a53b495931f05eca175a44d5d0c144ee5c0d257171f345ee8b20249a1e580141076f23e0ea5fba07ff2c056404aac3fe4ed5943354f1)
(k 6 10 0xafa2078092ec92b9a2012105f0e078092988fe9339b78b1cb590a67da0c4de8a17af4d25abea00e4f92f5b99672c73531a41ffdf312543))))))
(br 58
(br 116
(br 168
(k 6 10 0x29c5fe57013523fe15c57cb1717e7f01bd8ae2e6600dec55b280c2a12a73a0a8692d0287fe9cbf4a82a1e3d819d95dbcc96d8160a7d72992193d9cc2d1f7211f)
(br 216
(k 6 9 0xfc9aab13d05ab1349e9285f07c2ec45fd50265edc904d75a4a9588160fd53d050baf60093e40f0980f854c12bf8813153d8bacb7e6a121d8762e019980fbf351b)
(k 7 11 0x15dec09355904a8daba7c869576f0f69fa3e62298f6355909f23605593c21213e6fc3fe8ab6c0cf4c47dc4a81396f6049ec2565350642e1ec54061289a9b38151b1aa365e21adf8c9e10541eba13ff090bc42b978e4803a9d77b311ff0b112815759236c3e541c34ae9bb2aae3d904652e9a99200e0a2a9fa63c21b68aae09b74530a87838bf2c9a94c4fd31093ff3f1)))
(br 132
(k 7 12 0x2443998ce87313d056225372c660459c5f187312932c190661cc5ec0403e435948700bd81a87008f4cb03c0f0105dc83fdfc40906a1c7a1880978949a9ba01a081d0ff2fcbf01022365706434bc504ac12b5c7cd1614ef67203e5ed94321a0225e3a1fe0744eabc769cfd41d2ed2f300d2b275978afc1d06abc0d04cc7b32a2c0ff29357f)
(br 196
(br 84
(k 5 7 0x37285b2902a5e060a2f887fc194fd0115e02c50640a0f57afd9a8935f187)
(k 7 12 0x2f58780e570100e026a009980101402b6099789a8011a53acbc40f00ad8fde060056c06bd6fef201c0c1a018281ecb01c5f0d7f017300e057f9301406e505d0694816060ae5095151901c501ed22d868070f01350f7270ea63742603177280600ca4560596c5403170572e29ba178983c0983ca414d493873b))
(br 212
(k 7 12 0x61efa4cc2bad8ae9f317f540d9515e4c0dfc010145ff6a90bff97cae254016fd671ff00a1a0143c0602e600c364d4c2d8a8bb15dd6898a871162a2994dd84f167cb033b052222d8029d62f88818dd00b48acbf191bb16cb20a7a8198b65a7e8a88205c525ee0a978197acb8a01994937ff8731)
(br 220
(k 7 11 0x6a689a2cefeb60d5942fd0fd57dfcbc445812260d0357adfc0d04628186a01c3a7c80182a7c800e281af5b98062d87ea06f20081a4ac44140dccd11741ee5034f901a06018263de0c8a807d21fae98ff979b3a98f60f11ef2468e2821090fbc3b290e0386818b6293140c048fc43eed202e507de1c872b2fcb603051531)
(br 84
(k 7 12 0x8217658a85e1485eac0f08e5818fd60b978aec018295b28f614888b6374053ac3b5394e0e5f1103005263975d6c4fbb900202a54975c561f58692f7d327ed381833762ace2d87ac1487afd9a9765e8fa12ca01a1eb4f92f71a22a0d210387)
(br 68
(k 7 10 0x3c1a0a011945f49bfb75a222d1e20bd3b5dfc056c3d899d2536585e6eaf9ab28261a868561fe3d8d42e9d6fe5e20441fa958f597ec25e90ac009588a2ca73bc5530f6088ab3e589a5f4981226374043417157f03)
(k 7 10 0x16c6a22c56ec5b16c54d1651940c00d8b94098f78322ace009fc4132f11ec7b9ed1ed740c957fc131957d4008ff80abea0557c956c01bb0145ee17bc38f6ce067eaa615c140f3d16c5b650a868b62b8942c0c57d14f9))))))))
(br 46
(br 218
(br 116
(k 5 6 0x1cd741ff364c47e2ae07fcffc736f4ed1f4168147c64691d93)
(br 196
(k 5 9 0x1ff4051305bbd050086bc81f905008032a3fe2e83ec7a8b77a0a010d73005531d93)
(k 7 12 0xd68804099589e7d60668aece55b02a4ad10f03daa68ad89847ea9c7f44cd11d033b05a05571a203571300d5a5ee9f2008356509a7880a8780dd802b616c160a028081a0806084d1574f9db4381a058182988ba0280a9f23fe2b84c01808060a82f203414c78400e5aec0a53b4a226688a8e99765819d816d10aed72d16c1434030153034212bf29270e05316f)))
(br 10
(br 88
(k 7 12 0x164863788bc265207cd0c312bd645f2f0994f4a5c1d27c44d4c9727b81f343298e8a64f4b89bf88135305eca3c8981f3f13cacaeabc1593dc644f1d09dd832a0bc882b29e25e20621e398f82eb20207fd64653114e5122d95fe4651f329b9a1df8316e8057c5ee1894c0f011f5b)
(br 76
(k 7 10 0x164445c152b14e5ea20958111551bb05c032b3942d8fe8ba08d1796f970445ee051b9173fba122c2b5907cf9882183fb423241344745421b99a23d621d68981d430f026865687fce6394764c7ca7394747284ce51d1fd078f8e53f541790353)
(br 92
(k 7 10 0x653100db100654140d68c98c8bdc3f72f80a7e21267e22bd21464d3ac65571d04c13256884eb1d2444d0cfb40ea7d87293c7e4ba1aca00878458fc86898736718916890985733a7c8e8539955d3e40d539faa0bc8165d069a241931f032b)
(k 6 10 0x164593ed5102a82564ba7c824fa84a455cfa84029657d05440f9942722e4f87f742a372005722f92a3fed9bf9f002818fd57ebe577f9412b31))))
(br 266
(br 76
(k 7 11 0xa152f22769747c14593d1f40a5daa4727a36522a4156f2a5676c104544409393ddd0555a0a84d4d0c4983e8802888dedb0287f5bc4bdc0265c7f40b179b6ffe220894c5504150bf2ce5531d0bd6e608aa5e55a3cec84353091303)
(br 109
(k 6 9 0x2e4076201cae58a24ae586a51e9bb5906a7d6ad32cffd0c071942a32095e45743095a403091353)
(br 175
(k 6 11 0x10cb2ad002560aef8431ef4b9a80057fde50486591f3569ff8261aadaec210301af23e04acd49ca00c3bb21e689a2e12193af641aca4b89886011553)
(br 219
(k 7 10 0x395be07cbc4d43eb568bee008fd48951f3910c02a6bfe364c43eb1ffab4a6864a8fdf83e59831bbc2f12d4aafd06ad126591f39344060f8084eb4f507cd7ad0d4e9c1c37e627d66e9aab40304abfe0857fd05e43500cc47c0359a916401688f9c81501384131f4353e9)
(k 6 8 0x12af2d95687d2524c7cb2223910c0b00425e41f5687acfc40aa1c9a981a84ac812860bdc0307048f583dd9006559c0993531ff)))))
(br 196
(k 7 10 0x9e5d012d0d27685dab1ccaf06454c4bda40446de4731f4747d2f4ed014348301a7e27900cb6e60abb620f20a05978862523602f6c0b16828182d0d2b87d311b0195006732d3442d4319174e52d1d93)
(br 116
(k 7 11 0x32c76350542d02a9833960145e232753bb914cdf07cf2ca74e2f59d85315194c40c8a84c7cfa6ec16b48195a1a4b47ccd90a82a1213530055d175b2bfe7db52ae14cfb4d21d6a41353bb365265e229af682da903210ffc7fad026fa5d1a4b47cc1fc4c65ca0a9fc2e7da0ffd3ae11f9175b2aecb5200454153eb054640f1d009a9731353bf)
(br 132
(k 5 9 0x15c835d03e45a1a2efa45636106ec51148ae56620fc6fc0247cc725e2bfe9350a21257cb01)
(br 212
(k 5 8 0x158864d2aae06a5403933b3441e65454054c0055d7c402c555de42d2d81495571ff31)
(br 220
(k 6 8 0x152ae3f81815af58e9a6ed0402819cc2080b3a98917fd0843406df812ae7e23e92236489a4147fc91d931)
(k 7 12 0x15a24a831db2d2ff002bfe019a2030d47cd5a9e20085a06bfe8254952bfe623f25d96c1b0f01412263a819763a81a08fa2f7313b02a3e601d482b2d568563e60adf45ef52821f45ee3e6a9310152b01535714c0500988a9dd0281e0376688c57b4008f58a9573b152ae0f54107ccd1a9310321)))))))))
(br 116
(br 26
(k 6 7 0x2f680eb407866b62c6f8182665018ba099826670269a5253934198b29c198b3b24d164d4115bb)
(k 7 11 0x3787c5a0fa76ac8f6132c8ff845169ff85db16a8f9f897e212a53b436708bf45db10f82b981920dd8288c8f985a5d7b196a72e4c4d0ea82a228dc85f9340726f6413301e9a033162a53a8dd9d8ca2eabd641313b41febb7f129c252eb2dfb99ab7f8735d0fc55c6d9ff8e6de9da39b2c19bb932eb))
(br 132
(k 7 11 0x9a2b21ccc4f198ac4f51bb0af5101004822e07ceec1fe52194bb4ccd4353f86667279ba0c86bf85e0d35db034367a32d9c07049cc179686abdfc04978b9c331e4e797766a025f2488f4ad078c38048f61c2b6729bb03a7eaad0dfad29bb7fd305a1a4ed2eb)
(br 196
(k 6 8 0x2ecdd0080200ad8265e2f203c05ccd4ad015cc0781e0b03738700a14899ba1ef20d20a09869485e87dd73353b)
(k 7 10 0x2b654980f015fd19526bbe9014548a8080a16c54040100c14baf2d9c05008136e97b872be5e26e8056cd4688b8db178ee9a85613ac7cc7ef2e098b62a03cb03c976581c38b66e878ddcb13351eb0acbf6459a6bf72e2789e052ebcb027bad109f2e07d239897bb93876f3b)))))))
(br 58
(br 116
(br 199
(k 7 10 0x17c641b029e8326baf6833266201d3eda70319fceca04b5c7d10f3bd998ca03d45e6667e5898b8098fc875d503cf1757b42f048ba0a0bfcbfab9ee63299e5d0f935307b56111943c0ec1ea0ae6591335)
(k 7 12 0x7d6411500d726633ccc5c135305fe5265994d4bd531174a24d4c84542ff03f269d62a489275d6bd998fe18dc8b826a60486cd4bc4647f01b547f00ca4bf419ae914a7178e786c5abee02bbb62ae1a8c4b1734990ba8fe458a82a290225e0587adc83d6290ff7f103c2105cf65e671315a66fe5e26e8521e14d9c4d7b4079480a29b38bc4ca90b0369))
(br 88
(k 7 11 0xec215897896c317534832131943272563c87a1913f4ad7eb26605e25b4118bc85e23f886ac80e2f101cfe2a51789580d79398c5a47f743116c070f3fbc87f3db9ac8625703e4341c86838f8085b3285f2b0f791b)
(br 102
(k 7 12 0x1606038750d5f3f5333a59c0f94ea0c17064ac19330d0ccbdfba2f81c5fe70e4cc043303f52b7f10ff375a23a80ad80b009a2017ef03c020097eaf5958219d0e6c5a40b45ba81bc87fee701f206dd17c0e039e34806afeabfe81edd00836c5cc5f90d2061e1580bc9ba7281c98fa09ba4113e1fe20c353a825617b743903e5d57e190d1040ff1f013359)
(br 60
(k 7 11 0x52458edd22a3c9bcbf6002d22a0af0805a08ab7802e517be7f3808819163fb208af08d98852107741a2a0882a1a0a1e59e062e054de590573dcc153782b9fce03962d80fa233c0c091081c54cfe70153)
(k 7 10 0x1ea2c562abb0762a2082a762f961fdb2c4114822e5652b0bdc1a159cbcf9e5eb2abc5c1716cab0f81a0b2c54c42e5a69415c2cac141ead857051d4f42ea5a200f9ebd148180195a09567d62a02a6044549abb0455a7b00c822e0b8f6ab415fd33014d23a8778b5233c2907d591227d88e28194eab150153e9)))))
(br 116
(br 199
(br 88
(k 5 10 0x1eaf04df42e82ce81a3e22e3ac65cb4fd01f163d6e6078bf28b653100d651f359)
(k 7 11 0x11603e2cec00efe581e2f8c97b40f93310578cef994c4098c9972c5c03f23e60c8aa4d06ec33fa47e49f5f01ae21f35ed17b47d0ec65be4cc402bfc8136f109e0aff27d60ffa4cb27796a20263ebcb172ed963ed5ca88131fa8322b97befe24e2456a4d44ec0a8c8ca0f1d97b78976079c213b200a9e0602b2e78322a7d6078e81f0f59f882adf017aa7d79e5ed077521f731353))
(br 111
(k 5 8 0x41311448b049a226a6058072d3c0105e5a16ea2081e3a178982909b883ee4313ed69)
(br 232
(k 5 7 0x1f5e59c2279bdc34a9d61c4511f33102e3e79653b913abd6cb14c3eb31e9bb)
(br 221
(k 7 11 0xeeacd26d89da4fcf570ff9e67abf08189ff3d5c710fc93b6a45a3e03e62c5132d5d28761945c210853c0d7551cb0425951329aa7881f3329a8327503d53d441d9d54504df1ae58ca1353bb1fc06994574589e58ca622e05fe3275311da88ab6553b9)
(k 7 12 0xd262074541d0f32a981ea2b9d4bc754ff45e5876398263e2f30a4ef7c1f07bea41d1f335194c43b0cf5eb33fa4577d043502ff1ff1f4e9a43eb754fd0d42a51af1cb3440233de9d413ad13d731653815193a8e9da981ea55a995e659f58753c0b1f68df0bdd1ae3d02a8b8ba829df0a4d41353697f1bb)))))
(br 196
(br 151
(k 6 9 0x1b6d879708dca80e575d17e6a288e6792b1aa08037f105406f27607fcfacf2621a0672c0e4adfc2bcb4108acb3eb3102bd50753cf)
(k 7 12 0xc7a5967f10c43e62d5b32c827f15f958593b1885fe678bc7842f133c5e3c36203de59ee1a52b1b15c3a1316407c95a0bf8ba07c93c417f7105ed8070f2e85fa5d0b0fc45f175b873c2982cba5d605d8b9b885e5a0a03e57c2fd22885040f514eaca2261fc3cbe940c01958ec0e9581d4cbf31d1))
(br 176
(k 6 8 0x35d2a1d8c4a55f1084ea3295d48fa244ac034a22f2158a229bb18ac8562fcad04458a882a22f504aeec2fd7c2b45e131cf)
(br 236
(k 5 7 0x2c0e210ba5e22c9e81c10a089f9e5909dd0422fb884ede407caf81f3ccb032f25635590d)
(br 216
(k 7 10 0x19e105fc7e4e10bdbcec0904352411c506de765905f7db52e5e7ee82f1192d85b1516d045b6f3b02f95a0bf87d62f958172b41cbcf32ca5589585a6ab21a0de592d0d00c0190bc8215159091bc071f57dc42f2589620e0959050568237c56837603856825fa95672c27854240f0753cf01)
(br 206
(k 7 11 0xd5db5f70be1a068bdda694dba9028577f10240cad29af6908ae00c14a90264205534f9790840d0531e1042ae00828009682c540105819d926055300696814567c0d2b97b98b78120d42613ba07c89e1f96d97cdea0a2d0d5909e07c81832561a2b827ab85edee92e53d1013ca04ac8ae1f880cb6bf095f01cf)
(k 6 8 0x4a8ffed926bdabee2b834db2ff2f6d2bc857132943d150f40ea5a2038080a96c989e2f7570d6f))))))))))))
(br 94
(br 176
(br 132
(k 7 10 0x19e588884a723f84421c887be82a17ec6f41344431435ff30d58c82c089ea5408a7d8949519254ace4391ec8833189fee99e07dc4185399533c236210b7e076acfd7c2b06356253fa7d50f01)
(br 84
(k 7 10 0x2b83c1f713bdbf47c21cbcbfcb10e8fb85fe1f701e5fe1788fbcaac50c1f7cf1ff02f5fc906407159517c84aa5136c4069097b6e42faafad8fb872958e8653bc009aa3fe5fe178afc865f2277a141c008010f432f945cfe117c9de208221e1fdb297f83fb65870b62a0e98464d40045e3ee2e8b0729fa5ea417f79)
(k 6 9 0xaa180a83fa5e4fc0ab440203a1a92563f7907e020acbc5f10bcbfcdd078391405073dfc073a6fe6549056ca34cadfcbc407c28560ff7f04d0f0141cf0f1)))
(br 116
(br 175
(k 6 10 0x55e4abc3d0f78744c07dcafc3d03c423b762a22c57e787fd38748f3f2bc8b1ef1cb263a82fe01a56255ed0ab0a9295e567d6158edd8566933c96e407e79045e1dbf31)
(br 65
(k 7 10 0x472c4888d68ab578784c49878f404878f4b2932115bb15f5a032bd6cf1523e2c3fc67a7bb4c8b0af853f5728eaf5a0bf8029100564010f2f683a5e8548b2f119bb2accf0692dc861aed3e845256f1024fac821dbf31)
(br 197
(k 7 10 0x1245e3a6597d8b20e89d688f5595f7a0c87492521e578992a27da2c8b211d126de7a2b7620804d5a75ac85e728e8522fcc4d58aabc5797e93acc66905e1e0168836fd3fc81178afc0fee24be42e97e975807cf2ff1d11e2f1b938526cfbf416ff31074448e8e51d4ff313945eaf1f8e51d1fabd3fc0eb983b9ee1e9417f)
(k 6 14 0xfc1e5407cf08f091e9f59f4c2ab23cc29f624774fa33cc6ac0f555a7db181a67849582a0ebf84da4153f9f82a0fc0c8f78e8add80e9f883a3ee1417fe91f9))))
(br 86
(k 6 9 0x650d03a220219423962f32fb00d1332a989a55b29f8110d29c9a02b35a1297c43e009a2bfadfe32a7f8af0107e25011f57004b2651f50222f658731)
(br 196
(br 56
(k 4 6 0xca044feb43f3740179005bb9e1eb417f)
(br 46
(k 6 10 0x7103e457cac1af41eae0feb602deaf83eaae07c958681f8e98e883f20aafb3c3f8fc82a0ffc1f2be274904be5fd7c340ebf83c1c4903c2a7f344155b6f33f0c4cf7f255701)
(br 26
(k 7 10 0x20023a3d66e8a4bf3d27f7600376520793ec7debb11ad02b87a87256023cb3c4993dd417f0d21c97ee83ba21a474dfa0200803a22ac74cf2f7291f5344be2547fd9e0e0bc9f27ebf0bc5ee4aae9385001ab728bde9cdd4d8731)
(k 7 12 0x1f22d83eb7a0faab82e87dc14d43ea06f481f2453eab929481f8e98e880fc6b7bd37674905fc729147f63a4131dd11e56e902a7f3f5f1ba7e2b4d1247f3441f5dd1156dbccfc07d4ad7c8a4aae0bb7e560ea7cfc1c03a68622aaf3a42b417f6901))))
(k 6 10 0xf3f8ff4e04aca3d3faf8b21f47e4743ea0bf958699e32eed64bb3f9fee956489e809dd1e8a85388838783ae91f87de7d417f011ba017f002ff9e3f0ff)))))
(br 110
(br 214
(k 7 13 0x29025110f013b19e75dd00f3ac5af5a18e10fb98c2751cac8d507cf011abf81fe1fc1c6c0221e1fe021ab3a1fe36b20047c731b3f32c153284d3fcae2c8ae678487f8eb969204c2b0a83e5c580f73354305401379cc7ac0aa1c98e94307e1e3901593bbb0041fe24a187e5903083888784c7c099f8965bceeb4d10fe3641cf06c0a43c3fc0a9d43ff2c153b01590f1)
(br 202
(k 7 13 0x42d80a08d4005ff3f9c3a54e2ca3cc7c44516fe0f11a81e3978a32f143aac86880474225607bf7535041e2fe002bd6f26a1fe00800879a8015987bb04da23143c06b407ee80ae287808789d875cb01e235a688caba0a9965403c587dd8752b45873678f580f8b5eb417f43)
(br 250
(br 116
(k 6 10 0x24c55240f2c8880f11ad3b02665733503c0fa1cb344655d1943b458a9e801152f4d45f0d82a0b161f760b5d402bac58592b87f958b12f5b99645eb93417f)
(k 7 10 0x17a308ad642b3087a2e260040f11a101fe221e22a7601e2a039609a7f76088340208806ec01ad3be90021f3f052ea010ff07891608854ac0082101e779002e63e3d6164ac3fd05fc3b1fc133b7303c42db141fe02fe048340f10f3b7935))
(br 76
(k 6 9 0xea1ed59841d078ab45c29628abad430f1521f430f59e443bb0788a887629e892ad1d42a2bbb4359)
(k 7 13 0x380bf9bacb005fdcc3288b2ccb0f1004010ff03fcbc40b8240abedd6897ad6dfde44d1d57e2206ce4ac1b01e15babf87fddb2d640f0375e2fee920b2cfc0df7e5eb732cbf8b20487fab404d64bcc0495dfc3a1fe5602ab25e6ad8bbb0ca13730266573bb3503fe4fdbb00f15bb59cb43)))))
(br 70
(br 105
(br 116
(k 7 10 0x5337806e60923261cb9314f3c068ff93e4de731273d277627b54f16495d8fa5f2ba9c27faf99eaea77f533ad041bd25394610f318bdc906b3c953ec026fce54ff1f92bd7abe3217cfd4bd253ed31)
(k 7 12 0x535d84fd296e98867f08ea1f3cc3988d8be95128249f98e8862064c6f77429dd9ca1f543988183a3d1d494188f8bb9fa229867dda999e623ea18c281f387e6e9baf23cc3a14c46c7ac1d47d4fc06818170d0bcbf4130e626614e739d00311e9793943eb9f5a0f10ff))
(br 111
(br 84
(k 7 9 0xb9f8823ed7ef07ede23f71257ecec3d6781a3feb79d99e66108f8fa8e51f07e847511036ea1b0e1eb3cdd1f116db113b03ee3ecf1b851caf608494212fb49ca7da1e84a16ea521709f61bcf6143)
(br 78
(k 6 11 0x9f60f43fd961f6b38ea760f4ecea9a017968f5a18edd43a9e802752144b4a99482f0ec583ea0d089ba6ee78f99960d94d0a69f82487f86cfb47e00585e71eb5303ead23f3b61)
(k 7 13 0x7c3ea37a250c1f103c7c0f0587bd1286e6791eb01f5891eb13ed12879e03ea3d6cf4d09a5217113f33f2c00a7d80f016903c294fb13ecd3128b43112a60756c578b23b52a9a3603e2d0c8b3b3f6707f63b33c3fd3407a183a1ff1615c7fb6102c5d0c3947bc74fc4316c344fb1fd3b33ad)))
(br 117
(k 6 8 0x6883bba0ea1886f621b08bb24af78741a9bcbb1f3b4ed1228610c3e4943c493794c91433d29)
(k 7 12 0x3f1b06ceca4039287e193b6110a0e1147a216c46cfcc922b49487e69614d08531610ce433106c44a6440ec4576311a5877403c5924ce355d8ae07ad254cc50c0da683f2f0ec4a4369bb10c430db78825692b8bd244d2b8e9894de8a5108d8330883e8849690363b67429f80bd835290cc0caf85f435ed1f82b9f68be328635bb293106a17294daf))))
(br 86
(br 190
(br 197
(k 7 11 0x3c17130e616060c5941e0581a981ae5036adbc3981a7fe5f253cf094218947adcd26628af6501a1e780d0f40f1403e69c2eca1f8c34e2f502c5c0d0eb40f434c22935006ab12b2a1ac8050910da467a1c98b2cf0147e29367a7f9262bcbe73dfbec5ca6b8e61acf257f9d)
(br 219
(br 236
(br 102
(k 6 9 0x41bf58aef1eb0f78f98ca492f372926db64abc07cfb1027ea1d68130e8163fa925e61ea33cbb42d9768fe99e3de4b4e0fa616ea08f98691eb491f479071041ea7ef59b14d)
(k 7 10 0x2e731bade44c350bb45ba3981d4acf7c9b3d0d940d1a416e67967818062681606f63f0bcc822fb2fc179a187a8947ad95641f501f2262e03e40f9ab15e1eaab4ff2bc4a3ed5d3b2a18cba2728733f034094ff0369d950c211703ad))
(k 7 10 0x498fb84ed06aadccbe47d039f88437d7281e8682d5b787310cffc03a1a997c8fc73c3d0f4243de70187fa204a123ee208c47c458b95fc6a5f203426b6033f10c4b2bda5da7284a3ee035ccbe45fd5ed07b56253f15ff79))
(br 87
(k 7 11 0x71e96c0b1f0b372578b87d4098733c497912a5784ac8fa5b3f9d01c757db11f449190f57f0d07d432a08ece90fa9fd08c41a5240e8f587fce85b05816ffef207f85da7ef419db109f2821eaffba162879d590f83ee9dcf1b)
(br 76
(k 5 7 0xa4171ef03fb5a39964e543bcd083a0d1eda23fb7de061e80c430f31)
(br 54
(k 7 11 0xc4435913deb2316f00d275df9ca7ecb9e0981aca0581a987505ac8173d0787bc291d1303c4ff050f434751d00f91fd41ca83c5b3dab650f50e0f9bcfc45b731b75f9e073a024213d030c4b20987aca6da1c0c597f39d1f88d272aff826fa9f23e21646b3a034d53e4bfa3ee17e9bc3d211ca426f4f91567ae55ff0ca1bd2352f979)
(k 7 10 0x539887262bcfd73ce503a491eb3f790fd4827ef0fd40d07fb9a7e80d07f8be53f5e403e476740f795928492f31f87a8f585f24f50fe1f52f9175ce97dac81ef05c74fd406ac9e526b40690cad163281a3ea3294d0eac01a981a87792531))))))
(br 250
(br 102
(br 159
(k 7 10 0x31cee8090d33c041f58697988f0d3501aaf0ff1aa7dac822cf17d9e0608b3c044ff0253404b296d7c34fc13d4bdc22cfdd33c04708f8572d028f886988decf0159e2ff4ff01406bf5e7af8ca1d5743)
(br 71
(k 7 10 0xf47e40d211f88139e0669c0c86a7dac95edd23c34d4124320c8e8924ed650d593773cbcce90343ab207bc349f60185c9f79f1e60755c108f9a68f5a083d9107f55e01825a25fe9fe03416249e8f58fb49124979d3822cf018fa1a014d3f)
(br 203
(k 7 12 0x1d475950d578af2b0c8caeb9e0079e72208bbf7b944aedabc9557e797f83e86b28750d8f33f74af7ef728fc81ef064fd474af690445b4a86abc0106865191dcf05dfbd7c17226443de0bbf78fcf499e67ee95ecf010247a009d5f43401de4345b579883ab205e79fa82b27d9c99e2efde9a3a8359eaf57)
(k 7 12 0x374213aafc3419435fefa43a97687d0d008bfc7cc7b1f5c595e1ef0047f4ae9c01124321f587f8bcc24d387daca623e9ba3204ad9f86a685e20501a0a1e4365409cf33cbfd3fcaf1cc05790646a0f43de7e1fe2f31ff0d01a0a07f80e7d381233f742b425cd9e0f425e434fc00436540109594d9d021e1310ac823f79e5))))
(br 88
(k 5 8 0x3d686ca03c0f0f8f5b99e684e93080c9e435ec3d88808f585255b08bf0d65a159)
(br 116
(k 7 12 0x3e8403cb00c1e00cfeec1bcf415767e23d6034b42f87c85fa6f3d01e5e5a0690b9d68062e8f594046acf5856419434b43636cf41157eb83ff650d1ff0650d2d0ca1a069bcf414fc4c43455e1d2bd7bd9407cd689ae8c22ae84afad650f01605cbf5fcc0bcb2254c1b3fa10d11d3fbb1641f26885da2befd94267468c4a9d68181243c2b09655f019655f7f331cf)
(br 32
(br 132
(k 6 9 0x6c1b3d0321a0f88d888ab111567aca088761eb03a035a3de00474ab110043f5b4252006ac008020b563de3f561c5157ba0b19e6f3f011f5)
(k 7 12 0x7e3f1008052f3a8fc5bc7ac0e8fd4fde40fa87bcff3c0423ee6008e66f3f1ff1eb07a025b05abc559eb283e015307303ab00cca3d682f25780cde058bd5e008781d3f502c1f3561f9781af806d55783e7d083d796780f9171f156115787a067e3b0d33c1f0fde59e06af01ad))
(br 158
(k 7 11 0x3fa11f0030f59502b7876537306f39474fc0c1eb29b281a008781672b853ec3fdd05fa1eb538903a1cf00c0a53398d129a7d80300cff1400a988c4e7d6800bfe888b61a1fbe273c056d8039e1e68803c50897e4121aca623d9d42d10ee82c09088f6290d17e720fcf0159)
(br 105
(k 5 8 0x37562c8182882311706257ca3a831dd05f9ed3f0dab03aab088923fbb60d033d)
(br 95
(k 5 10 0x76ad130160fc7f4027e21fbc8f58e541cf02c0f9b117b94c43f0f27a213bad03)
(k 7 10 0x625588abc010151e2b3100b5622b2729bb160ec48010f2d8be16220607f6ad5e131655e62006ac4405828f40212404fd43d0f52bf940d84530263d6760423d60614e063d6a603a063d677421ca3a0601a9806133bad2443d5084400c4e787a1a06af3106c0d8288852888d9e80d310367a2203015929))))))))
(br 202
(br 84
(k 7 11 0x2b203eac5e3e2ff9fde4d101c0465430ae012f2c801c53f90c3c7f42b804bc7565078f5e48120090c097fd5f0cac902d5d388822218c80443b7404c55b030220ca184b283ad3808645ed16c323ff62e50243e0287dbf437968257c4bdfc3401344090d6500a010f58ff88bdd4ff13b516ae062ad943dc481a185fe3f17fcf)
(br 48
(k 7 12 0x7f10b78fe5f1418f8de068f8180d1901e765f9d0347d0c2f81f2ae867316c0f3f0041a323e4a83ea01346bae240f009f7b79f8803e90fd7140be29d8ae04d48121a06e89fbc801e900c006247cd4f142f37f0eaab03d3ecfbc0e848b4017eb1574faa34af7803171217dc7b4fb9d0f943cf0579faa68c87d422178443ea061942cbf248247f0d194305209190159)
(br 132
(br 102
(k 6 11 0x7be9c094d0044a8129a321b3a04905ba07f5216060129a321a048087a80c868247e41f869fbd7c0c8681f1f70347c4fdebe2ffe900534af57b113ec2d048e8ae0b0480c090d3f2f)
(k 7 10 0x748564937de581d1fd3f79d83a030ff01f2490300b083ea7e0484d5ef01868430503e434af0084ce83a08bd83ea7e0681f1dacb6201804017b0bcd947e1ea1a86a523f2f1eb00f031d08976110bf401bf0361104418eb0887d594113f2fb))
(br 102
(k 7 10 0xd13f0af3a6f4310c0d07f8a55880d059d3f51243d47acfdcc1f30349da5da014120d5f3f50bdca24eb8035f57837a40516c7cc0d0f9bd85ed106a48f59fbc8048081a37a80a7d8bdfba820083e406978d20601dd2f303e863aee83fe9d0d3fcf)
(k 6 8 0x6a750c13004647c0d3a805bc029f86a19474fd0c0321aca869fae61947ac76029fbc9ba0107e0672b2f4872819fe28cb6543cf)))))
(br 84
(br 135
(k 5 9 0xb82f0fb9097db6148281a79e57f019657f0ca42f61743)
(br 189
(k 7 11 0x86c44a23dba7e5e438ebce3d84b28526abaac84a1b0253ff1ff5903c0725178f8df64f51f887dc2f14343f0cfe81fafa7f80e8f9ee96221754d072034e3a97e41d538de2fd872f304b2843ab2ecb6021e03dec629e87d487566bba97658a480ac9fa8eae5588947b10eac3c0cd59d5940c9f956923f12ec1f53f6fd595ff)
(br 171
(k 7 11 0xc804a41f80818ea032fc80612ca3a80406088f6bf20478425947d44d03202f637404b60613425961c0497b940297b942f4ff5f012b6651d4025bb117e125e9a0ac040cba83e0329fa3ffc224bc8092b969c72af8962011ff577f)
(k 7 10 0x17212d58bfcd7244651cc5807720a0287d48756be6b81401aba707a05818861f56e510c04a695f74873f90d64430f2f03e060bb29641f1f51e61c01d58e5037b0b85e02466ad950e84049788bccab1797d41ffbf21c865ff421940b574e2ae541b055f11db))))
(br 48
(br 116
(k 6 9 0x247b570fb9522527c81217df25b6af3a1757db64a9b6050f00838f9f880cce9bc1cafa90610f0700c9f21f7211f931ae4a6f0420f9051f73)
(k 7 10 0x1954c1e9d594fc1ed5ac82e0c96d940c8b9d8750c88abc4787ab6f2fe7e0c8a43ea0c8886f3faaf88ea3ee1ec25e5fd64345b07c2c1f502c5cecdb0f9cc07714f4fef27e068f43ea11590301c7f8907c80e531f03ce9031ec92fe53790340fe2bfa81f50a4c38b3a038f9f887f5091f703cea1edfc061125795901))
(br 132
(br 102
(br 203
(k 6 8 0x15e3a37e9fecaf178eaf8010917d57e831f90ea3ea7ef0e4bd7d3fc00a483bd20e87f83ed7b07da7e921d2f3074caaf414d0bc1aaf57)
(br 181
(k 5 9 0x495c83ed1fd0f7959720395812049081c347fcc9072021a3f34e07d4357c0d57)
(br 159
(k 4 6 0x1a355793ecaf1d00d5fd5006540d093f)
(k 7 12 0x248681f53f4d3255e1e87c2bc90da70410445e63fe07c8fbe48d8217903df923fe0243fc5e69a2fe557c3674490321bd20657dc225e6539a85765410f4f61913524578e8321bd215ec95f7024447fc578bee1a3fe3f1e12f30ae0247869a82686b295e3a833fe15c040d075e424096fd3741a0369d3f4d4064353c45edd303b2a1f54fd254120d1f71f897989f61d419d0f5))))
(br 78
(k 5 10 0x3ea0043e6ab0e8fa87f83ea0ff37de581e6a02444de01e28031eb748087d4fc0f9124ab090161)
(k 7 11 0x13407d5802191d1100e09430352402466adba07c869ab28116fb27e822e9351d94865210021356c21f88067488e287488e2808220b007ba023ea7e0e934a71106a760fa87f94801d387a8224ac2088018088e2807aee808fa9f8860d836741f51e83a5f80d063b6c40b1e83ea822197987a8067525651eb)))
(br 102
(br 116
(k 5 9 0x1217c02094fd2f31ff0945f090bef9264edabce8b1048f5905cc0e89845764193)
(k 7 12 0x107399bb263e93e40927d80c255ff0340ddb72a7ca48ae6ed27a8f98ea27da481ab6394740cbb4750bfe9c00474e44eb115f3f509ee4f59eb93790af2a2500a575f0041c7c0517dbdcc3fcaa4227ea6e96c7cc178947cca73f504a0ae6f603402bf261490041f30300dec920e806221fe08abc5f10de94fd793f))
(br 78
(k 6 9 0x6585e63d6930727a0f0f40cc2760074eab2924c067565530190e83886bf3a078023a3e088f4178780d0c028f9bd3f5cc00c3a3d600475969fb8a2acf4010e8225e06afe9793f)
(k 7 13 0x3d036280e04ae6c50c008680afa00838f83a650781e0287fc2c0c033fe87e5ede0e9941e0581a183a81e583d033f4fd730fc4bfac51a8028fb425963cc4381832e2a1c0c7ad4c1ec747ac0f5c3819d83d6507a3d60fd475969fa02c0f5c5ab3fd85b3d1eb011090045e09c51ff14e7a0f93f1157b6af5fd4fde9033f79374629f6bc81743899d94c0b89821bf654393)))))))))
(br 78
(br 214
(br 116
(br 168
(k 5 6 0xd100e75891d775740b014645302c32560e7d1f)
(k 7 12 0x5a0e9269c133b0ba0a255f0dbb14a8ff8fc40136ec40b957eb0563a13af03e62d5c45ab80acf1680acf6db789792a0553fc7e42d4aaf8c8ca260785401549fcc46a0c958e83801c90be2f9f8caaa4ffc7d8707fc072f9f886be4afb9ce8ae9f23380caffcab24c93253f4fc4c78407cf09064765fd2c93e41bf72785cc02f6c0ee6e1cf1b))
(br 176
(k 6 9 0x1d97f4041797f404bd47c2f008ec9f26d83fe75642fea8a7d50ff27c83b03a0e5f1eb9d3f7335400a48776dca01fe06fe0147af4018b07cf)
(br 76
(k 6 8 0xc560adbc131f02c253d0755d64a4030ac0405958fb6ad8405a48623d29095a22480d385ed10ac04745404a01d3739d14a5e2f76f0bc07011f3f)
(br 56
(k 5 8 0x30b008fe6a81f38571ff00c008a83afe0e058055c7c0303a03153f83805e13d7359)
(k 7 10 0x64f90010353cf002a600e580200d38dd071f9cf3f0df67efcb74ac874b2f3cfc2be799fc2cb3115c06d100c3d15015305fd3730afa201cf005bc7af9c2fab87e65988678a858bd4c0c2b12832078e838089a6e80c290fa8057acc42f300e9a7e0c8741f3039faf5f485b030320e02a63d617d5c2f748c7742f9f894c90701d31f)))))
(br 202
(br 116
(k 7 11 0xacba70ca94e5702a16d1aedcf19e5fe174fd57c07a879d8150f530eda63eb8b1fcca729ff454652f11a22b7e62320c83c1915065ca0c949883b290fd6243b0f52b01e2a65351d0741e033f994e53f83c0d03151302c0cbab883472916ce3fe729f8b3d5c00885cc4ad4992021ff868ff95264868b27e200b9f08d18f51a754035efcf0949)
(br 76
(k 7 14 0xdd500e1c02e50aede590f8fa8ce4a80c570fa707d4570480b4477a4590ff0de00b9802f34ea60880c0316558062b80a480f018b611ca1f50303c0a1f58b3f0d21a4222b0e1a43c7d7745b1781819150168de8020fa81a068497a8190d68a76801dd0656e54540ea76898021e06802b209834840069c016769150329)
(br 56
(k 5 8 0x748654945bf80d034bc5fc3ea0c808020b02cfb46ebf8c8f81f5031c43f7097f7359)
(br 196
(k 7 10 0x21c5b1f5030e4047f2c87f002fe3a5e625ea14cfb40117994c6407d4fac3a061fc3ea9bba7fd20f78fd5562dab87ebe03e57cae560faba431cb0bc2f29da4440b1f553030070f5301a075f2b9880e28320fa9f87e563fba42f31dd00f2b3101d3)
(k 6 10 0x120681b7453010490353e900f5301a705b530d01ea602be29b2c33a981a06af8650d0aab98b7863c2034afca0514c073c730133f153394c5bcdb03e41457d10122a0f901cf1ebe7)))))
(br 226
(br 116
(br 168
(k 5 8 0x323787c72b787c54c45f8a8199d0900c4d4c0c8fc83a7609ab958ea22b4816e55749)
(br 216
(k 6 8 0x354421d9623f20e1a4f494d70d5741aae8265edc969384de7a0a1a553aec90baffe9f23257fc2b248e8192b17d24034fd69e10932464eaaff8120bf555242bfdb1b)
(br 240
(k 6 9 0x2bc96541ff09677246d84abf3aba0beb922fae9fb92a3a22832019557b24af64a7e98f084957038af0e84c1c13575d0faae07c91f)
(br 252
(br 84
(k 7 10 0x26a97eaa419025bcc0a2f87cde02588fa19abdb066be54a71aa02052fd22e3c0737d485faa9db2a6bf5c1f5478df5207d3f43d73fa0691567d30134e9fa1eb3f50122ff15c125fadfa329a836348e825fc4352f15ffc9)
(k 6 11 0x26fe2f412c78a8fc3c2997e8fd520644924198b7fd7036071243ea532115951163a1300e01155e8780f8b7fc90572a254526a4a95ab89212074ac01491b59))
(k 6 9 0x4e9646f15e83d6f1153112bc25f51aa36b20381f19050d98bff8ab0f55ec9e1312c8fc81906cae5215cadfc0906f5c0c8d82654556464b78692f1f12a2b1d17838244f91b315f1)))))
(br 76
(k 7 16 0x645381a984a80c2c7d412ca80cf5ca3383e74e17a1c3ea3d01b4477a41f51e87f8311cade20f9f483fd24741f3a7bd1a34ea60747d41d3d01c58a855929a775a21ca923a1f6d381b080c8fa8f989bd21e87d62c09533f09a7a559d4440b3a94e1d4ed1e8981115978785e5b0191f54ed1bcf6ac12858669c3d728d23ea3a2a0585e53c38881e0b3d7281653a487da691d1f50329)
(br 56
(k 6 9 0x320a4643407812c20c83caf140f35010072a2acd4a4f40581e025200b08fa8191d5269c195787a1907a3d61ee9ce87a91edd0cd887d1f32f1d7f)
(br 176
(k 7 10 0x497f01e022a30878ac81f3bd0ae2c30ee8bd012b0ae563ed03493103a00c79bb47ac0ec5b39f81f683c4ce9ab205efe0ca77829351ff1f0520a4efe1015c5e9a7e8613eb2f452b11d1eb79312f500047fd259d6407cd1229794d3fe9)
(br 196
(k 7 11 0x1ba293529c01179f5800bf8d4bc74c4a71f689da320bd34ffa40d0183202a607d40a9da02ab9b65707e0abe4181f2be572b0d1966205a981832072b84fdcb3f0fc49fe5715e034fdcb3103d4c07147f1f94c050fa8028ffd383f055f0155c94a4e918ee8c23753542478a9562f57039f94c0b47fc0efe1f5116fe9fa873101d3)
(k 7 10 0x8841eb28034e4a3ffa7c8078ab393e7840d00b780e07be81f2011e928b13d009080197eab79f812eaac4f42d0d04a7f15f9a84ac8796f074a602a029fb963cf08ab57156aecb1d6f311d2068c8017d32ccba9299084bc9f8e50c64dbc251f99dd200cf40d01828060f0153791ebe7))))))
(br 116
(br 100
(k 6 8 0xcf0499e5fe44b2d7c0f339d87a2283d73052f01ee6121ca2a079ea6078f4fa0f53fc7653e98c99e7d602a320f5f1157e213d1d8b)
(br 102
(k 6 8 0x8f1d1503aaea71cb4e2ba6621a40c0207a875d52433b4c67b29123a1fe9fe374742f65572b)
(br 105
(k 7 9 0xaf0a94c1ad58fa9f63edbf11442af0f4545fe02884212f1116360d90df8fc87a2ac1574af2f124c36d1bf5f1901afa2ff33c1a57ae8161799fb83feac5d188079e5ebe034c43e8fc9764c0bcf572b)
(k 7 12 0xcb455e5feaa2c932109216d103013aad102da2ff635c7fd2642620847c0d97ea3f5c3cab11754198b00a6f3149962e6427a07b44210903316213d2bcac53ed844061553bd01ab269b2ebc578456457af78744d741122c73211503a2a267a0754e4257978857cb0e959a43ce55792405e5ba821a703c75723ed690329))))
(br 176
(k 6 9 0x1f879162a761d83f1580c581e8e8a99524c4490444945e78a81e8ec59fb3811591a87f8115f9f681d30808ce0a9d948c800c48023b294d3fe9)
(br 76
(br 32
(k 5 7 0x75098541e9782c0c134a4647fba0fe8443f030a4221e1e83c091ff03c7a42d51501)
(k 7 12 0x499cdbc292ad843c24dbc5b058fc7894e222a6e82c490480ac80a8e8fdcc40ab7d958637a148fcc20e83d0119158b02ade1f49c51242c9580105ac8c948954900233162a044a417b889ba2b167ece27d8f5a20783d62a020eb4e3f031f503cd54c0ab98c20eab4a564568f8c22b59c50f259c5350ff))
(br 196
(k 7 11 0x64c41f53f0fe1f53165819590ff2b0fc0faa7e8c42f07ace585e070bc1511050e62f70b1f5530145b1f516c3f0be91eb1fc0f05ac87f8185e607d534fda60fa9fc19590ffdd05d5f050642b659880337de587ac5b3ee99f8695ccf0701)
(br 216
(k 6 10 0x2c749f868e93f0254c04748060503c04df7967e00901069af482a30bf7e5ac87a1f90f42a0f0153c50b42ed16a0c7f6f50320a83b10d0247a14d899e9ff2fd010ff)
(k 7 10 0xfbd9638465cf490afab578b02a03966222cc5d2005e4df7967e1eb44026273c1e012079e2a02a6012f201312079e020573ccf3f003163cb3cc5fc1f78020315cf67d300ccf01e91eb08b1d19606c23ea7f0ff)))))))))
(br 88
(br 196
(k 6 10 0x70101f90be57ac3405cc078db74391081d822f929cdd1d5eb017900292190053ecdd2f57480200ee87f8012f15fe2ac808b7405045b2f51ba014118cbd53d636124ac1d01c531)
(k 7 14 0x5f0a58a851b05f4480df84a4ed277895010199532d88685fa5f251ff0afba250344a3fe4ef9d15e4a3f73747785062be9c07dd07434755787405cc3fd640ff05e2bd6360a9d774210923a611b042938a17cfd41d47c80e7e2bd61fe084240a2de283a1eb0ff2f903a1ff8202004fe21281202478697880d7f1002124786978b987fac8538be4058abf60f59be449088ad7ec5b2f51b3179))
(br 72
(k 7 12 0x48be582920acbc40ff0ea4236929fe003ce1b4957074655fb017ba014115c27f95d25e47ac045274c49698bd42f55ebc50fb8ae9de2fc28ae2f8bc6e44ff2a45eae92f236621299c7fd12f386c428d82f4ed1d57bf741c9597c053fc00af803821b57cf)
(br 84
(br 116
(br 175
(k 6 11 0x5dec8b538e81a1fd02cfb475b9005ca3a92126e43f70047cc74b133f84de5c87e2bfe0d8ffdfcd263e2128bc40616a4c2bfb84a3eba62bd3e79e2758564d04018e8251f11f52f5)
(k 7 12 0x2bc579fa8525ee51d01a06af6503a923ec599e7ef37c8bec3d682394774c892f50172acf0f504254555ecfc52f52ff0fdcb96f103afd6679fbd3ad0420d88bcca17b94774c578195e9d65eabe9fe046fc728f982d240087ae15ca3a0c37e32024030ae51d03c063f500cea4ae549d303492058ff21e061293e47efe167bf9a4c3d607d7ad825f6820b8acbda0ad7e49f661bf07ac7d61d032f5a7))
(br 176
(br 214
(k 4 5 0x1b60747e47cc972992bfc2cf)
(br 190
(k 2 3 0x9de3ecf)
(br 204
(k 6 10 0xb82b01ea8469c088f78920601aff8fd57ec2fad80cbd46f911e49090ffb4faa27cd8e9821033558411d15fb314bd5fcc4d0fc83f2bf62f587)
(k 7 11 0x93a61274ec42b8ce3ffa69f26a93fc208fca778a71163aa7d301324a7950f13f5bf47fc7c110447ea8b0440f8b0b81e985fea93fcae9fb8a088bd48b1aabe07a60fc9aabebfa04c380d045fbd7ec5f0197a83900a1f74563557c0f4dbf47dc7297f75562874efe1))))
(br 196
(k 7 10 0x34e00e9cbdcf629cfb41783776e52453afc94e1e15b740d0313b5fd5bf50401829c41a2f88fc40f1ff07df047d46fd3cb197a80349126d10f00a08560e9497a82d81b4402820e97aa7f80349208025eaaf8a1c8b62d95c94a41c846e42b978e8b62779823fe1a076fd010fc93a2034022f4d004d2c200802712b9681d6442d285ef62935f9ddd3)
(k 7 8 0xec581692195257ec01428f24a820e9721f917bafd9ba00c287d7967d8a0a7f803b900d163a0f78fb43fa2f75fb02a3e221054ac65034157004e57f5679727b3944a07cb56bd47eba60940c691ca5f21ba65fb2f7791eb))))
(br 87
(k 7 10 0x42d8181fba0bb4ac2ed2db480803c9ee80d7301d31f0e6790bd641506c7a8877434a494e220d0300d1e8907524043fc01db11f79d59254123247afea9d27cd8bc84f95905fab24aac4bea0f9f0a0249f2b21f01c129f3cf631b)
(br 83
(br 175
(k 4 6 0x11e3284cac0b054dda935b032bc8f0143)
(k 7 12 0x450720f9528d958014eb0e43a2f59d24e141b6703cbc398fb3cf24a0623c0417df8943d0c4eb07a8030a2f02f0321af8ea2b218fcd888610ec57c7d433e146c1b0301e395f0117d0e5402f140c0f43934ff094af08822af01022721a561fa83ed1b6707c07cf0f402637925030943487b382487b3b7c80face8690fcf675eb43a7))
(br 89
(br 175
(k 5 9 0x48667004bde4edcf17e41e091768123a33cbe5833e60dcabc83e04c2a3e2214393)
(k 7 12 0x105e63a2ab10bdda413210022f32758e803690bc7592679e43475449ca3a2a0697d4691d3a89f48fc803b1056722e01afa89daea1f922beb123297681501005ca9d617a4c0d17ac9798e87e650bc74016e83a061a6242f1d8fb9fb0e42f1d6ef0fc2f1d91aed0759e3f58fb4347911244ea260e8bcc133ed15e95f0061a6917681a6bc283e64ae51106c1200c2806cee51da7))
(k 7 14 0xe87bc5b4fb122be2f793b400bc8069febea7171105cca670181b8320c57a1849f6836932c9798e81b1768365fe434ff10d234e2217680f59fa844bde1ef0308ed033f50a846fc1eb0743f5e703de3f8a430307bc3fe7ac150f78757ae9c3fddf8fd3fc0740c7e3de2ed57892b)))))))))))))
(k 0 0 0x0))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, true), (112, false), (109, false), (133, false), (127, false), (121, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x440004100000000000000000000000000000000, 0x11002492012000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, true), (112, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x10040004100010000000000000000000000000000, 0x411000410000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2.result

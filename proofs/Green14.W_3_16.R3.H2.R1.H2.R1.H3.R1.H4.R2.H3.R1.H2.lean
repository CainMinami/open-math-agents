import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.lean
-- Credit: @bigdegenenergy
-- Credit: @jmillertasirio
-- Credit: Michael Siebert
/-
Green 14: W(3,16) upper bound, innermost unequal reflection pair p in [100, 102] (H2).
Fresh refutation trees generated for this case; bit-parallel lane checker and
soundness proofs adapted from @bigdegenenergy and @jmillertasirio (Apache-2.0),
based on Michael Siebert's lane-parallel propagation for Green14.W_3_15.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def laneWidth : Nat := 480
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ laneWidth) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => rw [show 480 * 2 ^ 0 = laneWidth from rfl, tiles]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ laneWidth) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_lane {N : Nat} (hN : N ≤ 239) : low N < 2 ^ laneWidth := by
  change (1 <<< N) - 1 < 2 ^ laneWidth
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 239 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 239 < 2 ^ laneWidth := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 239) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_lane hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 239) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 239) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 239) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (_M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r d2))
                   (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d2)) d))
          (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 241)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := rawR_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := rawR_at hN hj (by omega) (by omega) hmr hb1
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 239) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 239) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 239) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 239) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 241) (hmst : Masked N g st) (hmb : Masked N g b)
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
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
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
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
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
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ laneWidth := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 480 * j + x - k = 480 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ laneWidth :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_lane (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 239) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 239) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 239)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 239)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 239) + tiles n (Nat.shiftLeft 1 239) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 239)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 239) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 239) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 239)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 239)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 239) := by
      have : 1 ≤ Nat.shiftLeft 1 239 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 239)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 239 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [show 480 * 2 ^ 0 = laneWidth from rfl, tiles, shl_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 239), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 239, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 239 + (tiles n 1).shiftLeft 239 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 239 + (tiles n 1).shiftLeft 239 * 2 ^ S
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
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢
        omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 239 →
    (Bit (Nat.sub (Nat.shiftLeft h 239) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 239) 1 = low 239 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 239 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 239 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 239 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 239 ≤ tiles n 1 * 2 ^ 239 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 239) h =
        Nat.sub (Nat.shiftLeft h1 239) h1 + Nat.sub (Nat.shiftLeft h2 239) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 239 = Nat.shiftLeft h1 239 + Nat.shiftLeft h2 239 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 239), ← Nat.mul_assoc,
            ← shl_eq h1 239, ← shl_eq h2 239]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 239) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 239) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 239) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 239) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 239) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 239) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 239) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 239) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 239) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 239) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 239) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_lane hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_lane hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 239) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} :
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
      let p := Nat.land (Nat.shiftRight code 1) 255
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
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 239) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx256, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx256 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_lane hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 100 238 (0x8000000000000000000000000, 0x40000000000000000000000000000000000) :=
  (br 112
(k 0 0 0x0)
(br 130
(br 133
(k 8 18 0x4d4ea35a3a539574b69290d363e2b35b11f4b6b2b7d1c3492728f1f39d8c348994a90e5a8eb53099398ca9398898a4e734eca4a629da4e0eab40cc9052a148f3160623e508b637a5aad7ea12f93051b14d4bea258825eb7b0d833b94a5a8789db0c1fd665fd4b6191e9dd26364bca68ad5365e15d94a9a93aba952d43e5652427a46a16aec12cc49893598a8a15832f12330d36378f657935545414f52630d5352d23284b38d88b2cca1085619676d4a56309e9855d134a5d46da9397a96322de97d2412f5daf2aca57495355b91cb55346d3b83bdc3964218616330eaea58ca76a0a5696976f70f60f758a3c991ec9b29e4624696a626f5254b26d4b2197a1e16224d32489365d956644932154a3dc864aed)
(br 98
(br 109
(k 0 0 0x0)
(br 113
(k 8 19 0x78c5c849d69d8c8ced093ac81cf475a07378bce43d8aee5cada5afe2c6b7a62b6976992c6a6264264bb4399c9f132a305d564f24e9ee762944e94a204bb295333b819d61773b4dcf12b4a31616cce4b11624e9728189d5354154c9340d3251d6d309269ca063ea64bb26cb12b45655a3eaba4993a795ec862e8485e51ef1133092f49d91c9413b37a644b23c9b28f1e1ed9322ca120cb92fd3f49852cbbab93650a7e999196d53c4daba0f6995dd8c499473b09928d3e49d2e3e24a9aaa2a54f529485e32f)
(br 117
(k 8 16 0x4bcc29c9724e51a1acaf51d5ba99594e44e5fa6552454c8fa8a6d27174a42e6abce5296093956c8c6088b99c6d2b647a5e9cb0526ab94d48549585394be472b195a491a9c97214317293472e496a926f97263a9a5256dbeb7d4c8f4bca993badaa228537174a49f8b95265e2b89dac75d5b652a3cad264bcad53ca4ad2b698253cf35111a578389025b1bc8d47ca647252724e4b949a929188324c2bef249ada34c8d825f8732855a48496a7297942ad55d2934c9d95e08f53c8cf61a50e4a4273794ac2526c195ac5310af97ae62862eac892a847d50494ab234abcdf2c526d5050d3d2f8b813e9253d3e464b54916c7734cabc8c48ed33f0961423b9d593a4ad284cbcbf928b792a286b75325237942494f2349629383aaced)
(k 7 20 0x65d4d414bc79528da9c93e8ca7e4ba1e7f946a19d88ca6e9345d1f0932862ea789328c7b45e4a8fa94ff819aadf19632c888714caae4e32cad111589ee5e24296972499facb9da1ea59110b1519272143c910cb4c92245a72197535dc871265e95a65cbd2f09959fe4e413924aa266a4c4bd4b544f266d26428f8668cd498c3395ca8d2513990a5a5cb2e46ed))))
(br 140
(br 108
(k 7 18 0x1669d55c8d3751f619925f9695ebf45892e53c7924c6f5546194ea78deaadb5824783f91eb127cc325c24c835096261b051a2442d12c41514695991e4f9463ea4c4792e60966b10faa74253a29f231acc35a48f30446c4993a41ced820f639d3e46a75ebcca5)
(br 141
(br 126
(k 0 0 0x0)
(br 110
(k 0 0 0x0)
(br 106
(k 0 0 0x0)
(br 159
(k 0 0 0x0)
(br 166
(k 0 0 0x0)
(br 114
(k 8 13 0x50a7a269225ca9f2f28e4fa7a55d4c2ad32809725fa8c42a7a0f2bd1dcb917c614f31f4ca02c31112865e26452a232f2d5562f8fe1a5374e4a71dc85292b96197eb314a5a93653b2c9f319065185ea64a528db65984f6b2a9a82b2a5e850ae0754e97af50152d535754a3290a5691a41a6b1f61b0414a8550a02176a12146d976559665285097b813065f5d4c8c152cbb244b920cb32ad015a8852449ee3c5ca7a60cbc774058723)
(k 7 16 0x18d5a992608afae8c14254f1592ccc1aeb4291b07371235ea7657c967a2d4ad3053548c545715049d264814294225f7729f235e95e29e852cd2f614ad274812ba177aed6523685359baf4af60cf44295e5099260a5e9d2d5391fca1144c95a52312f41a9ec12bd7b4753853accc1424c91f4c1a9e1834f53a132317a246bd284af4ed09091d9cc15aa13395b46095eab9675d5f8be97b3952d093ed1d62e9)))))))
(br 123
(k 8 15 0x14213f9ccdd771f4f96da6259aaf531372a7393e5a76d8ab8cab697aa897650a642f4bb58d33419795b4b0af55a92b297a768a5a64a14c4a54dc529429baac4c942292539429955ace5e60cac1fc42849ded3e41a6c6f13d1f2ce8fd2d862ba6dae452d266db04a10bd2fa7e50af24191e294ab23cbdc595d176bd6d89f3b48f55c80de696574c12f656999c8ab0bb2af26be852e2edb4b28cad2acbba88511f4930b6d2d26c12b4b9d1b0cf917207120e3e9bd45734acb94c820d7655a64a35082a36da5a56930ed3760d7495aa25ea9661bb65f23)
(br 126
(k 6 16 0x87564c325e5da84126d52d4ad2cc49c7d071dd7a5a8bac329ca338d3224c1271f2ed8624dc6bd28ca72b5433b3742767e9d945604a750a0e6e8831332cf3)
(br 132
(k 5 10 0x126f315a49d34f33fc5e8bd4d96b2fa98f30b54c94674cc656ed45d13)
(br 110
(k 0 0 0x0)
(br 144
(k 7 16 0x9dc5d4b48cae85da65258ba9691a74c328e4fd6f596a62ecac842859d94b51d31504bb4ec54f169daba5dc5cc5a7f2397af4599562ed232bd5a8f926519635cca52b4ca568fa245669f92e5296b2f14f23d3997a3e1663dcbcab49d5a5ab0c97a6e9292e5295629eab295462773928cab27e52c944fcf652ab4b561cac9d851a9d0a52c1e4ab2cd5b3b4ac48a62a39c849a8d5159e5f2358bb501304d5)
(k 8 16 0x32cc35a8b12e4889333130e735351e562cab12b5632d65e9294d2e57312fb99573f9caec5a97ac294acb0a89ed625ab0e761474b26cab4ed111964c855d1c55ae24ddec61cecfa2f69d996b12e5265ace646ef296a999291a765ccc12d65e978e6bda9d2ccb48cc94ec4bd57a59965054f95a4a9c860aaf4b2cc7b32ebab1a394153d254e4b51515653ba0a46a78b35bd595353b92a7445951605412d545a58bd24d411b481c0b05459da9c52e8eac8a2d2d47566d35d9e931614b509d6096a91d9d7154416b8541f1e0da91b04ad41d45b3ced4f32ca5d7652247512be72a0af4c3234a35d54d57448a56131aa9dc832447d2768f4e996b12462f4b14b95e61ad5daf345d01))))))))
(br 119
(br 92
(k 7 12 0x22272a1f3b28d11295314990e7fa5e8f9872b3cc49a76e94c68a5792f72aba87a5a1e6b32b52b11e7bb0c7295e5853196a8c5cc51d6cf6c5a76879ca21ea33ce56939c89c95a329d2a2adaaab2e5a9e59723)
(k 8 19 0x989ba51cbc9592b2f447cbd3da56ad29e5e498ab4252f2556ab4a773149465484e516a2ccb296b239092f4ae1272ab622669ba9952c25e65a631f574f74d53908f9ed5a0eea79c66327698f703b9872f98865d854f5954949d794e64a25eb321c49cf29ca6e0f69d2948fa4b0d5b219d85ac4449556658ca9c92eafa6224ac9ae6bb24a98cec972ad2652429e851869248ab53123cb52544fd4d3d89598ce5872108892a71988fb0995a1e1695e575276659576127223ca73c9664b853e5ea29779c9e5461f55665d2642ad25e5599649ce528b4914639561499665ea773932ce33143d3d49646b1091cf5115549d53d2b28caf534c34953124c9694e4b94b5ad3b4ea568883dcbe4656af44948f25e9a277394267e4252b32e62126bd27b3b2d4cb91ac64ee9))
(br 126
(k 8 20 0x4a4574c63e878ca13133c7d763ba4a9f81dd271f61af4dd4f676a110645a761074b1ec8b929760c638a2d3b2ec514846b1cd5a0a4907b52ba2c734ec4bd169da1c4a5374bd554b45ed4ba9cc5160763bd2d379da4d42f93545da6294a7a4a5495e49f595512d53d6a9c6f107d498c32b4a3a4a76539ba1167fa5e6d21c61a0f4920c03ea2c831cd3ba4cbd26a71d5422b4298d64195ac3204a7018d6d3d22e9dcfd42938f9e2c922e45c2866aa58a19eb0d373e63e88a3a07b27d7b530ada5e3ec32ccb0a72a9a6e9e9464f99227b4b21c9f28c7b184815297f170c94e8e31029d5e86f27c4f4f237820cf4cb41528931d49b13e4f54f56d8629ec34da956128cc950cee4a6eb64e9)
(br 105
(k 7 20 0x2642af9359d2a931a4af524cb58bc4569825aa4e49d1b9e898c9cb54bd1b3c5395f692a296b2329e2649793893a35021254af032f49cf495262ada9e75b165fd2646b595e93891a723bad3492be3640acab8a34952bc7d5f4609d624c534b94657de42357ecb8fa78ade8795d1d1158827c9ab129c4ad23589824fa35b2e91e2e32f51f374f7)
(br 147
(br 128
(k 0 0 0x0)
(br 143
(k 0 0 0x0)
(br 93
(k 0 0 0x0)
(br 116
(br 108
(k 6 9 0xc1197615754da8b163e926c1d3d6f31ebf9869f2e69ba474f23e373d2372b14e65a5627551a6a362a9263fab33d574a7a5458a756725)
(br 148
(k 7 18 0xee478fe41dac963daceaea8e8da229925a9fb0c8393f91a267d13f304ebb6a0e9b9924aa22b51d63eb0aaaa624a9233ad31a791b4b44ed5d6096657ad5311f5353ae7a26ec9aa2692bd3156a9c48cf264a96589222bac292a41a468d44d82659e29313712b074c51689a4657856a7b372bd734c513a5850a5a0b159e7eac9435dbfcf63628b3d575932b5534fc91c1e769d)
(br 158
(k 8 16 0x2cc8b4dc83282b0a46b94c45ca4a93204608de9b9162fa465ca62bd3544c93e379664989fa7c9948c5090691af66e2854d2ce4a6a9fc2450650c6f0acd902b79261836f48c1ad82935752d9b84767f6b2054724d4d2ce4a5741ed26912f459a46a14c4c15c9aa8d26e53c4fd0796a3cd65795f20d731f4ae17c9bb2ebf8ae8341ceb3f84e9f4f1305022d32d4e44fe73255cd4f3ae8e60ca7b2e59cfd3b51e465050748d370e69926f2b57495ad65995ea6c9526b14d428562378935bceb2c5825a8da4e8c12d5311824bea3235e84ed735ed4546d8298af45792325d7a59ad4c63ac4597a8ddad734eccc87ba8a369dc8d1a46d5953525505572462d723504752454f30d82214bd2cd6b513c66a96897c6d4b10aa09024991b5896ab310a9d95e349024e97ac14debaa7)
(k 7 15 0x16b46ceb63d235bc9bc4448d4da59d665a4c2df6b25a5e75a6eafa224fb0b53246648d65acfa6ab0ab78f675a773f14d4999288d74899252e74fa989fc4d4f1399fa9aa5cc53f4e43e9949114c9da969dc2a9e5ac94eb19692a9e534a0a9b2530531af8994952d55c92ad52f2b58a4747))))
(k 6 15 0x2ad416a94a14a64dad416089355d2d4fcb349c95732b5234a4ab23ccb5391d5453f45c94a6e91a2ea144c4faa289ab465a26b92269f94253a9e96ae614e49d7d1391cf562f1)))))
(br 154
(br 56
(k 7 22 0x8bbc424c60c954b234b531264ab445e25697b29484445251832b0bd91a234f74b64cd3749d2c448e522f49950656a4a226e83052f61c8d0f4466278bdc27f234b4f197a7289a0640cf1929d2e30a9a766caf6b5993254bdf23e4c0a224a52b32ede66ab430d624ed7b4ad5a949294ed4d6099a65cc4dd72c7c1d692986c11397baf49d29ce391a3e7fa228b99301)
(br 70
(k 6 17 0x129a4a7226f2361a9f3146d3960932889ba3050f2631148d423eb9458895a46b15ca62f13643953256a5a5384c65e9db963e94a4a6cbe413d78c8ca8c6d4e60a224ad4f099a794f236c9c6e9)
(br 77
(k 6 16 0x245011114e5ca7ca842227ca853d22252c052b375ca405e299101758ad37541124b52849ca826e9a52330d29484834f49380a22959ba8da65ee4eb04495f2d9)
(br 63
(k 7 17 0xf71119bc85014fcff14e59bce06ab962609b690a7e719ff250b34e5017b9e2929ba61a029e93250a72959baf716292bad828185e942d93c4f92b4b579c8c494d9719810dd2b53bc0b04a132c3e9ba7cd75ef1f060ac5494c5e3171291f4dd4e5ca1376092e91a9cb34fdd25dc6d13)
(k 8 19 0xb14abc4bd334f914b4c8a39c6994f5e26197a87ae4dd324404dd5a5ee45cb975a0689b047b9d681c4427aa4a84dd7bc6c27eb1ced034052f48cc97c894a025da92a51f53d2ace378a36669bb251e227af128e1833b9ec6d4e9f8f180923265112f51b6c9c6e91e20f715ca391b04e345cc98096a0854fcdd476ca02bd4a4b538d11325d238cb51d2809f26c8f13a4d91e33d3250a4d1d61e32347d173050a8d9b23c51b3654a5d1e6bd5c99a3e4719d2246f338db2852d425b1148d1b36a72e5025e7b3779880a4699525397baf47bb35421e2b928cb52f517335491cb1b44d014e430d395c92250a2e8d9625e99266c945ea2671ba4fa6e8e92ed0f3755a63)))))
(br 168
(br 56
(k 8 18 0x48d8288b94f14849d2f42c5ca29de24e97b49107729d66698689a851b364e3048e3ec32cd4d4e50732dee75872c8c2952330dcb1f45d133c5c68dab4dd06cacc974fcbd0bf53e7eb9ad296ab6b18d853d0a6ca72b129e96a5e10a7d2976d4e562b5162bd918758ca3c69e5fc8c166adafd2d589b212da3d752328e9697b49a7a7f1b9b8a7899c683ba441d117b8504a79cba636354dd909e2898eb38d4d585134851f0a7b04c974c6d1196a2e66c042b4e3788db0ad4bd624e52f60b0d293c4f97b85696af189855d5b4b5867ca9a6d9aae58fa2e4e97a0c19d9b6a6b941264295a91a8ebd97b8cdd90a1f3105893f2db234fe8eb15f8ca539b21623791a5a922b309d5893f5ea0723a7c6d134bdd24dc24640b054aa74bcf3404c978a3e669bb25)
(br 77
(k 7 17 0x2854a83c4447d863190651a0ec19d9071393fcdd1f2548361ad683b06466ebdc1aa9ba4cb594976f13644855a3dd7a8b9e26cbe4294bd375394b5117b9c67582bbac4e54d3553261b949d29ce391a2e66c051b)
(br 63
(k 8 18 0x47d82659429ca0e1971f41db671966f70bb4dd7327c9303991e3dab66eb18b9c66dbad031865a8c3aba52c15ace35742b5829fad67c9013753b4dd323ece50772a4a65850ab42c55a9ea02126a592ad698b04cb789b32346c1d66dad692a8f8f125819d66d9825694f5f3e53f2fc14ead788599633d32e067cd3e465a891d253d305031625f95a53aaacf95e598b352569406fe60d1c29c5fd1ebaa4ab6524d937a473709ea9cb12fd2936d5b60a922c4ad275660a71f5625093e6dd2459c0e474f07b5e93e24a3eaf6029492528a9290a4e95a4b5cd4f4f5371662cb712dabd5264b2358cfe3683ba513)
(k 8 18 0x44448e531f41eaaa4857e7294c8d8653ab48f2d46157b56586c141e626ebdc8394e56a7a3551124c6f4dca1295762645290259ab4af24c2b53d9cc8d2958bacd907894f72cbd5a6cb8d1b13d27eb11f4d929c609665392e6f0ad2cd4e25d391f5494fc568faa792c915a562609b3478da222b73d182d95245fc956b55d2f28f4f8d8cbc953753e7e968b1ada97d1d3f5ad5b09142d3e9298a06b10509be0678a4c29275cf5312b4bdb3a5a8184f2140b50a3095a9b9425ed2503a7a9e4671a0ee9))))
(br 77
(k 8 20 0xff8d98648d2b3566218298a0f3b88923215414b50f44602f73e4809766a9c6f1053e77257cb6420f4b515738fa6eb5a5a9fa1e88ac6db0295271f4dc8328cd565937619bb3b09ca433709c9fd5956d2947d8731375828382f4af604a59c8ea83a645eb0e03237b8d548c3fc05e26c82b4f651a7680b94d909f6cc94f145d2f7cd7c48c098a4d4aa12b6771130cdd4f50752c83a2290c052b15a399010afb0e4695a428da226dde4d53c83994393574dd40480d2eb246cc337521405114cb05ee0b1a853f494c2992b4e51e4a37c82bf2b49976a7a6e91ca49fa5aabc04e3789b36d)
(br 70
(k 8 19 0x488712456a25a97574814b55753d4b215495dc7d206d64b529585715ad5b306473d09da5292d756a49549969034758ba4e31235696aa08254652b58651cc5828393214b1b54d1f4b5311dd0788847d5a98cbdf2f70b2ca67e968de5aa9e4fa964c89296288a4e56719e64f42e64a60962c799679d1c58a529e956749c74f24ab5a9e74a6e14253ac4bb24d259e9c73f9193f23ca2a7e98a4a96d1c9338e2ef1053d831b749c695b641869c860ca647555244e4d53048fb0c919d82f32d4bd5ac313b52c832557356d86c141ca191cc4dd7b81612be734758a5e60c5c247795a4b3569115cd1d624fa732b41d2911125e4e4b922260d753b95a9f232cd624fcf531759b20934b4cb4fde26cc8d07495e63c4e5096bc62e9ea52d08b5bde3e172f13944c5e272a3e9fa7a9929e472f364e9495c75f)
(k 7 15 0xf311d3d91e79896d1e22b1958516d695d1d534c4d58ba0220295b04932ecad32c29a9c9e73732e5a65a528ea92798fb2ba381ed5a659e6a79eac64671bc51f42aae9ea52ae9969ca0e2a6a090aaea5b1f4fdb6719662f2ae861b6eae9eb056b38d3b13b3e449b05860f6299c6db24cdd4ed333941e4675bdc08f1ed7a5d96725285f217ab19394ed634454d9bc94588c23e97b23749bb03))))))))))))
(br 122
(br 137
(br 103
(k 7 18 0xa1a8a9da567192679d04e51d226acda09372d2564dc9c9aa7624e6124ea11c45c9665a93630a4e8f0b7d152d4ba4e38a521376353c8f1ad3b30ab65f093442cca52d61206930a0c671d542728f2528e309225469582538d615592d5455554d388832b2a6cbd5549c4bd674deea3c91ec68b3dd677294d4c309569e61464dc3c9483ac7d2d4a55a3896ad3a09a339)
(br 88
(br 150
(k 8 18 0x334ad20c8d95a21f41519252b49f08ea3999a21ac4746cc322d5e11d06853a424e8285c948350d1b3a64e7294966da472a92a0a32669d210a4aa3e3e99a5b2d4f323eaa8fa23906748be4795e8b93d342dc8330d1f45d0a47d2a0f3574d466a774145d5a4bd5b749a29723692a828b92e394a961823c9c8d46491394a951a16a51469e97ea5a3e7491b4d51f0e24088139a5445a36a33ce4ec136c4692635ace458498c727608aa08ba8a3f274cc1ac83978be8d568954a48b24d6eeb29e08342952a1d6d6b3a4b624a79a9b51958b7b161bd2f2bd4529214ab8ad214913065eb596f5b153a0c7d164961650d1f24ec11bd290deb7789eeb3)
(br 146
(k 7 16 0xf95254f2fd2b5c51722d8247e828bacce916af9584792bc959c651d410f9a3d3516505175255ac1a285b3cd71292579e72b0b3254bf46a6a608b8982b32851f4d54956a2ea28599b2761c49df29aa56949d22b493ae34d3cd3da889edfd8f2bcbf2345c50aa597e93be51fa299b1b)
(k 8 16 0xa6b0c8d2445691a8ba9f2f50eb6cd96d536568dc9ccda8982ad9f31b0f98dcccb353d1750537506a279a667c95e45c51d2a7cd3516669b68dc9e8b195a4e512e7495a6d88d28c5d3a577244a92b6363e9ca2934b214ad4cc74aeeb4a2d0b395662149eadd5175845a969995b172d499c6caf36d493c4e5a6ca4394ad25d465b8f915a66ad7273969a1166d99b27978b09f297ad658545534f93eaa22fe875c54d45d2f5ad5a8b52cf76085fa4cf908532a3e609295349747ccd4995a59ce52451f25ca933547330625291223d514f4af47d82b299a72b0e3735)))
(br 113
(k 8 15 0x2b4a31d251456b064b4b4e492a823eac68b8b54e54197a6c495222b48556ce99c8a52048524c971f44d4e9bca724bc8f9ea84ad608895aa2cdb2a33b4dd6a609869984befa5ecce325fa3e097a8f33a6b3aa93a4618a6c7c3295a8f25e6674b066a9392763d7f309725e8eb452fd1f4cd3524e8fa669da32a3b064a24a6196e3187293e64a8a5e93e0c11e9b51efe5fa5ea896f1d167b598632ab4b0c912d63e978b9e5d2f56d475dd7b27e6693d3454a8e5fa5e9286128d6e2a533a8a4ebd9cc6c3ea7a2d91a359165a94a379724dade5185acea5a8fac12a4b716c49527a6a731b26c99ced1f09)
(br 73
(br 96
(k 6 11 0x11946cb51d741475192a4634f96619d5e394eb46459d49c1c6c535254769f2b478af5354727ca32329bc6c635fccc255529384ccda3ea3613330e366d1f69a8ecd67216e8b3ae831f)
(br 117
(k 6 11 0x8f93e9b49c2054d5046da8a4e26c57d448d3092a298fa5aa064a8f2a454e5e4fa8e9c91659add0b)
(br 89
(k 5 9 0x1171e685296958e940a3d0b07e3e27a169e91e12b1f13c8f3465a54adcf7)
(k 8 17 0x2361168da45411d48f518fabf0aa8c829a8ca91dc6b23c7d252b7389d29525645a1e618d613999986a3335192de36a14047299a43d6e5d4389516057142a4f29286368088dc9d6f3364a474a0b067521c474a18d9cb2927a22d255065a66dc6727491d0854965268a82809d2b53349e99a4f96a369a2474cd345465088b46d1d43d6e79ce45793e0cd29ae54668838a14b52444f14f94c9ccd5b9d32dad93310a4d5c51d334a899a36ae2613944b50b3533571395722148b3356e74894a146d334e5579c49a96a369ca74a44a14069a890a92dce95090a4ac47d7f1bd0a4f96b1b3357268a5c24a4da3a5cce6c217f335b52b3dc9ba8922a08173394296a54937610a6c6e668ea2e7bd44a15051e858a09c519234a9394913443968692c5c2373599a8248a2e459ef4d51a02a5))))
(br 68
(br 148
(k 8 17 0x28e2e9b214e942c5991621cb7254af2153685ad453ee2978d10d1b6dcd554ceb73905b93e8fdecb5205162d4b711f38d04814d89cda616166d153cad12f8ba728f9a2a1a8eb72d36c0c647e969b928de45a4e799334bd533fc4891e7fa3e1eae20dd3adc51d4d50a9b3cc369514d96e8ea6aa6ab6a13a50a46902c39c8b3e04ad92f3fc8f47d352b685b88f21d28fa5c47a6685a8b0e5a12e97a67512551f5ac6c46cd11a2459873920546e500d9b72f18d392cd1e9392a4f92516aa79169ca4a31967535b9a2f1)
(k 8 20 0x18d66c1045cd51d21d3b9c986a33ac2b6a222e8e93631d457151e4a60a4e9ea86304f10c2ae2f192a9a99a6a87d447899a93a961e3951e3171e3719293352e9b2da0a36ac8b8a66459d6a68eb0ebb6a3c23d8630a8d1a0c248dc5834ed6e5e88133445565474ed4d2f51d4dd9d4349c54581285b30ee66b8a82184872671bb59259d8729ad41494b74ed662b4b9304b7294a11725292f1b618eaad244690e49f294a11444715b6196e63186529825b9673b2f516334610c39691a5ea0d1d4dcd6731f1665b9ca1ca57cb5468e9e30b3cd01))
(k 7 14 0x425462e96e5facd43374eb01ae822823acbd36a789b133a0985451d686ad2a5e284c04c102666b509225a9864aacc71608a7a67434648da32509a259a157246906479166e942609666890339519d6f7))))))
(br 136
(br 153
(br 167
(k 8 17 0x13ebb37aae96a45ac5670294b34c4cf4b48aba10e55c64b552cc52958278bdc58d527b95a5c93a2c6959ca9fabb31525352e4ea2e47b27c5c8c2389310ea794f55258a4e9a314314b198ad4373dc9d1ed567cc3c97a725fa96958e2789b66689aa5ebeb15a74ad534050e304ce99a306ba6da42611212a4cd62aba5994c4e9b647531614cd57526b54ad5d30a725f9e25c99a58d2f5454b3352b299b6752ba5a5850965aa32c18e9625753995a0287af9995452158d651d76d5f5019481312aab562c1474a52cc90a5e5696266b142c49d2ccc52b4cd2fa5e23a4b43cad2ea66a5e9095259a449eb5405560f25a99a334b54e6c628a5aac4871b51d4e5839113e668be99a59ae4c14994711f2b43d6262dd69b2716a23d5203acc5524898a21972ba956932ee1ea893a9f9f2f3)
(br 147
(br 161
(k 6 14 0x2742761e5c962e95454b305092fc5cebab6d45254dd4b5f5933af1e2acf3b7c848ea8ea0a52a4af610ec12e4b1aea2e87cbcdb)
(k 8 17 0x182ab6548b45cf330ab7afaa59d6304b92b4eb97c94d497656ad2799473ccb4d34ebb7a963ae5ebe8eb0c1559d6a6d1d7f4943c3ccb5305474794db789f2c61e2b55d5fcc44beba66a8e2aca8a428cd1d0f9289ca835d98897b4e304eab1963952de58cf685a5f2943c97a1e49c5c4fa425fa9697966aba4dcd011758ba9a589564c4ab5ac58cb94997658d374e126dd9b6a59fc74a4cd9d2cdb3f87fbdad67768d212cc9f05593ab142d6666aea5a91ab4a82a5ac4cd5ce626d9d25f2ea484c52c582b199a0f2c1335213a44ea9a66abab1308496ea95688545793a49d49a54b1126799fc8e8dac15aa3ebea3cac908a9799624e921344b14f95a29a9491eb19e749b7a3a95874aeb4d5cd254e5510e9c885b49c9e7afbb8f3c7a3eeb5318a7496abe8c560c86be2938b54ca9cc57f37))
(br 117
(k 5 7 0x564b9927a751ecf5158c5d962b3d0c4f47523562b12e4b317c97298b1234714f56b5f)
(br 177
(k 8 16 0x9492c23053949569fb38c13e65ea6a6e0933392241a3c3146094a8f14e563e66e28d379892c4c6e62d4c147956bcaa2279762cac656a197d2fafc6c50ebe59956978b32ad2f9c922f71215a9527197662962f30ab62a164e89f514b124ca4abaa0a8ab49d67e7986d152b4972c51ecf73a4b1a68558ea913a41069f1dc732448f6291a4f441a04711d49f919aeace5149aa454ab285a868c848ad556b1989f30f)
(br 187
(br 67
(k 7 17 0x13745d5d404f31ca9c9e669ad4b12ce9f25cbb5bd2b42c4e4bb59c9d425538d8d317253275093e6ce589831b2ecfe7b8ee1ca85a7a4f6737352c8dd9cbb18359e374316a4e972a1cacbe184b5424274d38da3246ce56f52d0147d7c25d67c1b329b8c54f47f5d8ca50c56702c15763a69593305191193fd7656729e684cfcbf)
(k 8 17 0x629a24891942eba28c2f2b50b4ba1254cfc305eebf5bc4b84eace74a4d525d95a1ed671bd3e58c3c7b9b658a7a9ba2e1453e79ade4c52b464f70de4fa6a859ef673ccd39f8f713a5685ca4d2a589ee7f4f509095a6262d9e369f12a7c962304c52e4b12d4728faf8a9314e942d192ed3e54a167b96a3b89f499b49d23c2d4a94fd263a93a859ee7b0753a5262568cc6d8a4ea16973e4b18792c172599e69d2fc7bab4419665faa51a2563914d5d4f4ad2ec3e51f0f2ccbf3cd622733d28695952b3cfd19424f727a8ea56589665d9ef5f2fd4a4a51757c95a869e976b108bb149d5c96220d6714c7b549c70f2fcdb4253e5f))
(k 8 19 0x146528fe9798a68bdd2b28ab38c52c4bbba9ee7cc3c798e6ae9467ba96599018b9622ce8ba631b3cd7e85884bcede30a7cdcd6750e5e95871a6ea19762c4ad2e4ab2d4b9a56a1aec5a97260a864193a7cce4be2d351515432628ca86418c5299c65f4bc6d09af8afd9d7350ce523679a12809ca611ca959cc24e366998a8ba1656a0297236a9adec3af68cae695aee7e22e79ace52d1750d1e4fe3c84dbca1cbd2b3949f275534856d23d179bb46bca4a808b4982a2a6a576727cc6e8626247a8649c6e56b3d7f66871473de7e2ba929533fa6a5eb7a1e5584857672e34262bb314f94f9570f8b8f97993f2325354323cb3608fe9798a68b945594654a7e479ee589f30f398f32d4c13151d06ff06bb59c2bb43c1c767f1b42c1dd379f9a297b950f8b))))))
(br 149
(br 73
(k 8 20 0x22ea94e53f504629733d374512c4668c519a512c53d09e92cee3292a87936ab09b254fe4784e913492046d62a1cff12e23d1223d2f2772a6eca56a5d4375a55d2c4cd52d4311e874bc4799a9b8bd54b123d435c4c5614814f4951b48926d4d4c425d72589122e53657551564614e50eb576c6c09e8f2ac874fe167696616a4ed74c145c8b8b5244a945d8a989664783053a62d44ed42d312cd0f7558853d3f43ad4a92a7471623155d50d55494fe479739fd469613ea793a4babb517489d669b727162a0a525498216654a7f2951d6af116662844966a3a5eb555972669d69e8b12873d23c1938dc756a37a7ac52cceb439e6236b594858a92accfc8f2ad29769bb21)
(br 133
(k 4 7 0x5c9d49d27d5327c75548a266c9c87)
(br 93
(k 7 16 0x255311e4ad2425a8f23153645a94dd3c44a56aa8a427e9d68bac4768b92d56345cdf3b6aa1fab5989ba668911ed5919c7f22c8921ca9629ccf6448f24b8ea3693a6f9da2e44893a54ac6aa989ba668912dccd2a58a8321e4fc4f3d8379de4da34cd2c7062d4cd314b72a475a4eaf99ab5ac4a53986f2a4b7334ed24a4e99a8b9dab141d0c9384a8f2eb49d1a3c50e12af122c9d589feb3)
(k 8 19 0xf1a79beb52e49d23616a758e49d294599be87a88b350d672acf320c6f5fe7ab143c4864e87a36378b325dbec53fced4042d6521be37916eb2d49d46d0f5891b22c879be831ccb362a02798dd2d4f31669d3c4ab2a475469d26e95b29335010b987a2e4da9e909d26f9b6c50c5286a54a48d90972ed1172ad0f398eb4194a3b86f8e4755746fcf4b53cd0f3b51e3ad291d53d43cef3cd16b121e0c2d4878d8ad2a543939be2b48d50dd637c22e4258a87274bcf31751b49d938b1a42a1aa7275aa5e37b0e6fd458a20cdf106a1bacff3ce7a0a6df9bf1b3acf394855a0d4310e58957212c6bbb36a9a872776a027f0a1ad63639952a79fe608ea7ea4e24ec12b4b94fdda2532146cfd3a58a788f14dd1b12755a527594a989df5323693d0cb33cd6347))))
(br 141
(br 161
(br 139
(k 7 12 0x12641d54ad38cf72f9464f9777717e306cb912633589ea526292f55499c62a23a97eb92522fea2913e5768743c2d4ad16abb38d525755125cb50ea9ea965faed0f38d727bb34972fd8323c8317cf72ace348a6c24e7f27)
(k 8 21 0x3dd633fc94b0e332be7f8333dc7f15cb74db0f831feab02ed0f3f57d3a4d91e8784e8f4ca7f84ed2cc159e7e479feafa1ccd51c2769254ace9099a44ac4ab489ee0c14e9577f57c9b01193687c18ca4098258cfd2743cff087c199a9395153696909ee91bc83f952bb262b13fcf7ae98c9faceafaa28789ccf50f51c6f32a52729fe51ccd4fd672ad7121c379fe5fa4e40952b398b514a4f7488aface87ae527304ff2d23348aa8a427290291bc8a8a1c9b57d0f3dd273feba4f49151f0e931390aeb06ce9f13cbf1babe668bf224e527ccd13f1187287e8d5f4d95d335fed10e32b6ceaca729ba4e909269ec240a5519638338d3942cb72965897c7f24eee52ca3534ab42d3d21767b189fd754b63db338d395dc629629313fae98a5c9625689fabe6328e978343a4eed))
(br 152
(k 8 18 0x9bc2ce315960bb4e53345a5a2629da9c9ca2ecad394f266a320796099ad12b4bb3dc60bb4f91ce64df2d4ff087499767b97d656522e65fa9ac5a4ca33dc7bd4d378baba54c43ac6a9a5e934a4a3304bb769c6912ce9ea5e949c656b4cbb4f526b3a1e56aa6c39ee12749614a94a4f7489fe13d246aa569cac5334be9ca66d7e2eaea328489fc7451ce4b534d0f859c615941922c126d1d34451522a5ab269ad5db83)
(br 170
(k 8 20 0xea319c652a7ac112113f9794b2a426d72bb9bd44bbaa55162d595ecc19fcf4f74a706275295349fa5e93b0413e9317cc12a67e94a9ac53dee6302c15a55d3dcae9767ba537fa99375cd2171c5c30693cfd72b490252ca54bca2a6e9cbe443946588b149cfd22204911448324e51a1cab4e582ed3fc3bc6d4f6725888e93aa51b55272b44609623dd227f876ab4650ed34972a4952a690e948b1449ee913fc3297645a4e778c551d5d3b4f7489fe53a98c53b4bb4a4b12a4e5033cfd4d5c962549ca653fc10ec5294f73b4b925cee948c117e7792f27359524d86f449ba9149ad4df0ed9ba5293a1642d354a527486bed3)
(br 155
(k 7 15 0x1da589828ba4ca34242a726d14f58349ac67b9c642e129c8e31273942d8376d9c489522c4ed1da68952939634d448d145cb151cf758ced34d4a424d145d828f18211ec15347f4fc6d49952122ad2aca5272937685da7c8f4bd4b8bb14df)
(k 8 17 0xb1334f738c97a7247ab2a6bb529314df15f52d2f939fe42cff34e7e38d172ecdd4e4cd3dd2937d094d5394bcff42ebabaa5eb2a532743ee67ba8e4bce321c85cfcd33ff166bbc8b4ce52125d85534e34bd272a6a3b06979ee49d2f3dee68ba9baf57cdf45c8393a5e51f5ec19a6a59c78b4a51e58d2949d2f4fc93a4297a528784d9fd8743e7e93182176acdfd8b9fadaa6a1f1738cdf62893129b18c54a4949129793691499eeb528cd1424e337ecf4902a4be439261265ad8cbf2a65ec5983a3b051743f4254d67424df3bcffa695d45cdf3bcc1d1cff34cb39be779fe8bd4eee24d0b2a6b996232887d9cbb62f067f9ac12665b9b16d1a3aa397626c2ecef43d26b537f06c534e7f3d)))))
(br 133
(k 7 13 0x3949f1cb39604a95750f51c28e58d8c3592a26c955496a58d0ca387cc51d11a5a84ea9531374b55a5734e51da4a6e98b042754a6e96a317490754953a8f60e457e8494766925525375cd530f2c192952b196e9c99a19b8b51a7cd32ceeb27)
(br 161
(br 139
(k 7 15 0x1365dcfe522e45ce3522c52a4b5a8a9e8d52e9ed996aae9e64d9555b55d5d96994a758b087c389f1cd4b2ece99fcf42a4e99f9310c55c96274cfe7ab49c70f0aaa4e5e4193e5d852ecaa9d155553652b4aba0dba125e5595a4793e90b1416a913cc579094fa593f97184b5574833ce4236827f55bf982aeeae5e4bcf3a5a4ca5aa6bbb1ebba899b27404518db1b4831cca3314ad488a52b58266976f7)
(k 8 19 0x1474a5091d4ad52c5aa4a6082dca231a5259ad4576628cd3c629ce5ef74e4f3149574f73a66258cb1242a6891314b198d3d2f3dcde27f3d4c4f79293d27a98962bb4bd6309fd953d98a9ac55a9f30f3acff28e43a9aa9a42484f1374cda882bb51304c290ac4b93364a94a1213a91474ad2a4b1535393344fe96909562748d0fcad97834a1c8958d4d3cd62878fe23a5ca44b3294a9b8aba79c845f91d2e5493a67f4b43c7f5dd4443c7f7490f5765e5f91d2ed5d2c4f3336434724229749534e94872a7894da7a13295a869e7e60a1d49424ad4c5474a42b95a4a4b15dd2c5a56a51d6284971425515a5494e5476097694c854d76a0327))
(br 165
(br 113
(k 0 0 0x0)
(br 139
(k 7 14 0x64d554bc49bdd6f404f31fa87cf5294bd6f2b9e6c9aee80a7e14993ca4fd2b50f17f9793b169e9fa87ac4aac867eb7a5e9e9fa87b14d625262d54f313f4beaa79c9d3d3f49fc3d01499254bdef7318ab6b167e86fd549fb1576569e73707298b77499469096693a027990f4dcf74a501b4859d44359673510f909cac53cc2fc9e7f4f)
(k 8 20 0xaba7ad6928bfa1c93294b7202a0abb3197bdca33fcfd3cc2e4e92a49d4bcf79faeea6846aecf7929621d2c52c474cf4f7989bb0f3ac304df154a25493a458b537d2f43ca4887a3b49b4b329aa7f4f4982d5829d234a549952a6a44f33acad43c45824566a9a92799444895a7f2a45704ed248d484892a4cd489e6935aa9ac5282749665487318c9348952aa96674ad6d217f25a6a1e3a4b12fca90b5a46e6afa9aa99d2b59f9babba8831ab5311ac5c8d69128c58aedda16644a4459ab5313ccdd5342eb3f5dceba4a626ea9a56de4df3b437d2656ad2769453f6624d67e75d3e52314b1535290ad3d862dc4ab4a5224fc5f62d4d749feb5162df252ed17ea994d3f4cd4985acfd53549d3311620a38b54cbf3c55fbc87723d735c9d325a3a0327)))
(k 7 18 0xeb0989573d5bc6295347879c6588b116246a43414dd7658cfca94edcd4d26a5d92ebb82ed3b4f9fa9b6b3345891a629520bebb2c56b4714fb9a425354f5aa8b2993a12f33b4f736c3dca95bce34865e11aae946f92ccc14fcf78b9fa758b7a7e9b854a7d7616698a3e8e2fbccd327e75855562eb2769e98a6e8495b293b4db93d4cff)))))))
(br 133
(br 96
(br 142
(k 8 14 0xb95249c82dd72a1a4ca6a765096e52a8cab35c7d1b4dc2564e21c6b17c9f7594304b5a8d3274e54b59cf13a8fa791e2871495752d2a64e78a552614ab925449cdca104a94b374993a359432751a3c3f93a47939998d615e7f9e2aba197225a5ca944d23d590e65aa09425ca747925546096a1ac7491174fd5fa1827974b5b19fe98d2c1735bc993da18755353d2ad71b19433911f4b6a2314a0aba64e9a57d2d8de2e9227b631258fa929b9494d6b7939ca672749afc8fa4a752d696519ba96a5611f4996e96946b9a097e3272527b1f27a5196f5b9c88b4ed4b28ca927460d57299465b9ff5b4ae921f5e2b3)
(br 118
(k 4 8 0xab2a74b4f4a35591f392a4a5)
(br 82
(k 8 14 0x49a66d1b069696f3d3dca3a56a083ab4d2a4394b49ae53d4c4b2c2469d652b21ca312b4d4f138a123e93521d733935c7c5190e84839c254b2a68e34e6240a826293a8746e72728f71ca9ca8c873ae863c5091099ea96a1a6b631ac288be9d827e9b094d5414ad1c48b06a0a6b398f835cf4511252867a9ca4cf795a3c49ca324e922c6a49724d5410ea388df7f93a4a931aca94f9d63ad1b2c657ab2929254b4914c40a77f46c693ad264e93a384cc7b8da5a92a4e4b44d16c7d3146d2a4a6ab27647c4091f27358faa3059558ea28a4a50875244a11652d262968a34d2fe9bd053d93a4e72bf)
(k 8 18 0x1225fd5750d3e1731f9ccb52b3944b49d6457552d3d938b6a5abf39673250968fa4ece57e51a969ea56728914f421c5a4e9469ea7cdd3952bb889d146999d669a7d2b396764ace51caa317c9d47c95accf18b9393747d12479424891279693a6ea7d2b5584fa4c8b1272754d4358d3f9e9171f4dceb4e4d352c073a0a84af49a127588921c514e4fa5c849d72934253a8f1474f64e6ea727ba3eb30792e4a92991e24434a4e36439e2524b90a65c84eae46949c9ca93c53e0b94994259a747d47d439cafceb35))))
(br 91
(br 148
(k 7 13 0xe5312409dd3117d1b34c7b93934e6ea1a3cdd26a11aa35cc9117e726e83586e9312a4693ea33fc5f8d89528c6b4e6131f14623caf55cff1d6965c451cfc915de726eab636a3b3d1d553244a69263aa5448a8e4e23caf55c254b515c851cdba9cd0dca9b09e964759c92284a56549623fdcab3)
(k 8 16 0x594c54d4f72cd0915259a127ba3466bb44c51b5a91b4ad26728e55999ab1152495ca3dd3d2a6724f4b33de12c199a0a949c6d2b474cd4c525424669ee36a7a98a3b39b89d4a319a8e835a7c1a67a589eea53bc4b67a7ba627693f4c59a9b474e623e9ab1627a94773dda626b0f8791a3d85e2951d3595258a131f13c6f27d46495393fc914fd0959cec4956a51a6a549418788ead4a31dea93363633492cc4a5224b3968b384857a3b3d1d4ef2a42a63e77a8c91262cd9caac10a54a7c2b34b5a9531d3bc7511f3bcd7394992215e9b1531f2c49f3bd462d4911d458a5648a6e732a5392962d67a1447758a729327a2a56248acc59854c75832463e5893ea393858c95351a5414e45453f527022b2a4cb535aea732b72849d3d479129528cb31acaaab25193e9c95324ea9a555528c914e51b1f3de134d))
(br 81
(br 156
(k 8 17 0xbf26eb69d53541284b306d5c97e9887719c874e92266c7c66ae5312bc3ea6a4ea4ebfad9668133c49cda9a91e9f8f64d8814c49316b4d53b359ed7e6788f9345fa3b251093949a4a64b5b59a341129155972548f69f844a66578da8787a9aed09b2fe8623a50e4a26ced491e90e9b88fa1d1d494b31ad4333ca626b1f1223393b49d3a54afd0933d564fc9fab24b63aafa82a6a6b1f27ccf2bc848894399e40acc2beab578964da4a26a54aac4ecee4ea0afeb6a5)
(k 8 17 0x5c54942449ca4989224da6e5093a5cc74a943ce513b3b827e5a42d6d7e4a45f9de5cd549f0ef2e5224a93b1d424e5334d65c5367b2c44d51d4c4534790f4d4918f9de4da24525315f9123b91e9d89aafc774248f3beaa22e8f4ec5462e3593a5c952bf4f95b3bc13b492e4a95f9df51093d25312a57e9b9df2d8e9caa5252848bf2d2a6a631f44a92ad97f274cd094f9da15b149ada669aae2a0a764f514a63a11f26d13412ae1e1123dcdcb372c94308a4d6d3fae929524b93bc3c972a4ac29d8f65a4ec9b5484e9da7b13b5f9dea509fa9b1da48f2929729a86d94974a923a2acef52ae234a252211faea9b3b2bd3e13b1ec9f4493698d061e16652aaa5091a33e822bd6326ccf5653b94a368525a2c481928b123481564cf949cdcb43))
(br 141
(br 61
(br 73
(k 8 15 0x852a53ea5a9452cbf4b4795a9531d3b45c5369b9de3be7a294792148d5fce4e51da0f24aad4a93bcbf2be5365b4909b4de965f9de54ce63a7294450d2d8e97f5cd3f23c29623d463a46a6b434d92d494a8cd442a7c50ea31d5f9cb170afa635d24a8ed442c6794d8afa6b1d3ca6c8fa1ae68fce696254b911f50e6a9ca3b893b42757254dc4699e9355c53127d1d11fa68fa8ea7a3694a46ce57e7b9d49c93e548af193a59229cad48d2a43095e2971d244f72356a54d0d3616a48a6c9d56cff254a98f84883d08e29a456b4b27c26a9b2beb69f91b393fd7f29)
(k 8 16 0x9d2f93e792345c9352449f3cc7cf733454a7a5783eafd4d254f794ad52d2047d314911224f55240972bf2563a2d45d2fcf7254ff468664e41d5172d55296afc3aa5a5aa2e533dd4a6682995e6b2547712a629da4eab25aa7a3d09b8e9222d45aa44a74b11d255361d57e77aa45788f9ac8e8ea46a7a794da7626d4957caf4ed7f39335574314a7b92a2769f5f84a535489163fca62191abf5599b330a947854a95714a5398f95ed3))
(k 8 20 0xef2fc52a6e8f9fe5318c314be4494a7f9da2628d224ff3b48131a6c5aa725893977ab22bced144ff4c45a9ee914d81d4d25ca94dd14448ca4528ca9ace57e9313546952578de7684a4eaaf27ca92d4f74991613e72a4ced2a56223f3d3b54b2bc5a8f22d55e34a125093e54a4c8b16a54ac4f70634d942548b8a34794a56a54a6c953b4751f416b1d4a98a54abce5499166da689f26cef17c91254af2a4d316a5492a494952d53e779a63a89b284a99ca4e624cc9c87545cfe4f44f98abf1d4a67ba6c9db4c275094f4699a939474ed1da75426be15242a7c671c49517e9cada69a3e512124aace753be9a7289d2d4a924e54c74753962e9352a3cab))
(k 8 17 0x273534ace543c77a1e5f93f3316a8791276829afd4b43ea63dd0f1ee7b37489296869b1fe52a3e3dcb529536588b95f9de930a8cf6569c9294e4a157c9ca34b172acc4f5355c94246a8223562175724a8da8e9425f9d426d274756a4f9428d11ab1a690209f5aa34912c4754e51d98817f5329d445aa92488ea9ca2c9d07f5a8c2368ea1727f4e9354754114c874b6724aa4c5368e4393ed350d4a17f392e531424f70e55c9222fd4a58a122951d45cb122f2d427665304ece57e5c9122c96225a9ca825cd1d577b92284dc56676a3cab)))))
(br 132
(br 123
(k 0 0 0x0)
(br 143
(br 94
(br 86
(k 8 15 0x5d2b7414498676458c655ab6a9af64f8a5116559751267a84813c45d559306ba4b93e78941768a68944bafea1a36a094146479aed6527030a36a2ae87a60a6227630d0d33a0dd51295139ac860a87415657d464a91e5da35a8c4d90658475a77514a4bab184da94c113d63514eb4a6f61d64d2e559276205735d9c8a16782a6767b1b4b9a2c5303fb0eba184c34599e3d89e832ac2e3530c2c3aea824ba669ca366b4484dd05db2f)
(k 8 16 0x76a548327ca39025f46148522ac9da28e4fa7a4ad74174c248a325ace51254a6c287214b92f504752a4db2369a01dcecab2ea242f8ea6b29a92a72db5082945f308f64b9b67f49c50d22418cf75404b5b4a622343d2d50151e4a575410be41a44dba6a252ab702ea0e7233d223694a4f9525c9392a602a313d35941106b2a4b4706b5b9165593e2ba9d8bf39484bb594482fa7c6b22d472d48130c730b88f69748916ac93e788b51cc9f0533ac8b30ebaa98ce83a39fd2a519dac1044a72a1459da51cbdcbd3928d3664d4328d394cdb61225c9eca354c12e9cd1ceaa9906c32a476c9e366787b1d49b16329a3cd1eba142953bc9b2e4794b85ccbe727f27c50902a0a62b19229c877ce52597ae260975494b909b929835f4ce4289272cf28e768f))
(k 8 18 0x2849b1ec4a9429294a47a4cb311b4ed1e5b9315a55b46d3933a9a48a24cf19e0828933d1a224b3408baad4048693b15b534365e1875ba09d62be9e8b326c8fa399c28d214f42ed05615c6ba96836d9c369523da82358f251d769a7533c979125d5195c52a3c862b3a72449869a67ab54a6d86dd6c15a8da4a89b48a346cb324eb646c6da4eb1d4e9a7529aad89509b8dd355b2cece90a34cf94ae44ed2a599563e95a2ac95448aea7b3b1674ed9f5195d2ce5f5b3acea15aa98b675a3c5d15a6b07b22cea35897489e2535415c531635254b4f125d5a4fa549ea4aa68755357229a674a88d9d699aa651a42359d51e9352b046192667a9aa3814a55d0c97baaceaea322269a95286a6a6650e82a3054d6ca5534cfb0933a0cbd5a2b425e752b5634857157d3b47a94b327a3592e8daad82ed))
(br 128
(k 0 0 0x0)
(br 141
(k 8 14 0x29a8f20cc129a9ecd4f34bc2049127ece51a5e989675e9425689ea9a9bb3a42939eca14c49717a54aaa9ca4e30f4d56f1e4e459ee290922a6ae4ac9364f9429096e5651ebdafa2687291294d4921454d1528f9c82be63395a851ce491294b5608296868ca9aac9529508957c971f4c12cf35ad8af224c19994aa34bd5aed2425192115ea3aaa8e4e4ed534911746b49d6a4ec5c83bceb355153b4dd4690d54285469396b3951d82e3)
(k 7 14 0x98ad6679215aa3cc1187432ccf69d9164d99e2774d13bb39675b33e3260ab423c90aa4b599a76f338c51afaa3ab69a8a1a5f3b1ad6e4bcab4dc8f28d355693da0aa76b2ad5b4d52926d2656cb54dd9e51d434cd3b33c4e5224da62a6a8c2667b1465a9aed64cd472d676c116baa8fa609175b07ba1a33834d5462873b5ad4f181bca875b9799ead7687791e909219db04b771c9ceb)))))
(br 135
(br 124
(k 0 0 0x0)
(br 116
(k 4 6 0x8d2f58a96a4267c9cb74cc81a0d0cbb)
(br 140
(k 8 13 0x97956a12e47bcacb93149b51d259f9ba989ef1b0896195646c56d129fa8d765c98b4d0519768da74f750972186a12e4bb44af40e34d2c25869a48a669dae5218da8292bb499899cd52f4ed1210699a36519f52537d562574346c44a8cb713b4cd1b8f8de1f5254cc6f0de67a834341ab4ef5d91f19ca333c8f99ea38de50c67a74672dd0651ab4ef0ef49666768ce39a5f2b23ea3c6d122591b4cd474ba3d86b1)
(k 8 14 0x1da50cd52537456dda9b3142573351c9b47e6a1271b76aec5191b4cc812dcc323661a255a2761ad1b4f57fa1b0d1e6289ac6cfd0c6a2cd4fd28e36a0a66ad3163e1433ca922b506ab24cb723c50c812f90679234895096ea4b0e5654cc45b92f0b144a7e9899e4d84ea7f250899292a9899e57a8d43436185da5eb7169a09db25959351528bcc5393bd47276284b117ac39a98a59559255354966276c7d2b3763721))))
(br 134
(k 7 13 0xa32b57697956b14e4fd1510d6a6a6a5ec7dfab93bc50872ac4b92d4ef2cd5a2f494b955a4796ab12e4ef61cec2757a58a8e9696a16a76cbcb14b55ae311751d431475290655c7dbeeb3cc5c9869c936508162e541c5c9ca5a394b9a1aec72acd412d4c35692922d4750d57749e32b)
(br 139
(br 124
(br 141
(br 144
(k 8 13 0x1a317a5aae274a6737172b297515258cfeaab082249f2f506b293a5aaa66f6d16d5745ea5eb6d8d1d9b976ab9572b2429833f58d974cd72589425a97a54ada60abb37aab146457a9696ab993f4ccb5e8d97046e94bd2ee7eaedfeaa4b44dae627d8b5d074a0d1aac93a6297aa99bd445b5751839bada42d54306aab69779d5d4c128c2e50a5e98377acc75259f95d4dcbb0b9ac97eae91f1d4971e5dc7f11e8eac6aeef43f8be379724296247946890de5faba4d89b5752755565935b5632fc8f5763a5dad426f510b98ed55692f742ae8a12f48762d79be88d5a4bd5757d475791362f91e5f50aaee0d25aca7eff43)
(br 150
(k 7 14 0x4bd57c1d24274c7ad6915669254de53709bb594aac96214b2f564b142d545458d9892723d6d2a65e52aec39174814a49d24c8f047a4531a4a4b275f88f1ac591748d2ed62b505fc9ef225c2afa758c8fbcc9c71a4a6e548bf24d5925c4994a1467d11ceaa9aab04b5afeb4adaae9271fc9f5742c64ead8deacad6b6ab4bfa48d1cc4afad65fb2f492feaf9875b2be2a6c661cdea2e9)
(br 152
(k 7 12 0x11a6f568939bc519624d94a2ed272955a1bca538d457a912b24995b4d674853a5a54dec62f4ad206aa24e8a32ea32c7275c4b88bfaa8bf3a4a34fd6cb191232f7d5deaab8cdebaa915b429524795a15a429348e95b372a65e534a52ec8d23cbd5884693e549ec46ab57eb5)
(k 8 17 0x62cfd4924ebaab343043b165e9da865ac28eaaa1ae57d29522acd444dd42a895f49caad45759789f15193ab49d2857e47ad41d33723ca1555512b3433f8afa6e873032f524e92fc931429d97e74937555434fd264bd5952d74976294614b7d644b5629d251ac6a1d24a1535694ee4ec115a588baaf493a190aaa80e37da1aaabd2168a2aac52c47d5a4bd5485fd15332c447856c9cbb5fd0ce9186408bf2c449ba64e4dd256b291727497f2b2b91f48f2168a56850ecabf4a42367ee913e5dac49b5a84fd5756cfb2723d59514596fe5f8e2d7abebcd0d8325))))
(br 144
(k 8 12 0xf3799824292e62962710a12c6a699ac65fcc560a0c274b1a9c944949f4fd63a198a9b05d4746f5cafecd97e162a32d45a97aacd0e4a62aec608a7cbcb58e93e928aeb048d4c4c524a4298a9f09d2f64a5496a62aeeb33b0c1b193e5d9e613d2c52e5da345e9d2a9b6ac68eafe54af4b527a98a665a952e953c8f92279a3aaab06a24955d9d9ed5524a5c93e9b3cc39aeea794f3d9365a5773f11d5caea609d3631d26091f33a184b53c2c67b49a76c126c9f2ed8b6b)
(br 82
(k 7 12 0x23ab92a5312c49123cad2d4206c2baa752d2d63a988e256cbca9ab659cb5434757248aea3c8b31ed1d26c792fcbb5ac94a18aeced1e459421f48f4ec1ec1624745d4ee3253155a9e95b5248f49499afa3eb034357d4f4f4a8abac5ad9ecada92b4aba96cee3ac1)
(k 8 19 0x1d3299693a8ca86913153d1c416a91569d351514a3284a2a5a5d84eab46128cf35c8adae68b28d828716a58d225da7a60a8abd14fb19e643afe28d764cd6325eb2a66ad0a34f68699aec3050e5e8a1a34bd2849d304914b4b913c8516cb32851a608a7a2d0f2f568c107b97a7abd51d6efa6f4ec4b5822d4b928c4eb063a4bcc14b43d916089adad4c5979461828b16d0f7d4ecb15685ed5a5191e50a2de6810b523e5e23ac124ab1bcd1641853de65f85cafc8fa19ec6b54c9bbd828cf65aa632f4f4a12fca92c48331416638afca14892517d97a7ea4a87634f4599071d3db06b693))))
(br 116
(k 0 0 0x0)
(br 128
(k 7 14 0x11e972944494ab914f2fd1f5c97a98cbc47d4a28c7f5e89acfc52d36618d65da94815744eaf687250a1ae4c5a694a14a8f20c7ba1a14bd5bc732ed4625640ca447af42f512b14c64a26aa59728ca6694c7c92cac535314794a619762ec5f57481418a697c8f295312bd374356b9413741937292c4a5ada5617c8f2949ba5694af69fab65ddfe86fd)
(br 123
(k 7 16 0x38ad31b28c10a5da862f93652ab48f95c641763fade8956ca4c55044694628c9a8de34aed5b314194a055ab4934ee3692cc45f5f91eb109da4b1f4a4d649896a584fcbe4494a51d0d362572513e49937432fd76478a5057eb34344ca4c556e36b9286142569633107340c6498a76bf559722fa3e12a8361b04eb)
(k 8 17 0x56966a912e5aac53d2529a95a4094a9ea42588a55dae42ce321625ed6423ea54d91f5fcb159c85773b0832ad5552c6b08d5d962b3ad8ea2c5292f4a5252a896235aee6e4fa3a475199fa5e90a8a58a53835ccbb4ec556b68ea424d51d9d921494b94a696b323a9a8bd4a8c52e4a52f65e10296ab4bb24d63638fbacbf0a6af51dbe962ba8de62976059a0552629777d4d454586b19029781cd423c9028d59ae455ac6b194ad652821e9641aed2f1729ac7c20e5e59b142e2a0a951996a522e4c8acd634bd379aac5e32b)))))
(br 128
(br 143
(k 8 14 0x7324c5317a72cc54330cb90b950dcb4d162eb242a29365493137696394dd1cabd2aca999826e829ab0dcb5b2a4dd282a68dd2e66a54cce720e5a79ff330e55e9627d0b910217a6cb172b0e86a35454b4c54557d297b9d617aa0bae6626a629365cb969a22d4b1ca759fe8c8e59a953331354a5cac39c83ac8f3d93e518e53aca733129729d6a69f41064dd6c4dd35cac3a1ab418b3fa191661845d3d5d53539040d6cf6a694d4fd395296298d0426d3552b0dcab71124e892b48948ad44af4791339aa862b45a55b4d575125bac5ca7884da5e5696ee51ed35294f11ca75a823c54a1ef4328c7b54d4b4ccad5ea3a6104da8cb77bb0d7325)
(k 7 15 0x2f5694a51e9f9361473f51cc52952f4c66e75852d0d250af61ab541a18bd23e4b372dc30c83ada7e47cbceb8c9fef725255a6a11f254bc44ce4912ed7a5292f4cc6fa5eb121dd637c7ecbc7e96e62ca6427fa3b2b2fce3))
(br 127
(k 8 16 0xd6505672b4e4bf6093651bdced30c50e8207d5bbdd2d2b48b2d48d2a46091a98953333b56661c7c152439469d225fa8f98276c6413647d3f51bb5472fc6f266518712049b1519c936a37697f2937d52186549231f2fd431ee54ddac188fa66a5534bd1220bd35a4712a6852ce31f4f6e2ed5192b0a250a6a348832f6e31f4749b61ce4498533a903712849d5468612761544a15a9da14354673252f41c6e260c3ad0d73464a9a8ac2ed519be1fb2b23e3f656a495ab38a4d0c6d4aca1205367928d87295c93307bcd5264eafd1930cbd061c66ba929ca9996917e9290e494b7519eea1ce4ea1872f52c533dca35ec7c50e7211f3e8765eb365495aa1a673951bb5831b)
(br 123
(k 0 0 0x0)
(br 126
(k 8 16 0x1211865998a5dac29bc7c255124997a24e4a94a8eb58bec1a56b3ac64aa24256865daf63ef11762a29f9033b257298fae49096e75a82b197aa38ad2f4ab2ec26e7e909592c459c85773b09fcec9556a528ebae3e12f4855b274bb30d431f09758ca3a7450accbb8fa42b93c43ad0e4f96e59b143ac535d8ba409561571f2e4c54fc97252eb3996e096a7a9a2e93fa3aca5f0ee97050a34adbebad860958f96e5d8c1d445c9e31f2ec5cd6efb3b2ac5cabe62ca52550566b195c64f3)
(br 141
(br 118
(k 6 10 0x545524ea6e9d91e9fac52d2a238aea42d453f97a42b28aaaa52d9da4427ebd5188358a6296a42bb)
(br 146
(k 6 11 0x191aeaf69196d1c564bb455c44fa9aaf843ae35d4ed65214a54da1ae42b35d49d813a53a0fa7491f4790a52bd2424996e5f890aca5e8c562322b1485814894ac1)
(br 97
(k 7 17 0x1435f2bc9341b04b960c87060a0cbb58d3457a3d1f5886a258ce38976449524993612e499371f21d732d049874985425b95224ca958a0d827d13523e3e91e5e45d31d1c6f5890e0c8912b2d1e3e238a243a0c3d962bb5c8f29d2941e6479e5420c1aea0c892e48f4e93615e589d2831dc7f26c875494abd)
(br 153
(k 8 16 0x46cb5654d55d1474ed7b57d06b3ab6b14dca2890a147b468da798a94845d3ceba13e4389f1752f3d91e799848b4eb144396323d554ec8fabe874195d27441ac53779b045150a2c68a43aea52ad2a8922610f6ab9238d5953a29857d3a875545d4bd633049151eba21ca510a4b976a293e6f47d3b96ae4a4a8e9baf65293e44abe5c88327d47224b9ac85d56474973472788328d5f3a5760b1b4d1cadd54913cc1064392d5d3cc8f226b223cb9a394d52bd)
(k 8 17 0x1e69d41a9a47b04bb26cbf224a514dc1b2a608c1275e6c5163be9747b19cf36465e2593e5daca528b2cdcbb4c52fac825e8f93a7ec88ce914853712f2c522c1a3af413e79cd53f629824893551c7498aa190e9a98c675896328aa6aab354fc2fe4e969d34712279cbeb617aa6a7cc109d62a5eafbccafaeeb897ab19d3479b8a3ac43a48557843a0552a68ba5b85355f42d14873a42153ea958b145b94d588f63cc8e4382453721d26af284278ae3782098d2245ac4a32eb0451d27b2860a425d27d6262947555274bd52bd419f4b9)))))
(k 8 19 0x2a4a12bcbb2f6669bbccb93149b13b57506183414ccc3a19da51d634ccbd5755597c7c56d824d9da9d84eaf4cfd4d3b478a6b124c9b1ecb756cb9928c5a2c316bb5b1ce5e4cd3b22c853149d96225ebd45b04edb18a3c94a30a32c52192a7676ae45447691e359175d979215ed3b51e4abd15f4ecf612faeaf51656c29ab1319214bd7a5297e8b0c8ac5215964b3ba3b052224a5e96ea326662cbc815454d4ed2d0c5596b618aa6d6cbd5ed6523d163588751cbd99a7625f5b0b2dd54b3b22d4d2f64ac13b63a4943890692a66226a6205295fc932fa49d06f69ba2c4b68eb6a9a5eaa2a0cecb77984ee42ba90e529db2524a5e850d736f4b4de76a8cc51425498ae92fd7727)))))))))))))
(br 118
(br 135
(br 124
(k 0 0 0x0)
(br 144
(br 116
(k 8 15 0x4ed4b58c9127426f5b96a5cb516a9e8a34f47735a4a89176579669182ceef37494af57e3627aa4a5cbf2bc4b5635268257ad6b61eca91dc58e865fa253d28aa091da18b5a4922a08ce578b65f8de691ed1d9eace76930954f523526ca27e3997638cf49513b5f848ecac4cf54351d12695aa4a992862fc46d3f50c9d91acc5495e95c298515e49afd1b0add0e7691a8e892362bc591c4911ac999dcf56a4756d5849da3ab5d6d3f13b24c9710c7b5f91e3e8ee15f634ecb727657acccb4925ab1947a58af47491a3a21926b38d82bd125fd6d2364d1b091328aa4495eb39dcf6ca292c5adf6349d2d51e4a8d)
(br 141
(k 8 14 0x5348f2ec3bdac76358c6892958aaca3224c4491f24e4a47d258cd7d66b1126a1a3e14141a4ca0d7d29475663b95ea9136176bba0c4d962938ca866289e936506329314a8eadc94a327b22561bc94e8f95210b799e8caac89eab2b0cd632b159cecb9a5a9dada09354a8e9e29c6f2cc10eb344a3ab195e4ca4d3b0a726cc59695e584c55cd654e54d1c53b5988d4e4992d54114d594875049159a7689146c549aa67b2314b56d254d5395dd3f51a46a195e9d976d1)
(k 8 19 0x14a54a249546b0c5a67a28eada2692a7ae69589fa4ca2a56a7cb553232ec318f6438de4fca5099b488744d8d2396b4411b3f618af85a9a4b9661a36527429a655898b490a268abe4604d6327b9dcfca498b2311f51c2cb54cce50308c9524aced865d9329e98a1473f2be1630d03448ce428862d94a37a0651861ced5b599364c9773d0c30852956657ac4999d9464dc64c5a68834ad452d412aa952c8f619766c89595ec351c14b631cd8681ced5b44cf4c517657b4686b72061772b47e9a9aa8e1536b4f5471122ca8e54a352d1bcbb0afa4d1aa6cad8608fa8d1b5f1632be8e958a3a1a961725)))
(br 140
(br 133
(k 5 7 0xa318647d6d51cfc28c9b96c94a551a669f95e9d9771b)
(br 97
(k 6 12 0x256283615069b2b5b95e952cc9b3f5070915a48910696d352a7e8891c4a76acec2734752cf65d892cfc2f51f479474d959fa524af20cbb13544ce4fd1359c9527e94ab329e76b1)
(br 141
(k 8 17 0x141b6ae2b3acc59ab62cd5b15eb24ca6cb1282268e2489625a93d505369cddd4d2824c91fa6a676317a96ae65894d35ab63e819cdebb9ed674f12555535468a6a97354e53f2bd4f589aa2c6b92c4bb336b3a08a6a8248a4c49ab64d8b92a4b12249b3e90635a8ca6936948914d65aa0aceee2aa8f95e448add551f5ca8c5363e5e91e9997947c914ca6c2454d96a825890a8facea6b70a9a64b1a684792a8318cb92a658972939f88f92e46972999c458e9a52a67412453683834b0b4113cd61192252adca73544191a538b66a9ecb527248a7aa6a5a1eca7254a5389fa9312e478f60bba5682b71ed1a4896a0713d9bc8d24448cd4952d40f77b58d774ad0526b9042dc599356ea9c891294499224192e529b42cdc4d5aa86122575584afac2aace53d9a9527eac5673b)
(k 6 11 0x4dadc48a5a8ec950706ad85520975bc1d6248ced4113956d325c9361279cd34a5959661073f389ec9b25485244b59d897095a99073b4749dac56ebb))))
(br 148
(br 72
(k 7 12 0x10708b2591966618de4694b4ccbd4ee7e20e51d849b1ab3d40cc5968970c5499799697aa323447c935b94a46ace36a91234ad464d8f2469665b8ee9fa8c792351f2ccbb0f2469322cc753da4e3681ae43153f25d729292a25a975b91224c96a5d4f13d53c8292a349559a0ee9)
(br 160
(k 8 21 0x494950c7a3ea4c8d039291b3f5450bd8da8eb491f28cbd30d4991c95120a39c84e6ef3b5363681d548d8f6a598695a07254a887236b5a766fa569362aa40a7e06b691a7241a36b328c511e54d498af1e44b49c7728cb72ed2a4b89c8c2a32bd2325aa794b44ab634aaa4e48918457dd676b346ba447e465ba765d84b8de3d9456e478ce91a7a40acc6114d332f42f4de8f91262902a32ec9db0651a6612ea326cc7a3ec0d6c4d92e37d342de9e8f9365792eb3a993b53e46938da0611a5f8f2931395569e9525de6b9)
(k 8 13 0x57acd1f18146c6d2b929866a836a0caf354c341a7e579456d2fc2da3681a352aa92367eae4059abdab5d46b2244883d54839128d8d66c9268d2ed2aa4ba45149198646c9416693246a592986891bec55492a46cfd21ca31fa4c9472312e6296609b3d9e4b31663da9e33a3636935c8a7ada93e245fa729ea8ac0a9e3cc744e9068d92e3cddc0b75324d2313a7bb9955316b641a64519815854953c4a8f75b5555e274951ac8955463d5e5d6763165aa4d84628aa92a964a86b0dc4117e9f8159a35d281)))
(br 116
(br 150
(br 160
(k 7 13 0x18a44a0525106145122148d524713648911a428ce5da0566931255251a5e8a23da5c234829c822a928d2f4e217e931acb32ed0244a8c8da462bc77a1a7eb088115b35cfcbd1e4af16cbba7a554349ab2a9a921c8eab0a66b28d5e15235845a98a1e47749d3d339d9534cd618d82569e1ba7eb325c474af31702b09265eaa63d95f81254c2aa679a7a7e8923eb6a9)
(k 8 13 0x1e4bb4ad3ca9555253540bebf3143151a4b8eab3ad9774929ea389a4aaee41d7fad89323c9541c44b0a62aa4214552551a339aab39d8c526577692b64ba468393b1e459aeed21955d255251674f41eb21524ad3d1d49459a167aa798a44a4a4ada5070ea4aa4a83d67029108d3d9325a8a323449952a2b0a9bacc958d96e5d82292a83aa483ad4652349d2ec50d4f4f5264692ab39d856d671b2fcd52eebea7a3292a7b1764ab366ad342b63d9528da7d4c53e36838a912643a8ab335462a8a4a91eafad9771d112839553d854cb6894fc4c93a449ed5e5d85792a8d4f49121c476d225a7acd832d546b2551a33a4cbb59ced0361))
(br 142
(k 8 13 0x574a959912b4ced492aaa495e64465314692bd079da0c2bd494f566329128d2b6838225459eaaa4ad6d07c0857cf489106af9e92a9fe049d29e83ce4555528383dd6d075788d19c874f512c2aaa53caa932ed67619d8a325ccab920cc52ccbb0b4afeaa5d97262a641ac7b5fac25c98a15ec51552559a369281046a86a7acd265b84ad3d456053750c3148322459995264a8ef6141e769103da067aa292a92a7e10a92a4c9730aada36922f6236c6c29725d8c0cf5378da4c2c2beaab5b4cd1a418f617230acc4aa254549abc48cb356d631bd2646aaaa2aa67741)
(k 7 10 0x49da5454e41eed31b2bca69ecbb2cc498d68da3502ace04a492629aac9ed7a4895e27f4748c9307ba6aa7690f691d250371061636935997a24d3f52d8b09346d245da8eb1926bd5182ce97472369357849ad27b5bd4528e598d65ba7f4b12635a8aa7c6d5341)))
(k 8 15 0x2de368fa920a3b0c7c51d26465d83daec282c8d3cb58d9fab39dc74bd4ac556b6a0a7a173bba3e47541ada7aa1c6d6e04aa65433daec5de36b39da8e27ab3a4a3e9e98a8da569fb02a0aaaa391cb40b39196e58d051f5667a4d4852447e966b9265078e8b1585771f46b2ec479623c96323d43a0d348e89129a712247dac8419266513689a0adc2fd612c5322c4b337caa8fa8faf6832392b64c32ea9da369f85198662abcaca82a18caad8ada86670fd3f51c7e722a4a52b610e89b4a8d232e4bb051d6d234696e9dc6c2654631a764289d90b5b4f5125d8af264aca569ea8cc52153b9f8a1e464739969b21a7a1d8d771ec992868f8b2b3a835915f36682a50a95a6e21471f3155546d2d9c9b3232ee4ad1))))))
(br 132
(br 121
(br 96
(k 7 13 0x17e9aa5e55895a6a775694e5a8aea8a53ab4a933d339d8ab81c844dd493a8caaa89aaaa45ced5a5a86b4ce56a35acd91ed3b08b4ccee519b2ad2d51a08b27a44ced8a77365632718aa28d2aaa6a21e06152a7ac4cf554b529e771b)
(br 90
(k 6 11 0x4653d32d62a7c9c14390cece63692b2d5c5214d457848e15214d6773d93890cbd4148676499964ecaf32d63272ae9a95967588e247922a994f3b2bc9d94e55a5a2ca8d5495f2127a54c6eb689)
(k 8 16 0x90a9c871f47509dd052d484534cf20ca730cdab8d54aa25ca6ab69da5a86a56236999276b6b52da2a24ea12f50526618d6558f246cf64bd6c9d95e224939cc512bd2655d352aa914114f5540d2732caa5154d32d5549cca4c4b9ad240d734ac97a0c9d1d15b9ca9a2bb1b5352b989315351d25c98a3bad8c9348ca4eb9a3695893e145524e4395e939892f554aac428ac39d956bda36a2abd811d5735252f2553740eb60bab0caba6ab2950f490a5e95a3693893c856f24490cdc8146543b4cd49096345448958ab2ef1b2c4691cd2bab9dd034b91b4bc2aa9a9856f2a51f3b67ab49b8b197a9e2be365053d2a6af4d418558cf41855f414452d9395697da51213955d414a8daaea6b1b0a9aaeaf8dad6959964c9375252b32c49a8f5558c9e62c5)))
(br 86
(br 103
(k 8 14 0x25cabafd156918535554484eaa691e628bd1d47748536242a0d34c52d48d12e59a3c97349863e8e2515372f9d8a2d049b11f51a5e5a945909a636a905aa3252cbca34cd295c4e214634c6c53e362d4793167651986b1cbe824ed3328a5acbcc52945150325cb534c6e428925226e82adc7d755ad3511f57e829ac6d2951a0611a9b986a0aeabe96a93ced039097d2fa9b124295455ec6c26cb64798a5296a26ca72247b20c8f314b534ced0397b04f7)
(br 85
(br 123
(k 0 0 0x0)
(br 88
(k 7 11 0x5564e8e9dd192f4aa845d55824492b1f24e3ca3e31a3247d434656632c60c7d3925eaa9131413b17e871f45a9a4897a2771b175ada9aaac7e7209cd6e768b244bd2a67728d1f2a9221e97a8917a318de448613bb064e7d)
(br 144
(k 7 12 0x959fd5b1274acc140c9da36819ff1f12e15470b35dd5b316361dccb959fe8dac6ada8aa6d7cff51c1ee9aa2a373b8fd6446d3b3ba8e14b4d5163e7d0734c92209dc7ce6992456b5998628c7d244cb40d82197692baa28ee9aa068d0ee15d5f4ace648ddc169c0a54b55163e95b0eda8da9aae92a9aaba9396acf8e71f45a0618b494f5299dd05122644ee3ecb234a38ea538653fc0d4b43)
(k 8 15 0x971f488a9535232aa9969116d52519a0922889113148d2921d4a5c2a33418fa248890225d3947d55444b5488628aaaed04bd3649144512812248b2448d1f4c326e5ec9d03057d098b1b027373afa0559576ab1f6094144448a95354ed27234c31de3e81a5689204574592f4c5529863e88da7665d04c3449848ea6e26e3688840d363e7b3ccf494a5693a3a4092250448a3b1b2f67a09481225394ad1d11f09555ad9666e88fa257946471a6dd6de2cc772f48e8f64ed1b4491b48aa71fac849d1f2052b6194a893640a7bac0cff94ab6c18506ea4cae289374d9938dd1ec1e67645a24d98f9cc1bc5f1ecdd5e9661186253a0691a1a54474ff0be8e1227d204951e4c55ea2208e3aa2c388f6911e449d4725ea646846a32a0a4e23a54a5515867fa263ea3))))
(br 97
(br 143
(k 8 14 0x2734d5151d0c1374613a83f1d4812c4449869b431823a96a7ba7252a6d2f169675122d5366e94a25f3949c2d8ee2b87e2048d1dc3f15e5215c8f3ad0d1614b2f395455559b24eaaade328beb4a8a7bd4c63f065546117c570fc6508e978c22f87e2bca51611c8923ceb433dd6c0b1979138552a724bd47505552d4555413a96252d7d832b162c0adea0a5ea28b19c9ee28b6157d7d464ae89ee052b614a549a1a8a72da5120b152561204894589f433dc9b52826d527b2d4f71cca723c204613dc5d2c4f61e5815845b2c23c9629eda541a1a269a554b550c64e8ab496a52c853911652ac44e4a95068a3296a52cbd833b)
(k 8 13 0x2328ecbc2bca6d26b69bad7270bd4d94690a524595e045d6c9ba6c9d194a6aa2d6a483dcbd5322eb72747ccc4d4b160b0a4869212a3ca3d8b5ecac0478d67a9cb04a511652aaa6095b465552551f4d939375cd2b56ca9464b4aeead9520ea5b53a248b1ed3323d9c4aa8a5154949d1934a3e5e7bcec1d4bd448a6c9c5eca53517aa495e32d45464a871448fe4788f28d827517cf73d822537adc9d160772f48b3ab06562d3634a51d11660cacbaade588cfb26ddb1f6f9ea6e2b258d6cc14f4a7296ab273de7743))
(br 127
(k 6 11 0x308e244902951948fa768da523cd1460d542bc97116364daf4b512f1e4ea0f2912fc815a89484b26d4322cc36147c814aa6536598f68ea82518e2458f222cbd224a32fd024bcb328d22a5)
(br 61
(br 157
(br 123
(k 0 0 0x0)
(br 88
(k 7 12 0x2aa954d4c55999c791fc4d5455548e8fa5c235034d56693a8a44862a6a191dd167d0c23151f4ba8e47e4223e97a429ea6b5d5bd03255669106597c7d224671e8c31f458239a52e8192113c48c0d111226146566a5)
(br 82
(k 7 14 0x60dfcd95c51d044a35198fa3b610a1a35198f95e99a07470bdc7cae999331f49c99234d9444bad06922350260a2290da449e7aa2ac34126519bfa3b2f5546c823a3cb34892e95111194768f94d2f84891c4be3ecb458e20d26591c6c8b2488e23b4b8d916536792428ca3ac9ab62b8c193a22bf)
(k 8 16 0x4646095244a829b92253547244f28ccf41048926e82445375068a62a332f2fc11e4d25d2244a9a9508f9cc9092aa0aa555244af2fd666c815d30b168230c6d7549c634bc3190a8a40a242eaaa3ca46d226ea4c9d4140c8fa83212fd392c29e98a48cbeb626ca29064d8ba228ca62cbc9eac228f9325f375068a62a07212fd828d05cec2613645522642484f2c2a9a14d3c97f3d0913cc666a14da3c849b952a6ad3611a481153194a86524411e65154e648da4348c2bf12116d4f4e6b6796294d444b4a6b590753889a9529a88aeea3afeaa99))))
(k 7 16 0x2b6bd15ccb40c4b3dc81b4e31a9a8dab699a329484891ca0a0c5366631579ada5cbf50c7f5ed3c8b27a818c2ad329a1a368ca925754d2a23aa9abdad91665c9c7ba3e2cc8d4449e3c9d59325433544bf22d7717794a3a8fd0ef647d290c15051ebd2fc8d3dd5722eb67307e6caa2245415f461254334644895232d457a484812447d0c2074f22b8caa51b2954c853d3790aa288a64ea9b))
(k 7 15 0xfa14d1e3f9071b4ad1e3e8e258a864a8823096ccb22c1fc9929e7623c951d4bd2fcb64890265916731b28dab61843c8aa4aa457a4592b1c53b22ccb196c54c9629718aa2a864b8cb50c5b23d7a4596a40c6291f3b22d1ac1081d3c4b12a4751a8c8c54ccecd2458c608e9294cd6d7b2dced0312c8b32ce6b320695a86599030993654e7b9cc4491ab39d93b40c314e681cad672cc9647946458973dd96a5))))))
(br 114
(k 0 0 0x0)
(br 96
(br 149
(k 8 14 0xb59087d9ea24b193b5391e3597b654f5294d6bf31222ad94e46b149397aaaa5a525811fca551d3d4a4cb196c59789920c592c48f1f51a978fe58cf4a55545aa6aaa94a3ecc42b2179a52f1fd325285bd964b25d5b10c5b58b16768709b07e48a3ca35290e5a96229ca928c49d46549d458cc529276948ee4397a54cf512c324246cfa2c45556252a427d539962236b605534c4042b54d6821d5873d1148d2c5125183f32c8948445196a52c48fa42b58d649c9928c4530f212c4ee7d0ee65889295112c8469dd2946ccb3aa1d8aab)
(br 156
(k 8 18 0xdd5653d5553532a1a33d4958a824792e9699f3b29d5332c9eaad8a21cff33cb129cab065ac50e559ba86a7a915a832d8aab2a4a48ab62a8ce316b3b97b3d3ac9c3fccf315465a9623153d30cffa18895ce771f054b16762aac5155a7a868729c9b0a35ea3effb389da9f55585375dd535aeb29e99f1b129a394e314a4c9d313745bad82d61ab3dcd29374c5282629ff1f99886a6288df51f2ca17a659ea6a32d8a469bb672228f9ba758d847ecb31504dd4352d14ea4a1a5052d54b16772f)
(br 163
(k 8 15 0x1d40dd3ddee5aaba632f40cae8a54c606559529998a7fc842b6b326d433fcb109eaca9959936a294b2109159ac7273b3d8b2a8a9896a893758627ac09d5034c4b128c9b375571f28671a764b4872ad8b5549b5f6622d5ba21d3b6292f4d5559d946be96a3591671a5f3d103b5cc41ee7697b150629cab112dd38d4f1568f95d2e7595d4b51352d48686b5a9e97b141dd1f2f68615d5cd55a19dcbd47d4d9dcf4eb27)
(k 8 17 0xa1c9c8fa4ecf54c33ad647b0c8697b8f99650ca747c7d16b314348890eb0a6e67a3ec59dcbc2cca72954f584ff62986818a528c62ac447e767fc866218a4bb264d98681cbc1ce7655c7cdd065ced0e6ea829aadaa7911196adcbe6230c4790f3b1035396a25916b59372f294c59ec9ec686a445897e16c555758a9909962aa49b2d462c9d034394e6199e518ff4ecab1567f83dac4ab586771f4450324e4c55925e3688a1d0d48846bfca51a4cb088a5aab4ec6962a1c13b8d8778fb14b332d573d30ceb55))))
(br 101
(k 8 17 0x671b5266149c6f204a3529572b20cb7a5e35b069ba36938b1245568f8deb536413d274ad623a8558eb455e84bd7b3d2c5272bc47f0a2c91e2f4ab98cad4a4bd2b25e1cd2f95a9a9c95f3d1855c549b7a3e9caa658cad4d46e765593d5149ca453b97cc56a8904cc9d395196a0a595dbd2758828d4a9896699225567c82cce7212f4af294294ab95a72a2a36348f67c88ea95831fd395bc7b2f4f92cd32294af2cd228712b5bd0e5592b24672448aaa964eb19d8a511f59a62959465e91d4f4755252752a64c2a56126834750e52ac44ac6b16521d2a369d943939669ca465ec5)
(br 141
(br 76
(k 8 17 0x12e52cec9d96aa9cc5293e4988e24c4b155afa9ba3243817daea943ca5cb549b146f16230a3212e875ea7a5aa073147e5f2b374365665aa86097c84872c5374b94a7ca4c29f699eb52a89212ad3d2a4b5b0ced8a4bd0350dbb1d1227c8bd9aaea549ba1ecaf26c87262a696654a32b12ac8cb752a3a89516210f2f9e8fe892445113bb3a7a4ed1f2d6479224389693a7a9397cc49d8e28fb74f95a858dcd5f1a561224b549d6d1f4ecb32bf313e45e9125a9312d5739d9668762ce456c713d92e528d9a68713154d2cc52a3a598f63a85e955590e29a988bb3d2cc8c8718aeb32958a6ca1c5286f21d66989063da545389aa5d3916c412a42628343be471628989ed2a0fa3692a2a922389ec8759ac67628681a729528c2ce9e3695e2e96a9ccf5ff55)
(br 81
(k 7 13 0x1264e63ea907549a3e578c341125319c9067f867c7c8767ab66e94ab38693aa4d523fc43a5c5112c87294dd54a4ccf489f2c504e6627ca9aa74995606747491af8b2d3c8749e5e932acf962906b1152314514f5192c6729892a6e8dd18a989ba8c99f394ad22bd)
(k 8 16 0x52af454a726c898ce4a938e76870a08c28957820433a1cf99ca256a4a9b21132b4754a2954d20d1d3e5529317a10e6726c7d294592f5526cb3c4ee32a2aea389ba1b25649321cd948a944387110676a90ba12254a322a4911252747d2b3b41ac6aa67a5e122dd0aed8522c54345d2aa9da1a352b0d05555953b33cbaa92ea62ab65989d92695194c59e9c6b18e8b0aaeb24aa7a8d33c934c44ed22408c55599ebd3e52f374869416e8911e4b0aca9d9f36b54d81ac9335456547e5f4162a32aaaa42aaa92acb5aaa914a9c61315ecbc5dc91aaa5e8f912a0cecab62ac6727b)))
(br 81
(br 151
(k 8 13 0x54922bd12ccf07120cf644a86b18c547d6324cbd23e4991da1d74c23146ecce723754d23a96acea3ccd4347c1f4dd5ea6d537b23a2863dc9d5350cd65fb15264d8b66e8dd4e5334c4a1a8299c9d0d5edac459847b53ca930e3a2d936162bd26d2d2a4c55067215243912c53a845a729e83d8d72721d268fb149b1361ad2a62a1a43af5235b135af84b9523a84b92c750b29aebf4f529124c48f43a4d8a8c8489068fa5c61926338c2a0cc57b2b)
(k 8 16 0xdd3152d20ece5595b629d44b38cc326c9137519baab35347c4d57a588cf47d8a17a679bb272a467c7f4a0ff5ec7d29314b1a2833d47b994daaa83271415e96262c7d19baccc5072e539623490e49cb15445b0c53aaac67ad98698cac14aaf3d97a969163fc6eb0d3d1ba28ec5272dd3aaae3e24d6330c8715377243314e6561552b747475213e4ff2566e9f341629d4b109598a4243aaa21dba388933fc7f9ec8b62a464f43))
(br 76
(br 151
(br 149
(k 7 13 0x4d90eb5574a71848f8872a4733896290ac64385892c58cf6ee932358a9723247a7a3890e8f8c2825aa761526fac52d49524230c64a8cf526a50c55390e1c425a948b4e4bd2c4b5498606ca9094a438969a8dab529e3331)
(k 8 16 0x58c3163a94d0d194c539169a1af5039eada6e8ff8f96254e322c4c547e723151920cb112258a66a8a06b38e9ec49a62b191214a6295240e426e8bf4e48953e4f4718a99a6ea1c74f76b0a52b8f653a3e14a449bab529d264e54d0b248af4dd9991d374911d6069b1362f5492fd2147d610e6939227f87b4d96253d4e8e2c31957d2916a3394e3a8b32c5273d937533767225449a3eb123edd08715d6b598908c2b34f4bf2a4b11623297e69544933db163b5b2426e8891f52d544dd584b39e8b1152b5376322c4b54849731662484b2ac33149cdd0b14b94a18a6ea4e3e4d9673d0b35a97a4d96319488dd2d565535275cd494c4589ba4c4dd2448facd6b199c85892e5494a5acf45992f192ca26f934857e9e8c092eb129321c2848a5c6128621eb6a52d4909694dcbf34a3eb3b0b163b3b))
(k 7 13 0x1310f6b125cf9525594ac5aa628cad74747c2b6734c58a24562a6966ab12a9889891e892ccf95a95f155c8cc491474ba8f64b9671958ab238afc41ac48f161adc7d292451d4b5551633162cec23a3daa52a28698aab2747d1d5a8eaff))
(k 7 14 0x3647b22d128c8e22f4d995a3a4ac6321c3d8de9390ebd3652286a945ea3e2d8b6c853164c719581466240a4e7221c4492abd2cccf48ad45aeb6a699e12267b14f607152cad4d498b5d6c5e9ec9316bad89caf4f68f9268c99e4dccc5ea3e0e2a549cac8ca569e99e48a256a3d9064a87b2f4790eccf1748362cef3a33c8726d66a9)))))))))
(br 140
(br 126
(br 121
(k 0 0 0x0)
(br 92
(k 7 10 0x6196e234b197b8c474b5719667c96a8d5d95a5b89525e33a34f92cc3395ab561cec5197a5896e23b834ec8d12d1daa92a7b16b3157d872b17a468a330c6199c6191a4cab4719668e8cb2748b51996aa272a8ac461ab4b34a8255673b21c4b92acb2b44ab0d6b23)
(k 8 16 0x4aca5b8d3b264935dd2f2b407d55ac55a498b24c9c665c8c28d5a28e8fa9f231238fcacbb55c9cc8d634dd1f599c63ca62a885690ac892b232ed573b58855ac52b2b438c93494bf1c6852d4950b54ab2d632343c74262ab23ae35dcb318c1769ccbd1f2252655cec875a9966aa6c13a83474b748cf25982b4f25d8408e2b321cbb49cf941d6a55cecc1a76558f72b0b2a153b2f55a6a8499664196c7b2ad2b235482b4bb4751a2ed1d51e4e2fa625a9f21644e566ad8fcec4ed47475312d4ab534be3d93f2d4a6a625aaecad4acac21d4d57cb52f4475754acb293a8f3b22d1e16a95cec695ccbd4a95666cbdabea3c742778bb8a427d1a49556c8d62c3)))
(br 114
(k 6 20 0x131a5c442dd474bc8b15673a594649acb3147622a52ed2b48cad30c42926ac89356457e5ea546b44bd272b9)
(br 144
(k 8 16 0x276a52ec2ed4ab53a46181ed864d8f291ced1b569e6a908dcecb7419761072561a4697898c6d2f5d41132746d59196772548852d225491e5dcec0aea4d336351d2d48a9b2f30c23f4b56c2eec71b98add6af91254bd4d52855d3442a9339021d0b6546b0a9aa9a55c8d250ad319565ba96c630c992453346c15a49a565dd36e6999ec52e5e3da8e498e655d6752d855a64a8d87330c9346d565fa9676042d1d4db282fc9142d96c69fa972f2471b2da30e765185b91a47932950999ec6757946995f9765b98648a16cb3998c2cff)
(br 147
(k 8 18 0x44922aaa469dac6a0d345f5cc4aababda5d2343ad4bb4c5252f42c551204cb9185aaac2a2398ae792346f29d86a92c4cb5685b1ad37024ca7a8ceee6c58a74ce96af1f5e7072e4439366a8ad0795dc6d2f5c93948cd52466ac6d530d03eb06a9518a68fa6256853cbc55a76ada63392d646ab9aa48d3d21cd51ad2b2b40a0d8cd68521c994c506298c656aac3e8a9d45414fc133513ea0cd554a62529725687d1ad1f48a8e364bd4d61bfc2452d4189121d62474912c48d23d4a18cbb0de41ced4d0de489064d91e4c5575254d49a64cf5a88729621676aca8254531504ba9725aceee2911655884cad65e51936bb33e3621c814bc9d9462b2835a4566777148aa65fcb51d5d64af9)
(br 127
(br 156
(k 7 14 0x2a27d2352f5b5611a492a9697a7aae97a8f90a914c43c92d4ed5b47c43a7e8f8429359956b5354b6965147253e851936439669e8ce410b347d412089b1a6ca95083b3c970247d3b4bd412ad3b178e25e90e59d9410a5455966b511a4d8d6518f6a0c95226aaa498941535465997a5854125e43a466a2cd6ab9)
(k 8 17 0xd51a4a991a34a8212b2d494a991a34cf541c09aa97aa4264fa4b565988a594b1f4c5562740f24b9697ab90f64994a25a792953f4a5413e94e4b5414a4a54be3ea951cacd116a6890a2ccb91a50b26d52ad0c0d950a4cd8d7128e7a9f80af751a67a4aa5eb32ad6a4ea6295b1a2643025aaccbd42e46bcdc53107b55cbdb8a16a9c952b095cbf3ab0a4ab3a6365a88ab059dc49528ea7811569d94ec18d2b1a5f4b968832ccaf24c8fa625991aa3194b50b1a8c9b48c9359d2f4fd0b21c9ea5e9facd528517a55966ad1468590e1672f28d4a3ca6a5aa66ba91))
(k 8 21 0x156358ce2c96ea94b45a89ba5e9367aa6568f9264a5544ad85a5624cbda7ae4f31225c9565d8bb8595a11e54be4bb2e4ad16286976488a0a44bb2e5f3754456a034d552aa92c44295eac962babe511216559664356a2f45b869664196a85a6d524296288ab4a508f2149b7ca9eb28932ce1a88aec265115d4a5b1647976acaeb6508397a97557ca7a4aa1a91a88606aa9b564f921d110a925c79196aad2df2bba445c92f7caee5a172b0cbc97a7e999230b59d079c9e73b02155eb57ca22344bd33c4c90258a22a52be4c8d288a169684cb3d6ab95d8b18872cca5aad457122252cb44eec65dae23ca5aacad408e91d54a54c90b0b4352295848d5357ca72ed3b3c95615eab489532772f4b457cbb48cf23795648a56aad12d4d59c9e731))))))
(br 110
(br 108
(k 7 16 0x24ea3255334ec615853148c438a8cac9b9793115214e5b21d33510a921499a894aafd0c9a952a297339519a2061bad0d57415555b4ac9b1e52f524d1568b92b417254d3ea229e6256cbd410934384dd45314c9392a2a0a14ad4c49955cf44e5525c8a894aaaa629cae5260b699504915395aa38dc74c1)
(br 141
(k 8 17 0xa34d448d954153c9193d4d51f59847d2b9a99423a915043aaa97ab89519a9d5472d2725a93daa94b534cd23244992d51d23a5a94ab30499e47b276a64b8cea084b9ed228ea8e5b312a4166ab26c8f9aaa39c8a5a452b2561d6a6b2a8cab0ab48d052f13629d1fa58b3978914bc0f699539125ca3ea092b65e6a75355473996b040ab48d451f9ea5e9aa9698aba60b444d6a247411d40a8cb7aa98a528e2795065a5689b5352b26a95a3f392b53a095aea8ab326ca5a7aa7a86b38b3a3e411f64a4ace55115d62aa24bc695e85b545aeab649abe9ca87412063f2b050ecf2d4095e9c94f494af1dd834aea2a0c75521398fa8c52e86a0853eab2f59b063ca564ad1f60d414bc55e5ec1a8246a724e63e53d1f60c9796d55467526c47d0a3b97a4ed1f9795e998f209b1f1dcbd51ab58329)
(k 5 8 0x12948d8695a6286ae49ca822ac4a6874b61a7699b0507)))
(br 95
(br 121
(k 0 0 0x0)
(br 133
(k 8 14 0x8184d98c29532a0a5a60cac4ca069292b495369fce4cb2ee433b48c2aa2ae4a95a6c7d819234bc4cca72bc5950a9695f234d84a9a45293a3cabd466709991982133654b4ab4ed4a62cacbb0794c98224ec75f52c871ed87304a34281e64a3dac6b2845d9525b4a069928d5f3990cc48188940cb291a81c8e7252a6e294a9528f65dcb4932bd034944b057a66466c895594a9234d90d91e936891b6bf395193f65a0f1d)
(br 136
(k 7 19 0x91c0c059569fc6b2c6072752d2b3e53b1aa5e96a9b20e919c6a190e81abc7eaaa9295a909caa51b27c96a3f54a38d39474754acb512b7ea951210e6cac4792652d2f4b54a9aa72cc40c1ae95a4aa36067e814b49d3752a72fd40ef2a4964b551421d7a4592a9d0f4972d44b28dbe3060653cd993d542360623aa57e96b3150e469d926b9)
(k 8 20 0x9895a96cbcb115658cac2a6427c8b93e4ab96c8c2e5824ee722a6672ad2b28e4a97941083a0a636b14d5b4bc9182bc95235044391ac19d92b2ec5dcc65e9b909fa16690912992c44d8494fa44a8698a6459aaaa0ab67687059a6536a08e609d59a64a31e4df484545712675166563978ee6fcc53246d55413e9124c49d5ca4c13b3b21e4a2cd5a519be95aac9884c53258a1ca72764a399720fa4e90a939584c53d4ae5e199a894e9da5698e564a992e5362b4df26d57238ec0cf70fd395561fa72c8d2f60a660894992e2753639c75b307))))
(br 90
(k 8 17 0x48d4961976ad0c34aac44c5365698691962f931430ea2b090e91a562572f5654338d3748e62b90a096697a2457922e996a3b070568d33b085264718da951f599564ec9547d8601a676ad908d64594a559eec360899a773948c1dd7644a7a38812abba0dcd975d4a753d3d9c95a60c6d727cc347b8a5315628392a061aa86198a368eac2f7488c54b53212b43922c54f5271ee7ea474904399dfa72830a3ae54897b314484ee569c92a8ec8d272ed7205de6f2b53d0e96a965e97222c8f2ec6b1fc831076f95962a18fe35a9e234b11ae6e870af41a96a097e7e2e45f20c8f1624a8514b93692234996e64688d26493a7a1e464dd412f491234bba9a0fe8d24d4d15d0f2b4b895614bd10658d8511b4f43a6e5ecb5211a491162b8a42a397b4544c9dd311)
(br 85
(br 136
(k 8 19 0x12a56820edf31919315568ed911b27525155b31d314e53a430b235646b50db21fc3f92abcd549305a4d64ad6606a5a772547d4793a42729d2123a9aca9ba3aa09624ab64e51ee9596294a46d52f662911b2939827ea0e7b8d5083bde7681a4f253443dd5a4ed2351e4a68d9c2b60e60a369190e4c9b28e91d688d94ad54b28f98941a72959228ea82b2a7a3aa24992069eb44d51471d5b28e8962c9227e9ca6aa54bd98a6c129495826acddcaa1a36247211cca3255a26c9d2af0d613b5d15a8ec85a2a581ce6e83ab41ed1d9ba3689265ca7e8aac94b3a5292a868dab4572aa9095aa3ab32734434525a0a871d06b15d0b51d1d449472de858d6a3923634acc5b2a5)
(br 133
(br 142
(k 7 13 0x26259d3991aeaabc0ca089fa46a92ec9d4eea24f53b9c9b31b15e049c4aae57e254656d0cabc6c9ace6b69f9b228cad2926295b4340c81c6e47210a34c9aa4a9522caea4dd079c97614a264a5bc8caa498a504792a465524c512a44a65474302bd1291aa686ac9771b909b32d)
(k 8 16 0x9692d4f54113d3eabe86c9b044b523505394895aa314a2c71f59d8b4acbeac34364d8224aa6ad2c2c7c775252b2ec4949a5dcb54759182554c162cad2b235a36a581881a3e5dda59341e7220f590c649ace91254bb40e5a618a50c51f53d16f1fb98d6ab9cd0330c2bca527e52a4a9140d6e2d246ce52b26ca540d8252452a354d2457f1dd5b412ec5283054b3d2c72530cbc92a928c15bc7bb4d0d22819772d90cec52d3748976296b8a44bb8da8e0f56f2869bd8c5350cb728d7757eb2a39aab79874b9c89d1f4d54f4aa9aa58d55a595f1638fd65374f4d59ca444aaecd99694307a2ac954d0246b325a3a9a4ca240913a8f49518651a06a1ade9d9298b3914360a3646cc1316732314359452d6169567acad32548a06a6a362557662cb64331))
(br 129
(br 134
(k 0 0 0x0)
(br 142
(k 7 12 0xb348a1421d6ea794ea537c9e90e7e8428855b8933d524b343a3e2c8d6428855d48dac642da67b2552a24a329295a4ab7890aaaa4a4aa5a18b3c951b53c3333b92a3e8dcf6d213592c7c9085f4316d1b11cb3c2ab4132548ba43cf6363236ba7ac4a529c4ccf4214999ea264a6f9462c54960d212367ee149e8b28face90dbd5b23)
(br 82
(k 8 15 0x11b264c12825b9329148452d3da0a472b28c127a0cac815248792a8e13792a374157cb32b48c8d2664251a24bb4a453d634ac9128e3631aa3165232440a69669e44c6e82919ee4a7e9511ed2150d1b0ea5da6662951510a1c6e7659abea4a4e615275263f41929276453b28ac2a4e536aa60a3f23948652467b2cd1f50c51d3b46e6eb2a468d11a9e977bca468d92555d1b5988de15278f849c8d3d887234e6234ff3ba1d0642ad)
(k 8 14 0x13150cf71b16b50e3e20a469ba36ad11b55e7a9ba864ec4b9671ad83419293d2a695c8d1f4dd411552163674a545652a3d9e638b429530499a796652cb1159609324d5853cd62b3254ca5654144c96629116791aa6aca6e909419288da73230b23a92a515232cd5b210adb2a8a48a4613960c6d232dcae3c832f678dce42a672acd542453db3adf233d957252b30d46b554548f656b0aa7959aab1b1ba0c96767e94113a4cd55391824cc8c4e51a26b21272a7a3694ddc1cd253c8ea8da7353a583caaa4397a48c6e467109d265063a9412f47548c87484994e64a7ea242b2919ed3a5652b24d234ca56629b))))
(k 7 13 0x91a6e25662b108d986919668923a38b167a1235524cc54b63a38ab2529231b4ad2a1fb1d3944a95e915892b3c96248a467b9672554d433de369196661cc4fd1372ccfd4b4c51fb2b9eca583070266372162824af74f4a99bced072868fa771b28c46d432a6428f9472360c34e9))))
(br 145
(br 70
(br 136
(k 8 14 0x3f4d98eadeb12b525314e92cc56a62629d259a4447485a36595691e8fa6c4746c9c6498fd4faf9273f4954867620ead224c524c95948614856f49c2f9470337cc72b4c5273647e9b31d554913043448b2ca868fa4ead2ccc543a946295a969aa81abc294ad439622c49525a951954a4e967614e45893a4389631d5423eaaced4f3392e59cf5fa859d227a4aa6cb13a47f14f516ded8a3ac2a7a2aa7542ca52548998a1e06b9)
(k 8 16 0x2563eb10b94fd5a3eb073b58be4a9277214aca3504e90a94d5313049b939fb070ad609524c636186a926c993a426d827494b490832cde6619363cd833b22c93316430d12a3da429ab055b4351b5155a4ecad41d2b43522145436367e9f48fa1aaa9be1ed5556c435131b51ab63a1faa74c40ed553051b0bd5aa3528baab49d25d311d28e962934bd0d3f57220f6727a518c115b9ec6c9d93ac2236baac33d2554b9dd54568554f4753ec851f0ada48524cead276725ca82aa8aaacf3d8dc7430546978ea4a94a5c89923ab9214a3304a58dcc537033dc5954990a5a83a3e03e8be42a8d225c92a52a072d0265474358e5a6ca922932b2465e8d853a64b19c8eb21988292a32b643434ccd92426cce5258e9f30b))
(br 133
(k 0 0 0x0)
(br 65
(k 8 22 0x254c127a15b3d2554baa94e15253964ad10e4994e3c9aa7d92846e7a9990c0d113e51f0a9c6ce91322757b254442764c994bd2547b32cf392ac4063b2c85251e4faa71d487255320138bf8f5dd4695a8e7b14751a1c635ea6e067ccc4f7434185a2a44692249522d62264bd2c4a8a76b1af2304aac6e533d27aa4aaa60a6ab5a3688ba41369953846eab675e99612a8758cc60626e1a7cc9c183294c4b183a427ba06af3f4053e36a4c84df3e92244892a429caea4ecaaa9e489271b5d67a7d225669933cd56c9ca7c84db3d1b4e4813f5113e4545111112acf5756c9f27e8a4c0d0d3f6424a9d29956828d3215a90a650f03255073a552484f341c6595a6a8b223e47e4a989950e0859e90eafc6d2b3544cabea0849d8c870ac7b53cafacf1b27677253ec0ce558c7490916839fa8e9ee589f2c3)
(k 8 15 0x1033e4fd2072b4850d09b8692f494d532db2459faad1212559681a1a4352913a9ec94f690c0d113e53659cecf30a35e84ad3649997033e507529e617a449664d99660c0d0748a1b311113a4c12c60e133add44f35694e7b32d3b29297a7283af28893d41d114beaa98a6e0612136546ad869f3270871bd3b3cd453049138cad4e6223ce1a28c56a765e93a489627b1fa88a1ccf24cf381ae42949b4ee4298a0e589669ca5a7c9214c4f91c65987b22e76a0ac4e97e85b2e45c8c64399e4494ea32744e97243acc20f5b4c44724d2b5194e2e4ad21cf24e9eca88869893b4c64a4e9aa9ca6e0613248b149d35521488ae4d9123a93a518d943ab4950d94392a4c926b93a6231d))))
(br 150
(k 8 20 0x9eb0d2f4a4c56092a282af74c1d213dcf90e509174abca34e4bb41ca56293a7c9822573b0df2ee36e32cc935cc44555394897619c912ed694f5555855b4e51f4ad83518e5224a55b8afc95834d5835941d8628c57c8f5d4dd4b1251f4b9af82663f634dcb954eb29ece4a5939afa7ab3aec8d976a38608a253912b09764cd7e8629648d1d69594bb92c86625055559c4ca225d9729ccc48d9492953129299a1a23218e898c753338c2dc9bae8e3a59325c94b4be7254a4427485498e6549792a63aa598617cc12749926ca748c8461a4a83b940cbafc6c7b4de62bb9dc2c24d727ea6693a5e798b73cd2f24ccb2ce0e85a5d03)
(k 7 15 0x30428ab979c44b12a486c84b33e53b43a729892662a0e58a42979e6266c12728e976b926415341475355c982f34ee1b1b25679bf4196a515965a3e304b9445369da1c93978a697688ab417641a6e433b087444bb54c4e922792f53b4dcc44c5458fa6649ac69da56b95b84ac452179c0d0b))))))))))
(br 116
(br 102
(br 113
(k 0 0 0x0)
(br 98
(br 136
(k 8 15 0x8f28246a4c914f44967a9f24a1728f0a7932bb379069f2bc0c2929651a0e733505174a502a3aacbf3f0a949976478be2ec932a4952bd3e102b74f47527c9d0a29941827d3a811d4505529fd9d7f4dd8b1343b8eb4f4aa524f945561b50319c9d13eaf1290de9e209cac2a7aab46cc42ac6f4f96a4e8c61542d6c6969949d0de714984fa445b1b48d24c950554cad4a92751e4fd2d27f732924ea5a6525a2449dbb8da9dcf50723106254b513a8d3dd560deb1a4a8e99c9d4b40a77396c5d26b3)
(br 142
(br 89
(k 7 13 0xa64e9bc5268254c8c4688dada4614fad9bd232365a3ba7a812929d93d40a8296d3c5e21c254f23bd2c4c5494fcdf3b358ad2829fcec952746b2348940cb6b67b92292adcaf25a4692d526824e827a5a5996469e7950e9281928a7a6e9eabf1b50c9c95ea0a9e37d2c58e92b2853d1a5ccc541aeade2fc98a82b7d3c8914e5a10e29922bf15e98ac689c0d6e2e93)
(k 8 14 0x1025192230acb494fc378bb28c6b2d8463291a5797c40a7689059c93add0533264b74fd125052d4fd3b918990ad2253f4ca4b5b4f408157b176b5596f3398d0ca08bb04cab7028bcb541408214dead24c96cccbb50d8d13365aeace7b9dc204bb4c94646d74e5525179697e625b85ba9e399bca928d250b7419464690a9945c9344cdc96926289221e42bcbe812a64a4484b4af2faac579223593a5195696a92938b82ae5a3ba368105b40a244b24c4b493506932308942881595493b8511d48949cc532bf))
(br 148
(br 89
(k 7 12 0x499564e912ba9e56346d2d468eb3d495491815152a5bb32a4837a4c854ed492e51b3112d1e45244d34ad52506d358ee8d49a445584796c9d13d968ce3baac85a795e5d86b13d8da7b411aca0afc5fa7a8d4beb644a4c21d7e9e9634b55519d3d2769eab8b82ecab3ca8a3795f2f2dc022d3cf25fa4cab21703410890ba2d8d6454996e37a364a81)
(k 8 15 0x3c8314caba46973311a41f487114b52657635a443691225a5b1dc8524d76810938baa641844a9e96a835b49c3796abb52e9a5589118153ed6a5ac7491442ec992ad032d9f84fdd4ab66449a0444a34224831dd4b4c89346c9663370a296a9224a47949495715cc534f8e7232254d0369f46920e464ea4d2213d236924b4772bc4951aa493e4c91a4f9f517265535065aab9f97c4ec934f9b4499064ca25020daa4893489128d15616c4eaad5e810a4a147516c6222aba4083b94765274752058152526994ee62bf))
(k 8 14 0x16636d3d03492243b9024492371036a4c891df02b39caa5ae20eeab25b470af2d87125a9327d7f5bcccc4b8a36309664a89c9c479186ca728729c4799685f96e5c8ee71a48bf2240c2bfa49124a9ca851815a6caa49529313fa39529e9ee774c846d6655a7f4717eb8a7b5b3dc24cda4695e2f85583c94d274f59906a18a3e0595adc6d4d5a5535bcb35fd244f6868ba7e8d8988a3474f4b35353fa782fa3cab5e455af2b3112d0b5aa6945c0afeb72d4dd0341))))
(br 91
(br 101
(k 7 13 0xd911a379329f9dd29274bb25cb5a4a7e98a2e7b8ee329b24a4a5b64f792dcc53652a19317b8ca2449923498a86a92d48dc69b49d1764a93a9748e66599b3612ca5969abca8a8ea5a4c42cebb634b6522cd3a2640da9327cf2951dc9d5d828cc42364ab3265ef4f132218f24ba3c6b1dd765591a5992150d171325a9b46528a79194b54b6eeb1a2e972cd265792145c8122e92902a28eab324240a5d3b3d)
(br 89
(k 7 13 0x96a93291290e24aced3a9fa9209534cec5b679b24f49e92a448eec0c74112699d9562d8a26c83a9cab92ac8d22453d37a49129549ca4c3411b21494dd266cd2c14c41225269e9b35b94c5c2536333c1e65237a788a3299e5b499ee6c82063a6488a9eae608b5b3dd1a9336696094c7692b293d1947746a4cc93655725)
(k 8 14 0xbb12a6ca4a5c9b49d33c3784ac757651a241325b2ae4a908cf5e86b33d3b49cab4ce82276cf2ae3a27699a96691dc5a8ce44d2c909135b4ecab94a4c44b64506b650676cf9ba0c4497a96a4627698a8a7296c6b2d6526d225264e8bd2523aa3b491419e8c2524958e8929e53b554b5949b44c4712d57a3b92634a25764a42db648d1bc7954e526ca244b4fc97274988ad2d5973ca7e1d42f53a9f9211e4432065a819bcb544921069bba3b2d25a98a43274baee6e8f15ba08ad86622a3c6b1de4a4ec2b52db2ab6b0d05236788f2ec6b0ae5593246a62772922552146a8a8690d2254fa0a4e5313)))
(br 84
(k 8 17 0x2ac891065ca822e4892b66e7b2544a853d56650d56d65c953dc4498902449422ac11e579bd23328579bc4b48e62409ed7a156479327b88c9491a629b93a8b81ecf33148e8a9694f1dc9922420cf655a3653d1ebd0b79eda71b69e9bc464a15eb1d0d3746c9889292a32a3d553d9434f262af5dc8712c9946d06a791b52d5b47961515976745e3a9341c4853723d553569a06bb2a8620c6badda4506b2659564469f6f111264455593ead91e5ed8c5ea2263585a0a764a99b643dae6a18d639ad68383bd0566cf)
(br 147
(k 8 19 0xb997aa0a97255846b4ec49a6e599459da0f214c4262a0af4f62f4af5159635a76474bd9bc75616ad4141a934b53d6b1ac2769e27572c294d5156acb4ed2683ccd2d113579aaa2a5a9d8af4ed0732d132cd3a52d6b16aa6a5a98cdd1316a96b2d3b167a09965054d55517a5a7614ca4b2d132253b09eac244dd4f2a78bbc85412548357a5f4b5aacd27291725e83ca7ca12b4cb1aab3b186acf54d5ad2144459c953ad90c94c64aaaa829e8cb4f63a6a859d257332d0732652145a4898d566e31966899ab291c511222599924ca628ec9427b372cd078eae6516221968994d48d734c4c9a491c2ceb9acd2665a265541e53753ca4228a50b2d3323a899aa98a4a88954888479bd7a32d326a9c53a13d4796664c95112265054fa49968393753d0744d41446bb2940e5abb)
(br 161
(br 70
(k 7 13 0xab2848914d65d3c5f9976311d41abcaa9658ea226a86b51c932ccbf17e9faaf424cb3e57a46c5ada8ec464a2f34d51d3953c20cf655c750702f8eeab2fe4a4992f1199a745e4bd2769a4c942276822f4af88bdc44a0ed9)
(k 8 16 0x7ba7c7b354994cc7b9064b9219da0c7b32cf73653a99af4cf196133257ba666c99eaf020eb73d51d334e86a9ed9e64ab5175152f494533dc6f325266790e3d9aab32d42b49fad8d5027b8f1a4bea4d6d331d2d42849727cb54994f0c226a42874cc957e29e43a4c5f2d4d55989f28a5aa4c509269965aec5654997966648bd44d634e5374ce823584ea4c89524999b2679763d8f72bd3133e82991491dccf5db246c9135d85f20c93144d95580de654ea0cab126bf53cb53daf64a17e3653b33d065a976bd25a2b655cb4af58d559ea8e4f58567d045d9b267b56423dd89254ab4cc4a9317ba7b413644e8afa674f58d265a83d92e98aecaf364e54cd962271))
(k 8 17 0xf649c95311ad3b2b733276aea5a23b7157521929257b912b3364b3a9eb0a624945c4ab4fe4a348eb3d4ea922f4ab265ee6cb2d07117163adae237ade9bd06ca5591b4b4af5345a57a2b7211232057b71047d6cab4865b419ea74a6a82f7929b213762d3d2064a9d2624cbdcd988a26838ab131ae8ea88ac2a68b8a433d536ca1552daa95d6a865d3c339dc574812f92ebf2ce4a9d2d42468f44d254094288882488c2b3a79065a82bcf68f284cb19655ab641c8d3125c40922508de5a8c22ea85a0a4269204a12e4cb20ace7a28453d5d92a763aacd133b9551446127ab2aaa30a141d67aa695e478a2b52ea4c4c0d6ec6a6a72061ada9f81594cbb3848b0250d6cab44531aec957e931264ca76969aa24d650a78aa6d49c94d5598935a889ad4950b32fe361264fe05392546fada272557a26536d)))))))
(br 134
(br 132
(k 8 17 0xee2a4975097239cdd4f29c9d95e508d224695ab2691dc4d5559da92612a44d4974f66ea7952a13ac745351d4b455d3b95a36918ee96d54556763b92e3aa5b459ba5eb127ab095a14257cd55d494b148e562a460ae4ad12fb295abaa5a55e6a6b2469a850984b9569261943d504ad972928a14b541b2955528f12346c1ad5258d94ad554693a94d2c46b46e4a624ad9aa9e9e4f42a33b91ae74d4854924645962154a71ac651755207720d8255194a349a93551514ce9a44963254b4309e23c54147aae53d6c3d1347754a5a2ab2b1dd82304adb063baa2a94f543359ba340f2af0e630a3cb129d5a4995b1eca730caf54b54e5)
(br 117
(k 8 18 0x5954d62552dd90a9ec74b926547504bd0b9a3a4a8ca3a4754d5053d2e4bd9ba0d3526a58896a366e8f08c98242aa4bd8ea9a17a4697335a796211aa908d969529baf4c12c68ea70b92c4bd9faae4cd4154446d0d4e4788d12aa92c499aa2969624591aa7a784bc74c11a4a4a8aa794e54a3ab10a9a8ac690a7e2e51d2553525cabaca49aa4ee58862d262f9636555d4e155068d27a9a899214972551d20c5969ea150cee30e9ed45435ad574cd4553d4ebd9bc8c54982266a9495358e8d2465432a5335894112a8eaae505353589faa33b5cc9947aa42eac45057542aa253d2351d3f9292a4ce6ab9468186469548554ae499a9e4aa8425d52429624a9426b266a084c93e509c48da892a2bd379aa0d7b2b)
(br 114
(k 6 10 0x2b49b966c31f42de772b83cec63a0a8e5985bac5074de3a5da84a7a6ea2855d1b2b8e9768dc642874f579665d962c9)
(br 144
(k 8 16 0x2573f14327eabcaca746cb4106930a69572b474ac6495d144ad7a5ba869e8958712dd06bd9192b4bc9597a9ecdc28e835ea525b95a54854d049929c8b0ad94a8ea0845cdd5b4ac99b2a151b239dae4d50afcacde50e8e838449722aa7a50d3da2af428677a3a7aa8a52b2ada2ea341d57aa950e76a19b85391e4aaf4a38d2a14ec4a54337a0e2ea365a26eadc6d334bcd58cb0c4acb74ed1b37a66498a193254ae4a732e9ea56c315d4cd3dafadaa19334f52b266b736d0e6a91b41d3d4ec1bc6150d1a6a8954acd554df586a19b899a0cad12a4dc9da3d491de8299aa446c975484ad049929c8b4ac9728653a151ab941e471d0506b73f44982b0947137b7ced5b36cbb4fe861655543c93b5ba0cfd6f13)
(br 70
(k 8 15 0x282e34fc304de28258aa575306327187c8df7d539424294659aa29cd1c93126608724aa8e71d065b4f135549824293d544c11f552458addad5551e729ed3d35a081a69f65304a8982a99192eb905495151e734f37a6a06fa7aa6324792e51c29cb35491e2a8da608608b35494e6fa0d3e5a2ca5d2e44ec8f37af41429daa4df410a0983634655154cd66ec30933e97313139a7a6a53cc19192eae9234d4215393ba6aadb042d27760a7210e29d654cd87691f4a7ce54224d35a0aa53d9b9c71d)
(k 8 19 0x5cd2b0a75e8c34f054a6b4152565404871a66e0b2d1539141144967b54d457a608d243963375ca5a8c9c61d52d1412148f96ac4690545628f2e48929cc14642254e32a565caa66ebd38d8697057d0af91c6b1a784947d5556249a75350a8aeb4f4ed7aa9304995c8850a7912a738d7ac11f203a92e6e7714e718ca895eaa5860779b9f442a7335169a7824d233aaaa9ad6e82ae939504c308730ed29c8adc0abb5b18908451b4abb659baa4e38ea842849ca5abda095a7cacac9))))))
(br 114
(br 117
(k 0 0 0x0)
(br 137
(k 8 18 0x4795e5a94d5957748e5a3eca42d91630496a974d4c6529ba469fd0c112c6916af4fc23ca142a9b4d38d375f47d245654b496acb2bb7d4445844c5d4d4e523ad8894fd6538e776d90a96a7845abd470fd6f1ad3b5dd231bd310aaabd835123e528d186a796a2934d23d23594304b2abe969da369ca36525e93b1f51748d7d2f53f20e478be609666195e8ba469fa36425852316123507b79772196cd4184488b3538d27ce1c50a5ab292253966349f3792465194e9caa6989f31747986284c364d5116f24d1a244a15465ab31864d4be488faa2b046fa795351d3528c39906618ae5b106ab048ab7534a54f9685b20c9aaa2a3a9f4b46acc45d355451a6194ec1046a24a76193a5452d4e5358bcc55f19)
(br 136
(k 5 13 0x117a58e64ca7e9dadca708bd2c7357932ab5bcbb29aae966b524cbd)
(br 131
(k 6 14 0x9591655dbc96a6a91cc4bb0bf3e8f655a5a14ebf22455a642acaa398c6abb173716d215e58f524734ecfa1854157a866b1d)
(br 157
(k 0 0 0x0)
(br 139
(br 142
(k 7 13 0xc118a60cad3f2dcab942286574123ce30e34e4ab4698a2c4830bfa0d5648b165650cb4558f6af95e96840ac27b304a1a593108912240b055635a9e9e25b33718a0aacbd244b7284c195c644291a5390214b53a4cc56094b4ad191219a8a3485035b5e93a24cc527c9d1627323258ada50a6a9ea5a62a152252cc1125a5ad6a7aaf2b29d4b2149124b024ea4a24a814857a50931495635b57972bf)
(k 8 14 0x5a9165090e5655b8ca5253a246f2acc10b14a4a1304e64a444c956d29d262f4c1504b15352955afc11691d0cb794895c8cbf3e45e95e49d3e4a90ae4304b52455e15b564f660c651b10a929595e839d6d4b4e54d4a48cb046ba7aad4e71b0c29c8b38d2b8ca465c8b95f86194f293e4c52e4b1091cd46f22d5a629628d276ca08991ac49d09d3896eb94982bac0a724ea0d0211ead3052b2ad1b1929a0ca8d62a524e97256894d556957d5b58afd5e186f93154111a5597eb14ae5b31))
(k 5 12 0x4c666af0bd2de662b78f5b97abfccd3749491a5a5b1d2ed1b17a579322f56ac3)))))))
(br 106
(br 132
(k 8 16 0x31a449532345caf149919e25495f454bc57a5ea9a2f4d2aa78840ad31712d2b9694d49d2d578f115913cd248cb4612a5272bd4e4ac9ca92452f594973c4a495eb28fab8a5e9adb449e92a895e2d52722cbf909d74d0962795e75a572d49ccd1d123b28feaea3a95878a4e54cd55d475260e76f16b29de3171e2a0cd4594d23b9275d2a52796838a45272ac2fa4e95ab68d2c44cd569529c8ea4d5ec5123485175387724d6301095c9d4345d3748d2f569b649986d9)
(br 117
(br 148
(k 7 17 0x2bca4ad6a492727a2aca57a2e468a7ccd270939994f93a2caf4fe6b6d48414f3557a435d284c937ea89164f9925888d24521564b13255e5452b575214981f48d574deaca9c93465434d14993a32277274fe6b3d2e6618a88eb6b284b18b9266494318727a497b1436b17513aea4224d274dc9106946922a715e23527d4a762bc46a9c9345a54574bbbd92756c8d556d629cbbb98892bcada9cbbb6a666b2d)
(k 8 16 0x1bc2366a1c4a9a88bd99b14810a8b1ea0b4240a6ad7a9e664dd2f2ac6f1fd565895a48a54ad1ecb12448153dfd352b65590229c952aeda568a74881a491b5d954198a358b2d266a4829e6a93526a29793e9f9355253d4fc9930e5ab7c9cbb24ead93b4bd7662897cf45f51666554559664fcf54d2bcc515149d3762a6629f815957d2be7aa7a9a5a17d2058a2e9632d8b93b4b54f25a25aa716c932beb6a6952c54f54f54d57b6a8aacac2b4a5eb7aca9ecce6b1916550a6ea4a7aa091e4d5272a69aac654a4f3350d4e9f95ec893e2668124c5494e4caca4fd05192823eaba4aa672f061a2a66b48ee98a7b355dc8513))
(br 144
(k 8 16 0x2af3d0bd524a75fa0214e809854b57485509234fafa4eaae9fabf3d404ff430aba96cca9e7a80cd450853a865280c9c202775691a4ead224c9d1dd012b67a117afcf42676b8b99f57d1727a99b3aa761e47519693d94aa6afa969ea5a2d7291433d404ff4327a80a5b352a63a4a49f252a154c9d4cc29d165cd76a294952d35998f7230a12ed4e4e9495149d4990a4d4a4cdca4c8e7ab54064e9116f4fcbb9aa33130c94b48da1a4e2fe6650d2b44c8d575270b5a18fe2d52d2fcab466fe466b73d16b332a53a25abf4744cd068b4645aa625f94296a6a116a123493ad67ab2d2cc953abcd912d58d5f508e6549922de6f23c58e6e41a666b57ca9326b626ab5adf3d475134bd335592b5aca16c96a458954d4938430e2488ba31cb54e97034cd45d3895299a3a56aac24ea29c51947952488d2b532576c3)
(k 8 20 0x27aa8a7ca14ccb34a6330312652e66a8ae60539bcf645ccd4d5bea66c8509524ab64b51bd5929d86968978e9929a8aaad4489632d3652326a91863d5948ac37316cb130c9748e5a8b2822ba9130e6e186a114f351d45f96891a45415156db8a6aaea822f94e488919ba46b516ab995929d459a89329cc3ae92f2d459b36b1865aa6aa0814f554655eb5244246bacfa5eb1af6aca829f9872db985ad5d459269130c15d9adcc891ed2261ab29f9b85aa7c7f91cecc90969b2c32d6ae8ad30c3aa9e5a99a449d4b99211e4fb0c7313f42a924d65a1f94959c559199249a456abb94c9d01))))
(br 98
(br 132
(br 142
(k 7 17 0x17f8115e49a3c9d8ba9ea9eb08c3375045249329d22588b7a3e76b09625f8f62fa735b9b8ef23445274051705b1dd0e24c6f4d5231dc3492655a4635a4e3ba369dd3d5b538c0a34a7244406bb172a57e4055b16c2a45b418ee87959334d52352427ca317ca9ad8ef3b0accad535748dadcb4525819eae24aaba5492b29cbf5745f9073bada4e6ec1)
(br 154
(k 8 16 0x4f4a9049e5647a8c20cda269d62eaa4cb4f4a78de29ec197a9d265683b95296d047b4044aeaa97b04eb32d564dc56d453d5a453a44d90ad539b2c1404cb4f9d497a068d896d045d0f4d91f51253a02888ab29c4889ddf449a775d289127d24e26aba8194ead98895e4d272fd6f4b42fc9aa1a563b94e3133b364bf1de6ead91a6457a3e5e8ba06968be3ba3691a4e53d5b50c40d5ba795a93cc53d3ad4e6082bc9149a5a2f8e6439ed3b24a98c6d7e56c97c8c5752743972b9a7649a0731093a7d063b956ad97216f34ae34956cb9aab04eb9595b1cd2740c9118d46d2724eb7a06ada8c8c55abe9790323f1a5f9034eebaa3881c6d23adcc427c770e693a4ed60eeab28c8317cbf24e6ca7eaac13c66e8d)
(k 8 14 0x89304ab1dc989822cab678a4c28e6d2d4d2ada92156b51b4e20932ace32b60cb44b70224d1e818ad4b51253a022b4695b448cb50349d55185019189bced3124d6d2635d15d228b25f94e3b8c33d5244ee623b97ead8a72fd2b15bbe8eaa991cb682990bf8da46574ad9591b4ad71524a4c8e6e9788d0a95557e8c8af04fb88e654a4d135b039df5334993749d3ba393b5f4a946eca6dcc41dd6f11aaa952b6afe8e97c8e4a26e834ad275055360aca9884e5831b49e8e774bc4f9235912cdaa494e75abd17182988f6233275743992b5264e8babb413c4da939e8a49b6a9c9c6356d172fd2b919d69d952adaba4bd2345d7e93925574bf4ed7d1dd279b893ab76b2fac13ad2324ec0952609d691d565759123b78acb032b54a7275aba6065e3ad232fe2f6596ac440d2796a7b11)))
(br 117
(k 0 0 0x0)
(br 129
(k 6 10 0x27d1157d0153d2511a25617cdd279ea0d3ea7ae52f1175b93e88865c5c5395a5bcd51a14f2953c9f4464e92c64ab)
(k 8 17 0x17b1d02d6ba16a58a4b5d499255057a4ed168f19094a5a9198860a460be35cdd0eab22e9694e43a4abf8ec0491837a6e5d93d20cb14bd1d534468df259da1cb52f44eca946c8b2d45892611eb11bc37a4efe5bd1506093a2d05711521f46d5a91ab192abe3216ba1cfd4945d334748e8b15493e4caea2a53a5e8b7aa64fc95855fd312df1796c6429a26c6522102af0af98ada1e9b499125a38afa63178cd1d254d52b194a73fa4495968d25ca3a8d06d256569aa329191224c992543692a49d153a13f54e6eaf9735148c4e8da4995e4cd512246d589548d09d54d199b9722c5226b177a5a4747a684ce149d16373a38e2468a29ba552307b5890e46abd352a422853224f68c92a0751ad12a8a462d17d621ad1946a465ab588a0327))))
(br 94
(br 137
(k 7 15 0x60c6d6f534734c4ab53d2709fd0642bca9ebb4bcb5a2f011c65156f1315052ba2b3227f419cd1c1433f535314bd195dd464e3e49d56c7ca8246aca1c65dad449214fa4e9728f0893c8c2b7284ab3ea86718c73f9095f253c45056e9aa3212f93d4d35484eba8875d0caf4d4a78093b2d)
(br 128
(k 7 15 0x4fd374b4962869e2fc539463dd3c9351c53e7e0f6bf24ed31d5caa4711412a3413facaa3c947b47445e62479729983d9254494f698ea8ea95fa5a60abc5f87a12db291746c932249d92a5e2e7179aafd5e4b85b92e44a8691ccc5791695cbc5f92e5bc5c5088baba9794e4790b651173292f50aba96cd4fb378ec850314e4be869b96e5492f9a923504a709748d529a9264aaca97cdcb78ea9eeb)
(br 136
(k 6 9 0xa2ccd2309d92aaa9aa8b219996a4a93e5489527c995d96f9385fa65632b2573551450d5f506473da3bace3)
(k 8 18 0x8d49d2115d92a4e42aa214392a3abf22c855052349e42b92d49385d485472c454cb56ac324a1812268b258d8b514dc7c95555665e45a629e830298aab8f99d1d37063ac8acd9533264b1928a716a8f2a42255e4851f25a3c6d868e89e91eaf30ca9605311122bcc341834a3a7920d4f2d0932da3eac55eb50f21fd0a3993290982a7619524eade5a88d8a2832a46f27499126a38964ec8b1bd068da146091eb557d14484b14b48b619412d44b43eaa48b418ba4e893175475aac5812e6d7ac6a383c93a54a0c21226972157c964f190ab5393129c26337155451fd4eafaae428d84f912589371ed6345d2e8f2a4ab0f2a882a9e4979a94f2b91a9e8b2e3d3551e66a78c81acf24ea7b214ad2714e97a56049a768dae653a7e6e8392c8d4f5cc0ceb))))
(br 129
(k 0 0 0x0)
(br 90
(br 128
(k 0 0 0x0)
(br 150
(br 132
(k 7 13 0x1a4a930491a4e45a7a8888d445335593ea7117bd88ba5e6dace0541b7a724ad4993a225252b25e9ba9e61aa4c199a4609e8949d5b054a26568348c55a76a70a921c69504c1958a69b54109d6f4e4929ecc1a4afe8eb1)
(br 137
(k 6 12 0x53d4993a5eccb0a465275252f5ed8553d769ad4426a65555a5956894dcbb50e4215eb12743995e37a9d2a9a9664baee97a361837346cb325e92930b0a9e5ba98b9a5d4f48cb3a4a32bb93ca53f)
(k 8 17 0x28b7f555215456558d590b6b02adc8526ac9632f5753315d0835792e2f850e3c8518caf47dfca98daa60aea0d3e4ba8e2a4975e4892c6bf1b9bb0cb7037a9c83498835091234a4a1cc552848924a6d32a929f5620fa8f1bc691e45791e23c9741a86a6a6ea12a586534a154c5da891e228debc913594a447d1cafa5e3d9762ed1e5e53755cba1144793413d06afa3ac44dc83c78833794e2ba8e35e59d2d5e5fca720e5e93041ac49d24ca1c488f5da6eb748c9c23d1ba391b5ed19535265fd5349c54d1c2929b9fd27545558dab7596196eb5c5d2328a5753526a8711a8ba9aaeac5231128c92e16c9f9077358a461123d95f2574b36ac55e153b9a969fabea1aec4ae7e2a63320c5f1fd12b148d234709194385565372287111ea79247f4a8a2cfd192cd5e9a84aac49353c992355d15e59a9f1948ca64f11)))
(br 146
(br 136
(k 6 10 0xeb42424dd7230bf759099b95e3ad099fccd17099488ba8c8a2cfc36d3509588b114ea7d74b94992e4391a3aa745763295a9eaad34eba395d274aeda54f2c4eb296afa6ea79e247d366727)
(k 8 16 0x13ba2d1d755a48d097a364fcecc357a6f210de1635d51b51d26919da822e220a9aac8fa276a5a4c8b30cb7489748da76a68a6d2d1b4ed228d2964794551ee65a5459dac55f272e249a428c96e468b6a49625264f1712138c71a350a7894749cb33c4469f4872ccb948e8e7894d2764e8f11a93a46a693b4f24eb993a71a332f49858a24b33ac758759f54d4494e5893a9cca55f1328447a422ba6e958d65f95b48c5fd35374ad1a27a23655a25232e491469429327d4e1b5654f49baa611a93285595f4a94ed3d44d6ca3a6e046a4e8e734e4a95fc8caaaa6a492f525695453754c951ac83398935494914945a9d4793d356309))
(k 7 17 0x15da2850cdc2bb7f6566e7d6191b1b48d2f0a724d374bd397193b52493949761f44992f4908d24d5f29938b7a9cbb505291c60fa8f5b52350527652527197d4647194e5d96e8fa3a7f3b0aad1d27b9b0a9da24b324d6594a7eaf90c4d3d3c427b294fdd68b895d341fd2653a364f112728ba9e8ca569e99648d524accb938042c11a446e7a88a25269195a4f9d414646505212ad125c95248a354f09))))
(br 86
(br 150
(k 8 18 0xb716d4696f1d2a4c30c14bcc34296f272622be369aa467595350e669194eb0a6f353c51b4ac4d4eb1dce399a46b753cd084dd0f3329cea40a82a98ec05191d6559323c455a5ca93aa764593b26559504eb5f4a0a6ea695b9a9d68e1d48d9e9594bd7d514554a4a85857891d05f9b97f1748d2f4bccd5d127aaafaa29450fe7540848eea7524697d35415f527a4aba0a69ceaaa72dc539fc970fd414bd2b4758c2422de26194eb7b0a8b90a2338116fb6a8ac0c84a795e145c0dbc9ba46a0aef6b3052f52caf15ea745a37279493f3c5414be0313)
(k 7 15 0x24242cdd435248d49c3b95e53caf9e93b2844ae6e93a2e1172ad5481195426d18349095d5cee137aa902418ca6d50a8b3358c24bb17e50542a295e95a6e296bf29ce350cab2dc1dca72feae27e45adc85b2a8a52db761dabadc5ca754d452d7575766b379085050aa91dcaf184a75948b2dde301))
(k 7 15 0x96a35432dd2725aa29831913f4ccbf2655d2eca95c8b148e4e96c452910a5c9265f82fd4242a575723d2d43844afca75793f968ee41a46c129cbf4bd17604af15e53972328fa1f4a72e4eaa990c0509))))))))))
(br 120
(br 106
(br 133
(br 144
(k 8 16 0xbb2b4dd3f455324aa95a14a55cccb315e59aa693326fe6e8ab2b4af284a54a494d54c9c891c9a9fa648c952529968ad665191d45fc7556d652d3754929329aa97429699a7f592665a3a9fe2b299cb55d15f2fb4b969fe7edfd766495912256e853f5e52d1e45d214a129c953f6b2c55249923eaeca4949fe28485524ddac8d275aa9cc15e619264c8be55cb48d29d227e899a7ea7524aea554b5d92d64879524c1a5f592b228b125d534116514cca18cb12ac932a53255b65)
(k 8 15 0x30eab49979fa45edaae9fa568ad47d173995e2e71f49d552b311e4498b6a34f24094e5a959234814a8559335905d9792aa52d425f593cd3533569bb1915d5b576379325294e578aed4533aa933535274fc8d97ca51306faa8ca9b89b91b29628fe45c61927292555e14b508de732254e4c89529c224a7528de9a927555582db71bcafa2e9e5312f6399952f771a8b1b49053ace389ad4a988734cd2ab88f3190734a9330e4592ccc3575493581fcbe2692a812ac7b23e5991f62a7e558fe8d264f359568ad1322355646447859c644123d1a48a9359569e4a72661cd4e574ad4c55649a5576122af2ec2267e5694a3792257aac59e7e949be57a4d932d))
(br 148
(br 98
(br 149
(k 5 11 0x8f9cd2f1425797a60d3558b3e97c5d212ae5795d496762bb7fd2d155157d375353d4965e93)
(k 8 15 0x57a3e969a699a7a97aac17a96c84d355d646b2b6baa7a9da4a23c9b25cfaaca125d121a1a6660cbd9786992d538b9bc9e8da225311a6ba45d435765a03d50ca698a548525c9b5eadc5d57a9e8a749509ae92d5348fd145e9f642930a7a6f2742517576da11ba592a4211517286ac93797a777996890add2712d3514e92a4e7a1172712d90cbd2529cd312f99aa69ac5c0972d9995e4cc7337a4a4c42672d2f47a7957516b72ca44a4e8b4cc89644731f4e253a1292a4eaa24a9b97a9325e539265b9bc4a9365bad25094a8912c53642969a60c6a525a579095ed2d50f1eb59bc9b97a7a11e3ba2c5f2b6535bd3ec69101a47bb198d332f62eac88d4945f1cca922499a768f8ee92a2e97a55560535e91a9dccd255b92113b2cc8f38a6e449f4aea5eb9a6b2537d26bb))
(br 83
(k 8 17 0x11f575434ad5344450ca949cfd2ac29eb1996912be9fb59fa35cf430e86888964fa4e499535550c85252242a8d641aa60aa7d29493cb5112a73d3f5126983988524cfa41a7cfd8c95507d8c92d2f53d3f9fa41a7d2b50ac424a699bd734c65693a7e234498f63f8e66f26c4fd5d4953d49b5e5b093cb5532d8de96a7a1e95d4da622196d874646f1f48d49d7d3e28669936143508d27134d235509652a66bb23412739a3e2d9c49637a7d561a69095246a566f4641ccfa1ccb334e5a46a95252ba9997a909a696cd62e95)
(k 8 15 0x16a84a247125526579624fc7cbd12d574b54497a2d6a8a572f4ec9f24d2a84a4b5500de89aa9d56e2c52b54c632451f4f82d6bb555e5334948d4652d2be41a765b92e96a433d49a842852d58a866f2c559485331fd5661825b19c7a3f3b498b130c47d512c4c7cfe76379fa90a4ec62c4a554c5912cc30afa991f4953d9da420cf2147d6d4c6be939596e0d74f23d2524caf648999bf194f55d4c5252d43ea4a9506958c5d2144d76b3)))
(br 98
(br 139
(k 7 13 0x4dd314d52b2ccbb54d1923e0d7332cd2b2ae5a7e91f4b5338cac5519dd8cbb31a3f895451f2552b59c7c6f24469254a7969fa9aa662668f9fe8d1714cd1f4b492acd4a53ab6334b2a6998226669bcb415e91504c725bca6a505354de122553754d25534d38ccbc99b22a297aa7ac6599532ecb34ccc1ab6626672d3f6ca23e5e95e3515ab9d4d521252d2dca92aa14db1a954554d3131966ad2163321)
(k 8 16 0x2a64292a76934b44b531506b244a4ab7121225691a56e8f953712be8fcad09464ab1529298f57c7d8f8d23b9251856e95a322669bc648f9669fc952b546769694ebb24a10929e5b1f2e32548850533accb52595a32ff2b454eaa96959257098fa6ebc8ad5751f5352d2b733a08e6a7acaa2a9a96a3e24f552354d4b666286bd14358eb60bdd2d6e672d516f27901c69e6f48a565d95a8faa4dd908bb4cc953fd098c979b4952a8a967fd6d192ed1f15d448b2a455e0d6919da33531fe12371205428ca3f332ac56b4d2b2f2b49fe505634242a6d2bc8f296ac684dc5228c95615652a32549dc9b0915a52e4d9525594d7695a4e4b2f))
(br 143
(br 151
(k 7 17 0x15f234af2f42d4a8aaaa94d6ba58a3228295d453557d459e97a9316a4cd43464d33fa5656d4b4b5674ed1934d2b145a89a6aea576349b75172aca582672ab8c952d44559117bca9240e54a51957192952a0a22acccea29092d0a5aaa62aca7a5a9767fd8cab063529562b255d9e7a1638ba955996cce32af8aaa8aac91a9eaacb5a189732c9b2b6a1936ab23da6ad)
(k 8 15 0xa4ab234926a1922950c244a7aacacc1274f89597a9f499773550cd3539675f2b44cd5f5d95e4a8a91275453f9998555525194f96650454967255251957c57ec6bc91a59ad5262c4b9ace9fb1e2cf87163730fa9ed7d7695956b39acec5044c83fa32a735cb69692a6a24d3350d192d496a6692d8e7a8489a9fc8350d27524474448d2a51925b094abfc14eb197659a6b19259094ad3b5c535375611666f8fa53c651a2c6388961d45c6fa14f63b5d452b49374448b3253f4969fe29cdd1132d528ff25a50ac6a54ac641e48329c95568a0976b314eb2d8e4a7e896ab4a78c9fe8da5899ab4276a8a957556c656b2f4fd4b535588a5d94b1968faafc64a94944ce3298953350a95d962b33f42cd3158c63236be25906998b2afb2d4c429ec7454fe32ad3764317))
(br 93
(k 8 17 0x1216195719225314ad5149499a4ab326cb712da1a929885bb0e5ad9b42b5a9ab2ad2549335126e4a50c14b55a8a869eced330832648f61cb6332f15a4aa3292a5a0935aab3552ce7a5385ba33792cc574b7359669acee6711133a584acb4bd1498c9533390847cbd4552c98af52507e418c3478fe05bb1cbd312c6a20a2936ff2f5b54b656672d5687f25a26a7f4fd25a5837e972d58d414fd334d531494c75123d671744cdd)
(br 88
(k 8 16 0x1114ed2f4d44465a84a547d534fd28496a4e97c6420c815265ea2a5a53a56a0a122768b424a788ab496a224d48b9529396e9dd552aa6a5e111bf89697cb5434ad4245c932851112d8b9969f4be3224e5ba5b2114255a93195150944c2965a285458cada64a125ec5c22cb352d4958e76698eb1156ccc4f95ea4a865e90659a7695822d431997a92a99225688f2f4ad212f5352cd1915a8c9662cd06a5cec4bd19a9b264bc9f24d4b4ed2bb19675f88a273d)
(k 7 14 0x242aca7a95a0c49495b893f5b8a9a857a5097a44a7d2520ca92d67659c44a69225aa6aff0a94f96a4885ad44d33a97a13f514d5495541369f20ca9a8a6b712653b6ecbcc922e7f966508fa5e95a98d4d2d45cff4a9862d6bbaa65ecd4295358c952b186226b192a53f171d4ff90869464a922543186a98fa2563244d5492cac54af2349128c967111192f51135bfe7aa7)))))))
(br 134
(br 98
(k 7 17 0x25423e9aae6b18ba6e28ab990e4794934ac646c1485592f54337c49cb14cd82928a71a47ed653338c14e834cce360ac62e2dcdf13d6fa9cb114329f5a2da7aa6af2a2ac537609216fa9e8391d1d0b09eccd425896a2c63e4ba1298a4a2f437e3e5391ab0a9f5934d3338c14e6923d35425062c96e71ac62e908df85ce44a8d6a68834ccd32944692a1192268a831a4a9425632360a42ac97b2b)
(k 8 19 0x30469a831f2dd2524a14fb2af4b2a4aa56094f233f420c674d4792dca94685090a4c952c137c14edfac8a72de7b275ea2e5a84d5064294e57952c123a33add6292b8c3a90a529c609b2851b3d38ca76087510a9927ce310e93a467cad5fad11822e7519297a6989924a9c936a52c4bd8f96e07eaaf354e67a4c90a90a3475296161fa9ca347eaf47ea952b0aea6c8d2de721064fa6cbd465beb2a54c31354184b907352151a1d56eb1305258b96547d3e4da865da5735514bd0a54ddfa37cbd9e976959e4752dd2526451cbb7ec843049f141368ff251a44ca4a53a872d4854adb1191ddfa809363f49b1012deae5dd954a959250992ecaa4b8ea5bd5c4ca7cdf1769b9be1362f833a677326d4f41d5ec60624cd452d4f54395a366a5950127d2b26d7a952c646b9))
(br 110
(br 143
(br 136
(k 5 11 0xa5d0cd327a95aba932fc9aa9ca5829ea38723a4c83b197e9382aa22ab48144cec7f69a7cb3)
(br 96
(k 8 18 0x15250a5f292129990f1d0ee508bf97a6424b5b3145d505354cd26918918332987e54d5d2f4995a771fcd111d49a5262acd0e287294756b4cc992152f6d94e2668b21c990a7338993a95a8ed0cb35faac47535998a74988d69a4648c9334d29929332fc93296d1b06999ad23ab84cd26399ac9948cd397a7c5795a549320ad99a2cab21c6b34c458ad55a96398d7434bcfe4f897cac9792f1c48d4ad429a9525a9dd2606b229fd432ac934d5632a54ebd)
(br 86
(k 8 18 0x9f40434c8d9ca16a19d4b50a70fe53a15091dd565493e24f25425451aca746aaa27cdb4ca174124a53853ce62e938ea698236ce265173f94e4ace52534d5668a56a18a0d0db71d0fe9392759e4a8092d2ea952feba969723ca2f3949d3b55d2f8ca162872d287252cd0b4068250c812cd334252545c95a668ba12952966db5697ad292afe3b9a7713463aa51452ac834687911d998e635d7d273f8e2809a62bb2d4752b235095268625a63da6389527f2ac875ec772fe5ebd)
(k 8 14 0x2a529152a51523c972a4ae296a7252ac76745c24d7a53a32598bd2cc7f438611d49f29d1d1198e93e7f3baba308ca8c8ea44a352a6249f34d4107bc4a828c9ddb6294a758cb334c41a3a9991d5154316aa0a8735319a6895f818cf6a527d1229966bf34c8d1fe4a858971cc59448ce8592a18ceaab1e48736c33af4b5a892e3c9528588cb12a51e4a934646294b5254a934439aa20fc4f2554a2599cdb55a4ca18ab13e5c98cd325d1280afc17ad328e69889b1d4519b3a864051d46656224872fcb905ad4526bdae919155a7a327f225019aa0e5e99))))
(br 128
(k 6 11 0x50c59e5aa4d35299584ae9aad30686b282969a9aa665f192f495a5e99a8489464af55d2da197e5497a10b33424bf4d47559cc307fc094d9997e96cad831d)
(br 133
(k 6 13 0x48d1d214bf4bd094a425f414d4df284a6a664e17ec1556522a35925533b2b04bf52c7b2663b3129416693215824894955d3b4755b19)
(br 98
(k 4 9 0x1fa5ecad254252f2fd3d46491)
(br 83
(k 8 18 0x474a9a6cad19050aa34d58e56b3a86b2a728cb04df4444755a50a524f9be889115ecf4555652a5829c8a9d95551dd7f59e3a7ea6a235454d5294e5610bfd7d824fc751148e562629f8c84a4992859356e9ab097f50d82528f6a8d35638ea232b37c4694b19a5a4a0fd432e53509f569531d4444e6ca95952235712a6862a93e88af67a7912b9cab62644f4c1b2b1e96933391ec60a563d94b438e84fa3abd1494e499165295ecacb349e226f929444a58ca544c45ecad35496664b5534f4552bcbd2a686256bd88895ca632bf)
(k 7 16 0x22e9fcc63a265359282de7b1d59d6c14ba6c74712cd3960a4b2b48cbc91da19864e5555cd1d446562571d57447565a18ee65c65099789ca6b435552b4445ba22939fa91a85099e8831d4b5475115f82974d98a7a9ca4a4757f4253955549979be23aa3a2f3f4cd3b59d6c27ee659b2c515352d55545e974d2558292a5e59a7a88cad2729))))))
(br 126
(br 133
(k 7 14 0x91a3ead2e42867a5ca7cb508ea565a14e7549a469d890a72aa9d4398be91a54bf0fa132952a4b52357648d631a646a1ab24f49a34a54931315652a5aa9ceb350ad2fd4e28f432b32324d274ac763e50aac4c8468fb3d4e4eaa4a5a4f8ad2aeb18ad96a6c9f24d0a18731a6c8ba46978a6a4a4d6ac9)
(br 137
(k 6 16 0x11f11f5bcc64f976176692146b58932908ca5aa4a529764dc7e2eb91d44bd625292d485372e2a0cbd4956977012f493)
(k 8 19 0x27696a5e619064dc64a529c4be772571c75114042a72d4d57380812a87a991eb129d6320c9f889672b17613dba90e952d417a6f21d2a3aa85620b55e46d10e95658fa56ac6325ba6e98a4a25c8da18fa4f90e479065396a989971d494214bb32c45588ca92853ac56b1971c8c12aaaafe90a7b835b67693a58b65f8ea1298ca763a9435d21d2b142b52e44ad634fc7b22453438ea95918e628e50a4c83234b925643a73230ab08350d5697ab57f1d4a5315e9662d4b1284690bfab5254470e34a1cb95c423d625e91926996b12f5491c5252a5265295a1551d4ad58a4a5494b4b25d0f3b14a499425690e5ecbc16d4dd2f5eab5258ea325ca7a16d569131d32d63237cc7cc516e4a57329449d6ca0a52b32e458c642a4b91ed0694af58b17)))
(br 98
(k 7 12 0x469564d89745294a385acbd232ee32a697a56a4e1194e56297b0425f379caae8c8a129576b727256a5e5d91aab94b2547e2ef909ec7c47e62751654a4693d8fa623a8b33955a6e02fd35434bd1a52897d653910ea525aa4cf45d8faad5a4291f0b)
(br 94
(br 128
(k 8 21 0x12b514cd5b134844cd3661ae2bed0cb757cbb525392c5135959556b0a4a983235540eec18f829f75264bb56d0c7f44cc14253917d2c4abaa3659ca8229c18d72429828499243d94bb6b4b1a1c7e4604cd0c7f2fd72165b3d45335556b5ec4857343a7c7d2906b1f5534f555305365fc4cb797cb44be869b94e1ec57936a1ab6999335fa7f21504871434ce4253d7e98a472f8fa1260cd426c30d529993684cac69a86aa91652a5eb59372a5094dc7d825397e59430a6142aca9b06192e4da3e53dd4eaa0a664cd1f42aa4952dd5b1d)
(br 113
(k 7 17 0xa7053cf54950d15672b4163512844bd4351d6345cf4a9aac7d3312f5c83ad7d2726e9c94ab750906538fa58898d355747c55672989e4b14842e4bcc7ceb6b4cd5b54cb7af89b972a5566a24696293cbd5a2c52f25e909214bd3f5b91a58965484b7234b156cdc4dd5b5b88d57d51568fa2de5f318ec5c10a9b2355a136b712f54516228a65bab67b13)
(br 137
(k 0 0 0x0)
(br 139
(k 0 0 0x0)
(br 152
(k 0 0 0x0)
(br 97
(k 0 0 0x0)
(br 136
(br 143
(br 158
(k 8 15 0x1722e6c6a28ca955452bb6353a82930a1b1b4c514f2bc95284ccc5255d504b9afa6a13fb5a42a2a96a0a4f0612a3889093f5f539062556a93b1a874722d335250956aea9a9525a8b11c47f4a8266494aac4714754143815db1ac68ad30e246aba5c9529accd3e03c8d6711953e8b0c2999094768aa12d43c95f459069a9295aa55273b2862ed359984aaeec64d9a61634ccf222ebab8d15554f87f50d354380f67999976a1d142a29cccd634a492a2a864ccf2950fe4cd395450e5a97607e4184229aa3631c56b4cd26a1c2cbc2a2a72e53304fabe71c396243b2f491725494e43d768a0c3395c51d028493751e48a0fe9f38a9cb90ce3c9063a92207f509250e539368b4aa820c32f2c423a489ec9258a556b23)
(k 7 12 0x10ea8ac6ae9365449fb26b1aba20cbfa8956f29913e5a95158c6722d2607f2aa64674389322c8751d2fbc87350ebe7f4397e4fa66aa9ca12a109ce16ba0c2554c8635768a548ea5e68693936a1ac7790ca36ac50e992a49f29eaa84ab45b6528e9294c813e979572b5158ca7ca424a8a53a66b1a4893484bf12695906b126c499224f88d1946d58a657335))
(k 8 19 0x2aa99ac4bb0bc96449d43bcae52a093254eaa7264b908314c93039926551b6f29929cfeb1aad1c12f57cbfbc9fca726c9f4c95107f26cbf27ca7aaa655a548556f3474cc0553fd54b55897e99827d6212c9f58d54bb4aa7e5f9fc392368e992a54284c752915d53d394a6aa29b475ca673506a4aa20a3aa72e533498b10284fe55545756049b50d2a8ea9ca92d4b991a120fe2e68ed7d4e5aa854150d35a3816a492e52a184931bc952d542b1037a84775aaee5f3d))
(k 2 2 0xb6a56ad))))))))
(br 90
(k 8 17 0x48caeac72f53431b7149c5363293a6f1747e5e55d3f5251f04fd5c91428911f4b723cc149d36265797f2527e23f372de5e92a4e163652bc57cbf47cd60f6992bca712350e764dd438f94e7d58b0417f3b24e4e8bc940fa56d6740aab3b47ac43296250a65065b93b4d555575334a64b2f8c856d342b52551c853062f1f89c742ee7e938478ce9353cad14f17cad9f9422864f21e5ebb49e4a54547021eaa95ae8526c7335553f51d299ec7d275341792aa8e23a56aa2b32f5e5472867a143564a911d2b5548c2a512ac9433d8f96e2ba37bcabe5e4879ea7699c8d5513f54ef299c9c2ecb18b623d0f2ba8a672f2965791610632d76a24fd435856557ca18b18def35d91815495194f626a9fa0527632bec1ac658e7e5a5615566a879dc7e331d58c4414eab6087553487304bf24d372948f8ec2d01)
(br 86
(br 146
(k 7 15 0x29690a7e3e6088727c9b24e608875c45391a5f1f2de26047c9f1b5747c93a6e8fcbd6513e9da4e3a8a7db593218b986f904dc7cdaae92a5ba42018ee2b9a1c7d190ee1fa6c4529d728cb0b231c4b7529521430878f97e4fdc552758e90301)
(br 142
(k 8 19 0x50d534cea3275fca3a664f8b3ca9795043f8a69fa5f4711d3d29c9faaa132b1163a8a7505331639da7aacacab5cfc2a8ca69adaaa8ea58d099dd74f62648b12a3f9063192c28a63919a6554f96611a0bf234aa591b52a1c942408ea8b1554fd434652b0ca39a54a2aaa4be335d2aa650f1f58b2c5552f58a265398605b937559691a9dcdd311139c9132353b97c7e2e93b8c2fca754899cad134ccc9506569eaf25fd348b46489d0d6b29e7e5b855d423b95f2344c4d96e8c9534d9b92b5152d4cd6b9795d4bc55c9b439563a94597ccc63504a2919324ee325191d541bf9534329e3f010c1d6517b28a7272a5cdcea204b348d564fc43ab252cdd3d14aab8ca2605f07326a9cf2aa90e75294576461d686953263ed1)
(k 8 19 0x47d135cc5c031dc562a0ae6862644ca6655916a1a829b899860b130d2f2eca75ca92c4d0d135041929b3a94e588324c64c94eb9a1c7e47014ec53d6e2c539ac82e6aab71555b936458fe5ca948d97ada9084dc5cd7c5b97a94b15b63e98be408e5984cef2592cf2a039de68e9920cb354d4f27c47464a7426ab2b58a8b1100f34d53a5e9b90e59a151a2eaaa15921d2fb29953255943142478f22894e8515555131428faaa8d62e838c7e5ea6a7df22a31718d921675aeead2c7d1350d4d0a116dc6268f9134d653a424ade443a92c12d8ee50932269724aa262271757d4d21cd65383590e55d057d104955370a1c6871dca12e48f9aca725513caaab5104e5439ba1d5b71a429786b21ca78c92a89d954b0b)))
(k 8 17 0x8f8ba6f2f48e3284ada53a728f94329cbf09e9bcbc8b8a72fc6b21d6d5953327699a5e4b8ca858264b8c4ac8b4797e23e97a47332aeb5afca960a826494f012b64a8a62fc5953fa3c4d3b2851749c4aa2693aff1f559862fc8f1851747c872553760b443049f45d1f4245b62e23c8949f1aa292e69a8e7daba5e8e847a1c4dadb174be3ea4aca3ac4df22526d4b49559448d29b2c7c2dc959492b8cc748e82a63b338fa5abf01b54323a6afa96a4204da543196c8d37114a904b53f55e466d2fd37b8d05212db358fae60325)))))))))
(br 114
(br 140
(br 142
(br 101
(k 8 16 0x4bd2547c9b88938d4f4dc9bd1d77159b1a7e96aee285c615152a4aa7d8d8d33453d77449f287275272f5e96613154cf929716ae852ad47322cf9bf931a7cbc9f8932f52f509327cc7d6f4b14a3d94e628a514a9fabea10ca07f4d9149158c9d5089ba3d3f57ca52fe7188fa5a850f473341cc5a512873e696af8a152a7e66cbc2c9821353f334408dea55098aab5e86294a262c52f4a5a58ab1bca52f59a9103596d35d2d5f528a67c96687a99262953f24d7a048d3d2f30ac6bfa9556a10cd9f9f2564954b49d52a656f33)
(br 146
(k 6 15 0x629731730c9998a9796130c62e06961234b3141ed4b60972b8c8d6158e924cd4b15b57e8b4739a97815c4c321462d6d564fac13155d5857af9)
(k 8 17 0x41c7c4724cb34acbb48c2b6c32866ea8a2e2631753d3714f55a96b338d352f62620c5590ec947cbd33e5652ebebf87b52e3e508a123d5d2157a53be52b2acbf435139984db0c5b23d4f434a32fcb348c0638bc5d4f20c2f0fc673ea1556b79462a691b028529f4b5bd67132f6aec10ada6f574c8a35c97e6297a918a3a94c356c6191c508c323a8d2315645a628b850c5c1b54210b575245107e33a84faab60a46bf10e5392653cc35595e519890bb56c56498c6a59574714fabb0d32b389ce41ac833063e142a55991e5e98a2640af21d82b733e2e59b14a72e65687a462d56f52445cb58fa5abb29d3727e57a9296993999336052d51d3f526ba9bd6c2dd065ea6e5c84d20c5b55f2c2a12f4faba8deb714217b1f3e98ac1ae91f56e6620cb9284c52de9ae553314947d63c1a6e5791f21c83276da3057b5d4cd2dc72f)))
(br 137
(k 8 16 0x17a91c5c578ca5396646c2c1be2e919869f845922cdc5d4f5fa5a5987757a7e8ba945114c6527cb385a1448e165f8b9344a79485fd5cd18b9665eaec4fd7641a8a9591625a9eaec931435794e1dd26a515751d3757ace1655823c67545664fdb53f11e619a25ca2ea1cf4bd9196d2f4bf055e07360a5bbaa6bede5519591655cabc8d312952b5cc5c579029e8c3b6859abc9f1bd175c89952c2d47393e445d2324d1e6194653854cc353eaea1d2cab2a6a8ab29ea86063aba353d21cab5a987235993e28e5393e99ca52314328c8d2bf022349f244af2ace328eaf175fb042665ea7e8e5f90f51c98afc165bbd3d0f23d0a51d0f4c56529e609165fa1f5349ace531b)
(br 97
(br 113
(k 8 18 0x1224f9724c94b4b2ec3e89b56d7f4fd2d514e28095d16c932ec995a8de5cd0c4293e29d4b48d7a578992e545404915ac944293e4c8993e8994e842cc545afab22c94e4ca74934a45647125331429f5012623ea0294cb457d2153a3e48af4f220457d298f8d249a5a7b2f49123e5e9769489fa2a02995ac6c5a8de4395e3c94a14a7926501a289b2bca5ac8a747c47e869b02ca16ae359368fa0e7a29c29d3252a14b526c46d3f3fa9637a4c9aaa69fa869eaae8bc7c23e48d2d06af3e89326d1f2bd7ac1)
(br 92
(k 7 18 0x7f49a6d82408d235a5e92a5b170c11dc6b47e7a80a7e98847c7f11d5a22a5b17085a1a5e809a6524492d0b69bab2b1ca52309197d0a4994e1659987ea9b166d97645da55b50686472144295ab1d2c283659ca7a94982a1c8e3f17528a51471f495235e9e414b60a4e2e07f5945f2b48b36cbba19454f63f174b5674c8694b52313d0e285274bba18a1c8c6db05318fa5b1794a0cb3)
(k 8 17 0x4a42ee869ca369912997acc4b5320309a6b323419369929c6b30425e7726d3952cb44498245c57539adcd48911b1c54b4dd4a60ca4f291c7caf56a830123648c91857d368560d652d28653860d0c5f1f52d2744e90ab2a6e9faceb299334f21579f9821829fa1a1e15aa553a476307f5693f24a429829f2ec9943ccf4d82155a49a954e0733f99ead2644c9dccd304930c1309579faca929295cca72743f8ee53cde5e87a15675946b44bd)))
(br 102
(k 7 14 0x19f2f46cb32747326c931e532559421329d4bc6f134ab2854a033acc9392d2c9294a4962f4326a62cfcda831a48f1cd66528a2cc48f51c6f3dccc0a2a1cfcc22b93a62a656f112e42951a6588d59c2c2f53f20e5eb096e8d8ad1ecb78892f52b6cf9)
(br 152
(br 124
(k 8 15 0x172a310a489731b196117ada847d2bd1f32d36102af4b492b0d2c7b62d1b2ec46a2e9b5a8e21f42d45c9b09b45eb608b410b533a59410613ed752d8da8572b733e9689f5195e6584dd9750e369ed8c7332cf61ccbb32d6e4dd7746caba37233429ecbc4fd232d491a5f1bb6a5a47c9796f752fd53aee0c42a3e979969ea5a16a9eaee378fe57a84cb5bd7cc629c5196f5d4de522368532d6d1bc7b2e45b91e9b95f4de365c9f44a49d4f4f216e7132d425cd04196b73c9729e865a829bd749152d3d50ccd0e1422475bab8de8fadcbf173adcbc5955da2a66a1b2e2ea5)
(k 7 15 0xa7a0d5eab08d559234cd43585394d8bea1244b94a4a511a318738b91746d775056d234da13d415756d2b55e0e62b934bb2354108d98354cab99a36da569854a11a5155a62c6d3f2bead6351f1e666c0a8a732d52d5bc315454d55ab68184c6b522d3a99a5a49d2d23110a152a52cf))
(br 92
(k 8 18 0x50902529251cc276bb431416048195ce49289d4847326e864fd657a85a9e5dc5c28695d954a21d4358d2522e9fa4aa0aca96a0e5229449682b2982a11655b53d4b449a66ca23c3fa64935ea84a352cbc8920c4b49346d4a9fa4a6089fc7d254bd654b4c14197b29a7a460834be46814fcc10c1b2825f2330506539f4c51454cd2b50cc2539769f9b54256a64b692616597db4b70b8a2f815a65f3d50a9446c1fc9352a7e28a432f4c8a5cbe4abdacb6cb30399769f2148736ca12f5465a83ea1c10ea19e86321d3d36d173ea958215e51a149115e42a2e7d099d7c4bd3dae9f5176093345c8142a84bd5b94745caf2f46da6645c9336e86a310e1372336d174c9235852536d26c12b68b8d6091a1a6d57266abd2d426dadc1429928d3e48d7e52d294b450a5abb4cc5e8919f461275435dafc6e8af9)
(br 133
(k 0 0 0x0)
(br 87
(k 8 16 0xa1234612755da189127666cb26ca30266572f59b3cbd135132c159541266199824cc5b2ac5391e632569ea5a8fa6656d9345d1e7397a9542db060aad1fa09855dd63061545424893b33658a1c5d3347c9babb4328e6a92a22a0a85b65e97e59852d7f43d1c584cb5b93e0bd5bb36c14449fa5ccd5724d5306320d6fad9160b74d93245a455d224c502dadeb699a6eafaaebd88d65447af696c192c8cdb7c99f45)
(k 8 18 0x1295da974350d379a94e8d851d0e5299c7d5a5591e15b635cd3354d3d09b23c8b56a6e15b658b94f435051b50c04bd2ccbf28ea8a7e8fa862855128c50d0e2e225512ac4fd129ca86a62d4999844a4bb984f23791e4e8b255a6421c9a478f2a0922b69668faa22b247a865770a8b9569fcccc2a15bc45231375eada9f9266da2e246c128c8b29d37ab9761c5011234ceb6a8a5a80adc4cd172b653a6e4cd746b5093348c6f4dd7ac1a1933185414d54b2fd378895f504b721d112645066a9197e48d7a94d2d2d1425f94148ebebb4cc4cc5ea529f2fe8e2fe4648cb729d6d184894449dafd7636f9)))))))))
(br 128
(br 110
(k 8 15 0x3d8bd2bcab4d9062b69b5cc3d86907b4dd94a641d0d5a26a99af47b2ad732862fca53160c5d2f29e264bd0b5a66823ccad316288328c14a7f18c932b48a14a992056524cf648a9e871b266a98c18d9064be662daa660a64a320d73a895a28c830a72b483968a7a0a8a99224c115e518a3539065355b29a18245454c8f2a721c9f4c4c16284e55d2d906994ccbd57c50a564f9464cb0414f431cc532f46921ebe41946ad9ac7d0f)
(br 80
(k 8 18 0x12f4cd2b3053941d0d4854b4dc9b1439b883e6d378fa667ca72a5cd42db414e55b435329ea866095b17222286994e4f94952b969128685bd819aa73219b839a8671a96820b7a0a96a1a94892b4c14dc8b9434e54bad94660cd5113e68aaf48c4869f2d46cee5ba7a95a6e6098a92a7e4e44d89b9ca951b4ad258b89693a51982a5ab290a6f1b7c94325f1b2ea8da6e9793a99c8426d1b57cb72b69baaaa8a3d7b394f42be823a89d5897a97c9646b90c588a3696a5690a8e86a3e4bc9b14f494bb90a3ea4a97359ba2e0633eb54b146cf92368fccc2bd35588896a90f2509aa3c50e7a56d954a9293550d628dc5e4613ab6a7a9a9367c94a3e47d2956f754b50d1f2a1a1a8d9c4a5c95113568331091a06828899e4493e56892a2eb15251133d8a529aacd)
(k 8 21 0x13a4d9323aa14137594d55a2875955567254e33bb0d2d47c252c3568c326c618fe459464dd5cee04fadd5af9061d7ce38dac56f26e5a8b816f5794a5e9c8b758ae53509aa4aaed5d4d94848adcc558ab4d58fcc447ca294c7d595255b53c8f1a52f45ccf5697a52a0e659111023aa2279224c32f536069276828111e8bac58a71c3caf15e4b4a715acb254a52bcc50cb2dca540912609aa9b988cb294658cb4daceaa8d22c8fa62a05072c59aab)))
(br 136
(br 152
(k 8 17 0x13339cec2d4a79da5e318ad398c34b3340e29139ac64bc48aae6a6693657c2c69d2b6f257a5e8fd2d2d5eccd9da66a1018696ad2955607918d3b251846f234c541e1e1c4c52ca92a0ea0a3aac9856a2ba3ccb51b16a528c24cd223564a3cd2cbb4e51f11d5863e3ca5a839254693b4cd1b57507107a48f21e53634a9e59d2d3b4150adc06146d05391e51d2454215f8b94ea7a248f85555f44a362e9bafd2f2dc9b90e4487a5b92d26c892b4b73c9172dcaf1acad22c9321d1d235225e4155c1cbe83a15e4a70c1d07428bd16da99a351d134c2a152be4c1)
(br 146
(k 8 14 0x18a730f4d1051a1c60912935e85cd339f97d1f5ba16a1132279424cd1f5ea166aad44cd26245268bae6338fe895e92a60afc2667b5057a6a88d3554262932ab02dcb2a12d5aa949124c9f25f8285aa94ccd6355abc13f44aae6eae8a0c7d37126d59da5e5b855ced471547353487312aca926a96e24cd52dd423149b2dd57632b22d255a6d125bcccb3a59f31d0654a4478c69d5b9266297a24c83cccc550d172cd4215a97b1a559b47b4ca16cd)
(k 8 18 0x15f0aaa82afced6550a9533524993142fd5a628a0a6a8ea72a53154f0a55794b9792f9da1d43372dc4aa66bc8c26692d225494845ba9297ccd5a68945097add35a2ac649abe4bca8b12aeac7498eaf34b3350b11d42d794d5331132dae9510891e54a57a5f5515639a6645d269666ced4307022e5053752e5ea15ea968a7c821d4252a6a4d98abd3563a1329ba8423b4950b5452512628a095c7319c471fcbf3e5364bcf9089afa96388894e4f95fd554a934dc17952d56ba39a72b49f21269b234c558c733e6962828ee4e6e8750af676878a59b4c547494a7e4aa4507294308f22b4a54ca0f0f3e4474af296964885854b45274515074d88d52ceca994a839671da0a856f1f)))
(br 124
(br 137
(k 5 14 0x91a2ea560d446190e49a968929cbf1f48f28636236a590e46a84b530d8291cd4b9)
(br 145
(k 8 17 0x1515555b6d0c3b685baab212ecad505652155d5cb23434b420e8ab9a5a8fab69dcf4589822157247ade20cb93148f2fe8a46a3e17b3fab6b598a2d4f6a1a369b2fe772509bdda766293b55cbbb68a14ee8650d7b50926af8be9690699a3e9b2ae619069caed5b2e56e57cbf51450d0a4797e2da3e5dab69dd5c4788d4ed39568b7215394ed632d9284e4be9f09ddb54a5c98abf11a5a972509394952d42d7e3731)
(k 8 14 0x60d3c47e729eced450188c23c977611362e75d55d4f8d9c56f31047edab990aba4bd5d3e95d50d848d534b99895b4ec4da76ad97a6146c47cbd4d972bb928c34ec5c89f174b12dd8725284a511ea8abe5084f3148d2ed5a284a556cad5951f14abb5bcc6aab547427ab750a3a9ca764da9a8d91a1775b5bd5f4ccb90b7244479768d56d353905b94b5bc7a762e6b72d539a785dd6db52458110a4fb065395aa12d539afc6e622b51b2625e8ea9b224afa761129b5dad4b992cb41465e94248d7e3a5895a2be3fd74bb17a50a8c6324d726084c4e2aa98247d44b956c8d13b46c6c9c93b98d0d4abf)))
(br 144
(br 127
(k 0 0 0x0)
(br 137
(k 8 18 0x186b30d68927c8b1465296623eb4a24b323c44a7e36b906f51845972a35fc5c22c5b5c9665ac8d0d354839668ba3e5e9169d86aafcb346e623046723c8b46cb3265129c88390796adb6148d312cc27d070d55f96660aaec291a2eb6c74bd16b5591d4e5463e8ce42a473b13b609336aa46ab5fa3646d23599166350cd4bb1435b52322c8d976a11829c90a6aa47490216765da8c7d23e2f315f8c133d374d52d46c555825d90a51a729aa1b2916a5d91651c8d668d0a1b689f9e9660fa59db54315f3d14e468682da24cf1872d2cc30d4727d33230af4fccf2d8a5284cf3789f4a647395184ca6a96a4e0f0b)
(k 7 16 0x2b7414d97aa196b1b2bc17359d65862deb7535674fc27eb71bede5dcb6565cc2d374741cd56c361acc8f4c4af4acc523a11dafc6d4159aacb5588428e65da6c8f2ccb56882d49950d669991ea52670b08d0fc5328c52a8ea7a9295d04b559c75430d47cbf48c5445fc6d4f4ccaf2825895a4f54957c9b4ccad4c5424cc8d565da1707)))
(br 134
(k 7 15 0xab22e47ab4529865ba4a9c843eb25bc6d2b8ea5ab32cc631c5868e95e47a565aa1f2941c13b9bb0e5250a2e136b5a5f41045d429bd054950d371b62a0ec1374a1af68ba3660b240ad9c8e66e9face5180bea35ba6ca54cc4d9aa52a6624a2dd6e728da6cb141d1a94cb483ad4264851cd165d8a14a53683cde76264b98b6b71dcb57f89bae6adce626d1)
(br 142
(br 100
(k 8 15 0x224bf2854fab887535292fd2b98accdd26586bc92642a9e9691e518c145d7e6e8b5c8d4f30c2558651cc43794e45982bf0ee5f912ddb6ce51b166b0aa25f8838a5c1e76a748cc32151798a721879dcc48f4b43052341e9214b9dc1ca345e62bf2929b887d263651a460633e9232ecab4c946a3d456722e72b3449172953f4c45851b4f5265853d031dad4e99a2e8955b052326e8da1e51a46a78ab48cbf28d470abb4d851b9ca62b313f4b4a5a7e2934b4fcaaa78c266aad4f0750cd4b9)
(k 8 20 0x2bccd5452b2edab3104ad4f4e6c68fd058a2b64fd2955cc49947c5fa7255c9c9a4391e6b640a6ca312555afe6244a3f232f4a4855acca32f53364e52b495b08955967494a44cd3691af672296c9b0299a729b2d51728cc9ad2a5b028b853cd29348d3356c494e5174d9574cd6964d395faae631b09328c47d49a0a52b35b8a34ccb48b34c49394d949950411b4c8d230a854d4c6822ce5244e0411b5992651b4691d070258ede48e974955cadfe4c45089b26aaca7a52c6c9bc8e62ab2de0ec10bd8b91f4ac15b47ebf3166c9887e10b3126339ada5a8fc8c30898c8d9b42a5b2b5bacccd52c4e5315053d4ad4b5b4c14d98a0afcc74a4cd2d24a9ed3d419c99ab30afd3d5b64e6295a7aa0923a5892a635b53d174b6729b5bc6dfe5dae4c3))
(br 104
(k 7 21 0x16a949722147b5cc7391a8e9b4ed3343c4cdba5aa5a519726682da973b2e41272bb9832b814ca855d4cd2924e460a6219262af51aca65351e42aeb7c8d3342ca686ff4d85c942504932851a1cc8522c9321d32ff3356647adc66ada5a91e5cac44e426cee292aba6f2f1cd664f88948c0c89e7711c65588e65b92235926268fe44ace5b5958d0f46b0cd5)
(k 8 18 0xaf2624c5332623cc8d5697b04cd2eca080bea86829b60a1e55c6cb12625591f11ba0ae5366691f23047d2ba0a8e46bd2ed8b172cd29005edc4e3394c54131546ada5f238f850d368fca4afd0cb34ad1f0ce525188a851fd5b2842cc454cce63658d732b69c9395fc8c4ecb3264772f6471f08dbc9725588f97b355e672049dee9ea1a469b2765b9ec5fa3e17c712651f5985b95661215395fd55988fa2aa615b9325ea73ad4da3652a488d2649309930a6ca31664da573908594932488fa9aa72aba0c6d8287bfcc3)))))))))
(br 124
(br 98
(br 132
(br 139
(k 8 13 0x20d392929c9969f2aa9cafe2469fb69974313e50d82a3a062bb5563ca940c5757ebfa07478da7288cdc3da7699adebd851d245f53c8726d599c95d304a328ec1d244870253d775ed6baecee365193e2fac469364b92845243fcdd4a5cb042e54f9da662fc6fafa4210ea128e4bcec939ba66871d015244ce6e669519630d29e5f8a526d4227293284cf51a0624ca116283a7abea49065faae9bd1c4dd2e30a9293a071d33ca7a865099e58a17396095529537272999334e49dcdd4a81a7d973d)
(br 147
(k 6 11 0x57a175f2957d24e4b4713b928a7d653b11f5f86a173948c92822d7e9da92bf60a43432be466794657d372469bd64990a32d582a8afc57eb691a6e9d8bf17ccf60ac6371d)
(k 8 15 0x28672929628ed649a92e819262c6ba8894a2c42fd2f838ec6e762c4af24c990fb3932c46d6b53f062fc5f9d99657c76469ea1642d11196162992fd6f8e8fa46abb232762a2692866a85a4a81a229c8ae9b4992764ed464ca067d12e81a36aa264bf1eca30419850e4b926528be3d8fab18ec6d3f3707328c870da47abc4d1de16999494dd5b2e57b56521a1b04af27d5709f4389f5f83795e7527d63259184da7cc1484bf4ec2693b26ca3a4c74712e42650eb694a302694f95eada065757eafaf6c1b3ebf95f3b40e8a15fa7936cfab3492bc5084b16c671a57e57cee3b3717e529722fd0e9184391e5191a4bafcee27a164f88f11b4f2659f04b9f4b11c4834e67643afd2616b42ebe9da8ca957c963747)))
(br 147
(br 140
(br 142
(k 8 15 0x58ab7174ec8b494af534ada8a5086f25ea2b0b065fc5d235da96adaceb79723591f2fd372e5475da1ad22be9d9065e9765fc5c58542498145914cd24b92bca12de475d978c0a054592a74494998ba3e5097257850a4a9b2bd6e67ad447d4d33d365ca4a50d3333d3b45d252468ba4a4fcca5e29250d7b8f80e44fa191f234999f5d1722f897906a124d434d85f9dc5f0635842af6b7d745757eacd84aecbcb29325884ed7e47a5e7d26d271716199b46a395faec7cf6c1)
(k 8 14 0x5a575b2b1aaeab6cb95d0fe564be9b2beb98bc941e54d4bca6ad2096acd5ebac19ea36534aea2e358f6872bc8bab8bfa699ec12ca5fcb5b0ab25fd772ff83a089dabca08bf2853287bcc6e8a2c65f5fc8f2fc9fa8aac97eafd6c5cb324857b3b04c97e9357c58a1eba5aa765e8afaf6cdd5ca5abeaccec43b02bda2c6e4b470275332397881285215b85fdfc528a0a64bd439425ac6c2354d5aa66a097a1353252890a64bd1b4a4a668b8debf9e48343ade8a102a0d7d3f2fd3b2f44868a5aab223c9b429215ec5e4abb))
(k 8 19 0x106978fa6d1b5ba77371b2142608f68da4a992f64e8adad8adc9636bd4381ad5ba2cc4c10f3255289da6c69305472e4a550926a8cf51b4e5490835e95a5d9392f493528274b79091ebaa5e5fa4d6b25a08b6a933911b52672ad9734330422e8e24260aa2adab421d3b38972bba18a1a7f656440f77b389060be834ddcc47b363053f2b4b72ff17499ccf6471752c9285b66e4ecf449562b51f6721414deba162528d73d9ca62a1125a58de91a6eb5274d956c2d0d))
(br 129
(k 5 10 0x4c9a2a1494889828590b47d42a522e8fc7d314ec6745c97a9e6b56d1b4f982bf)
(br 141
(br 142
(k 8 19 0xc0b073752c9bb04929624c4812853a6096a5944b87d21d26508d2c12ec4292e5c89726cb99d8b9a4ad4bdaa890a4cbd2945f09d4c9824fa1c0a517d823dbe849d8d4f058af493bfa1cf33917e0f6bf13c7f2349d1065c91ac149843a7eb11fc5150e4d88726d4fb2d644fa9e13e43b1f774ed6353eca4dc850a972726092e5c9362c4a793e1cc850a0729ba484fafd4f1fc692e52f9dad415952b04a321706307652765156343a9e4da5d939097a12f30a5eaaa8eb1986424badc1748590a1cbf1a4a5097984a324f06c1c0851c84274b51e65ec888553d9165c5b93e3f9264f9092e9b0978fec0add3a5557f6152f17e97a76c7de45b95abd2776d90a1cc1296ba1bd499163593f7f0fe4fa5ea4a6ca325e5282f5327930458aca85276fe51a1e72a19bc5d0d)
(br 92
(k 8 16 0x1065d93e5ae34a999a62121306b38da0897d8c9f57ca925e9fabf552d4306825d84d24c4995e9d2d48d2853e91d6547aec642aa9309956cc121526b590abe919625e8536422ff2130457d0e6097b81aed1cb517f9f982aa84fec2b1aca534bd2353f21a3cee3325182548b6c842d65e92d04b15654950caca625d82a57a88abb552754790c8c09e93b59492d53b444486ba46ab23e97a83aa82849f4fa3911284b516a2648d50b1a2857a88c853f378b8634bd496fe32c992c4b5af96e91a7c2f6eeafaba28d765a93b57d5548cb14fcfc4ed59444b12a50616251a0ca5284672de7e4997a55e4a99a821e93a24cb75e952832348b5796a2bd3b4a5465b932834448d284b12d427682a6a765344cddd63928af2f6bb214fd1e3345)
(br 87
(k 8 16 0x16b0b18d99af268c64908aaa6f19aeaa3312aaa5a8251982528853066e29b21a3c64ad4e51f9dc954f2b29a96e5aa330d0afadc935055d4452f0bdbba225b926aed55068599e27e5fc4cc8bbfcdd07190aea14a98cadaa7a9a97a1aa13445767e869a2b54f9371f5234950b2fc43a663ea160d1a5a6f4d5ba825f8792fd7a6599e234a31422fa4a449a25ea14a932d3eb0d753321c58a664f2fd254853b129a5921ae93b18c93304bf2a453552a5a42aeac64b5713a94d04549f533bf91a519124f9162244b605330a62cc950a5baf50719a38b524cbd1f52548d0b2fe7345)
(k 8 19 0x1214954b4e53504862f3723d5f51d3f3468aa1434971212a53224c5ea668a4e93f20c9d25c7908f5947925e4260d1e4a68a1b1911990a5e29a46a3e9baba56c84d11a52f4fad45aa4222e8cd15255da1a1452d65e92d051f14528d2f8bcdc574b5534bb97abe8f996a2c64cfb1919444508f256a9a9292ea926a92a3f210a1142b735a3e22e8d10a5dadcf2b5aa8a296aa692e51943174450d9ccc4466ba466760a9274612ecad5057e46c5c576b2a59a2a096222ead60a72574aaa83392749f2ec8d4654b5fcee4a53ca12f45e94249a46304a310e7b9bafc44425ec1aea84bd060d564a50a624ed2357d41276a49436d155309125191e50af672bf8ba16752351917ea095292824677a3a74bd2863288aec28c10e2aa82871955130ad27b28d7aa924d7e4b96268a2250a7e8aa5))))
(br 139
(k 8 17 0x852f4874f4bb0b2ce6d697a8613eb1aff435bc215272f2f67612f45982a15945fd8fa1ade51a5f3b4e50f371420ad4cc94c1146a19b8a2d1cbb27d2f282176854fab22157b258c82a5973d50e464b854d268f91a30c94a1a5f1930eb7c8c093b690ab592cde6250c42ab69d97a0b18ff033f5b92e278fe60d0ca34e4c3a7216f814eec660cbd43378ea6c24a989435d535321269916d695879ea86828e822d4265d0d3b13b9792e60a8e5bacb631264d90a27d6a6597b2509f9dab699cf43084bb4a9928e76b2c766e4fc659765a8eb434c488a7e1833fa1cf6461473b56caa925305739fa3e97a768316e97a4a9f092d1c8148d1f4caee32b9)
(k 6 9 0x13b30cdcc128ea0a66a39729f2b69e5dcf49785dcbd429b92e8b4395e61e9e4da64af4cd831d055d0747a2a6a5da5f191724ed591554229b2f574bb083a993ea3cc451d8297cee331f))))))
(br 94
(br 145
(br 126
(k 8 15 0x2fceb3127cbb12d546aa52ae41429d4190a04b4f9e4bb4840cf6d1c477a5a842864292a8a13ea3ada939e5210355aa8aa1a5a0d86494a1a290a8fa5eaca4a4f8a141a43471424c93e5490a10e8941d5573192b4bda7620d374bca72fe32908cd9e49883cd0c5946c9455215629da1ca55699603c98cbf5acc5110834ed1998a862634b4e55d2fc3c97eb192a1d12296a2a5a90996871559085395a8558a228d294908f65884ec945555d5c53246a8a9293a989951665afd731d)
(k 8 22 0xbb444c32bc9faa2515392e53127e5d97e9dd0e2ea7850a86a3a9f458889fd16333d16e555752e6229f96b1d0bf2de724e428b21a396d51cc156cb9a1b1a25a7b16e5fcc54932426cbb5967e9985b26cbbafa3d43089a6c7528a3aaed1ea19cc5c24453aec5090aa53065e90992a2c667a1ec43a3c2f6ada975d26d83432fc3054a09eadace53a922d87f5110a509321f5835d5acbe3b274940909634f27d765a97e2a2baa1595ae94e46b1a4297244aca5da6658ab511aa8bf08f1ff06b297f5f9cc5e629789ccdc2bb55a3d0d518ea32133acdc5550b9ae96a5f82f6b13e98b6bd5d47d64aa88d47d2e8b4713a479224c51a29f651853951c8d3c8a91728d5882727f131cfca55b51cf6a504ecf75554abab95fc5e4b1b))
(br 137
(br 146
(k 8 17 0x2dca94c4cf0b73049d183194368ebdd151f09fd949d6853333e76a391f21c33f2f475bce406f2fa0a2e2a69bb9906a3a3c474bc8b60ae22d47d26d1f9ca32184b9b054b25e04dd1e828352d827d28e51d1760a5eb88a9926319162d93747a0a3ca58a9d2cbba3a66b7ab68dcc68a67c9c22f27a0a963884dac68da971f1bd6ed92365195a4fa7a9fa9e28ca595a1368f9faeaabcecb7b4223d1f2b5369ec5eda28c45a3cc109347e8f4b93844aaa4fa14c10a94294e5ab42b28de7d2fc274919f88928aa693aabcf62e8daca9983296a49a245a89254a7a609f68e8f8c93f2366863e555334c415e831f19a8f731725a8c2488e65193a8ba06938895d9bc5547d47d3627e3c952655d91923e368312746cc147aaaa793d9f93a2446151c9d8fd2d6f21)
(k 7 16 0x1572332f2b54f535654e456adabaaaa8ca8a0fa9347c508853ea3e56c5d822eaaaa2e1e4615d68a650ad8bacaa7aea5ca156f212a22b4c128e3622c619796a53a2f51536aa9b881cbd4d4fca8b0f1b27640d1ba3d2d374d94d1774ce7e10ac0d44c197c6c9c855531c9a14c15949996a3ece6373740c1968e9fa9e5dd478da3e81d2d6e8cc7426cb59c9a1594bdaca99d053154a4f0d))
(br 139
(br 150
(br 129
(k 0 0 0x0)
(br 147
(k 8 14 0xbb4f4a311e28d594194a17f47a0d5f9ea9ec12fcac9752eb5b514b554e629dd350d0a51463fab25bd8c852d6629da7b3931eac976ada7231e6f24cb75fd736bc5097ea530220d4960aa2b58c8ad86cbc17e58ab45454fafce4af9652d4c2aeaa55f99f6398a5f1b11e3e98226c378965bac6ad18b277794f68258a62bb4c70acf8faac898af26f489724dd1d1a9c98130423d0d1f5232f06f3d91e9c94eb15a8b2ab630e8eb111b56d1e9d8fe86d64b1ae65e5732b6b6a9a1b2f28e5e6fe28f19adb5e9ccf50656d7b0ad588b1a8ed0ced23794e42f27fbdab6b9cc57f25)
(k 8 17 0x111165c591a5fc951f028c8d489365dd8e4b310834cd722c6b9b0eb786f2ec83ade5c176ada0c9d46c955798a7ab728a8890aa95756f5653b4cd7261a3a5a8a6a3ab795a38ade63511060b5c74bb56d55452d65e54e225945bd8c62d6a569769b04b41a221d49d46ae4c392db40aa9f506852d5825c97627e47aaa834c56f2ee9a978831078b2fcad885b1a6ec32ec2c67d23d5741841d1cb91bf173b92c642b456ab2a68b15450a88ae407f489ed7256a9a52a22bf2d539060aa5893a96e889629ca86aa061aa6425b96246e2cbf136908c8aa4b726c8d449635592a1a2bf65554750f4bb4453933c8894667aa4b103e92ca190a7267962b513648848dd4b549555ae9551e4a32c5522a24d90f4f60c519624d94f43d7d768d183af94da884ed227f9c80c49fb583a91f551c5224e92c3d94648a951154afe631b)))
(br 140
(k 8 17 0x5fccf47d5e7ac12155f4fcbf584b5162cca82c083dae645abe8f4fd83252f2182aede65f632be9f97ea6820cb52c51eafb053f19fbca86bf2ba5358b5056f97d8e4aa8a1a9125ea295b5fd7b4fc47a196350c57522a0cbd3d09d58d43acac64abb15b2c4b962e4a3290a5092f50cbf264a15344fd63286d2b15a8ad97652b365bd0c3365fe8562b0c968a306528915fd0cb54bea231e7b24abfab67d14ea111e14e7b3ea1a458a7509bc5890e51a7a4f64a0b5b4e2d0d4965e8360c7420e8aaa8bb5556eb997e4f9722dd55a684ed3f45a1842a2c9d286add14ad936b293a4fc9d1ad076314728eadcfec6c313f2feb64d8c5ac565506c63585fa7f5b5e46b26c50eb61ec6bc5d8d2262d472a6b7ab68f4fd772717950c9963d6fb19765cd3727cbf13e5ab166097e5367e7d13f431795ce4e5167ec3ade8fa3cee4b21)
(br 95
(k 8 13 0x1524593343aaadab2ae5030a1d1d7d2955a9cc9c224adae830a655590a062be7f9ca8e55503036a0c714e4971b44552155ae92953e727f11eaaa869d9412d5392ca948fb5598aa54a28ab2a626d4f7452756557531acaa411b2749688a0d523424ca4438a8e612a687215c87b28eb4d6c4e662ad99da3c6c5d68a56a0650d794f6765d48351cad40e374193c94aaa9ab4a728194a165bf95a5ca76aad0d4f6471eacaa281a72b58acd3cb54e50325d7e36058e5f8f51ebb550b94eaaa28ca12b5514896b1b40d1a33a8f5e58b2864f1d)
(k 8 15 0x4e4c30a1b0eeab28979827593a633d2942b52f556ba5142deb3659c9624e5550935aeaa9c860d8426526a3ab2b5983554e686185812a87a35a3644d549d089aaa7e5ca7b455bc7643372aa9891aa48306ca4691e7d92a1a4dd694365e29ca1155621f4b1cbe4e236428895456f313040d622435b093d391ad36b7508f642cdd2713242a6e1c9824e85550aa91fc49872939325b9769b10a37a4e4796e9144827a3cc114342983372dd31035a44792c6da61d54fb2590ad503))))
(br 129
(k 5 10 0x4ed2f9295b273f41fb434c5291cd1fa5c951b97a4f1d)
(br 141
(br 126
(k 0 0 0x0)
(br 140
(br 146
(br 163
(k 8 17 0xfa83b2e2d5504ea3d55418fb59062561c7b0ab6aca0fa91c0e2cbf9388f17e9d30216b271e4b9448b9605914ea445964ea1abec108f224836193ec5972b1acd7462eb2a18ace2d434ed4d554a5b22aaa86b89435fd94a194b5651e9d488c329418651e2eb2afd95822cb3b49cb9555713165f972aadb46194b574592ef165fa6e61eab5958cb4585521377f1dcbd96ab0a3cbf08f164b5556821e5554dcbf4890a8931e2ed89ae93e5ca4fb16857bbfa6eb0aaab1ac8bfabc9b27c589827d5540a0e149f6671f8b556ee2be4f9412375eaaa24c12c6da0c1505614ed3a94ad5996048709a4dac258a7cd0a5ab6aaac2b0248a8289bfa3e974509d469061f411a89276feb19469312c2cb779b961c5ced5e2253f0d4836185fd757750c8d2869d09f2fd122e95ea907d5555941a157321)
(k 6 13 0xafb1aff595754b5342dd232723d3f28696a8aadaca5958b58e4e9fd7d554a456493549219fa965d8a1d654b93aab3b))
(k 8 15 0xc32d52709ba3a5e1965e519629b8f2852ec2ecf2a52fe7667848d453144417359a393e98d946153e97aca49cbf1f68ea5556ba1459bd653b2be17f42b6367a285eebf679dd1caa95916355445519dabb2f33e662bb3710a6095f4724ccf4bca695951c60cde962957667cec4bf0ab6b12b8971a3805c6b367419ee7663cb797a472a67c9d6a16a3ca44a50893e90e9f2843c96a9b93e2aa930f642aab594186097241aaa38d66bf1f33c3ca52428a55642c56a52dc52208f32a143547ca5284275b1294a720cf2509c5772707913e3e38a8a6785d4854553452cf290922aea4e714794a14a7108f3295e50a0d82162891748f189448e29094e9f56c8f1c52712cfa609e4b90931763e566ff87605631dcb9575270d6b68342d1d872d))
(k 6 12 0x143374c48e9735d29ca9aa817351aad3e6ea0a6698cb51f0ad1e6b297a62056c94a758aa260c9e4e61aaa588f260a5ea494ea19683ca4e4c982af30c285865791ab12a56b0d)))
(k 8 17 0x9b9ecbb44ad4b585ca1e960c39734724e9687588a2bf1fa3f5251fa9894aa8d4d5f4bd3b5fa671130c37e5a57a3a9da830d2a69da8e14baea0d1d285412945753350c9b9ea1a9929686ad56e2ae8329414ab2d2eaea1d1c41a865294b296c32d52922d075750e8f2d5850d09d2c5064da862854a468234a1a4cd74b0b241a6eb15ac7582595551065cd357f50c296b7b2a822aac3a693ea1cf53b90a5e8885891265c7452e8e83284bf1062c683aa97eb933cb50b5215492847147972159b19652d4a15568e8ea6267d2cbb41b0dfb19))))))
(br 90
(br 92
(br 109
(k 0 0 0x0)
(br 137
(k 6 11 0x13fa6c853b4749a85d2049153d2f1be9a4ee3b1b4fc6f53d174bd1fa893b92a160a74d4bc97a4f1b9aab509)
(br 95
(k 7 13 0x34c5ec6bcaec5b24c7524e1ec4b4646b16d4b03f896938bc6d1f8eb0427646fd1273f632b5a969284ec6d8c9ec92a0e328e8d34768e97a4d6b3f636a1c6ca14c527475092b51f23afd9193b0a112e933fc6d1949d1f098c9d1f498bf254262e99096a4aad285198b926131285532d494992ba549268f8974b44d24434aa6760c3354cc66369f)
(k 8 18 0x418577ea4ac327d1b4cc2761eab636429fb0b060c74995cc838ba629a8d656a16151969a285584c126f1d096c65764b55256b2685a969f13e8ea8a2329f2b65a5da4e5d8d92d27c23a9991a164f9746b7ecbc2ab352e93b63d3b2ec6c3f50cbb8fa4e9191f7ea523a95a304bb2a51b5b51d50c499434650b258b9251529b9072d25d1d0ada8725475261897626a325d24a204970c48d102b7d465a91ab49d942fd4fa12494931795966f1d13b277195e6464dbf43f63a3f6328fa4a1864fa6b193f6365d93b16542a4e4ea820a1cecde8f8ec4b106398ce9ba6d27258b9753321))))
(br 96
(br 126
(k 0 0 0x0)
(br 128
(k 0 0 0x0)
(br 134
(k 5 7 0x2bcb2b123b1d20d6256c9d0911f4ee3669c4d0b)
(br 146
(k 8 15 0x5ba8f4326d6527ea3c656f61c5c29a4bd3a56a3cb307948448ac63256a1441b169693d2f20c913da86b12fcfa938b8a54e4ad85c9d3348c5962e8fa161ad4d4e475474ada59320c38cd949d1d4ad9081d4faa55f849ca5968b68f2fc4797e2a91a4b64e7d029e8e632046f3e9554b4410c6499f58617fac9321691a9494b234bf9dd1c5f8a6e44536f647de5490d642d7545a3c9d231958c6c12614f59919f5622c96e90a170913a20cad5264e4d8835249b1371f5ba5e47c235272dcfa834bc9b4754949a124643e8ca2695b275551f8b82969d8cad2b6a3c13a63236339d26c23d264dc7c8c8a3c651f4d5271b48d2f34e7713)
(br 142
(k 7 14 0x5f9a690aca69a9469adc2ff3b4930c97a425b987559ba4f1752d231179d90aa59431b4b55f2bd6d48d8697a4ead47cc195e48a2ece94ea682ff6a978d44ee464ca9ab2a536d50ada794a4834ec8f29c7b22ebf23e8b9162581e9ec4b29e76b116e2fe2f4308317cb745d6253d3462e2e53cbcfb19)
(k 8 20 0xd14844b20d1304eec6aac7d062c6260a73eabc650a12e8309748fa764eac4fac313b9fa929ba5ec98d94b19047b0d2f64ab4186a10f290a125fd548d8bada8f89bc9d43425a2588094d1d3b8da4c15b8dac727abaaab7578298ca7d514492848b91f1ae4f57129566c60f2a104158a424b9f68f1b61a0ca50aeb0e2e16e5fd1c08f1bd0ab692e8fd1d37588f2c34bc0bf4712d2f65555a58f646cee3616297a767d194294f66191a143295b8b44bd429d9671705a0b14bcc63c97e94d753b0418b51e528be23d9165da367d0653a5eb1284c694de63623cbf08f58ab29dd5cb38bd1e4e9142e332d))))))
(br 104
(k 7 14 0x12796a129a99eb73f44b53b4d95e849fa9f11e7e8853f4b798a4e1fb3146449d3913c6e5a7ea3349042c7d4a5696e939bf253599f4b1374353e469fa3f5263790252949435393f4919884895b253f5394364f2f15d27d2daaa7225a9f1d5259d88f29c9327c4b50d9c93f315792505c64a8f4be5a3aa6b394364e13e50a6ab71d527849fab124a86a1313)
(br 86
(k 6 11 0x33ca0a1a33d1f9cdec47e82428a29899f35282ada8e979494ed4f8ed4423e928fa4a8ba1b2740426d239d96e5a69a4693f1f48c98ada91ced019aaae5951f11fb6cee4b21)
(k 8 19 0x4d04867f3ba6a3e7d05f27d371d2340fb691459fa8e8fc6c4cd121f5274c493c7d06b2c869b25169adaa2a297645a322244123451d0693a5e99a3e20a723c9f44c6aaa6a5eb4a9ea3c748fa4e58a770d8da1233cc35ed19093a3aa647c3e92261d1d064da6655c469371f8bc8451c9b4ea3610a835147724d8697a920a4ac29896eb6935062e67c9d090a9bda6a28e54d14918c99e84ada2369fc655b2deacaeab29229d10632b4e753147cc598bb7a96b2a6230e3d8fdb4d390cee4a8f093cc5198d91f485814e52752490a3eaab0293a929ca253334c526371da6a2e1269b2ed1d47c2669d4fd4947ed2083a2d5d655251f8d83eaca499123ba3e8390a134d9285ccfb1b86add01)))))
(br 126
(br 92
(br 133
(k 4 8 0x854d5270be854d5623f8929553e4ecb499)
(k 8 15 0x2045547ab11445556228a928d969331d176b18a54947a4eae2349514d4a5275254b441018d4b4b5550e4cac65ebf4eca1142284fa0a132d2d3b564b116e8daa9431214192ea1ab34719c7b28e4bcec2b34bcfb36d98f62dc872c4a1978832853169c73618979dd550b190654f8872c450aecbf528538f68f9525b95c1ec87589b4116a5d15428fa769910a8f8a1216aa65a0c545219d9624599643a4a9f0b15088747d314ed3a4f8b9a23454bc509669ec9d1f155588ca549425393e90ced1abb8c95a23f511329d93ba1c85194c5252944e850c9d96a2d7b13b3b11622e969dc7ccb4b8aa9953548485444a54951a870775293a268458f4a71ed0a49492c7d2d32c32cf6378e6368ee928faa51022ba7b3b92e5693b53a151ab10695c56532b06512c5251cd8b8f9961626332c65a1c9952afe3b23))
(k 6 13 0x2dc12558cbe971d1ec9f5053b44416ea3a6a91a1b2d56858abe4ca82ad1d54208796ab64eb729ccf1d49d26536d1464c3))
(br 86
(br 150
(br 108
(k 0 0 0x0)
(br 92
(k 8 16 0x45d55014ed1f2225e511a88ea2aa65b1698a763a8cb92aa53e4d8cbccd5b32c32d0a8326d6e61c5c4590e48892a5f5727a92a5eb714e5bac50a1f50b11c6b10a5fcbd23165a6a7a5197f31060ced533454a5885c67a6b4c52f2c51b258ba8661a3a80c9c3025da534f808939525d8ff179895e484d18ba14af16d111f4a927c49d1622e6b0d637a1c3929d0a2ea947525e27a4a22f3132c4f4bc978f66b42a3eb1468809bcaf28c7f1f4a722c7b12280a1d2949c269760ea2a8fb554a55293a4b175f8a7abe6f2fc2de9f3717bb285bd64bf16eb1486aa2dc53ed6aa9943075f58a428598a4a085544691fc31af97f310bb1fd6398a222ab5f495835952c5d1f42d2f1b)
(k 8 16 0x6193667cd5312942af7f6195e88946678abac52952a149126e26f3910e2ea9a8f8d6b728eca9799ea4967252bccdd6d56d394352f9a8874a46b46c48a92368a49acd2a148f9ece433339ca91eb3afea0af2c2cbd4b270b11371758c514299e12f1ea44528d297996928fe8533e7627a58c946912546ca319148e7b2f52a454d058aa2654bd2355d0e539225ed231cc2b946438fe97d5ca752a164e8d22e9ba7692a228f8cf10b10e8b86d2bd5faacdc85c954b3b22e26f554a54952a031d1598b942a1a6e57afe85a3e67b0e365ec92c6d3b29c4d81d542c333d2f07d5899e852b6c7af228c5fcbd239da967a23c9a4097e37a4425c4d47a947d33cc392c5c9ba369e89e98d1706baba5e8723d4a67801b40cf51f4a4d617d462152f4950ea546c2d1d4064ec1)))
(br 146
(k 8 17 0x42b2e60a6ab910abdabf1b4cd014e52709b5ba2e27ca59d9966db641624b91b5d051eba9cd662e8eb050a57c8c8ba220a98fc449d4d52746d019091736d8252d3b1166a888e28729c972440bb48c9d353782e91e8daed5b93df44c63a8f8e290a833543a229914331a7cdb6ca46bf3444ec9ace54752e3e55d472c461a8ec14c50a55c55dafb4a3cb4c7d31939172a531316aaa6211f27aba153b5056b51f0e4e87e42a6a9396e2e5275055546ee25653b5b45b552939414db0d1760c7e424bd3b25e98a3f176ca16c9)
(k 8 21 0x97b040fa53da55237aea143352de720a950a92754d4c193b2485042a232105962f5959d4b2c48d52a5e61a02c18da6a8fa4e46c26a659947f1150eb58ea995d56d29c7d9787d4fc0c90893a95828f9656cc5cdb5f8c150d114ec222caa763e94f431fc9b30d829ac6d1f49e461b29084590a37a1c9f45eaaa6a475106c9f49e1b3394bcca1f45522cc3528d9296aa9394cc8db0d0e9ea475142a2e9b11b3653930cca67a2e15b4fe43654dd4947d034bd1742adc47ed6a7881d3c4bc8f53d1fcd9b6a5b2b3343860d850327e4fa6e5fa06a5c6e7667cd5931d)))
(br 82
(br 142
(br 108
(k 5 7 0x46d1f09b4394f2f45cafcf5492c6861699ececb792996d3)
(k 8 18 0x50aa296c5d1f4291f4b499544a34ec650115959458a852f1694ba766e80a22296aea5f11274676629794288a028596c6c0f47f53c932863696a230901359ba8ec361cc783429463069d1729294298a14a79db2491058cec4dd7e3aa84b905fade51ae52634a720fe45cf4bf50a5b178489ec5d4b5b52547c60e5243e169699af69d85fa975da1abe25e5c97e50d853d525430bfa1a5e579429b92f2bc8f2850eafd764623cb933eaea845f8bf4ed2f57cfa4bc6f4ecbf50d844ed493d9164d90a4f5592fc9b50973438b84ba1c792c49db165c9164da4e4b1993a028996148da91654b2bc2b3378b91712d1a929a60f4d6968b6349023b8f6971fc7549c4b52d7eb91291d4b28de3ac5d7e3ca965242bc7a615b4210e49159445e869aa4e699d54b9b93589a8422cc34fd4b4dd83509925fc0636c1))
(br 100
(k 7 13 0x16993a6a8c9b28511726cd993b1a9ab04136d9515836d424b48853047d2a50e5e4b14c58d5062e8fa16515698da128d061dd582a2a7213645b04914984f4e5572450a8fa1684cf44e51f939a26c96298a73274d4a93649b3450a27735464a90ea2149361a5e2734926d0e26d315062f27479270bf43a466511e51d194be667d60a129d)
(k 8 19 0x28cb79e93b2748aaa449632d48c59a7a0af5bd5f96ce4b71d64e16e388eaafa3b4c2ae978979694ebb5062e85a0213e46aa58d1647d1d501043a149f8ca6e3a94627d7e80a751f10298a154b2a575afa9e4f8ea808bb27c75275175fa3f2d8da12b91e4b2a4e8fa7a8593d135a615d0b649cb57e3c81eca347871195635f9732d1e64f1742c51a7ad33a91a8c90b29c7947c46562519a24690e3cc6ccb196d3196268870b44d1d52f1271747ce2bf48897096a1c971fc7b54a32acafe02c11968ba768593e112b4a9e5893e3ed8d5569a5e5da02d9)))
(br 78
(br 142
(k 8 18 0xa8adb174d41635d2ec8342a8a9285b97e9da5e7d0c53f50d655c49192c6497cb62e90a0327058a765fa42b6a4a970b2a42655b8a2b0b494ecc34850ab6a866ea89312c5211d48528d2f2fe5a16ea12fe031b049cfa4fac4a30fe919291a508489472f234a1a59b6d915f5fada9684852f374b51f5ca969191b40e028682cd842fc9749c5c8310e4191f1346b5c962162834bcfa8510e589655d52f165af49c96322bb4345d614ec869192fd372a91933d0a35a6a3a9b727048ade6e287458094eb6a6a86c6d0350b044ed72b682867e9baa2a5c6d6d495030c351c7d24d254be3681a153648d3913e43a5e86a4aa5827d86853052f21e6f1b47d039a8a6d956d4d54f1499b892d3522d7c6d2f33d1f40d6e8cb24d3)
(k 6 12 0x1359ccb51949c14643a0e5a33a82c12a429d251063e94e22b05368583049e7d21c4daf61f672a13049f29ca95266b418db24d3))
(k 6 10 0x23a5196e58c251f25a69c9d0685a36c11429b28ee6a4a3e858a9a2a84c258b046f5d636539274d48da2e51cec7749612c9))))))))
(br 126
(br 137
(br 128
(br 154
(k 8 13 0x23c25d3a1d4cf12e2ef4f26e7e4f99f2d3e9735252130a3a8ee868a699e9713e97a7f733ecb4d952a9c8ba8667a7e2433f5249945d0333e6e4bd6750d5b0ea7d214a7a3c9f21eeeada94c194fcaa861d6a73f1655047d27e9e1cc9f26d4556e5ecf96ab46054554d635bd7196829cab5154c9d0e5414bf568194f2d25a90adec1aa629d53a2d34968cacb4d2aaa423ea8b5b4b87d514504351d55a53cb43989b4293a4994e13756a5c931b57926cfb739fa0e0a2a162e97d6d3f1a55341c428ee47951a687545e7e83cdca88eb9962553505495455aa6999544fa6ccb54aa1)
(br 151
(k 8 14 0xbf24c8ca3a7d12d24d4e2327d334b794f4550d345397e56a8aa08bea849b8b84da1453962a8936a29f475a699a890499f54e5f8a70fa569568a668bf428932a4b28c0da6e2a6a842fd423994f1cd5a13db9a877159d4f53cb4ea971124d8921372d5254119929ecaaca834556976cf19e458b899e973ba2e1dc6722c853653614d3b9b44b69a23d24a788e4d92e25aa09269716d0f2ecef71508852ecb9a5a3a8e6bda4c4b8298638945c5714526a15f89327a3e9d56750e5a4fdc51d4dd4104f8fcf259224459f4754b52628296964526f767293433b8aba8a774b4751b5434d16725e5a44b3d4ea5)
(k 7 12 0x29b575c4d5162528c2a155a0d5aadc4b6aae52d35433f2926aa82544a0d14d550cad265da42a2aaa6aa0611e6b50d5a588b1a7f771ab55535451aacaaab4150cdc4d93a24c8f2ec895289d1b489185699fa0e7d0615a66e1f65a6ca94554fa28b8548549529ab4d538a7cb45dcd242917371451be6e515655a54396cfc95a8a1434b9ae9e0d297428ca6b294899fa1ca08a2a2543a4a071756c74cf)))
(br 133
(k 8 17 0x1254d4a72a49d1bccf11291a7c23e928ca91a252b1bd0a494cf19e6f142a199ea8a4b23399aaa33fc42a963aa820995ca145d17c7513e508ea7db489a885968eb872fc9a9323ad2d419f9256e815e4a9adc4369d41b5722f95a7f8ea9991a2c2da862d4a741e463783a96a1d4b5b4a253541c264ee5448b5fa852d48557214d54fcb527c7e58c8cfa930752156e143352154947e965f91f52d1d5cc24c5bad97e8ec5c631d416cb92fc634291a99448995d59e1259ddd4994348552dba9b)
(br 110
(k 5 11 0x349861dd5520d053910e411a4eaa29365490a6aa84cf09d28d5158e728ba1ad9)
(br 92
(br 103
(k 4 8 0x4965eb1d253d43cbd48d21)
(br 93
(k 8 17 0x5845aa4a2290a10f695354b51142409629c89ca6aa12c67a0a4d44d69d4848116a3e8da4ea1ca32c434a7d1255d3b2865090b9b54e929d90e3ed455b4dd2d47cc352c5c43a5a9d845a64a3274b129e3e24a8d295352044f94a6d50810e528c64ab2dc429d6a458ae18a0445c77958ca9d8bf5ce3e53cd6a223c8709f1f54242d444289d1b46521543178c8a12c4a52148925a61cf4448a72256a428c327c8752d464323)
(k 8 15 0x9a85095e57234b4a7232276854d45153517274a59594f1d095828a2c8521cef2360cae97a76214a58e8d6c306b23e92293511653542815d0a9aa5ca3508428da35b0d620daa14ec908da95ac44d676a713950a762e25bc8595e2da158b0e473d26a9da9aa8a7e6192eabad63496e9f97b512a2137695ba254da4830ed2a520d3f1574da7a508da3297421d3635906b50d250a9a46852a6a699fce435a9aaa95aada9651ac4358ae3487eb594a279453190e1a456f124bd4455c65468d29ec84814da262e53818ea25090e9d45cb1296aab169d8a2cee6aa7117abb0e471f)))
(k 8 19 0x2867b2319a25f4919a4fd2d2dd06b625e349e4554fc75275654b427b2f96d053681a42ad5451d01b256da53f2f6928c85da1d632f4863a27e28525544594667e87a5e7aaba3e932f4ad13f47525036a866b1f09ca427d2152e4c99b3d49a2d2b1211fa848f4690a388a207ea14954a5893a4c8d28c8fa4648fa4aaa8aa8ce250ebb9187d4d4714748b0634d962036a2d253e942b112c544a12da948707d1a54258a5c9b49cf4ad135498438fa9a96eb683b64121a9a951d498484a154512bd87d2e64ba9696932d82c5129192e8e8a12c50e51a4d161394bd24831394747ebd942930a1a48a390a25371f1365249b29695aae91a96a28f82154292a3e21cfb232b621d1f2147e8941f12284224a5508b12863255682524b147c26d458ca6aa0a87135b0a221d128f89bd252d52d45072aaee2ebf)))))
(br 133
(br 127
(k 7 16 0x56957546872552c13d4cd55253a949568939cc919329fa97434f99ea709faae62cb41c5396e075ba8b9a8dcd3f61d3e5b0cd3691a06658731b28891226aa0ced031b311baa5453151a0a6a81cbd2328612a991a565624a950a9288cf5566acad0f)
(br 102
(k 7 11 0x24b5b256829aa3a8fa6d2323e4c59681ac4364539b2a11f54361d6f56e72b1a566ca6b1f918d928681a22ba99ca30cb3a962255b21b2751f4a14c9036309b6584ac451d264e6a182f9cccb21e465551d2c525819e662ab)
(br 92
(k 7 14 0x14d5d94eb127c23e73acb3e5a65a061358f94e65a4ab114e818be3d96e2a90ab133c6791653aed8b8f93e65d652791a3412325c7d438e8b2255964292504a9ed2b8fa4f2310aa18854e99648d434acc57681afca3)
(br 142
(br 85
(k 8 15 0xb19aefeb3a4632c89194955fcc40235dcb5115f84a91a10c7544d0cd72b2b454a86262654ac7b5f95a2f85f2fd352d43d8a6448bea8a62959682b67e5ad24891d54d0f698a5525a58c5b0610cce950234a97ccb91c7c3492691898afe39a7f471954ac8ef2556929acb65612758d7e399269517c3065f329310d6a318cf649aaf4b08750c934c4734a8f69560d595d5652ae95b46a9cfd312fcb4548f268d836445191b391e4bf238f93b2b2afd260e7d29c1cd6ea3a2244547aa97e2432d505119fa061675452b2d52c2a6b1afc49a875917d67aa893a5cfd038faee9289fa767554481265212225f926a199d26444d4c9d4acb5030894a865d644959e7e6cd04a184d2765a3aa76818a78fd2e629b)
(k 7 17 0x13f2a6b540d2309b14921cf6b555d03a588722c7391c7c47c934a99608b32e3e49a548fc964625410f234aa3c5324a0ce39a563e9312a4ea56cb5a94eb135448c24c8b4a96a25cc51718c14c673dc7d035da462587e2d8d66581dd1649c8c9cb2e3e818d99292a62d4d7f1644b24c48c934ac7c4eb2d0398a1d075894e51936bf))
(k 8 16 0x2971f0891b6be35cb59b95a3ea584b512bb12c9f5aa4618b59d973147d834ad7eb1146d78be5f96acb2ed232b55b9892d16e9a9ac5f2fca39584d53196a96ad2254d2fd11296a98bec5b06758faaccf0358f6a340e56051a074195a3e6d2da9614b8fa22752b45052d448a09d52d39a0656cad565cd4b494b523e4f89fb42889cd3595aaccf93895a974147cb5564a089f13f414e502283474ac732fcd91a42553d2fe8e4386daa9d49f888569e49313cbf08949a06954caaccf98a6cd5)))))
(br 129
(br 78
(k 7 15 0x58b54db0db5fa1ca732c5f9aa8fa328896e9b026c939bb152e55996a511a284b15b9364197e025c74f31929ea32545d17c632fc8716f5c696baad695cc646835eae4cf048ccf56e3e9da2e35937195ca0e4342c5726a8b31959b0c223398ca1a91a5e28c952acc314528a8d4c68319034a55563a91a3cc4656ff)
(br 168
(br 102
(k 0 0 0x0)
(br 60
(k 7 15 0x1318ba7697a4a46a6a529625fa2295ae4db1238380972b27e469892aaaae5018c956c309f30d0d91a3288bfc224a55c92615b438098659a0e26cab36d7e186b91b6c52ac8d2fcd51866aac53118a2dc62cc48929692a77235caf6331d)
(br 51
(k 6 11 0x13147d0d16265a5f231b661846ac48333c954f5115cc644465698a5e8695595a9e41a9c4f2e4c321e46dd0ab5e9b66a966bf)
(br 42
(k 8 19 0x9b30d0114a5c90761a6a98a84ab32c8396698afc98a1a88b74559868e8952c48730e469d8872c51136e322e57e435114bdba4752356d2b2accb2e49b30c97a1a88bfd3bb7848d4a5ca848d32cab4344d9866dc6421c9b8e972bf10686a22ddc98cf45d3b3551121a88bfc9295a80c746da62889117fa0e24abf48d314048d2924095644c663a86e34988a5234b12b4bd8e986445ba86e046da62679aa8893529475435117f8ab1625eafcc38eeae967f21aa0a0226d1d21cdb8c895ab723504c350d55435196e85ec74b94457ea2972a14352b4c48326d3b474ab32c61a3a889aa6dc642c4bd8e972bf13e86a3297b745597267a626d98626d23234ab8ea7627d1920dbb6f20e80a8230d1d2c51136e325f92f6edecb6731b6508de599628894a6191a55a1a5fa0e48c5296b4ed2f4654130ede444ae35caca7435baa3)
(br 66
(k 0 0 0x0)
(br 24
(br 57
(br 180
(k 6 13 0x45d072ad0d4454f4ed312e51d20e5890e528f655c8c33cb125572629aa6d862a8cdb2c63a88c648cb74256bd8ea22bf)
(br 45
(k 8 15 0xab4749b2e50d444c30f653957234ec8ba22679aa6dc6486a3297b74559b66197e30e622acbf264a541c8d8ea764ac9f464836eef49b9565f955466629d919444a57f8bf48d19235078eec49b9565f8db9890d465434bdfe9d8c5404a5235078ee64838b95fa1a2ac8391888ae4db26c5f9aa629b658c763220d5350d2f435196eedc5fa628f99e8398641cc31ecab91a7630cd50d5519b658c749b8c92b435194bdbb7b)
(k 8 15 0x246468d530d429d9566586dc74b94457e435194bdbb6f1424695665a1a36cc3354b11b6a18c97e445195652f6edecb1354958c9ba91a6e979b62e5115f8d536d17445412aaa1a1a8ca5eff4ec558db5f94a46c76de48d0d17258a226a9b68ec64bf11195a46aca5eddbd9234346a9566dc6420c9f95a1a8cb745cafec79924655996868db354b11aa6da86322c5072cd7e0839593f23465116eedc5091a5599686917444d536c6d9571d8c8d548d2b4457e1572350d0d465bbab)))
(br 63
(br 165
(k 7 11 0x4c4db30ca3a1a88bfc55a024957e83c745c98641a1a88846c6535435114bdfe2acbf41e3b63619565f936679aa88923465117f85caf4c332d0141e3ac32acbf26d11222ff434d51566199680a0f1db1ec575)
(br 180
(k 8 13 0x6dcc4ff232559b71d4ec98986959fe2ac6dafd3b41ccb8ee4c989b6619fe404c541ccb8eedc989b6619fe3150141ccb8eeac6da848d2ad0d2024ee3a95c64cb37436e3a4d9aabfc98d5474c32ad0d32cdd07d8e972bfdbd1441e4695a3e658b926cdb476326e856c74b95f89b355111725993683c74c33fd3bb793136cc33fc41956659b71dab93136cc33fc418bd2e57f1dd5ef48ca0e62936659b63554232d566e8d51f57f63)
(k 8 18 0xc35052b25eff4ec629b65291a83c760eada4a9897265a764d9868691d2acdb26e32958836ed1461a829592f7f8ab36e3a9dec59906da84ab528cf5c9366192f7fa77bd1366188d5652f36e3a4bd2b7f8c32ac97bfd3b0db5f91b1db78c32ac97bfc36d7e46c753b1315f9ba86a0e8fa764f4cf354c34ecb136e322c4cb21d2f91a6f9913661a564bdfe494cb4063b75de855a94bf21cb932d3b26cc34348e9566d937194ac41b742ad4a5f90e5c9969d93661a1a2b458c74db8ca56295bb991b6a12ad4a5f90e5c9969893661a1a30d0147632958a56edd68bb726261a56435117f8cb314bf41e3a4c4c34ac8ca22ff17a5291a2363283c777a0db52a84bf2b4b12f48d2acb9444c34345c986809234ee3a95c648cb768b93)))
(k 8 18 0x30cb944488a46ff17e8394a46c745ca229d9fe2fd072363a371aa46a8255ab252a466191148dfe2363ad5235412ad592952330c46c7488a46dd2765c9197f88d8eda4619728891148dfe2363b4bd88a1475232ad0d32c8d2fd0737455a629199e5291a5fa0e6ee6455a229199e5291a5fa0e6eda68a2e4c30ca46c753b22291b7452a22919869d9197f88d8eda77b7b26280a829d8cb7f8bf41c8d8e8c32e488bfc559865291b1d1729d8cb7f8bf41c8d8e8dc80a8237a6e559965291a8397e959bb45b4b7b932626192b32dfe5f9aa808bf41c8d8ee1c55aee9d91a5097e4d9aa679860d646cac9b30c9920ca7435ba5b)))
(br 75
(br 12
(k 7 15 0x2e480b0d0d4445fa0e659b71d8b94a6a9366d9568899e4058658e0425501619624397e5ca1a888bf1acab32cdb8ee34ff1366da622e4b361a56889fe314db1b6bf294ab32e3b9321a5698a529965f9366d92b4ecab30ccb8e9ff872626d90141d86889fe36c6dafcab32e3bab)
(k 8 17 0x30d3148cb94aca5444ff17e80a8695a0e65c744058652a227f8872c4db8eeac2e5866794a8892f2c4db8e9731736d3133d3748ca54445fa0e659b71d2c71a7f85eae4a5444ff16e6199683c74b1d59cd871016194a889fe5052341ccb8e8dd464d559d114752f2fcdbc385cb0ccf2951120e659b71d3feae202c3295113fc36d7ea0a4665a0f1dd59638120292a629194e5697e5ca1a8890732d018e93b4c4b92f4c3504b3a7b19434cbc09fe2e49b36d3117259b0d2b444ff2024ecdb8c95665c772619eb92951126cdb232aa986a0a0e58956919971d3ff0e4c4db20e59b0d113fc839b64d9624ecdb8c95665c775625))
(br 195
(k 0 0 0x0)
(br 57
(br 0
(k 8 21 0xdd48d074ad1d2c4cb4dd2f36c589aabf1ba88a3aaf9622c6469ba5e6d85ec754f4c57e4912a9e9bb594a53d45d3b9cae2a395a95a3a97962659b636cd55f894509065597e88a0255519989fe2c4cb4bcdb8ee64559966d93d28632465ba474b95f8ab36c6d9ab19232dd0bd2c63a5cafc922accb36c6d9ab19132dd172bf128a1234ab32d0d1b66ac64a1a5edd0bd2c63a5caff33635a46d92536d314d542658cb5589f4bdba444d55f8ab32d0d1b68ec644fa5edd1aa98afc922accb4345595a5e8b94452b1913edd2226aafc4bab)
(k 7 14 0x9b2e46da53313fc8ca76559966dc748097e5ca1a889fe4653b2accb36e3b8d4953547d42469174756736e328699643556295ba3557e1aaa12363ab8a525eacf19434cb196ab14add23a5caff621b6a12349e9b719434cb196ab3745caff1b631b6354db4c542658cb558a56e8928fb1d2e57fab))
(k 8 16 0x6ea55194ac4fa573d2fd2f2c4ad4048ca0e919971d1b65590e58867ae48726cc336e329792b48d2f6e843c74b95f931404c33fcad106559966dc7498a02619fe5693b2accb36e3b8d0db5091a59cdb8c956869964bdba474b95f86da848d6d9865eacf19434cb18652aac97b741f63a5caff621b691a0ca132cc318652aacdd172bfc6d8c36d4246956868b936cc31b71d8c9964bdba10f1d2e57f932328398a4d8de6d8db5099630ca55592f6e843c74b95feaed219))))))))))
(br 177
(br 60
(k 7 19 0x4454f4c4db33d2a4c9269b94a92a3e8ca2e5e97e2cdaa4d96e629116db3448d419ea3248cb3255724d8a580956c31114654e5c95a61bfca49569288fafe6261a821ab4b504bf2b4cd0c55ecc46aac6322fcc5466031d)
(br 51
(k 7 14 0x2dcbd30d0d41c6a9b6db4c4b326cd58ca56334cf21e4688a0c16288ae63286a0e8d1aa43d2561936a115a9ba2e91a32599016594295a3e61aac2acdb8e9aa589665cafc48d192054e658c314150a3288aae568ba1add)
(br 42
(br 57
(br 135
(k 8 18 0x1498ca525c98b712ad0d1aa236536126d014446da22aaa3250cc54121a62a0283a22588b1356322e51a445ba1ff2b494db26cab4c542a0f5437519316e255a1a3fec24da022ae2236d11464a198a839f1b6889566197a83a825f8b9468db509116ee348698a80a0e8891136cd58c911469116e8ff36d42a0ef483a5240a02628bd356328896232d1a36d2f48d254c4b14d542295116ea83812026595683a825f8cb468db26cab4c535508a5445bb99)
(br 30
(k 8 20 0x8f8d64393692a6258972a12346dc650d32cab3746aafc55a1a80a8230d1d21c9b444db8c9ba5f8ab435015045ca226a9b719374bfe790d40541172889aa6dc64dd2ffab7b12326d37508de41a628ea1a559966e8b95fedc246a530c872cd312c4b95091a30d1d21c9b36e32869566e8d55fa239f21aa0a022e51136e32445ba17b1d2e57f8d095a94b326d1f4c4b95091a65956868c3474872549b444db8c93d43519445ba17b1d2e57f99)
(k 7 20 0xa1474872c4bd2e4c32350d32cab15a52b745eafcd526cdb4dd429891a8695688a826e97e107231b7192ad11504dd2ff9e107231b7192ad11504dd2ffab7b15686a82808ab36e32284a56e8bd5fedc6da4636d375091a869564aca7295ba3557e88e7c20cab91a22a0a022acdb8c8a145d594bdba36d233557f992028e8db8ca822473d565ba2e57f8121aa0a022acdb8c89b2acb13557e2b4a5285bb75)))
(br 63
(k 8 14 0xdb1b6a133cc32acdd1b6bf2e5424699655a1a26cc336e326e8b95fedc2e5424699655a1a26cc336e326e8b95fe4c2e5424699655a1a2f4c336e326e8db5fe7c50a026197226cc336e32445ba2e57f8d26e659568689b30cdb8c90d465116e8b95fe64588de808d550996558db5f99e29dba2e4c32ad0d4045cafca0a22dd2625c9aaa119655a1a808b95f92345d0d445ba354db50eaeea36cc3284cf41c52a22ff1562f57f1dc68d536c558bd2c57e56c74cf30c95a3288b77034b)
(br 54
(br 186
(k 7 12 0x2e4ab33cc34045cafc88b74619b698a8486a0e8ca022e57e2b5ba30cdb465438115688986808b95f9116e8c336d31508ab444c34045cafc88b74619b68ca87564350746501172bf15add1866da32a1c08de1a80a0e88a8236e322f4d5444ca32cb9469ba3fd42b1234b730cbd504bf41cdd284870f19680a0e2dcbd35495418cb469563557e46529508ab2b5ba1f)
(k 8 15 0x15665c8d41285011aa6dc6488b746dafc98a0283962888db356324451a6e8ff50a8301445192f5412fcd518667a3a6a9945c9968d374a121c3c370ab32e4650a024053b4acab32c8d41e1e354b12e57e3549b2ad1136e322acad4bdba1f1725295643936509b661a82445ba36d7e20cab444c34044063a5cafc88b74619b68ca844195688986808b95f9116e8c336d19508de964046523a80d546ac65112c48ca34dd1fea1202568ca47501aa8d58ca2258919469ba5090d4187880a0f0f444b1196ab2345e9aa599724695719504499b64d96655972bf186a115656b743f81))
(br 162
(br 15
(k 7 12 0xab504b3956439b719374bf46a1a65a0255a8226d1d4448736e326e97fd515686a828089b474872ad1136e326e8b95fef4419366da3a86956659ba2e57fb723250a6e5fa3a41d1d588dda0a0298a2399)
(k 8 20 0x474a530d41234cb2ac95b746dafc20d7252a6e4d9b68ea8246956658a56e8b95fedc4da3a869b6a091a55996505ba354db5fe4c355424d9b68ea1a46956659416e8db5fe644d98667a02529566e8dda0a6288a6cbf4748d1ec832accf404a53746ed05314476e4bcb121c6b26cdb4748d1b6bf2ad0d4472626cdb4746f2350d2accb3746daff323d6f54b0d5509366da3aa091a869566593d6e8db5f89b475015048d434ab32ca0b746a9b6bfc989b36d1d5048d434ab32c52b746a9b6bfcf937504dd10e4a9569e9ff19435014c511cca6d1d24c651bcdb2fc7b20cab3746ed053144492a1a808c336e32559ba3768298a239317e58ac2949065c986868d5474db8c9566e8dda0a6288e7c9b8d547632a09ba55a1a80a6288e647a494c33745897e509666a937194053143511a5b7a37))
(k 8 18 0x2345ec650d2acdd36c5cafc8b9862ce0e62a82809bb0f444372025590141d411b6a12361e2e5315f89b30cdb2ae326ea221f1ba989368e91a55a1a659b636d7e2e50d234ab374cb36c6daff0eff504a52c5354a5312fcd536c5891a55c750d446965246edc4ab4347fd853126d4140511878b9434ab374cb36c6dafc7fa82529629aa529897e6a9b6404a52c48d2ae3a86a234b1b90723a6d9366aa0c8d2aca10d64d9566dafc4694add4443f8d0d65cac23fd2a4da628e962439966d8db5f9234dc5ec6531434ab374cb36c6daff0e26d1d2350d2acdd32cdb1b6bf1e92f4351920c7fa549b4c51d2c48732cdb1b6bf0872563298a1a559ba659b636d7e3d1b84da3a43c64a54c50d2accb25edd36c6dafc3f99)))))
(br 54
(k 6 13 0x32cb35e9aa8ba224748732e46834eca530c5c9968d1b661a8443543669018ea2e95a3e9d986ab2468ba5e6584fcf51956e56dd13136cd52c47d8e972bf)
(br 57
(br 135
(br 30
(k 7 14 0x11d4a5195243517aa0a2295196a5222c5166d517aa0a3b2521b35868f68397e356564355662a8265936445b7b1598f661b36989079d8d5959564da22a09116de943da768397e356565598a65936a09116de65ba40962508f68397e356564355662996a09364bdb78d)
(br 48
(k 8 19 0x374cb4043517aa0a22951ba9ea3ea51fec5166d517a67c945fcd46d8de9d8f64d996435552fd56474d5444ca468db294c5495494d5422b5bb2b30d4136c6f4ec7b26ccb21aaa97eab1aa889948d11a4c9629aa8452b77aa4acc356cdb1bd3b1ec9b32c80996aca3e5e97eab2346d94a62a4a9aa8456b773f7525661a826d8de9d8f64d996434992f4bf558a5404d5444ca468db4bd254d542295bbb11725ba0e5f98a65936445b65ee0495986a09b637a763d9366590132d56294db355113291a36d42445bb8d)
(br 24
(k 8 16 0x20e50a33711aa5ba4a5599f6126d0128f111866da23310cb8097f4110728519b88ffb09368093d888db44662197012fe839f808ca9ea92b0901aa9628891d355112c63232d1a445ba36d422fe83bd107b8956868ff29cb7284ab33ec298a024d8db51e222fe83a5202a098a474d52c5118c8b92fc815051128941404d5444ca41d1a36d2f31535508a76eec480a8262895444d52c6322b4bf5050131511289315050135511328cb468db355234a4bf534c54d54229dbb99)
(k 8 17 0x1414c511404b11b6a1101a098a5fa0eb9494c555501505112891d444d58c94140511328cb469ba36d17494c52953550e6441956809aaa097e5e99e3551d50511328cb468a76e8db50e046aa82888ab4051120d41288953563250501444ca32d1a6e8db50e3440962a0a76378f66d93665901559414051132907468a76e9172953550e94809965fa6a6a941405114a932528cb4698a6e8db50901505112c46597e869444aa22589ab191aa651968d3746a9b6a1de901505112c48ea22589ab1929458a3244902a0a22511aa8899483a34dd1aa9aa876220ca72fcbd1ed2b2c54132c80996a0a32ab1aa8899465a34dd2329494a62a4aa0a6aa1c092b30cb1504db1bd3b1ec9b32c80a1aab17a8899483a34dd1aa8fa569ea629aa874a25))))
(k 6 11 0x1aa58972a14748d1863d9366dc650d32c86aacab91a76b38d6a1a3243a1a8bb741315ea248d2c4d51f63abf))
(k 8 17 0x404c34751f435071b719282dd2fc86a0e6e9566597e6de1c32e468693d36e326e97e18a65c8c6dc64a5374bf0fcbd554dd41374b12accb2fcdbc3e64314cb9197236cc38c9416e97e4f52f434dd2acb132cbf36f0f8d1566d8db8c8836e97e2acdb1b719106dd2fc3e2350d374b12accb2fcdbc3e04838cb91a1a314bd254d58c9ba5fe945098646a3e86a0e31495235112c4d58c8a76e97e610a15c9865594a445ba17a58c74b95f865c8c8730d0d2226a9b661c6488b742f4b18e972bf188a147d0d41c6d98655c6440b74bf5485cc64c536c6aa84ab434cb25edd0db1f63a5cafc8391a8f8d54748736cab8ca1a659ba1b658c74b95f8c45c8fa5298655a1a6592b6e97ea9b49412c4cb36c6aa8465aac91a2e8ca22dd0b18e972bf1e9fd0f))))))
(br 60
(br 186
(br 165
(k 8 17 0x13b30ccf3544c64686a3288bfc4657283853ab6031d1869596e5ea5e8f99e8ba766a92343519445fe41d018e8dc5b97a8399e808cf9892343519445fe404a548cc34a5354c4bd8e954444db26cb730c49bfcaa45cc544456b6cc33fcc245cc544456b6cc3222ff0f9173151115adb30c6594a61bfc6e4bd2948cd54753b2dcc3222ff2f4b62226a9116d986445fe315896e619fe88c64c541d0122331b88ffa48ff355114a97a9a98483a327f98680a6a3fe2247662a09548b98a8892f6d986445fe1fe199e444d525edb30c8ca22ff33c889aa4bdb66191930dfe868df5645cc544456b6cc33fc8b98a889116d98632dfe3122e62a222b5b661919445fe1f2226a8ad6da766192b30dfe3725e94a466aa3a9d96e619197f97a5b33f62cd)
(br 171
(k 4 9 0x48cd59dc65412fd011b7313fd1117283a031d)
(br 174
(k 7 12 0x23ea0a6f314ec95a3288bfc8ca031d5c9868ca228091136e6243519445fe41d018eeac5c9868ca22808db98919445fe2fcbd4aca541e3b9317267a22808db4466243519445fe41d018e9cc6197267a22808db9890d465117f901295078ee7c8ca5250a3a58a8288a0230d1136e62cd)
(br 183
(br 45
(k 5 10 0x36d118fa0283d652b26c83c7495a228cbfc7fa328e97a619b74f4ec889626197b31)
(br 27
(k 5 9 0x6a99e6b40962839ecab26d0126e95c44a6a4659d04889628e98731)
(br 51
(k 6 9 0xdb3551186a0283d64a0c74889628e9873117a6a9874f25688a32ff4ec6aa232541d01ac9078e92b445197f919474bd30cd5a7a7630cdb4466231)
(br 3
(br 42
(k 7 12 0xbf26ccb91a228ee2cc319683ddc6a9866dd3c49bfd3b354d6b141cf65593680937889112c51d98a83c322e8890743501aca3a33cdb988d530cdba79117fa77bd0d5359073da82989b6559364dd4765a1b9f25288c950d406b2a1a828ea5632dfe2f4c3354dba79112c51d98a7799)
(k 8 16 0x1418ea028890743501ac911474c3988d54469e32dfe9d8d544483a1a80d64a0c7488a3a61cc46aa226dd3c65bfd3bde8bf26ccb1566da2e889378b30c65936a9a4686a0f771aa619b74f196ff4ef6224c6a9ac839ed414c4832acdb26c4ac44cfcf92944492a1a80d64a0c752b1aa889b74f196ff1866da23314ef3231619b68b9368ea56659112c51d30e6232d07bb91136e9e32dfe9d89b30d0144486a0283d64889628e9873119683ddc6a9866dd3c65bfd3bea91121a80a0f591628e9873119683ddc6a9874f222ff4ef862fc9b32c559b68b9964de2cc319683ddc6a9866dd3c95bfd3bd88c33fc932acdb26c5292acb4373e61))
(k 8 17 0x11d2ac9b5050144491a226dd3c83a1a80d653b19e5e9868ecc46a99e91a3a4da025051136e9e41d0d406b29d8cf2f4c347663d52526a9628e93655a22a0a0249507406b29d9112c4c347663c388a8e8fa6e91a4a9aa3aa0a025051136e9e49507406b29d91d36d1198edc7fa928b97a86a022962248e8233cbd476639f18697a3e929aa67a468091136d23a79418e92541cdd406b29d8c336d11988c4a4ab24652956507476e233cd5b093655a0229622a09112c4bd4766255)))))
(k 5 10 0x1199a9ff6123255a851d2c461cc49b4454113197a2301)))))
(br 204
(br 174
(k 7 14 0x2e50d26cc34651140488cc48ca22ff2828095636e3295c75728693661a3288a02444db9892343519445fe404ab17e589b7198eeac5c91136e624ad19445fe404ab1b7198ea776f1729d99e808db446624ad19445fe4c541404b118a6dc663a7323258a6e559365f99e88a0236e6243519445fe17f31505012c46dc663b9f2c28ca5250a3a58a8288a02444cf36e62cd)
(br 171
(k 5 11 0x5651926cab4dd412fd011b7313fd110bd5f91a2e4c55049b2fd2b8c9571d)
(br 183
(br 45
(k 5 12 0xd520525525291aaa14ed1d2c5414450117a6199f31)
(k 8 18 0x16133d41404b13fc52c44889b7311aa948d550a3a58a1aa0a022c4a5888db5551d47d25314c3988f4354d641d29465475253b3d9564da82808a5888c336d11988c494a2241d0d406b2a09418e8d5444dba78cb7f8db444b1476629d95440a92948d550a768ea82809628891136e632b525292849b2ad3b474b15050114b111b6889628fa4a62987311e9191aaa14ed1d2c5251ab615050114b111866da2331189112c501504889b691d3ca0c7458a82929966ea035922258a8291a3b314ecaa7320e41ee2928d5b0a1aa0a024d49529622197354ed25314c3988ff30cd52c541444cf404889b731248d51aaa1474b1435015045894b111b6aaa3a8fa4a62987311e8a12c49dca5612ac9b505114046e99692a1a80d64619b688cc462672528890743501ac8dba7911465fe5063a36d2f33c65cd525314c398a7637))
(k 4 10 0x355297f94aa1474b11873126d11504c522301))))
(br 174
(k 8 17 0x13b4453133c83b0cbf26c4da22ff4042e298c64a55c96e53a828397e55a031d558f6959aa4d9866d9964050d2fd07bb9234469e29ca57fa762cc831866b1ed4124cab444b126d0124aad5b4646b3552b30c9b36ccb23a889b74f222ff4ec3e585194a4a147467cc4b1504cb26d012793147543504db44465ae65fa0f7717e8730d2b2226dd3c5cbfd3b26cb62f4d544465a03594d49b2831d22267cc48ea226dd3c4465691a5eff4ec86cd)
(br 165
(k 8 20 0x26cc3256ff4048c97e80a0f1d1366192b7fa022e5012fd078e8c4889366192b7fa02232b9405072fe3a3d23294ab2a0a6a929aa80a62262b936c7d294ab2dd2b30d078e9194a55950535494d54053114a495725b95661c747a86a229717298a224d98632dfe809072fcb930e3a4f22e679aa889234ad19445fe808a0af50714b0130d318e89b30c88bfd011018c9565397e83c74679aa98a2229dfe80880c64ab2fd078e8c44d98629dfe80880c64ab41cbf8e8f494ab29aa82929aa80962b936c7d294ab2dcc341e3a4a5594d541494d5404808fa619625cc74924a5594d541494d54045fa0262a4aa0c747a98a1a88a5c5ca6288936618cb7fa0241cbf2e5318e93f3e0fe9455)
(br 171
(br 222
(k 5 12 0x11748d06b93552b2ac9b20e4fb0cff4450123258a0ea0a02354b15f9571d)
(br 42
(k 0 0 0x0)
(br 180
(k 8 16 0xc34053123283a031d4351124a8fa9e80a6241d018ea2286861ae4a532d0126c83a031d0698492a3ea7a0298855af4c341d414063a86a223d3fc529367fa22808bf41d414063a4f21a6297e5594a4d9fe88a024acdb26d074ecc32ae3a4318680a62465074063a86a231741cdb8ca8280c74ab4c50d2fccb26cc226ca54053117e55a8280c750d4447a7f89b295313fd1140461a8255a031d27867ae49b295313fd1140461956a0a031d21e7c1f)
(k 8 18 0x4ac61c65554dd412fcab26d0118a5c93661a6280c751124a8fa9e808bf2c4b94063a98a1a889248fa4aa0a9e809414063a98a1a888f4ff29e9899e7fa228092341d412fd314063a4f0cf5c94a4d9fe88a0226d012951f30d2b2ad318e90c9ba825f93692a024acab4063a86a6288937504bf4949b4045897280c750d4c51124c64bf4dd555253549541404a0a031d435314447a7f8b933d313fd114049595698a031d2789b2950125655a031d435313fd1121e7c1f))))
(k 8 16 0x6e96683dc47fd850d505014448899f311194752941ee23fec286a024d622595354968233cc3988c491a5e32d07bb8bf43986958c336e9e445fe9d9365b0c33fcd641cf6a09566586a99e6b1ba40962839ed412accb189366d9174acab32cc336c619b74f24697bfd3b26cb7b15f9666a9264da2e61a026598a32dfe2ad2b24c9b45cc3404cb3149a996ff1e859b3cdb354c326c8fa0f1d32c889b74f25697bfc83cec3e2acb34acbf24c9b45cc3404cb31495bfc9e405414448699680d6488cc49b20f1d2226dd3cc511195a5eff20f3b21d05114755350d2f20f7747c5fa1cc34ac889b74f25eff1bb3b26cb769))))))
(br 51
(br 186
(br 162
(k 8 17 0x123434cb23a6d9ab1917a6aafc29e468ba32dd24665a1a474db356322f4d55f8d3c8d17465bbc9156808db2c4d58c8bd5f9196e865c8cab4046d9626ac646dafc95a32dd1ba84c321cb1504cb2acdb17abf10edd158c5434cb173192fc8ba32dd3091920d1d5c53132d4136cab172bf26add2af5455a02474d58c8bd5f88326dba284b933cc325655997231b6bf4ec2952a43b746e284c35048d32cab36c5eafcdd158cb2ad0123b19172bf2468ba32dd1291941c8d32cdb504ab172bf2468ba32dd2a8ab4048e9ab192fc8ba32dd30e044057e9897246a1a888cb918cf354db8c8954bd3d435176e96c869726299630d014752b8c8954f52f50d0d45dba2f4d55fedc919961869f4046ac752b2b4cf8c97e4ad2f26dbb7b)
(br 174
(br 54
(k 8 13 0x13132cab4ec53972ff2fd0123280c7662659569d8a72e5fe5fa02405198ef566265a6e558ab2e5fe5fa02465018ea77b11115c8db989194063a9d9116e943a51b652a7661901558db5f883445ba50865c8c86aac6dafc88b74a1d2eac4d9866d9195596236d7e4ad19445ba5093136ca1246c32568ca22ff20e80a331de18ff30d0d355112c4bf40465a028cc770f8118a8697e8392944541404a2475118c8bd355113291f41d1a9d9116e942cd)
(br 18
(br 192
(k 6 11 0x2ad0d4048ec64889b6bf2228ba32dd86a824695665a02476322acdb5f92b465116e87c889366d90161907405198e8208e256a8e95145596ef0c8ca56419566597e4da0241d014663a4651145dbb87)
(k 8 15 0x143312ad3b2568ca22ff20e8ca031d10655a7620d117f97e4da02465018e96c419569d8a7295117f97e4da02465018eec433cdb989569d9117f9194063ba52828ca228097e2866220d117f90732cab4063a50519445012fc50cc495a46439068cbfc65a0e80c740250519445012fc679b731222ff19683a031dd2ead965f9366dab255a764c4a5445fe465018e8bf26cdb564ab4ec9894a88bfc8ca031de494f2fd191433113252a22ff11b1d29e5fa322866229d117f88d8ef26f650519445012fc50cc49894a88bfc65a0e80c775650519445012fc679b731222ff19683a031d29e5fa3228662445fe2363b7b17e4d9b6ac9569d9117f9194063b6fd293750511404bf1433122e8ca22ff19683a031de19cd87))
(k 8 14 0xb12854144501222619b73123a88d3c88bfd6250a8280a2233cdb30d2f98911a79117ff245b97a6199e83a0230d1136e63994eeaa8c91a619198e91136cc398911a7a76445ba509414051120f1d1b68899f3153d3b222dd287937b222a0ab246986465258e91136cc3988d54469e9d9116e943cf18a86a0e5f8b1446322c5115050114a8893267cc4a235541444ca2fd0746a766e943c31426aab258a828899e808c34466387)))
(br 183
(k 8 16 0x14adb2dcbd30d0733c88b74a1a0a0288c350141eb26193641e3a2f4c398911a79427fa765b1b66aa224350141eb246a3a509112c4bd474c32866230e9e9d92b465116eb551180a0f59474cf1565fa0f7730ca117a6199f311ab4f4ec95a3288b746e611b66aa224350141eb2619418e942444b1474c32866235511a7a76435196e834a4ab23750d56507b88d527729b093655a0248d374ae2248e8230cdb44662314190e32a82bb9565f91a61a3a83942444b15051d988d530e9e9d959465ba55)
(br 48
(k 8 17 0xcf22e88a3b8b51cc321a83ddd4f4ec9abfca09b68ba224663a958db4751198a9e9d9357f8ac45d1147716a398632d07bba9e9d9fe4f2224950dac91a4663a6194236d1d44662a7a764d5fe22e88a3b8b51cc319683a8f7753d3b3fc9fb159a625e926958f64d9866586dcdd07bb9234469e4d5fe41e76db45c936cd2b1ec9b30ccb20f772234f3fc6ecec9e41d01314bf32c88d3c95bfc83cec3e36d1748c931ed2b26cc332c9ba0f772234f26aff20f3b21e1c679aa45d11477166196751d0d2fd07bb911a7a764bd19445ffab)
(br 54
(k 8 18 0x6f20c2321c9b53d3b2f4c341cbf2849abfc5b97a61a1a46a0e445ba5f943a510e4da9e9d97a61a0e5f942445ffbd18a889625c97a6191a8397e509fe14adb2dcbd30d0d41c8d2fca13ff4a26c8095a4a90eab30d4f234a12fcd54ecffde93c50a4a8ba3a9896288a822b602284ff564b14c5115049bc074a2852545d1d4c4bd2c51150456c077a8f96c80adab0a8295a626593661911a7942445fe41e7621c9b30d4f234a12fcd53fc6ecec9e4a5192c5314449b5050128486445774ad3153cbd30d073fc83ced1f26cb78729e4d97e6a9869d90d405562e4cb46942445fe464ab2c53126d1150456c04a11b8bd24cb745ccf36c86a868f97eab30ca1222ff15929464b14c49b4454115b0128487ab)
(k 7 16 0x22e88a3b8b51cc321a83ddd4f4ec9abfc6791147716a39864dd07bba9e9d92b7fef5354a61a6e902629628397e4da22a08ad296023fd439925e8e90e498f6959366199641eee48d11a7a764ad2f7fe1c8c96230e624da22a08ad296023fd43ab))))))
(k 8 21 0x48d2f19683ddc5fa1d2b26cc31aa61d3c91a5eff4ec91abea9a8697907bb9012fd0e959362cd864c5234469e9d841cad2f7fda55991a629da3a61a5e6d95621d116e96236d7e5086b285194c49b474dd1ba871117f9aa9536c6dafcb1218c3434d5444b12fd0120265c749e444a11424c94a88cf52f2c4bf40465a031d2d8b94c4c34acab32cbf26c4f6569da2eff404468db5f9871d128c32cd2b20ccb2acbf26c95a2e91bfd012329199658c749232cab20ec32fc9b12a4393688a5eff4048098a838ab5f9871d0c8db4442f9565fa0f7717e874ac9b166c324688d3c4465691a5eff4ed9b5d246838bd2c4c5254cf444d58c90d445174bdba5f9b739))
(br 165
(k 7 12 0x534d54464a8097261a1b591b65c98667d3c83ced3114262972aca623a95aff07d58a0256aaa4c97a46c744054a98a225c99e618a52b5431d50d45d117f8cb4063a7f17e5c9862332b24d4329d0d7f9074063aa3)
(br 162
(k 8 20 0xab4953b4c4b926cc34344dc652b14add059a84ab5297e43a22989724d986868db30cab33cad8ca56295bbb72469da4a9891a6597261956868c32e4ad8ca56295bb9321aa0a024ad1d2b4db8c8b95f92345d196e895a84bf4ed3126cb9234ab4450d23a6dc6429d3e41b74bfa0aaa8fa6e4d9065c91a55a1a88907919554acdb2b4cf8c8836eedc9baaaa0a3a41e468892b4051d2b4cf8c9bb7b2d9cc1f11a5597e8399e295ba464c332c8d2ad0d2fd07376f641d0d445414046d99e6ac6452b74b6a3)
(k 8 23 0xbf26ccb23aaca938b30c65a0f771aa889b74f3fd3b256619365594280a929d9fe4dd2b8891d98a83c36da2e88a328fa5691a625ea3a6a98632d1941eee3551136e9e7fa77bd0ff358dd3da024d9564ae222f662a0e7c5694a59972539365f97a95956889624651a9d9ba3fd42a0e045b97a619565fa0e679ba3fc6b26cab265292c542372528c99e809aa8e9624dd2b888bd98a825b22e8890d49535506b24469e8e9112c541476629d92b445ba732626d98632dfe41ccb4063a4c501284c315aff19680c74564c50130c4da22ff19680c749e2e4c33fd1140465a031d172619fe88a0232d018e93f0e4c50130c56bfc65a031d0f93136d1130c65bfc65a031d3f919564832ad114dd41404bf223312aaff19680c748cab24195688a6ea0a025f911988cb7f8cb4063bc339d5ca3))))))))
(br 145
(br 92
(k 8 20 0x2531f349428307b22c632fcb79889d3140be31b1447144f2b18c8b110620e561515855941d94b18fb14bf8ba1ebd1199594eff0836290f29dfe988c543d9e8eaccbb18a95829ebf28ea69d314062a88f24aa0c7f4aea69c88c91a2fc970fcca9d28cc58ea1c4586704b43a0c8b4e9ee3e878a390e9498abd18b2b2fd0f0f621cbd508c62d8aaa743da551a3ca1f1f58976cb03391a4b8f6b133e32095145163d8964ac5c69645a0d3a071136d22aa3a42ab5163d93a5f23a97284795899f198f8cf6e976c3)
(k 8 22 0x146adaf4cf6297e87276ab8ee18b2b24d392b4a7599aa67bfc47d5a55dbac30cb5e88fc44b32dd4a3e99a619fea102963eab5f9465095a5397686986176b18f220d2b61a3ab36a8fa12b28d0659ca4a529d0733dba33c6597e67a95212cc7d3549593eff6290732cad2fcdd0cf47d3159a22619e59aa913e5d85a53331314891e51923217e498b2448ee4797616b1902cabaa988d1a9f9ec9314cab338c29531596bd4396f1f8e88fc44b34741c6624492b4851d5992a8ba764593e5398ad5528948a159ac63c912a9c1c27a9350a5662a2ecb2b52566986b1))
(br 109
(k 8 17 0x2fd333109ba56a58d2aea244b5fa8620d4f58ca5a5641afe931d30c0e661d154228449afd074aca327ea192e5894a5fa0f1d62997174b4549624993652a0e61996294cb14195a6283a22a7a8432d0232d62619365299eea262a7a848516594ae68b8b2ca57345d42930b9a4e62ac95aa0a9f4b30c8883d9126ae0d2f4c50620e98a5ea5a85872b2b25b54941e52a0d4cf20a54c43f4d91e791bd26a94ac8528c23d26b1094a57414f519a499e98ab44ac651e552cb0b2a2562529aa8895b41c2b6735290683986a6937811865202c6534d36d95491a41cd36438ae25986a541d113c844a05110ee65ac408939cbd3661a950721a86c6cd)
(br 149
(k 8 18 0xb12a5512c69a98a7f475ca6a5b9125294e5d98abd0b15998a5f8de50936a980cd4c95250cd46f58cc452936295432955986d51192e49f5898a05ca0c5328d3b58d7a8726ca5334294276875895252a976311d49c83a5aa29dd4d7a59aae3f110a0a6e92c749b3348797ab9948b914a5cc9c734a51f3342e4cd2ae7629a52d1e4eb126e2261828e9d2c44be3e58a5d726696e49ccd65af4bb1726596266a864b88e99a16294902855ca4eb759b163317034c45424c95298a0e0671d48d27e7b1120cd528ca92e54e1414cc6410e7352c44a93558a0c35090241a82439569d31454c3ca71525591262830cb9a185453b2f59a14c5a499a08d428ee53acccd9dc643499a2b9464fc4652ff)
(k 8 19 0x224a54d97b1741cab2c4b93fc09887a4ba049d8ec7d0724e328782a57a5596aad1061598fc663a87c1cb110667867883274ad33d17191653b8fae494a1a33c20c8b4e99e4aa663287a0edda1b0c146a9cfe8e2aca527e8ba4ca39e94717266a53174749b3fe3216a8745cb93347b24d1232a8a5197e8e98a66a3258a2e5c8b145c2e6325594a5f92658d6d585678ed1c49d424a8a129512a498a32a8a5c8a3ae4a114c328eaa4c757f5343a9ebd26e3e1274713f3d5453905c9265999a5dac49b8b9ff1916a3263396662a4ca323d1966ada3d8294a92e6962e4b14c66f6111d31526a9aaa5cd3c398a15292e5ca2418558c7559439768b99b195ec7e76cb)))))))
(k 0 0 0x0))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 101 238 (0x10000000000000000000000000, 0x20000000000000000000000000000000000) :=
  (br 112
(br 123
(br 120
(k 0 0 0x0)
(br 140
(br 96
(br 95
(k 8 18 0x951ce6d474891128d12673a4695a7e23b33b0a2e24745486875304f9ceb08fa9318c46ac2a38b8932448d634952de46b28932ecb727c45c9348eaf450a3b28a344d863a812925b93e8b9ea2828ea4c1f6732356d0f2dc9fa4ada8ea1e9ca8e8b9ce5b93f530a551d265193e8b96e66d849a39ca32aea1a7e5bc8d0f19a19a9352947450cda0a2e2bc9f28e3b6104b4e51d2eccd53c73499ce0ec89334e757d4ce22aea1aa695add1748ca53347328c39d668b946754aa3c4ccb328e3aa3a7eaaaba16ea9d9446d268729049ed6c28bf41498e69184699a4a523336fe93529411cd2339d4610a952caaed254139d3f1b11d428ba4082e893c751b36d25125399a11e5245b54b6518ccd42934a715753a3691a525048948d1da4a4cfaab)
(k 8 18 0x2949f474474de5593e23c5593e8928d7a8f823cfa978ea2ea0ccd2f4912aca30a5a3e569987d27c9593a4d6e25e99a728ea044aeae8fa8a8f2ec979cdce1f4a33646523a489b25747f604f547e7a8fa96248fa48a432f09a57c74d940d4ccd19a15f3d2246149c733362e499ce8ed1497aac2452f47e7a1fc47e4e91124bb3e946a2a072961a9c5bcbb4c94e4aa96165224e78ecad3f0af3a96f23478b755a668182353d32a8e499cf4512339e3e8f2ae729481f4c33aabb412acd92245e861d2483244fb2909ca3cfa1c893a668f9f6522fa8f1ccab44c76c223cab2fa6c97a30d65574b5244955dc8394a7c2d6a9a54611ec9f244a082f9b52a939ea46ae849d267d5eade361ecab0fa0fb654a51a48a7a492549495e3b9ce5d97c4e58d73a365d9d412a489b53d0612d9f55d47956948915eade5eb3))
(br 141
(br 89
(k 8 15 0x126a3a72a4cd49536447d575256b51ca114247c8f1a9c855c924ca8ea0e36ca8d1535153349ec29189ad8589596925c8732ec3297745624505bd5149365364e2bd27224cbba0a6628435264b52c28fa72651425ea3ea0a72989f66aed097a24ba9c84596a8d294b92dc5d96a99a727d498a32ed424cc1770349116b91c4ef5ed74448fa4fa6a38a722d52a489414a45ad3548a523fb0c30b8158cb7532ed390612ef02989869c989a7cbe3e12a4591e24976ab8fe45912611249538e4464d2348a8e1e92a5a98149d3548d33494e4065c0985225a97691bbd262eca31463fe046d25f390ab48cf60e22493d6e91508bf3bd493423686212491c49c57b3d)
(k 8 18 0x27d7273aec50d0a8f97a2a6a2a729e9ce8273afd7713d30c7f39e5e30d2f4f55d284e71c4bd23c51afe6a768bb156a991e3993ebf5296e0ab28d1f40d674f4e762b0c5753d4e58a479334e54261906a9ab28f9ce5eb1451a84ef23e5e09a31aae73a3e51a72c51225650a9ca866ab72728fac610ac79cd6330d3d4e66a93afcf75b0b9224a30a9d5d45d8a7251a84e75d8aeae5864e48f939b2aae90ae4f50ed3884e972a9d94ed6c4929ca856e4f411b7f24ca4e74d5214e4cd5fcc417285093aad428f28ce75d81475d97a068709da2a6a1cec789c4fae9fd3d6182fcd4ab89497ebf5d3d4bd4f465ce7629722e75d4f6a72f5b893af4bb4d5395d47396e5e8e2295531cf332f4c342976ab82156e34a729ad9d5722d475d11651a6aa097a273475ad8f0f65ed9e933d5f9df23))
(br 91
(br 89
(k 7 14 0x92a724c5e8d34f3b51d51d2323cababa4223a934bc8f2ae72b909315f60e8a76afb1f9c9ce94a54369ce990b0ce45d2f572a307d4f44749947a6a62c7ced30a66314bd3b54b4a53311d565752de94cf69290c9e5e91)
(br 145
(k 8 14 0x2dec52fcbb0bf308205425f1c4835dd14a29729497e18da0c5d1f270ab4588b5ca3e7a942576a72f11d1d50a0be5ea14511c6ba17b3504addd75429771d1fe8e389cebab3a5fef29ad76a6c6946499166190e578e2bb2e4bd04a9749dc486138d768a68c2ff468b28c3d9072b50c418f645d46475452f55d274b528eee5f0b9314be23ab690c932f49d1ed2b4795d2851d41abedf5707aae5792fc9528cab3689511e4aaae851f535ae8579351f23d4251a6a4c9eb792f29aabaa988522caf47c45d1553c2b163a284952fd1f28d539e8ae8bea123c6292a2391e5c88f1ec9318aa32fa146184a45c7d3b39)
(k 8 19 0x2154b4745791676ce56f54c35aba5f9dea9ccc99c9d0f0a35591e4f906619de0a651a7ce72ad8f20cc33bc8fb08b6c853343ea72f0cda197623cab2e4953345da7423aa1268ea7693a5ca16ae22f5d2e4cd16aa5aa651a1f2f0e7285354a6bab6a3a768c35bd5317d7247916498e21c9063a97e76a14274ed18c8350aeeae66ec49210b574bd654d4bb3b64228c2adda852ae3f90a5188328c6d979ce17d1f2bb6529c55aa73d0e63aa12ca76ae4998a747d1d8b95728c8f29d1f978daa3a767331)))
(br 151
(k 8 15 0x9096d4f54a1ce7e91aec7b0f64852339ea693a96b093d9f99ac33bc909760af439063e8b63adb4c33d422d339cc757255acc246af739531295855339cfcb555c830669094e4e55752c8741a869cd5d3f1cc5f27c9ac84892d6a7310b79b5562590e156855cc8d764e44e4da0c3574e51639922e74854b090a34b54747d19c2655e6d438124fabd47c772653ebb59a3c4e51e9f90a4493f948b35c8852bd3f585572351d252b0d7429d3aaea7a46ce58613a52956774a4b91235858a948eab6891cad174fc36a1d72851666293a4090a52a46bd05cd3e629192b48e720e76f265352ae7e59a8576a3)
(k 8 15 0x2fcc32744ecc5230d12e46f6197a53ade0e791dbd334d4ad975625614ad8d9fa438128a37ac2a3a829ad757e730c5344b96191eb797a2473f484b9595332c2c3a6a99923225735d5fa1413d24a433130e2e30e468583791e46c5d0b48c739cc5f27ca730e7ebb40c0a7c2a7abb529de2749a85f49a3c8729ca52e4ababaece79f842a3ea2b0c73abca129490a7a62868a6aaf23c9e98b1fa2aee4639d5f54d0b0652e47149a6685abc7d23a11daba4d1f478e62de8d24c919ce6d42e8a76aecab5991d4cd5b39cb342c8ea66859862e6a497f6f2177d9f9ce6f48c50ab65f4c47b294af4e855e3aa093a61c8d5673885aca52a751d39d72852462467a98a6da2afa9f83d94ec51044d294af4ecd42576545cda13f2fb0c7b2bd3a738b9c5ce78ed854739)))))
(br 142
(br 141
(br 89
(k 8 17 0xa926a54d6b4f95218254964914d556bf0e25c85d535391b47d28ca94aadc5d96ab0953534b90c15d96e9cdcc3052a5c96a328e2a597654913579892755ca94e449d6551d2a48e44a9a9e439529ca46ef9e8951fc7b22c8708f5d952489163f85f23c9f2e4a95b99424ec130c694a97648afc17e4faec66af91689a4a4c22c9f1b45716c675f8e64389f093a24711cd22a3afd3721d2f9e94609f2acf6bf6297224c559f49f2b6318b6499569128d6ebd1762dce2a7a44a32ec5da64a916e51a463daa7394be7ab29da2ee6244816a54992ec7d06057f9d488a39c9764d05f8ca97e056b24d22519764c95210e733d226922eca31530ab10899a449b5f5f90e7b0fa126a78be4393c7f3b4a948adec2a1)
(br 95
(br 152
(k 7 9 0x2843da146d1e473a925ca5457d3e959f46d17285172951c9576514239c479cea1ad94d594e74acf42dd4b52499a9ea5a55267adfd4645a54ab2dd492e50b292bf4d54d614f54b498ab286ae2ed0ab4982ab0a3afa7ca130e9289)
(k 8 15 0x147613147127c95042912ab30d5727d734d305233d4a6aa660a82918fa5096555d4b4e4a139d2b3d24627ca37ab1a9095759d8f2f4f5246514a39ca66909ed8a6091239a9654a4ebd55d4745cc3304e7093c8d4b50947399e98f45ca30733da2ea1028ebe939cec53d98244a6661a7ec35b14626a9f38abe618ba30d2154ce6c591e93ac65b9ce28c89619eeb67e92949d394ac8b4a97a9e9b455d0a2e9be47986891161cc93225229c9860be49a44949132142a7c59d2b399765ba7212a61d123dca4c54e52b42a8e9a07d5593e732dc24e6d214271ac6f448948aa890e693a553e930e74aa8d8213950d4d2728c2a4913d9265d8a6b1293cf5394d49ca6a855598d4d48510b3955d5d51d9c1948539cbe4797623ce7398284f63890b8123ce793a2e4749))
(br 111
(k 0 0 0x0)
(br 91
(k 8 15 0x854e66229b3159d5b41a46268d6499865195231aa5cf46b60d25ea9558421c5f28ec27a96f28d6727e7a93aa7539eb129cacf493d4635064695a9e0dc871494ea66778ef429467b53c585391de3b53941aec7f1b90a6d04295353418ef49854a14bb4e5465f98a84a49ea4a88330cf51ea9f3bd33ad83d6735b255915042f8c6b39eb4991a56a7b147a88330ca33d4ce3d442a4e619eb49b79392144f30c518518ca49a75294297e620bea4dccbd3d4a323e46b9)
(k 7 15 0x13e5e9ce28e46131499234c9466d13a369465f429ea871ea49a629f5c88524c715152328d42778a5a8e91946558ab21ca345d23428892152349ae53d2f41b6d22149797c9f234891468b93eb192645c9f4e6a66d988732254958d2717e46a147982bb0de2785a95651a9e8708951a4632aca7a9fc488be9f6286f0f5368a244831a64a32fa1d670a37aa621b523146a797d0a7f27d72c3)))))
(br 89
(k 0 0 0x0)
(br 126
(k 7 15 0x4a52b4ed3747c9d0864ea9649a768fda428f6949c6f58c8595a3ebf2c226773bc97eba881292b0a972b4ef0a06b90ac2a3af28527c99051adc9fb9a76da28d335444fa926548455d569b93e22e5e525219de14a9abd471a556518faa581f557492f66e8f88328e5e1163faac9f28c5bd56c28fb6152d1f9dda51208526657510852bd1f266569ca6f7927646b9)
(k 8 20 0xa717e8916e5fa6f313bca11469e851d44a1486b60a3b0d453b1736948529619de7a82e57e5d91eaf94f6102e50e37a0c891cd76b98c1aed214e53b15e7aa52c3519df2f09dd4ea20fe49a1479142bbab99a2e4ed4f42849f24d6d57c8f1fd858b54e724e9935845b5eca35cd5d276a9a8eafce42e4a720caf6191e282b918d8b09ebd90a95a3d262a547572fade621125dd4c775d5414a412639ae751504fb614e424eae1028923c71b0a52bf1124a8fa0fa3c922518ce40dcd26b72f4af20cbb01f7169dadd2657d4c0fe770bcb728d0257b0d4f3d14e16a2da82498e6a5a9ec25d986f560c5d23))))
(br 135
(k 0 0 0x0)
(br 144
(br 141
(k 8 18 0x306b98c39793eb3a56769129ca874d085a0a7207b9796e48accbf25eb3a72c358e9b1f45d231399797e8b90a9a965515da16e44bbcbf2e42fd2a619764189ab992f5ca142e56e618bb5997f1fa6cc4bd12f274bd5dab69c8bd274bf4e64617e4293b8d2e45caf57db288948c9792357c8b43a143685f59d124fb0c53d3936a460d26d17c93274c309930cdb4f42adc2face4f8a308942a7d7612f95a9e4f986855bb1449a5e3989f4ac934bd3130c438fe5bd3e3eb318a30ca348d1230c732dc694e52a13e39ac651a249512a0c555d3cda60d04ca88b55a832342afe9b4916e1493bc5f20c992569ab745d236294a609462f47f3bc634a9aaf7748ede5da72930c2b5976184bb07da0d2495a9c7d662829aa2e5ba44a30c34496e51a460e76f2ed2360a7349116918c6a4ce68b91f52672955fcf4df)
(k 8 16 0x13f2f451a725b92354cbfb6b14c10b7304ed0b94e91aa891276d5e8a9acc42fcbd2bcc52ed290852e5865ecbc98ce5465ccbf4c54f5b82aebfbea55835507da9b04951954128d4e7798ac093a3093b2bcc52dc9da4ea2aae5e9de5db06861824991ea7264a32fd532bcc59ccf46184f4bea348c772ccbb9c9de30d6515e3d94a599655cdb5293b65e06b5dd435cc83579268f27d3f15e112da9ad464fae5bf0b))
(k 8 22 0x5e92691c5c5e9315ba464484393e5492ab4a9697cf53127a5cc7d666cc6d492c20a75145d216a6b9a4ea196b31252b0a8a52a8d5b978539275327caf23cbf2eca35142eade5aa9c9350cbf2eea6b4aea254a755e8a10227fa3399762ea9ec33d6097285a725b856d0a48adc0913d9475b5ba84c323c4e6fe01cc9b874fd369222c2a49191a667b1acc328eb6bf0525469c90abf9197228cbb17cb71fc8510ab916a2d48528d6e44a569b293045196a3d89e42a9a25e949533d595951834d5b83f946b72148d508850eab2d753514b4d1695093e1528b27d1728eb649aa65292b3d5fcc636f526412773604b52a6464eaaea4a7699a5e939469f92349cb95852f52c6f9c93efd))))))
(br 126
(br 145
(k 8 18 0xf6a723cfa55aa652cf4a314a5ca6eaaaf453a6f212f23e93a2fd73584b097e97d1ca88544895cada8b5fc7e5608955a4d47a9a56aed44a32a5412c24ac5928d35a8a9c2dd1f499512254ead27415ebf21c9d17f2b8fa6a51925124a3b16b7a86a288fcbe575153ae57a55ca70bd1dca9aaccd8d616431d2422ae8fce42bcbb244a319edb2149ca9a3f3d5aac20cb56ceb3d4752f0b92ae435725f47242aca3aa0a7a27b5d4fec327aac2c25f55568fa44ab265c0c2bc77aba529fae66c8c094eb9916af32e7a15e8d08357ab4b932e4285811aad4195645abd032064182c9129edecaba2c6b4fd0357a9cd197c34e9)
(br 103
(k 8 13 0x19aabccd4756537424db2c6a2a8e45d053f1032e4cb26e66ac8a4d8d8134ccb51e7a6dca50b15e14b3f5d50b55c53a6d774fd6da097285abe6692a222ca44a6d3d554ab84dabecaad4442bcad5297265ca66f210af4693a529a240c4f8db4696e4e9324388d27d094d49d41abd5a0ef494f4ad34c4e89aa0cee9e9520ea44a7b43459b6af40d4e086459063988b5cc732b53d406ae77274d3125515352427540899c944cca74dd5392a7a49468f24eabd372f)
(br 117
(k 4 8 0x9f2f66694a76a3a3e23f2b5755a65a431d)
(br 82
(k 7 18 0xada4a50a7c2b526bd94c25491dc89275332a50140d271253a57a6c8ad1b2498ee56a6c8923e030f17728e9da6f535e8874fa071124a13b44d24549573d88a5e7495a82c843d82a95abd2a415b03948bf2b66a5c95292a7a90aac77a98cd5653d0bf2ba4c8d4d511514b9a9a7292a7ac4aca46a5654a1e8e2a4cd19abd1de762930349535484a9979e71f)
(br 68
(br 159
(k 5 12 0xa9a7b89909730b40d49a2ac2b2a6e9ea3e6895590a071149505)
(k 8 18 0x27711505274bc93a3ed1216db02bae55335c4597aab8597699a6e949032140c30b1d6d91123f213a4b9aa99a1e5510815263adb43c5e549555758e94274a1ebd2aa8f9d32132a062ba4e946b38c23684719cb71b6bfa4aa25445591ebd5cc742dd6754d4349e932140d1142a0b4d0db55422e3e53976bd0f63a889492f51112f54d4732e3adb4e9d29ea16404cd40d2152d2f54cdb3363a24d3b4dd5347e4281a23493a447642444f21472bd731d3a5115ea021b64597b1d3453a6cd553d02bd1f228db1d4453a025bc8a9c7e92aac74a13a50f5ea7a819a345328db40cad484cd3aa3e51aca9da5eaa97616ebf28e924f839926bf28c51d37a29472aeba2baa2abab5b64191655ae48f24d1f559262f8e697afc9f334bb5ec750b051ae42e6ae93abc9b27e165b9569ba532140d1142855c85114760b69))
(k 8 19 0x9d47ca32dd492ed032f4d71265d96e9e9352fd2f4f63e93a2282a840b795aa69d264ab1fd754842ad3351d768528e3ab93a4213354fa565a87d4f487a566513e85415420af538fe99a7645abaa9c744bd4b2fd33514ab54d7a5aa2290c7d72093525335755f1d4250f809d24453b5ea0687a4e97a0a9ea855540482a3f253a4b907d9ea3e74973210d31cd392e64251a7aa5a22d1ad9ec2971f28cbf4bd3d50a0a9097292a022aea3a4cc98eea3859e61965697e79c7d2119655943485334451f49c93a4c5ca8ecb0b414da47c13bb3aef334dd034f6525c93b2e63f113ccae8f3339024bcef0b3da133f))))))
(br 117
(br 119
(k 0 0 0x0)
(br 95
(k 5 8 0x25ead474cd2ed292f493cbd6ea3af51f9491f4852f9a830e4f474a4af54e4ac5)
(br 91
(k 7 15 0x12a5691d2f66ea3a4e5ca742924acbd7a17b414e6424864aa99374f52f55d47585259ab1412b1d2e53a56c44097cc5258ea6a44ca5365c95a2f5812048530e5f2925e5ea8335585572b460d5730d124d9022d52a126af4bd5aa0c958b174250f)
(k 8 20 0xbb0bd2b5664e80791c6ce48a548b1f67a9790ebd889768489ecd4bb225314963a8182d4bd499254d559484792f63e51acc5c91f24ca528e4a4493abb3662e9f3144ea5288a4a84813d49ac735559671b4453b1a72f48e3e5d8bd16a448871ac930945d2cd5b1d027d6691a5e08759d9d125455754ad627aae338662b9034b2349f2f72149ab63e5dc945252b94a72a8ab6555495b55d1c5399aac2ab83b8b24d986750b3ddd452b8ee94986890a5a6e95a76b351a3452a7e8fa5e1c5664bca34fd1f48c56d1a9fb0c47cb2389123585e90a1cee23661c85571872f40ab64ac58b9b2af))))
(br 129
(br 115
(k 0 0 0x0)
(br 103
(br 86
(k 8 15 0x13b32d4346d2f3341272151dde469064f9964a4cd5551153d194d4a6258e61fd665599a65d5c5364690ad29481da755611997674a99c3be5e6693e0deab3047f2a44a567a189648cc1aba4d2a7704499c4bcf649ac6a91b99a04ccbccd4d5524f8a9133264aa3499d2a7b34c839d84a56750d11a3a4287a5422535336665545d4ccbc8339a9c9783da9c7502aa9cb339a555232898a529aa4c7b32c9f075255672f3f843e8610c5b979ec9f8ef34a529332c9f4ea1cdb)
(k 7 16 0x50aac870ed10f2f4851956d634ad4f4aacc2ac9aa46b34ad2a12a4d5455d90ea1116548e6a3aaa15eee9a9e4a9187aba422199c45a1d2a3bacc9d10fb092abba761eccc97e564492139a9e5e9907722c7d9790e5ccab59c9f0a93bcbc5dd672aee64f94e8cd1d2a5db2cd70194812245d97a0a9d1ac791474bc7b44a869fa52888156eb3f8c8994cc37416569553976c1))
(k 8 17 0xa54fd7d65c5c7b2ccad36c5349d2f6426d842916a8d355a1195d912a3264ad15b15d4730d3acb8bcd50909793252a32a1c84bd404ad24656c468a848146db4643bb2d8a9d22ebd3342f4a928db665ab66aa7098a1cc12468d93e5dc9f46c8fcbd0ead5256613516a6093f1b51662b6894cbd3b25e9d927372ad5ab390bbc224a530546a999632ca136a36057449423b982851464d8852053ec28e261ad42a90a48ca7c6d6fa4a549b93f0ff3f53c8951b0c832046d22d4718636a7e36c5a69231ec891963da94854644d93e3fad4a13e84dad42473930c892958a99284850a4a551961a86529434e49330c8ca36918ee7b14a908a544a7d8aa315348e4227d5348d1730c658cb053ad7)))
(br 132
(br 103
(k 7 12 0xb7b2a6ea0a6aa928459a4a1431b4ec549672f479828d1824399a5d96657942a511b57da5335153b55e6e27b3729d2990a4a26ab0a4c81504a52859a0eaa72ccb71791d6de999a4a53344d9295490666a844f46e9488d52abe5ead)
(k 8 19 0x16f49d1d498fe9f15a17aad344ae658eeaf21c23e4a66a8eab4cd0cb4656e9d93d94d4d274ec8f1e63e87af5268089aa1e8f8a128a8fab50f5ea4d0136d34bb35ca711d4941259eab47f2ed299083fab4814aa7e3e5b9ae54d4530a0739ea55194963a82ad409593a3d263b8fe99a524fa5e4bd7f55e3ead3349ba5e9293d4951f5155a2559a82c854ec109513727c948156a3619545284552448e90268ad57642cbb01950ebb1ed1e5195abd5796e9a83063e9aa7c24a87479472f53a02b300b3212b52792a7cd18f81d54346cb32ee7abd334a1166549972557887a4c25e9a8cc874a48d92a5408757a3f2f92acc242a9a8a94a55114d48792a7d4ea5))
(br 135
(br 128
(k 7 17 0x13f26ec2c7c7b21c494655da2a66af5d682989b4812542bc4ad1ec0a7ea35cd53a6a660cf579869f88655ab49fa620ea40e5dab57a8d534ce8b2f1371125ea8cab4cc5195244a84a54344deee618a2a050d979522a682ad5782f54a44a6cc31e4a147c1263190a5e9129ba0a2e51cfc5688a5e8611fcc397a2eaf47c94dd)
(br 103
(br 73
(k 8 14 0x2ca955fd3f29c2d295baa7e733024dd5b369029fa2eaf117339812049b578578b49d09d474674c6ca57cd4bb065279023a8e22d95e9babadc26c7719cbf51d17274a75293b06e4da7640d5d334ab04568bf2a4b2d5ce621ae698ab5339f9765b8a55782942d1f71a4495e5dd832bd21b2d04a0ac2a49771d20583250da5596e3c93a338e6578c6548870da989c43087244c9406dc193d3f50c81b2827e6fbbd05174d55eabcdd5a264ad1ec814d82a6bcab687b2ab5492fca9b26a4b2e9b156cb96e9fa8e2399c21d572fd1718c67087486ca47569cd2b1b)
(k 8 16 0x2bc97a6e43a8a9da84dd04c93a509dcaf55a36438605426eabc7f9526095e44adcf6284af4dd94157255689b4ad176085ba6c952264a339dc7b4852b46c568e253976a1a998c2cb635396e9d89d93b21d946355821a3a9b28576ad84ea84dd0378ca509dcf62bab4cbd2b408369ecab3749b29d955f4314229c14ca12ee5ea195e775590e29c7d2848715e9da049513a57a869d941574b751d251825b95f49292a195e43979dd3626c4e96c7f3fc1dd6e53cec4ea8613e3653a84a2897b1eafa8277a1a6a9d89d1419ba6d354ecb73129da9cdd28552af3dccc0a29e5354965e21aca579dc184a52bd65274ee44a9cdd4c855a748904e9dd564d87716d17119586a699a9e5f3b21d1b0389ec6d9f91252abd5a73))
(br 118
(k 8 16 0x145594a6aca2a8eaa2adc991362256e5f9655054d2d45f842e15134557ba49bacb1d4d4a115e13a7b042abd123d92a4d52b12a5791e9a9ed3a5a9774d5b847abc0952d6eea7a72932ee9ab78dc6461886bb8f29b1a4c3665595b9e65081656e9b21c0f2bda2a4e90a4cb0a6e40b0d5e136b73ccc32422a6893cca1a2abcf65d849d4d4529ca3aed8b58ca915379abc245425354146469ea6afa8aa6a9d472ed1e54b0e7e0af5d9525ed4d431bc2bc632a51e48932595415dcd68a69c47d1e47b4788fa93454e4cb534dadc0812b827a3c671447b4dd6e854d82ca428926d4e54b0d8325)
(br 93
(k 8 17 0x516a73f49d394c53724a5bcd43288a428ea1472f5f93b5b47449582183495d66223a275495397ec18c8a4941abc64a11129896b1d1532857e15f4518290dad675d57956577a296f29cb7a9d25373bc96b7171d2b690a9896a8d8e945d2fa2a6a10a49a365086a9a98289085305172aca32d4a1b794328ca13066e8dcc63a998286a992660d1d1e998c15ba6c4e8aa578896094aa78c853983794847d284a526eb7aa6529428d983651bc4f2454349a869790e8f4ccf31cd363c8ee5292124c9b21d17578c10e63ca3d4e8992af4dd)
(k 8 13 0x22ea32dc9930498aa64495a51a8b3f525319ab0c6093109398983172a54d61c744749aa3a1478da7f255ea4d7e4eccd21089304224eec7adea9d364212590bcca91213fa668d982299e6ab23646d4d5de6a5e8af3063a74d151b4d53f2bd252ac8dbcc2563226a9253a54af204a71dcb73064b5390a4d7e29ab3ab2b1aaf4546c8d9125fa625bcd44d4af98a9a60c7409d5ba54afa69529b82dac18c8891858ca929da688f2fcab92a568213756a366d1254dc9b274534091e899ac85871f)))))
(br 141
(br 93
(br 110
(k 0 0 0x0)
(br 144
(br 139
(k 8 15 0x1825e9668908556d7a2d44d5365c96b518e9db31294bf12328a8e93e41a14a52cd5e659112eab3ad6bfa7e444b75ed445fd3e57a9e5fd6c2fd0a5e9664dc769276b14194b37696a31ad496aaed6cc1a4823d67a927e23d9798aee9b5ec942f4a54d8b52f56612559af53e76a3c99274c132ca53e97e2dc8f32c305254d9963052514f54d1e29996b34f94abd2fd120523fadca54fca32cccb1969f1063f8929ca4a658a633a7ebb966af3bd8b3d)
(br 91
(k 7 16 0x57a0c1f6628ca4d0d26acb07d0b22b886a0c952f608be49a328576a3e2323ecc56a26291d25a313d215133707aa2982d0a63255ea6cbb9735dea66193e5265e7784facf634ac5790a5ec75111414d49927d11ad9414d67a92819caf5e8fe0ec9332c7f45d4cc324a9fa6c7c27d866587f0ec5f164791b491419472f44967167ab99659d7360d33536932f46646c5)
(k 8 21 0x4d4850e95e96662827d8a5ca14e997abc494af629d28eafc0f359c653db2a4aef0a7a5f6523d9e9ea4a5e8b94f44797a428c652c9462abe3e519d202fa7ebf2e50a49b14b5494bd09d06da6a145d62afa9e9d25e8853cc5d234bd92c7ece8724aa4a7b415e94a4c982469723155637a22619e62e443b14cb3a65e2cc49a5e8e89f916872ad252250a51b14f35f89b19cb921c9d043a94c1496828e91a9332d9e5a88f4bca0a5ef30b37999ccf77d5cc2afa28b4158cc392a7a99897af51d09f42a7ac5579d24bce911e979e75718aaf7784ea64b2aee929da8f14a4e972af32d9f37)))
(br 90
(k 6 12 0x49a7a32d247d314992149a859e6a874f68b1f18a54a2eb73a44747928d312953e5497a748b73a43eaa411a8fcfcce5baf4989328e94a9f4db9c3a4938c98aef)
(br 162
(br 134
(k 5 11 0x2bca13b445c932953676996c121c8f204752a46522d423c90e658cb1234793640a865e9d)
(k 8 18 0xbf0a323d42459964f812f29abd129f5cc74e91774fca54bc13a3fa26b69f94b174583a52691091175e6af47d11598b744428ccb0e8ca4d56640c749f83fadc2fafe3a46a2285132a6a32529261494d62e8f96e8ca448d88a753ec5087979539e8a99674759cc18ca4e9296689274491b45519493214a3314a1044a758a5dd7d9ec462e22e9388e338ca8921c85112c54649aa5ee95784fa25192324951921d122893a98a6c91865175254484bd3a48926419471d4644444b49c9f22a328fcf4daa1232a9ab228aba9acbd174a4af466463ca4a27c4e90a4fc751947c0c29d2163b2f44b156ebd05bb153d3a573369668b9828e83cb04b33a64a98acaed11a9e9821b49b144c14f62e085264c15753d5257e0acd6d37a6a158a659b4b94f8509062563b9e892be8ca750a132e7a8d26d524f53121c793a4c53057af5))
(br 96
(k 6 12 0x27abd1371d2fc196bf52c344d9660a32163b5d5e94a8684fa957f250a34f5524f8da8ba7a9f1751d1f43ea7a8e946a95fa567497af5)
(br 156
(k 7 15 0x74c9c9ac751f45d1114d2fd1d45874a4c79abd1f44566244a3222a547451a2e268cb8eabab3222aca4e949b53ec51d29f926489664dd2754c62add172cce957bb4a6a7a122468ca95a953d1675667e95d8c791cd3728cb932e9a9e9b5314fa3a91851a84cb1967d26d1d2345099695cf552f5)
(k 8 17 0x9793c6b1aa229494642cd47514642c9455e4a4952927d665bbb476810f17baa7caf027d123b438d6518b753e2f3d8897e56d4d48c89928bd2145255b5f96e9f0bd27c7d17d6f2f04290e92a26b64cc5cef8eb141b48942996518b75e9d2f5085a693d13e47c535e88ba5e9f28e6ac5594551d62205f5bb14832e45e891d24cb5bcbc2e66a13f61264855d6b61473598c5cef8e9d227ab72bc5bb14e910a5c9d2ed11298af22f44d1f49f2e50a0a35b93e8917d8a77c7432ca12965f0daea742475b2165e2e946a132e3a9f9da598ed9297e214b732dea097a754265c74754fcbf3b4b32952514b0d0a12fec28e8508fa4da1662a485f88bd6ba0429172629ecdd6ea4a74a3509965f9671d05d5099632d4b0d020d4aa3524794d8821d94223a8532c9ea3a399f57ef53b6d2a9)))))))
(br 103
(k 7 14 0x4ccbf32d374149317e32d4ac28c649a4a828cb2bc26e5b9fd2a57a2e9327dbc828a545a8e8bcbd374152530a7a4a92532d3d4145b99645a549f5d14a4aa2225455295253b4cb90a5e32d255168e12a5799632c5242e8ea2e8b3d4bd258b96e6baa46582fa5497d7545a39de15e329634ce9288cf41129b2768276a46c9a5e65c866e24ccb055f2b814c5699e996950af2b4cb9e9db454962e196ad275ae73)
(k 8 14 0x17e9f9f95e8ea5674b9cb7274dd0bd93a4a7f93a2ee3712d4b12b735f97a4ec744a97e5ec94dd3a62e12a9d2fd6f2913e5b97e5a84c5274f52a549ba4fcacbd7a856d04bd4a4ff92c7c15e4294a2e4952926692ae6aba8631a14dd0faaca7a376425a83597a9b2a4dd2ce4a5b5b9d22629e9d3455dd452262e5baca558b745c7b565239896f27b174c529749bb210f220e4239cdcb71cd2345c7f4d84d9e485136399572148d120732bc5d5a599bb2557bb4d7)))
(br 127
(k 0 0 0x0)
(br 134
(k 8 17 0x8b35c55ccb919266b831994499969535d16a909519649ab4b2127373782a4ee9535d3629477936539943b97e2b85953a54d7459cc26d2a82849a54ab29409d9fa4a2c9dc5b1a6ae9b2dcd70ee5b94e0ca7732d2a6ba2d522b43b912bf29c792aea4d545f9571955a9b94f2504d974ee499965688d24ca75fa9432cce3b96d2829da22592749b1dd4e32c53d74a715d57275434d93e7719e5e55d29445259ba54d739ccc1342684a4993ede1962ccf5291044d529ae1129293e3d92665dbc92929495570ee8932ede7309fceecaaaa3a91a5e8299694aa55aaf0549368d1369d1e481328b24489e9135757926658498fe7704114479164ee94a6caf32d4abb)
(k 8 18 0x2ec505e6b7594ab27c29a79d057629ca52748f2ee231f4dc49d6e9b8a724c9d2544aa8c73658bba8294aa64fa9c16e833289a528fa14a7d22415eef555154f5732d771709ea9cbb9397a5b85b5275e9565faed8d30e5e1455fa9d370ab5697a5d8ad23cab294bb53c7e225a8cb2bc349472728c8f2bc6904b2c882756194a65ab4b52f49e9165ba6e11e9e8c332f1aad2f55f1f29265a3ea289fa8297a3ea724ccb2cca98963993d4d9666511f1053d2dd36658832826f53931574854fa257abb8bc944a41dd2321557a2afc8f3a4b3458a281a51b45216929bc9576286575149f2deabab447d374faae4796e59c94e957bb424e57dcd492f424ca316c53afd2a5e95f3d05793e479029ba6d5b2cd125f89a9eaee2e99c7505))))))))))
(br 113
(br 117
(br 119
(k 0 0 0x0)
(br 91
(br 139
(k 8 18 0xb525e5ea12b0a725aa0a4156d45692955345e65eaca424aaa210b551ac955e93b2f235218aada84ac24b55558521575634fd6d82ae45b44bd550596a2a5a8b6cb4bd2d63aad051af56d59d2f9c8d98293a8d849936a0a8b2f485495b62ac5042a8f0aba9b24eaaa17d535869ba14455684fd371955a2b4a31e49b5549d5e922855b44de5eb58e86d2f54f4fc364bb5d17b55d2f2d5465c9368d6289ca9b490914293b2d48cd382cc42cc4e91aa3a8ac54b4a493f516ae48a2a96a3a95ba89893ed91456ca7ec553d1590856c0d5b2148d4b422b89516d693b06292a2a3a9bd4d5b26f6be78bc31515c3a9e9baaa1b38953ec6478abadd344b62a93a624794d5751d58d1540d6a55d034b55a206aba74ad2358b9b9786ca1495474ad2069fa760b25)
(k 8 15 0x184c59e96aa2dc4c553d4308aab9296716a92cbe6f154c53f42427a9526c655751d314ad2932fa593127eaeb5a869ba12a7a7e9d92c145aa224fcb50b5534911963a88cbe4b030bd9bd332d4b359c632b4c3495099ba7f1b03ca7ead07990a7e9d2d64aa48ad4854b5fc9546c17f49a6b1415f47a75835d6929793318a5cb0eaf3d17a54ca35fd4d4bd728e8c32d6da5051d535339e85fd4d775d5595b523141c197a5a92a3cb0f7f4ce9343031d4d653cb5a43afea695359a5e1414bcd2a29e56d5358a2552f25e915b54547c962b27))
(br 107
(k 7 17 0x13a891f495314257494c4c50ab629365890b2f8ba8c12f2322d2f544c526c4da793128c9f23d555b4b14fd394998e42ced2b2d2b1a7e31e734913e9caa297936b6cb62ead12d5291d4f49f4bd1722d561fd374bc5c94ac540c62c5cab5192b53c8489f3e8e28e871594d39faacc725e9b8d391ae5174292d5252f0fe26c6391d0c1029d22d2b25d263cb155b25)
(br 99
(k 8 19 0x47d2f969168b8fa8ea1325093c9492c55355265e58ad53d42cbd27a3c94aa1a760d6852965e2f4b115197c7d2149c535395456d2c53709b3aada58a1755aca929bac6a7aa646a948356cb926e4dd3685aaea9d55275d65e90cb42d626aa69da25a1b6a4e10f2727d1f97af7258b9432769090a5eabe11f254cd0f2724b1727cbf0aca1d255c55f55d33546468ba765ac7d0b0d14f6769b91650d274f4a92349f5e868d0d272348f27c49d1668cf525969172d6998e28b11e4da4a43d0cbc9123888b45d3b5cd44a98fcbe2aad)
(br 95
(k 8 15 0xc53caae4aaea9a4fa74bd50414645aac49ca99d9272565eaba1e4aad08b928a99785193e54c7d1b4b5455ea6b11294c324a3b88b28cb96246f25d3753c0c39c6931b5e53d444ada0862cf452ab49d27e4b3b8f8a1ab40bda49ee365595b3b052e5a62a748b568eec309d478f62b4c5a9a3e25686a089a4bcb51b47ca9534319869d14616d0e618f6ad9dc964e23e143cec7d4665a37414acad13d4e8a35e9965493e438aaa1d275681e58156946bd1dc8f5158a8b13a56865a1d1fa1aae1dd8a0ef3b4b64e4fc965f15)
(br 139
(br 96
(k 0 0 0x0)
(br 79
(k 7 16 0x9d295490b59897a68c6cb91a25c9494a88da54718e96a256b5a9a7f234a934d6d3462aa312f9d8aaadb5126cb5235474fe3e6c8af8aa7f26c8d5b4b598895146a5b3ab24a8aca3aa39791b1f274262715192a46a1685364b126e5a23697aa27f2a44ed465ac7c8d26cd15b62aad12a2d49d25a8aa9aa2a8d57366da9787d484710d951ab55325)
(k 8 14 0x69a56a6b151d2625b5954c5858fa4e214b123d1f10e952ac429361fc9b8f9a2a39698a09ddfd2d599fd4f5ac8f01646dbcaa2314565a33a8d21a6ab49d84a93b491559da16a8abf378a84a93a4791a4d9a261c5531115469624aafeaa9260fe4791a859268551ab65b1b25a23d3b939526c98a49c9d2a4c5559762da96ced495153949c5fe76b9aaeb68ef6f13b379568f1c49316489176fe4792a5a8ee15a469e5874b63f83518c6947a6aaa46cb95183eced1ec54b41fca0aaab4c7eda4789323f3123d465c91f0ea3e8f34f55ab64325)))
(k 6 9 0x4d4255471b2e4b951d5d5b2d0a93e92b1140c97aaa22d47235654d6231d08ecd65e4854b8894a8dc9428d114a91628c4b9bc8b274b55c8972ac46936b556923525634cc236db3b4be4b15)))))))
(br 123
(br 127
(k 7 19 0x4c54929d1f12b4e6d63daa69daf6af9bd3140e6654842ae4a52456d505812a5032562a6d7394591a6289fa9c47e7255ac2b9a629ba57335ed955e63aa345c9c9392e6664b854d4531504971512f4e24e9556456d2754298ce4fa51842ccca78e88523a4ba8650d579e9ac4e4d2438a12f6ada9a859892eab0954cc7d2f4859ca3a96cae2eb7)
(br 97
(br 140
(br 143
(k 6 14 0xb0c6cc15b53d3ccbb4853354d3e438b65da2e3f8f64985da95e61613a6835d52d2d8dcc56b32c798f35da9688a364e8f32ec5feaaa18ea57d3a389e6a4c6ccb9aa2f632225da2f1d)
(k 8 18 0x55c8d2d3a43bad68ba8a8eccc2766a91a5b1b32c3cd2db5af62aeae98359515418da3a1571d2a5973723655a3a9696e8b9d327262bf8c696890a253121c98a42c5244489f6b22b31b24d235fd3d50cbf98c5dc5d6e55a7c50c52bcd163d976a5a464fd5cee4ea3a93a3649c52966aa96e5493f33275232ab1b2ba8aaa248a7b49266205513049126e8bcf6b219d2e63655b627494b5d98d5d0a0ba9884a9756e0a52e5222f95240d650a38a6b1b14e55a2e4598e5d9665a8be14e89246a2214c0a4662e996d7c48a2e13755d4750d4b9694a91749524589122c7f50d5d2a5960ea930ea9a8a779cb5118dafc57533a4a5a8b92d274b5a1493ab82554362d7745d45abcf56d24c10685aba967d60a3b3f))
(br 136
(k 6 15 0x14c55254919b90e8ba8aa69d226a3a96a556e9730416e6f06d98a3a999f522329824dc5b8c6a9d0d174752aa722c18cc12253322e868ea6aa50349fc7762aba48a5a122459f5a15343fb1662a9)
(k 8 15 0x4894a4e8a240a5452682c547406523a95a4acc8329450e5a9bb228eae52285297274e53d48523a18d68e836db4915e45d4b48e979a6a833d11b52d22b2ada9ca3b498f8a8a15414844ea8290ada504a094b5069b915252b1f628915d5494f446d2e49a428e93a85096d0e4e12abcd2d8146d218fd3572b715f8fa6e9d85994e910822c88facca74ed224d0b38fc76925295248cabced1d16e939769d83f935531f9eb04053d7e773d03facca74ed22a8d264e9089d9769aa951b22d2d8f956e90b69d321575334e6ae306764854f27229dd2529732d4749329f3b9e8afd5d1d1732d0459dd4aa797e4894e29e5af309329cbf57eae2ecb91f43eade215731b1ace996ade6204eb1450d2e359069693e91a556e44972bb4ee3f17)))
(br 92
(br 140
(k 8 16 0xacccc12e49a1cbd47d66379312f58f5d08b2ed3e428c092f450a14e8bb5d24298ab65dcf62e13e5fa822f4bb28493a2d1d318da3e8e9562744894a409bca127a5093a8aaba40a15610a8c5d419e96ac093d546bb3126295ab650a5ab0c5c874294e5a951274a1ae896a3f5f45cab285771d97a8c99a5a0a6538855ea5a7f28eb649d3f1bc974b6968f91747d2d1228a93342af656131bb90f2323f4158d2b29caf9569f94e14f3f27d4bacccc8f89f274bf35a7aae88528d5717ab83eaf44e946b1c5c20cb3556bb5b04393e288e67d1beba49e674b1178e93aa5aae8acac5d4a12f5222aa93ccd3115d9faa29e8c31742aae5e5048529d9d2632d13a5193e4994e50a5a2cab7a1d5f3ed7424487314853e92653af636b7)
(br 138
(k 8 14 0x18ea1244b318a8b88bc7cb329d414dc8fa3ab68b35548515f8eaab1fa89fc545218ba6e29b3ba0b165e18aafc5d2f46c8b87f45d554b56f4dd5f12f5569a96d04df3ba1a8c4b6365584e922bd20c952ae5e17a911ac71156b2c869a4892e40dd4872ad2d47c409565253d93d3446d27a1a3e2ac55c9e9a6fa08a123a3685a9ea445090e9d5388da444b5422571f55cbda89c5555043155f2ac935557a96851cad81275215063f4d095cb6f22f6aaaf95625a90d3d2b25aafd651d9ea162eb714ea4aa24b9212dca31c4a513428c8b4296f513167a2849716e8da9ca33684ee43434ac43add5d3153ae9)
(k 8 15 0x29c559f49996a4faa28f97614e5ad955126d345384947c85284fb5d276539773d26249d5750d1f9ea372113157c5ac9d563889998521605495b5274c418c958d906259566f5b84f96e49c6d3d5b498c9d4f2d0c7a198a8ea5a16957e3a98c7c5550a10aabaf9fc3ba8250cc51d5d97a4c51f5ad5b2f4576635542b142144fb14bf1bc9398c6c9982ea5c852f58a302ab8975f5349398d0d46938ae8e64ba3e51956aa8a31b46f13c9d62a4f317491d2152d515230e625e9e49a3b3d17ea786050b5d1b427526afd351d29a4287d506f2af9632d98c6ca69575655124c9142aba4b9d2519572844f52d0dd4daba1662ab23ea690a39a3a9397950453d0a51d5caa85ad2aaaa5ca7bc9474d96cad6f17)))
(br 82
(br 140
(br 147
(k 7 14 0x9345c2c242e7ebaa0a9699aac3f9569fa8353475454cd473d94745c975cd4b2ba8eacaa5aad3347a3e24cbb45d3d11753af48547e8609e8b2bd4793350aacbb97b04bfab63796a1665fd76465395d97c6c488fa1777328a9ba8697a36bd1dd4e99a2ef3)
(k 8 16 0x1d24ea236d0169c5225092f14679d5eea322b6aeabc9c6a33d11bafaa68b93388cb41247d3a48d2c2a92090aa885dc7d2d5941cd1a42aca3aa7a268fa4923651996a93893a50d7427cbf0f6478e2bd17b231815d561274f75f8daa65592b2eca72daae9233ea7a934cc4690e91a66ae843984fa9ea84559262f96a539465daf58215737574aecce2244457e6e9893a9e976a74acb513b5d11e3fccde605daf49795b053d4cd314b4097d0aa3535fe5aa0a8699b2e2f455968a5d97e4294230ac6a5a6e8faba9a855d951f9995b4aca15ad4b302b0aa2a5af456d7f42a96ab131176aea63518b96aa31739eb028fac29aaba23c952ecab29ea2c1978a35142ac97332fe231d))
(br 152
(k 7 14 0x7d2852702866e99c9d562247d1c52f2854e54a3f074749ba5e5766a1468946a666c953112b65454349ca912d9397e54c6d1e57c8d46d2d50d461128d2a4d96582febe7f234a70bfabd552732dd2574a926a7a518da46ada93a8b414748dab65bd975f05a4cd5b53d4588a4e4e541515858dcb4e317)
(k 8 17 0x88a2f2d4e423e44c450341eda45cb196ced7d143aeada51622b2a0e18295ada8d9f66a8e844c450320e354850c19c90a969968398e8641d119a8515771131c143a79bd178aa8ac13551b3baaa840599db054e549168ea7249c18e4d4d57937ad68ea7213b979fc9131d1d4e53553aaec1508adc9d511ac9f1c4c750c9da728ea8c1a9a0936769ca3a50cab1769da83275081c55f4bea255a731d49d572a5433eb062e1414ed2d2449555c9cbb47e0f3d27aa732ca38aa6a9ba5691a663ea3683813b5391659d7d239ea6a95a3f159396a8ba8ae9)))
(br 142
(br 62
(k 7 16 0x2dd2b4ecb52f4bf29cc10812f52f389562aebec19ea3698a5a6292b3145594f4be3635a57313049c8ab5eb1e8f8bd16cab24d3947c97b4cf56f174dc2dd42559226094e1fd7b4ccab2da91366631114b4cd3547eca4ad1f23f33a88b52cd2b52c29cc72d6a248af4544612450aa5aaca5899a15515595b24cb0aa2ab4ae2e544b5314a75eadc266b9ebd8bc6a3e9a98d5b59947e7a604255671fa8b065f19)
(k 8 16 0x4dcab2222ac2231f5ba54c12c44be22a137d3c9ba9cb522e97a4260cf430b4d142a6a3f5f8b96b311825090a1465b9c4a13057a3096a5d4c12153349d56988b6cfd3d47d2d263518b98152d3325e231924d2b46d2725cc5509764ad1b4456e8192b4ed494e5373049bc45035596232c8d996a107951b144e98e589574f48d16314a312a5188b28e224f89a65adcab27ca32cc96ae6658b9aacb330a3c8b97c65031e6662dd534e450cf49891f111028893e5255b4cd2b4c65f1940d4e57d2b3044ad5b5b82ad6ea130495afa773d2251b4b4534a15b91229ea78d823ebb9ca36ada8c8f94e4890a272ab29f1b50adebf311514cd2d0b9cf5515751e62b025da635b22d2b97c662e87))
(br 147
(br 72
(k 8 18 0x2868da469dcb49d304a9185332d47d3a450ce91d32d9ea37172cc52d6eafa46459564493b48c8b23c8953e363534d4bd3b12ea19e94f29d3b47c9d74c550301f4e253876b70de5a8fa3291e99a7aab839e65f855dcd031e662485534b13a636509572d8bcc45382d8f6a0a969ea666312ba3af5175b916296998f6b750450a62998a0cf52d47aae5e0b320c8f96ad4a74cd1f798bd2dd1f4bc142b73ceb2a72fcbaafa5ed063719)
(k 8 17 0x18f5ed2b40c83a56464bd4ae668198441d19319061071995a062be951c48353e366f25e1c6367492d2f5194ce5662c5ca594b83a9e8b8f34b4bda671795a06465075052b3d857d418bcc51f3151941e367d12f8c8d94cc973087628e9792e3fc641fc8f8cc6cfa1151c5427f2f4855153347d16b30534df4f5b9824cd5f24211f8f305532ce6696cbe329c95352d414cd5d838830a12692a9e9314b53da78f241adc1f50696a9a629525eada4aa3e2e45a06ab1d23cd1660a36978834e92e628e2599164a9d3412152d2a63231531224950e24665a90a3e2e83aec4e4adcbd4d4ece99e86d484e98a856d1b9aa7aa14ec8f4b4bb3a60e8183648d24cbb5ba7a9c9e611a9c96250a9ab73ce5b174dc5dc1d219887d1742acfa5daf51b1165dbcc9ea929895b58d534c4fe27b735266690cbe32a7))
(k 8 16 0x14f1b4cd415b45093a3eada5a93d5b52d52ca955849c6d4f071e64991a558b29b48d134d912db2a06559f56e4b496ada7d2ad4d54c448d95344496d7d75bca5e46c974bd6a9e89d14b88db45d1953d1f68242857cafd5ca75b8a779cf51110a79a8ea1a3654a232d99c641f51b48c88d544128d75469122a68ac08e32f47d3b50c9744503b690a7485492b5bd5d3b2760fa38a14a35b4a95055faba8b2f23e42aaee99e8850a7c497138c6c8912ead90a55ba42dd192a5334ef1aaf8b740cde79c465a2ae9d996a28a732ca9969c56d22474a36ad9975f5569b17)))))))
(br 105
(br 119
(k 7 15 0x156869427ac9d55191aaafab589a429215552d5096a86c5cb1254bb59d371e498c5d0aaa9823d8cf52cc124c5150b1750854a6a871e4b529c0613eaa4a7438f359255ce90886aaaa929cb53d54b4c4cb8c64690aa14358259d4b4356662899b14a1bd50d54a1c98a6a2cd8a5ac848e93725d172428ea6a8762a9a4dcbb45cb5aa9ea9510e4d98e538de52d5f5566260ac6771b)
(br 103
(k 7 11 0x106a124d8a2d53d1ccab5b89ba6aaea32aeb14b45191a49ad5831723d250c721d1e5894629d2546a3d27204b52e611aa78ba8cd214e8b9e495ad6ad90ea3305262b6afa8d57146b11343889a8bb15431b)
(br 167
(br 131
(k 7 14 0x81e364291a357d4c5434cd6d043a978318a5c92aab49cd51705cc852749aae8b9b2ac8d64cd354ad3455b1e1225a9f44d536a66cc94aca62bca2ea0921495795caaa182289532520469123705821d5995a56590d5471244853652b2d)
(k 8 18 0x1472e45d5352b4b51d26cab25a5caaf2324e4aa7ae74dcb53149da5a4696a5c55973a2a62a162ac8731e4e8f4848aa4a1266cc954545567484a16390a6289b9a3152c55751428a872558a989a29f8bc6c40e4a0e214a7d1c52d49d0358c952163a7a08ec552d22a972352aaba4263d5412dbd92ea2a54858aaaf3d8b92d574a129c6d1675767645a9635a3c5994233b5b50d8b13ca19e91e495572848fa5c9dcec114d4b62e929a29ba7a24492a728ba5a339729313c92a2eaf8daa6a3aa19254c4d12e646858292d162a5b06a695690a5b2524ad114d475262aeb2c964e8ba2a96a556a52d531ec0c66ba591b234dd7b5adeab7))
(br 79
(k 8 15 0x51ced272524a98ad4a140d3d08aad4d19d94623695ac696ad4a140d0b5bcdcc513d4546d5b891d7d4727b0b20eaeb11fc958f75f51e4a98a7a49616b72ad0a62946d72b2b399650c0fa6129c71549761c4bb1746d29ccbb3a1c92925a6a5447996a38da7ae71152d6aa68a6211d5362a52a54d112a9dcb557519052851d234bb46d310d1255375345996a868ead56e6593b1631d4c498a569e85490aaecdc8e92a1dc694566ea0d0d399da8d03121b68635527d21e7695946bda62a1ad6aaabea52867acb4158b17)
(br 175
(br 71
(k 7 13 0x28e4a9ea16a52d68ec718e92a865fd6e5ac955150eb298a962faa6a9d4332c95b3b9d2b15b5b4a798a3a8a8a5b9e7a0c6b731c7b09528c792346953c2c77236a5b9e4b2731493891a4aab294b529d47ab95924aa5a565b07)
(k 8 16 0x81c6d035bc951d4b50b4553d12a5ba7a14a53c954b3453d3ea632704894eb791a16d73149397b1ec872dd03aca6307107969432c5055c9a21969741d8a20b2d50d1b32cd5988cb5adb742d3749d052dd153051d9ec5c3e98e4da625ba720a731c9b4dd0e4aaa35952e3665a86e72366ba062948da9cb79398a32cd120b3119653a3a6396e82cf62e16e5ca5ca7127969b29511b4b94e365366591755a1e0e6f0c112ab74f50b9b9562f6a34ec6331c5093652a2a4aaa3594c54b10e46aa2a1a969c8da29d554deba4a8539765ca1ca325543a6d9dce62957025aa14ac54b5aaa7aabb0455ca12552ea34145c898ce4ab96aae6cade2e24688a5a8da2e5ca5c559968729c8ba5aa6a560e7f))
(br 71
(k 8 16 0x14a90c95314f40abab96f2591946d708792aeea1a763a892ced4b55475a3a621e41c58259a1c95b389dadea6c955552c5fcc792a87474c4266a74c5434392a5fe764dd9e369eb9c858c72ad4a91a6285ab23aa9aa59572559cc728d214c56a46c9daca305475845adfe972518292860a2c9ba689b9da725bcf5317a98b2726212aa5937554c646b8a8ea692d49d3516a4da5b4b928aba675512b2349c56d53a3ad691c971f07)
(br 63
(k 8 20 0x276a1a72555434ec4ee865396f6791b9d1d4cd3d4ad0b4d53b73ad691a9a96a7a8ea664ba5681956858b521d033d56f37314929254b49524b335b85396e63172ab91a37070a14e4b78e9a205ba54b9346cf375d55912a5c96e51a725aa07438a896a55795853740daa10e2854691a0e9762a0a1396294a9708a9767696b04b74167b1705dd6ab3ac639add3b9b853942369265db04cb2dc2556e5d92ec7a76bd94d5f55d1825c99687b3c6c9b7398a9e88ecdd57096a551d5d6aa4b67aabb053105cc55574f52ab74162e52d772e5172a68d8bb26e2e8729c5ba2e15560c8d175065aa6a560f6f)
(k 7 14 0x13353a1c734ed432549b24a8ea56a1d1d3d27a2373b51d4f2512ae760956858f65352d2ad0321cf54f56f2731431596a696a6892a8da3a60862b2c951154a996a731cb74167b170794b94e8b893a972d3652a131a9c9d253652d12d92a06a9ace62a634744432ecec8c5d0f07))))))))
(br 108
(br 122
(k 0 0 0x0)
(br 127
(k 7 14 0x284712c52f5d52701acabaed0ca949e2eaacc56525e8b9165897e2fc4b916a597f4398c742bac0ada52e15559cb2a62832a9c85314989369398a53a565355fa1cce3aa30f3551547d97b0aa6acaba91629e53d35410f248a863e94a2ea9553d565662a2e2ba8b8aa9cdb5433166311)
(br 107
(k 7 12 0x11723ab5a5653a2a9d92147ca7294b123a8aa4252b162f432428f94ea4a2eb70f2489175ad5f59a3a9a93a4d4c754d1725c915894a294912424a93e8b98a9d5184ae3a3e922852155d3e88295ada22e7d90a3a48af49f94e268a2909222735f3151d5e5213ea756f25)
(br 142
(br 170
(k 7 19 0x99d0c2b492adca13ecfc0b4acea99fcca4954959caa875687d14626d5aa694260a9c854cc15fc8dbda15e5369ac958e5a98a136b54cd2524a5396a60942ab26692a1c9115d54662b5af262862958c2609229984548862268b25698a518ca5aaeb912eb311864abd5bcbd01182a597e2b5314ccc12de9a0ad534812454f304bf6d043a7d165ba9b499785b90e51af4650faa4b04639975bcc64b1f)
(br 175
(k 8 17 0x1f58123e9fa8e8b444b7287172d41f56e5090a518e2a8a22c50b156aa248845ab4a33157e5b98e4e4b53155123e9c9625f96e389155696a62d0d278bd24429465f93f1e4aecbd1f2290e5f9c47d5b94a938ca1591f52fc590eb74e89d294429594ac792456e9c9f47117d6556d9c95d216d2ba9172949b47ef2ad13a52863a145e5394eadd17174a53e8e216e3da3635a8645a1c9b1365a49d4e56e7d56e456212f5296259842da55aa4b1c712ac43922bf059914854885e9223ca6c97274faa4add828898b25)
(k 8 19 0x629f4a508bce551534b522e97a6a60a9a5ad255a5444097f2f1c58b1f40454d4d4fc4d90a7d5b92727e4fcfab731d82a28b232822eb15ba3e3f9f4b32ac9728d6a25e9b4ed176090a5992e4f8fe7d28c9152a2209b97b1cbf29d112dc4593e3294eada9e10ec725ca7528b729d3618e42c9c53936b73eac55a8098b2505ea9ab5b699643a66a48b527f4d6e42cedecba8698af4c54464a24ab72ad3b2ee5b89893aa198b7717aa695a5898262ade4b2f5fa024c4a4a0226d4d262bd4ed0192cbd8e54d2550c928a351d3e3f821d37255258f2f18aa4a2a2c5493056a0415e8b6910f25897a9b04ed4cabcb90ad69828792ade3f4b)))
(br 147
(k 8 18 0x1466095ab5484b15ba5f35244a531cbf21d0145cd52420c59bf0e9ba433b4c52f53abe8fa0e484a314d58cfd7f1e4ab1461469be0d21a68a31e583acc7c0b1c1ab23e9e63f530fa628c55195a0ad1f7071f58d7c909572f5b83eadc51a5e13144d653f1f52f5b81f4f29fadd7e4aaf4a7644b14895917628c91274c125d8e5594f1747d075292f2ec254bb2a51fb1a3660acc29eafc5d1f56d37afa66bc9769888904a42aec9d8fadeb23054f50c7d4c53b9795f2a49d5f8a9aad974ec20d0642bd2bea0a3e9891f3198229241a9d3725cab13125956bf4cd0747f2e4bd9125eafd854937a4eb22b6d041f4b341e82a1c85313cab4564de55a6e99a0e45e9e45d07af8a797a3ea5439b725)
(k 8 21 0x17b1b09bc458a429413164a50c5d350ad8a8c12b49d57ca31155e8fa4ecbe4aa385e4fa1415855d3e95b5559977258381278d5bcde4993653b066e99c5497963254e5470bb2cca992c1cc54ac2db493162a28343304c5929ab1752cecb72fd1f11b97a8e9fa2228e2ea78a6956a3a7e26e41a928da7eb78fad54f444a59a98e5f90e4894304ed7545a993f215461aadc4fa22a7aa66d862aea88818b875d6424f27f06bcade5e9f92f2c68da7ea095a17a58a9b630bdaecfea6b78fa6c8fa769fa225382b6866291b5bd3f634a951997378ba964b31))))))
(br 99
(br 141
(br 122
(br 138
(br 168
(k 6 12 0x155418be74cfd4b25f3752497a7ea58be74ab6a4dac63d37a4937979d2acad447d5a479d24094a9fb0c47b2e5e57e60a0e76ada8a748ad3042e97956afce9a48e21375f30d455de6f17)
(k 8 16 0x2b31f5e96e23f5923d0b2559ce906d49d5a5ba04b52a45f81192e9057a42936a34196e2f9d217e9f22e5f91e4d892c649b45d554e57aa3117aaa328f91aa92dc979d2b5c88b51c4a4847906a926c20c9b51a36aa74c5c5e91a8fced4d075234659da8d7e4496a5b93674c96e29111957d4521d1730ce925e3a52fbf88b9875f1bc8b2df235541ace4cd395a44ccc3afe04b75c5191c527ad9172dd194e53330e6ea11271d4655192e5b90a74852cb4835351d22d192a57e5a88c90e2fe4eb3a6697a948baa4358c2408ca3aa8d1e4647f16e8e8fe851c4750de479228b8febf96e93916bd5086188716a6192ca14ecff5f19192a3a74a2e1168f25ca31a4e915471a496a97c9d5ac1))
(br 156
(k 0 0 0x0)
(br 140
(k 8 16 0x2e41b4c2a8a8d8330c7d3a43e8508bf3f5742f8fa8fbd93328d7f21d3b60d514fac474a4a58857d624f94a9d97b333b4bf536a291266749da5254d2eb714c551604ed4bc3a762b8a4ab12fcfa51972a89db5d48852cbd312ec9f24a38a8ce91122e2913e88f998e25c88f12d8692ac50b2d10626ab24284292233a0d629784b11f4190a47a5e874ee6661846936428fa872c5daa909724d625497a00d936f6b12f4a52a51e085594ba5ed75425f852a9a5e4e94dca5aea4a5b9845f89a74d9449e5a534e94dc87ae88bb28832eac4fac1)
(k 8 15 0x50d8d2d58248984895e4a19559dabe5aa662fe5fd0ad789f5597ab3510c1a1ac2ae82c4a528e4ea1b049b5d6f274c94a911229a8f589522f283135372c458ad489ae8b12d527a283899127c9b4697a912b42fc8e4693e17e51ab45f23cb1aaaa42c6b6479369bad6a331098a6e9f2d4aaded52a49312d44c6b692d34e908dabab749044a170274abb37af8ba9d2afc943a52fab95fc1d24a4a635b9393b4bc89bfa6274a66afd55271c42ab7f5ad97c1a5e57d6b58dd227d24608b1aa8e2a6b3aac8af97eb1a4f83989d35b074d7cc34297e2c73154cdea32d))))
(br 82
(br 138
(br 146
(k 7 13 0x911a29d574bd2a471ce99b57ee33b22e8f97ab2a8225a2f6be71194ad19b46482c10f63292d2cce256a82a1dd676bf28a93847a3256a5b412fc5e53920aaac19d9874b36c4ee325491a3168f987afaaf3b5f5192f3735fe76d7ab6a7a3f273897d30e554d96a4895293cb5190910e95245d1f3895a8caf6822f2574ad8fcec4288f50ce232c5cc360a0359)
(br 170
(k 7 17 0x12f52d432b57525a23e30926828bd642865d50a325197249850a32851179ba1cbf1ad1950b048946a7212f48d82a112d692151928ca7ae57b453450130c189af94256e0450b056952e6e97a031d23e8c897c64ad5388cdd48fa325ea151d3448f9a2ad5c99d6355d2825aa726095a61c7d1da485191a2a9425d344a59724bd42b39a28529697b048ba824294e61ae2a88a3688104d68d60ab66f3b)
(k 8 16 0x12f9dcdc8f9424ea3a13abad45411a4932848d474ca968d113b5190e42a3a5fd0d1f56ae451845ce26d3051d2f5415f93a6888b94ebf52c850e243a2eb930445d3742a3e0c1a1c5d7e53a96a130cd1268d1304508d8aeb41544d1388bf60d7493abe51a2e9b8f71d3293b2d25fd04c33444ed1d43946619a38122e6891661a3e8ed453b3448f27c7151a3aa79415f871439b4a7ab24cd1750a964598668a1413e4e348ca358194de872fc6b1eca79da3e61b055b49085308e2969425e8a0cdd232168ab88a722cb508732aa25e89a5aa5b2f18e4e85829c5d3068265134d12d4608b5ceaf493cb48d9d9871927e3898654a5a97a3301)))
(br 142
(k 7 15 0x60c4b6629db02609429bcc5372b4a33058d235792c453e62a2a7260cb44c58d25b79ac97997a72215612b4c14e49ccc70749af8b10ade0cbd5d6be854e49729c91a895957e4e0bf1fec383272aea92c0d64a2aba1428530702a88a8dd55d9dd54287022baa2d645c98256a7eaea6251e0e92bcd7e8717)
(br 146
(br 172
(k 8 20 0x40445e769ba86b9a92ada0242d150b5951f4e4ad0a5a4f575268ab4aca9ca165a50b4e565429398fdf4344894890b49d454cd9b61dadb8b0ac591749d37d0d7d31ab90b49a9e4dd2726eb9b170b4ce762c4a38facb5d1415868ad096a5483e93aa1d15751a1224e254d1e2e98aca8faf45d6f29b9795c54934260cdebe07127d6248dc4bd6844ed5f2f4fa38b068e272b12452709d519633b85a9e3a823d62a9274b92f35d68539316b1b42162a92e6b64c4b9bca735f29e14fcaa15a35ed992feb62bf9f23ef32742e2f2d)
(k 8 18 0x57e4e60a924fcb46148c9395249e5a5ec5cbb13a56a5adb57436e93a839d29d3a3c8e2ae8548e31715d21d721d5012aeae9526d9951e4da752656845cd1a2a34a936c404d13d91e17247984795a531404a9ab9369d2b50a05d953455e4c34e6be85c5d1910b1bc91af8f64985e4b21ed66a7d7e16adae63dacaa78911ec9d4e50baf8ea8f588fe2e36545d414c57e6dc9e5a50c914c57b7547c8f896d1442e5a5f9b7274fd1f53ebe4646663298a832d2b6764b57b4b))
(k 8 15 0x4bc3ea760c698d7632b11e44f8f2a094e3d8ba6897226ed1524b9504c149e5e14ed11a3191d46882d2351260d5498af22e9825393729c6d2a444952858c9f5620fac2aea1a97251cc4c102aa87a2cccb55745fc9e8e29e7624f512765f195ea024c537098a4e8529c6f5898c7f4bcac959aea169c88b23c7f42c0c6a29c812d453951856ebea793e1cd453958a141fc892c6be2ba9ca8ebe5f8ff8326f59a8858a15a31a5711fca72fe4e7998c5c98c055b2d))))
(br 92
(br 138
(br 86
(k 7 13 0x28ce94da465b89a3f8a661a149db45252869faaa978812d63e2b3434bd1f344d250d1f0c65b91b552248f9c5255ed05014744b6f29da5e68de50a2697e5e941346aa28c9d8dea7a1c5e8b6bf3468614dbccbd492dd274ec28b0e3e74a0351)
(k 8 17 0x27c9b25e68a2e85494e936c1acde8f9868ba4a0928fd348ea92b3a668b8d525438d129aba93b8c9a26b1595063e96a9248ace87494db3d97e16c9327e2853b4ccd18c8d23add51727e4984396ea1544939b8618f91716ea10afcde4f41a48b2aeac8d06334d2eaacc95015192f22ea318ca4ab2baa328ea1ca4a7e48d3b30d0e51d272297a3225e8bab2a79bcc318c29a35566bebaa3253d1748e9287c0a852509fa5f759db444fe8701429d29d0c245848a7d7e545415d453c652797830a8a979ad27050a9291985171aa1d6e10e27a3e48a668ca6d254291727c9fcec9fb0242abaacc644fa8aac8eb25091a688aa0aea24d1942a4a3ad5546bd))
(k 8 15 0x4c50b05898d5f4864a939a2a4b0656430b83a8ae35f98c5e5a8525aa2890a44ad9284c65e2a3451d6429b1bc9ba5a9286b1d47137a8d0a74885554891f4488fa4fc94a129e32bd065488ea9aa8aed4042978510a3aab57947d659685e9275d604ca96aeb192b5da74a022852d485010b70c2d7a425ea166e80d1575595358e901090b2e9f9a31742a02ad29628f8b908a25f9598baf4e947e4a9d1261fd5a76a3a2b445d1d4da142ee5a5d105273b65e10b3150d250ba0bb2d515254fd0b1910642749b6b5))
(br 97
(br 86
(k 8 16 0x2431d09d8fa2eb496a6095243a424e49d96911eb156c7f486ae9bc5c7b42c95011a4a8aaaa79d3594862eb3a6a80858c2cdb53ce926e589b6a59d226ea49d31742d7d3510e6d9d235caa8e24aaad65354ec01fafa1725ac9d317bf892a92a8a43173a51fb49254d453ac429eafdd4a73a6620fe2f78f6959fafd664b174064f2d286286a8896a866993d272aaa8aacde3a4954915f0f942a4a6aa8c7c5e46241e063ea591eadae260a4692c9eb22d2a7959a581fd1e53dfc47156bf27749b715)
(k 8 20 0x26ea113750a62852b32526f01595350650d5755ba6e23cbb224599295211e2b31f56d375b953278c93723e938ca26aea2fea7c9eb349509b6539a31516252449c7f3c962a7cb6622e896d6ca927d2163449d6924d1e54ac64a4b52512d8fa7e1a8be17c972745b09d2fcfc5912796a1461585310d45d274c69dc7c934187d52424f4d4ed0b2509392e4d114c62e8ce2f8972d47ac6328a81224d1b47dae95f09b87eb2b19137f1494954116c6fbfa6f2796a5d3b74a02b5))
(br 77
(br 142
(k 7 13 0x4bca72d5512244fd5fa594653a9f492b297aa228d21a2b0632a7e3fa2aaa9849d4e5155257b3750817b854eaa2aaa1444896b5988b0a6260af3594ee4a2925aa4abaa4204f42cc65a9d55421e635114697c555b1713925c9894950d7d3aaa9454d549495830d)
(br 152
(k 7 19 0x850afdd5213a93e2eb5b15bafe0c750e50b172162b69d5e48f1362f5996a3ea5a4242c952f5953524a3a95a4dd2d45ca5c94d69389390b1f5d48f4fc75149ad88510a4697618c492164f5996c5d2f3cad46066e0b9d469f2123c7149e2e5192157d2728e4a8fa5ebd122224b548c2f6bb2f2465ac850a85bb4969da2735f1e4a2a6b2f15f93a72928eaa34e92523c4d0f22f54649a9d530d)
(br 157
(k 8 16 0x790d7190afb466e29c9ba4eb534632a7cb4688c2a0aca60b3a4fc9f42e9609f1ef1ebad1d3347e4245cb63da9e4fa3e42acb5952d215685fe96b2a4e51a7e31e8959643474dc90a4e359471747d7b250aa96b2f15f42aaa928ca871522cd0a92977218ca9eed11ea793e5694349c609494dd17135252157a599850e539a217b2529c3f224ad34537af9ec8f45c2f4c21864a469128c95a87518ad282c4cdd7549c7107b5393e429a21756a38c665f1505562f73a49a22aa611c4d12c2509a2a1d7eea29f414b41c497519a21c5493ce1c22b49309a2778f373068a9cef4e8e250947515412855213930d04a18ad7eb23175547d4f52449e92555de8adcc5d49d77a2a16ca313d4ea4d7e5f0d)
(k 7 14 0x5aaead12b49d50d9d30485596b23dc950d3b445a32b0a8e56a2e4545697a0c63dd7d1f591fd1f3b64a1f5810dc794b5494548b3b61a870b51945396a5ec547d8c8d15749aa8a77a2b7386cbc92a3e3da5e4594e68915142459a29d8691726e8f92c349028bc2c7b569174356128e8bc957aa3))))
(br 72
(k 8 18 0x119049a5e7d588f28b8bf91e97ae64d2a31953dd2b50b52c51e8f8faed0a322e5f9465d4e8a745c8bd343789a45b040d68245a2e26af5424296a28429cb7a088750926650978d682bd134b5216325749da5ab511a08d1d47b2697637d7c8f968cb49749a3151d2499466888bd6408c98d068524c8b3e88b8a69da151e8fac496a2eb8a765393a49ba56a11ebf13b8aa2e608ae9ca8c5fa247d5e9db2512642a9a4681e4fa5392c3e90a8d11ea7a464d29c8b14c9347d62208f72796a5e26f5f1125a91e429212fcfa5d4e31717e51c957a09dd95625ba155542d254e5db31058ad49d0d4a31394ea84c1a4aa211ab598a4e2c49d4ec44af64a1343516ebd0b711e5bd0c8baf692a14bc852d62a76c750d)
(br 67
(k 8 16 0x2041bd175b9591178123d1760a8428a3518250a6e65a0c64e902dccb59479125f97674c95011424b9462a4c19284594644d244c47d47c953b0d14f2fd5f98a76bf83cb5a5b30428e98d7c7f53eae8592aa20fb654d5258684de767984ec8d1611ea68c74353e2e8fd250d02050a8f33eb2cb89b258aa02ad12f3aa8a8ba6eaea32a089bd04569168b9124e8c25048b45d43494362a5d4854554130486a8298d2c306868fa62868792241644d379129d2a51f5992af4494858cbb47692f4950d4047b2fc285318b9765fa6a809db831378ba9e5f91e80c553a24aaa94245d354949e551654953a9c9945e66e27737060d7d7e93ab2a8c5e9280c544ce6e80a8e978fa9289bcc49bcec27d39c1a2b4949d258ba14ef5690d14f48e93378aa723e8caa1545215853105a62a32d54859b88527663170fa4295ab2c957b1d)
(k 6 12 0xbd50963552d53b0adaa96b4325a25cbd5a9214bcb142cc52718f2fd7a9cabeb4af24ec94978d6b28a15892e92c34ef06798e8701))))))))
(br 147
(br 128
(k 0 0 0x0)
(br 133
(k 8 13 0x2d4147650fea52d53596a1b390489725692617451e6d2352c55359e9154d61b2f042a3e5d458aaafa6e7928ca5454555691a22d632dc47a345507f4bcf2ad5aa1a47c2c4798fab4a743452a2e86a8c25f732774b52922282a5246924da14b516c7728c5f2449785d2c6b251a2ea5afa3d3a21a9d16d47a6c37a465e31ad53d2c4c3085478a34bc9791e3f95b4bc7f1f8c679215365cab4ceadac6aea23d62a0ad21463fd7d2f13d4bf3a5892fc5a3e76988850dea30e638a5e379468f8ba965b25)
(br 139
(br 157
(br 81
(k 8 15 0x5352f1694749b60ae696839d1e5388f571ce17736d1dfc478f25296673d6c34ec8d75595fe2b7397cf423d4a4d9ea598baa945994247ae6f597c653914e39cc129e5e2e49b9f8972054728397474abab2a09037f0a5ae90217a874ddcd5b1024ddd57120e5a30a3a2c541244894e87326d8379479732fc8eb9d2d59c948a8e71128aa92c8a72a2d46fe8e9822243b1ce474745ea2a8ea3ca711e599ea5c94e239be5e1ea6f07525c792254a5b17d7f43139968f27aa4b0d)
(br 71
(k 8 16 0x1694eab73d4352d4e41369d8a9ea8e99f434fc3d6322de53ab6732fd7348e7a9c8a4c8e7a96a1d1d17c974855b4da1a58b04bb1452a3159ea725a85693a53cf5452d56152682868a88b6aeba3ab94e86aba14a93436b73d2ee5a33686ad43050258bd4a58c88a9eb3d2d54943422a86a4d9b3994a73a6c2f5599e906b0a928696ee72f1224da3a7a85697a389227ada45ed06ea5cc2b6aea927314a90a2a5b20ee6bfcbcbb0a952922bf9f8a2936614849e87d58ab25dae290da49109b2d9864897b414e87390cbf09eaf38bb4979436e6cbab68c9cc4b94a3190e9b2c5822d50d20cabae6b7ae25fab62b3415156956cc15c6ff3d14a869ea0df5b55ce70ad73c58f55fd072f122adb165aa1a9e8439cc4ba6c2b2fd823d49b274b5a085493a1cc711e487ab94e5b58dd65b25)
(k 8 12 0x2427f4fcb12cd43126739732cd6320d3f39eff2f17939cbf92a7227a59a425fc96ae8684554abf48cf5474cfa18bf3c8aa429069f99e730a73992dce67a2a4e96ad594e39a6c5ccbf43a7e539068689b2ccbf7396e5ead13d584b997f253e9ea4f4f55093d496ea36b16bf48c83aba1a3837339cb99ce83073379360de7d26d0d41966a70a5496c6465252ee92966ada327a92ce6bf9785ccde73cbc9717ccf26d232fe86c1)))
(br 93
(k 8 12 0x21c79484b14c55316637a632f19ba4b5ea7aae73d0c8ca628a96a16b2d4742429d2a50ebd92a468f37743c18ada1e5e5397e41a66a98194892d9069d4b51e50ca1a85393362c97e96a62a51239b12d5b54d1e5294ebd2a6adb2299ac696bd4dea3047c950a9685b18c6f508b298a324c4176928aa6296a3d6a20ca307e9b1cc7f08aa0cde4d87e398fea1092a44b52ea623c8909229d1c4a920d2343a3d7ab7)
(br 77
(br 151
(k 8 12 0x1254f4e75145be4a86a4ee673b0763454a4c665a90a72a7a623d6f217a73c95438ad4cc193d4552524b490b6a987ec1cb6be4992d45469ea64352698c945d65a20e2a98a1a92cf6e645443a2aad050c552d1fa8dcf5b4cc2329d2970250ca2c34a5a4a4a1836907358cb63e906b729420efea791e2c645d3d194e4892da1d7a92a3c476bd7f5e54f4f50d087418b54950d2dd6e5a0f2ad073205255247ea3125a9a3dcf9b)
(k 8 15 0x12d4745ba8625ab4dc543adc9453e8629f255151550d6e24a5e95a5b50c96a2a57e4b7b47a1c494c1adaf29c95b14991ce4a5123438caa6a2ac117bafae660c94f54785251e9fce646bd4352d455251734b4b686a475b5b88748ccf3053f079498d23057a21d711e50b7339e873d04c58b5ac96e68e95a10e42b034320c4f05f9fadc498ea348bacd90e8ea668f5ec84a19ceaf97339d43a9afe09fc954d2f91f5350ca1a7f83ad839d3da6ae62f4a139e8692b3c8ea8a529ea15a5eae66099eaddd52192a3f36a3))
(br 69
(br 173
(k 7 12 0x9d2c4f52f48ea942952f245212fcbd92a1a8f27a43a62123514b4897a85cc5519a19733d52d1458ea25154864a86a8c3d65ac896a9089d23cb92952d4865e2929fc551da18e71620f2812d6625fa7b2d4552192ab49697a7d48cbf196328a9f5452046924d192844bebe5fa331d9e8598fb7314a41a3a8523a5aa4243af4bf9293f28437a8cbf2325a96615a7d295512d56f2cc8f2f7aa1ac1)
(k 8 14 0x27a2632d476725aab51943429447ac4872fe329ca2a5cd239ea1ac11579e94e5ca325e96a29f6d20d7f5cd614f5337abcc182b0a3a7491f3d5e8812d4c1474e98aa1b432bea790e5fce9b197e2e65e9cea314d4f1cee90fa319868fa98b997e93182a0af51da1c9458873a4c58a965e12d5893a5aa0ca71c4a995397a432547a469697a508e232c651514348d7a8acf45097a5a94a59bd43c8f55890f2543582454a567d212d51d17a57d418aa5b3d1434550a9ea424f51523d7b2525a8ea82b0a62928bcac353505314ce5ef556931494b94f4a1a5a2b48f9e8912b48fa4c54bd125a7863478febfbd5d38b))
(k 8 13 0x5a51525a5aa425a59147523a1ab50d0ad9697a142bd5a55f1c519a2847ac5215a823d3b3d4fd2d8aa1ab70b55d4a18e8a51f53d2b54f96a423229fcf62a98a1a0fa8707e43a86598de86a2aa31fcb57acbc2154a7a99e27e86aa5493d4294f597ad48ea92af97a86a76c20a99fc65455656310a59a951d3d632afdd43d67e2051dba95aacda43e8b728ca75983e952389c5195654942a957947a1b2d58975565732be51afa51d63ac97f2d9895710f734fe4325)))))
(br 138
(br 121
(k 7 12 0xa4a4a5ca5c932344b846b048b49834a9d73a8a96acadb1904dda85b494965a91186a594e5c89da1ca72e6862152321d594eca5a8551246a589a9fb0692ad26645a4a11e9e9468309a12d199da9c9da5b25489232969fa4699d0d2506fb989ec08be3dd3d729d1665694f2b69aa48ad28d6f496a65253d49676f5)
(br 146
(k 7 15 0x16e5dd64304bb6350e529474b2fc5c45ed795f50e51d0533ac8870e2569165aae661b06962e6b8b1ab7d05334dcb6ae74b90d4c11e7f908c25294648848d7d99b894b30d735767e1653da949d2d4ad30c0caa52f6f6c8a1d833b33c9f822d5b518b322e5e912d4adb8896a7e8fcec2965a5696a5ed2d3da0857e7aaeced414cd53479165ea94b51465aacc22d1e2a8e24b88151ab582e7)
(br 151
(k 7 12 0x872f4715051653ab452a1ca74fcbb2b5422b48f2e2a79694e7b244b921c612dcbb5ecf48f22cc1aea825c94e21d4a5a87b634912e487674b75ec6426779418a0cee7ab696aa58b6ababcd2d531ee9e4cc10ab3284de1547145d3cb5adb9d0d)
(k 8 14 0x8f9ecb512c5654110f2d8f9ce5ad2c2a6c34ce3e7aaec7a92399890c7d865a96d39d3d9d85fe6c9d2ce471928d3d0b59dbd4f64f4ad3369eafea7b9d5b0bf8ca92afa9e5994a47c8d1686b042eebe26cbb23321a997e16ab75b48b08350818d36b94f56e4f443a42afdb55a5ab0ccfa589093d27aa4a1d3a9fb0c43a3a51a669ea1ac12fe76266a0a847b2a499a5aa8a82ad2dd4f0a1568c246952bf14b525370df3ba0854b055b99a8cb573d342921fd195951d3054da58f6c3c18b966cb5304ad30d1d2ec909465fdb4a096b49a983053a372d4ad35660b0e762d4c32e48752421c5d2fe7a10ebd66e323db045ea8223b3d2e972a48a75f84d23d490c69e94a2fedaa4a2d0e5aab64743))))
(br 134
(k 6 12 0x4e8ea9aaeaa2a1cf528ca710e519ea8b0e75696e519835b1ea53a4a51892a675f3bce74b50f3b0a79c9525b935494ef4e8790ed9aa8692c7d829b)
(k 8 17 0x18323ae94e9094699d0c10b9baecbd4d3cc28e7d5b54d3ceba1d2972a49d0b134ada2eabb812de47abf511b14bd625653720f0220d5fa8935e6912949b2e56b2d09d14b60d3b43ae94d5a94a99a7614b6057baea76cad943ead58210e5baeb2f4ec999a72f51e5f8594fa5ed74b5a187d97b06471d16a458f6ed0fa55cab92296a7f3b47aa627696a44bd7998252c945d4c2749751d28b58aa22f73f594bdaca8b0bd22cbb2de827492f3a66751489da4ccb73b5521d2851121d28b589f4588bb22cba87d58dc52240b43253b65a2fca32f44d23c54a66419475b11d378faa6a5a2949728d1d2f5915964b3b2f64797e4097a48aa25292eb28a5518535227d58d333cca558a2d82f5))))))
(br 138
(br 143
(br 157
(br 96
(k 8 14 0x3892f1c54a2ca427b48ccf3d48685194aa94cd1d04e90a672945e95a7143a1a9b1bc5caaa6ea4a8525071509668d204850ca869414750d5b5429d4d95f544852cd19495ea2847acdd495b421c9348d1a1527b21c9348d439e88d24c9d5f843d3c2d28c2daaed650e8ba5e269953725529842328f2ccad3f9260652b65e7b525174d91a67ad456942419379095115a5091e4dabf6f2be9aa322ecce7a2b4f52d4772943590e9b24c12552a6c9325c7e7adad190513f8a50873290b254da3e96c3)
(k 8 15 0xe29b1177aa3220d6b511069d0e23174d294676748397a7e21b7f9c9399984ea6d51137a8cbcb950e2ea330c52a723d5524e8a5a184199d5110640a74d7214552672f4d85ccbc414e543275212826a6429b5a890a0b6d4d450841db6429d5045c9ea13a812167b5106b39187487563fa929bd0d86ad04bd2243af4ad15b412d499a83214d83f93665c890e5f9468691a5ca445486b61d222a902419865c95b413865d946a590699c853a2a451d2cb6c867f25))
(br 122
(k 7 13 0x1173d4b5672fcbb4dcac835a5a60a837b5be7b254bc2ed6bafa5e45a33330e22d56e9ba664ccb72a4b515a50952c360aa248ae2b553d5f1829b952c34cd4138ea796ecfada719c9335cd37136458e26090ec5db65e15f3fa5f414cc25cd65b96651b064b4b)
(br 142
(k 7 11 0x50cc352c8b27222eb74e9ae529862aa8310a5ece58108bd0d4a5b88b30d3b4960a84b515152e5e1424ec5d6e6196ab90d7459862b25fd0ca196f3918627c8730cd745e05425a85ad17a198c42a6c2996aa593743525396197ebf1fc530fc8535d2f45a06a217a7b22e9b5b4b552c50d2f458838ba1c50d175656f9e8852044394a7fa5b0d82ad)
(br 107
(k 3 5 0x97ada9b1fe96ad)
(br 167
(k 7 11 0x52c27b4d4e44e56b1d692a1b053aa11822443a90ec14e96a54d4b44c944958720d3624ba120d8b4ce42a494322c56686a8abf8b246afdae7a27b3950c9ca869edb4506be43ad290c9696ad2e6c386b5452d1369792108550aa290a4b9b35a756e2fd6a8b8aa3897a21c104aabd4593b41091d2d3d5668622d1797d44618f65ba2e45d2fc594325c83b5845cbd3da5c855ab9)
(k 8 14 0x45c9f2941368b45d3b2f05f26d238ba96b75045055f4b65ec3c94b512f4d8960a29b48c9f5a8bf27c62e2e9190e7f10e27d2321d372f45ab4c15c54154539524ca44a5a5c89e8ea47a5a8bb04892e54a438854f4a12e56d15f45f1e2852142d0c2e666266655b69690d3421c3f294ca07521cd68350b053905c4b732935229090221d83254e93513a52912209027f12591a7ebfaa6242a4e1d33a185bc954d22d7f26692a92a8d0f369b0c14d91657d4d1d48b5c43a906c14e4d6428a6c954361d6d90dac29b3f4e6da204835b5259094aa89027f1d4a8a7371085205363fb04d65b4c1554b6ce460c94a89834343d2d5ac3))))))
(br 139
(br 122
(k 7 13 0x266ad9761542aa84bb494b51d291b6a34c11821832db6afead96a2d982a7cbe769b976a9051a7f412464a27ec0b3e5ab0f6d4dd4157e5e9b0f311638ad75b2ec9b4ed4d9696b179478d6aab8ea79673b3cc4eeaa20e9e4d8e35b97a6f51)
(br 157
(br 96
(k 7 13 0x30c712341c51f252451d4dd492846f4392e21d5a92a92539666194615156c75231c52511e53a3a97d552330d5728d5a47542a52dd0d0d09d50e7aada92484bda3aaca873d28d2f5684690651dee4a9f8691cc712868d24e1a9b)
(k 8 17 0xd12ccb9136a1a6e5c9072f2872121c4f50db6b1244906a89a225a4ea16bdb564867e50d7b2f274b54848121d49c3a6cbf12f20a86c897ea49a22f6c8e2d4950cd19e82fee26b27a9b5b543346eaa592a3d050a926d0b43485aa2a6cdd3397a9226ca942c2e268cb6de9f8d152dd549928bf2755733d2fa1a8c8688ea43871414d9ae5ca3a9d242a0a6e38d467aa4a720a1b6a162ff87a8cf425b87b68a3a893a85cdd339790b2e48d29450482908d148d41baa92204b5504d1c396d9f9711033d28ef69b928675555148cbf27a9b97e17f51474a14dcff7b4bc1a29f27ac31bcba1cc5f2ccbfa6c8f4399e5f837a9419cc64d8be87344c32de1e86ad))
(br 133
(k 0 0 0x0)
(br 77
(k 7 13 0x90a0b392e45b6aac3cbc5ce66a99469097b64521545338e9ae23b492f5211c4d7a2aa68ea666ba9e16e47b0cd7476f6a19c8d76751d53d4597cf4609725189bab4b928ee60c1c0a84adaac74715cc4867e97a6633a8b5682bcfd2f518feb95e84de7ea348e9343091ab65ad5a86a4890af4855c8a4cf49150d212e52fa78a1c84c115f9e97aa1d257ba2c950d)
(k 8 18 0xa115b1d2dce91699ea92aaa5a25e99b2296cf52550d55ac8a324a9badd57a28a8af573525573a52f4b69eb935c9282b67a9faf5498ea5a484a72952d28456a7e52a4aa1cf586749af5b1825a92d30d57568e26b972748ad2e4e91c6a218225a8756c7557435253a4569d2b946860a8525121429423ccd9a1d5797abebf97ea8b26aba7e2fef7770fe9f97f8bac93f2fd2f5ee9eb9047a5cad42921508b69b8fe49b0c18253ca72e51b555eada31a931da1a2c47692528e25c851a74a52e67a4b4bd2e64abb)))))
(br 133
(k 6 15 0x27a5cab427aa48da4daa2a34166e9f8296b5479461462d91e409750556a6c27aa34e95a82ae44147ba891e4988f28d3a4950a268b2368e253a0ba15d5c596a7ea597cecb7)
(k 8 17 0x11f5f53c618c35dd014ed5a5187f7acfca7274cf35c204a1468e2465ae96850acd194ed3357c45ab5eb2f14f749864e6426b90e61c84d726d412853aa797ea894357d4f2fd7b55d166dab4556429e89f53d3692adc4655730d5f4f54f3fa4a22d7e6db066e2b4d711d9ea0aa730d412d55a389125fa77392e50117e3d9b62fcdb242484bf4596a6dc755a5b92161d0c2a4c3b8812d1f3b2ed4f50d7e5c9b7250ada48ee80a7a50a7699a4a6bba67e26ea12e2afa66b4b12a0c9474aae9ba4a294b555d19494a1abe50aa25faf501ac821e5aad3cd252865090a99abebda7ae453a5a9996a9e82fd7921d4faa96e5ad0d3d5ea031d2324db5e5f23))))
(br 139
(br 130
(k 5 9 0x854ed8b5b5378c97256cbc13b59536df3b26d5d8cc9539)
(br 142
(k 6 11 0x15514d1735128d3d5e8adade5a9dcc5390b55685be5e9ca6d6e9dcdc1425ed84655b53a5696a0c8cf6c28956b075d284bbc7b02bdaaafb43)
(br 146
(k 8 19 0x5bd6d16341b4ac3adebad6c6197256d4f2356f4c50b57056eda8f2dd36312c5aae8cd4d69619d25ccb42dea64289b16ecdac753618575cc7c8c93618b8ca874d2350ab68c309d23716358b7a243e9d4829b47cec2e5165b54727d4f0aad6c8f4fedac5aae45b0cb996845d0cb730c5b2decdab2c3842a0c5ca5b8bb1a6e3e186a71575484e96c96ad29e8b520935376d2141738730d63b4a6f439dab4274892dcbb0d0a3eda5b9475b50c6b17512268c23aaea3293a33982569469b8ad22416a8921d1e60dbca358d3f1d4bb1848228d6d224c1465073b4d8a31d4ae9123aa7e9d033d75363e93ac5a76458fe6109b28c9da1a76113458ca1572bd)
(k 6 11 0x15a9890a9b03a50b511d47998a87551369b851d0d734512f4d9554f56d1d572749313a456e628547d3705b61936c5d555a08f97c64b6ab753655373a632c316b56d375bcc497ae56b2d))))
(k 6 13 0x56a6acaa632da1ac2979e7230c13eb0d314bc98a9a60a5f2d8fa4a1374b08f9da6b2f48dda5c9e614b98a771f5152f494f35ec645684fd6fc593f58e773592a3291a7305)))))
(br 96
(br 141
(br 122
(br 136
(k 6 11 0x30cb7abe53b3e4898cbf0a3296ba4a9871903ea555153d9ca32fd2f57c7d2569ba5ea5aaa750c34dc9e99a2a87569fd1708fa694a5684192e3f8a55d1d4faa9)
(br 140
(k 8 13 0x2c4a922ca124a49d169509693562489524aac4973e8da5e942b723e7496e9f8fe4789724ca50d47d23d62159bdcb456591af9e62dc8f1fd95a6a464b4ab0c4990e489426546d15250d75160e6459f44d2954392afccf97a748da9d822ef72d2f46dd0ace2f72d4fcbd07bb3a7f3b4af0e25679dfd5f4ecbf0aeac53b134fa50cfc9dcbc43a5a1f4b6174473f8b2a9ab7b433b27e0fb3b3a71a99e54e767258b10da96a76a53a48129aa294d2e9622048b1b46339a462fc873a474afe27de42dac6ba7d30a9c0e37b3a83994b7b1d4814a88e29c1d5174d14253d74ba0e94aa9c8b14f4d0a73a9e6a8d74da13f37a54a920d7b23d250de439d2a7151456b2a2a4e9f922545495358b564a949d6b97a2d7aa3)
(br 154
(k 0 0 0x0)
(br 138
(k 8 17 0x95a9d1718c5a90e5294ec30a54fe9274a3e9c91ec35153b4e5672ecbd284a2a5e9da7295a9efe4b0f3539425e94a611e62556a8f95525537998bb8e6c591f7b2f33f928adaeeb3a924b3cd3f4de2ea312a4197e1594eefe8b9d2c325d5a564bf3a49553865164bd087154593c86b23c8334ab40e6598ba3e95518a329c3476321ece4aaee429d31738d445f94e8f9864b4bd3088f29c0ea8723eaa50a3ead51443a3ea5a5ebdbfb2a1171f0a72185a45a968fab4115332947b156aa479338faf47351aa42d65e5097e51895a4a51ab74d5151d4dd494a851a9cb50aa955eadc5b9427489da7e5947d5b4dca111f45a7e9dd2ce928a0e95692a7f23e92508df17518a323ea6c94a147423d91a4952a2943175fa5f27)
(k 8 19 0xaca93434bd6911e99a7f8d2fc4aecece93317f2faa838a8cc32ed6725687510c65d9867788f2f25694a51a3aa4afcbb9385f92aa296a51e0ceda1c94a914a16a9521d865d8792d463254f3538abe34f35183eaaab11d4a691e3f9164b986adabe9790a7d28cadaade4475482ff2faaa4aa77782d2a2de7075756d4d0d19d4b1bcd252b3a64e1fd7f4acb118cef2f2bf96ad797e8f4dc478e2779529b93723c23cff4927d9c28cbf2c86a4795258d5424ead244853f8e25fba6a32d)))))
(br 142
(br 103
(k 6 13 0x25c5ad748be052f4d4ad92aba2aa6a4692a2ca952748d5fa6619695495625a89989b53aba5aa2d2b97d7c495274da6a16e43a4e950e53526a9d2357e5a8b526a4a90e9596a9d13555979b769)
(br 139
(k 8 17 0x4dd2b2f425f814ed43234a32bebf9069d8b763e6f454eae6a127696abe5ead25cc8aa9c8556d2b4b6a2277432dd6f57d2b4545d8b7959062792e96d452a0a54bc95c0a5b15484bf50d5443a5e4294525c4d4e97e2beacb0781614bf64436ab727702c2b065fb22a38a9512fab0a958527453ad4850852cd0e6196a1a45b24ca72fd471556823c59afa4e599454e55fa1ac461545c5ace28aa159d6e4d827242d7cfe4d92f8349d5ba1a745557eacad6b385fa7e93e24c6ec71acfa4ea29464d97a2da7242e049c90a9386f50e46bf15169cea5eaaa86ca96ab3d452b4917e5b85157b694dca35245ea76b2c895949d43306a1ac3390ad2cd0a48d242d2aea9cbfc8b1a55423e4f69c1ced6325)
(k 6 14 0x13715a9f8fa52888c555146a6a5bafc5755f2bf2353d5914f5e9274aade2a22a8b246952953f24cad2cf3b8aa9d6b5fd250158525)))
(br 97
(br 91
(k 7 14 0x8cd648f4cd3747c20c6fac92d5151f09fd349dbc8bca149347e4aa1a3f1fafa334d1153548d65516935993a542c4fa4ea5a29a31ac6328a88ac95491746d93b2ab4d34938da9304aeb34d8ac7c4b88f4651f11f95ace8b9fc6d93cb52ab505252a9196a6a142268f2bc8e32d1f43ea3f25466b21f49d49642d5)
(k 8 18 0x4b42767fa4ab57748cb3294d2499428c91950d2524d2a25aa2a774974c556713693a562d91e24d2d5249d1279da92968b6585213fab64a11e1a4f2ad4b4a128626ca1afa54afba5378a8a49fc9b0954dcfee953c25b274a80b5afb0349545553fcb53f74a6f154442f327277062c48a93a14a7d1495e4714a8f28f96c9eb290c952f1747c4e94f26e5a4fd254664227436cfa2ea835d0a4c9c59a66aaad35916d2a90cb52e127c0a42b48d23ea4a80a7480a4b5d01aaab5960c9148542928911762e875a4aab594acb50f07))
(br 147
(br 128
(k 0 0 0x0)
(br 82
(k 7 14 0x56a8c4d2562e8f8fa50a329704b5455762f498a813493bdced171a64a9aafd2f3a422f2d4d4aca5a91a769acdd2d45ece7493b154be92274a2d657d4bd2aae96aceaf409b592beac97f675467697cb4d58cac257cbf08750eb25fb3a9fcec5be5a3e97eafafa4e8d25e81c65aa0973585495e6bf6f50c4b59dbf97f3bacc5e4aa7)
(br 72
(k 8 18 0xb535447a3e3aaf2a297a95a4849810a631ed1f3fa556e45a5e59ad6325fcb46757a268606f35960d4348d41d6cb447d424d85ab2359428a79d9438bd3545031ad50a4da9637a3ebd4a8950bd2f4feb548cbb4a966279465f90eb712f48cbb8de9d50926a78c81ad4a8d3499693aa2926bea5ea72351f74c54ed0a72fc951eced9d97a4548d2751f2cc2569b474b46450a095428d3592cca32fd652351f8a9ab5f15f50c8f8a8676bf154a8fabd5b849ad4853b4bd28612b152f566418951a4ed1f425b154aa142756ebd4797f598bc950d)
(br 67
(br 162
(k 6 14 0x14d119af9262dca72fc6912aa1a49d29d2323e88f9289559d5f5052acec646553d612b2a7c954e97af4ed27692a5622d5f1e48d1f535c1a5e478c6589db0d)
(k 8 16 0x43423cbb8bc953541ce921a8ba829a8ac8ab193a5178a833d26349765ee5453d375397e8fd664a12b0d45d35116429d25685fd262e4d5772b4e94bd0d53c54434b35fa3e42a2a5e85e95a4e88e8f2fd1facc946e6ad5c9aa1a769b48a9aa5e9da86856a4a86c54bb214d50a756a4a839da5fa1b9534935355251aa791aa9aa4a6798cfa41c1d8be0df151f5074aadcad12a329aa9aa4aa73bc41d6547d3b929dab09e4bf0bd9291a29d2a74aeeb215d8ca2ebc9d256cb5352be748825685f91653a849b32a744594e8ba54e9034ced4e459e6ada4c5425f4f5fc34edc09fc1948b23453c650d3a42767994123cd2a7a4a3e67ab62a17a4dd3a3c91756a966917a8f96645d5b59929aaa3))
(k 8 19 0x107434839de4bd251a4e90af9ed174a9d2bd5399e7f2dc3a4935e9fc4925c8b2ca54651267915a929a424e4a74a6a7d53a3e47a0e7783d8fa2aa5403f58a9642c94fa32a5e731a4bd5bad42562a6791645c8b5094e6a915195251178aa4ab733c8f5e845c8fa4c548ac345b99ea385a95a4ee0e2f2541cd2a3091abe9545e9245ca1af28ad64ed2c54b92a5e74857d2a74af45ea468aade321172857a474bc8b25c6f18c7924ced2c61b45)))))
(k 8 21 0x9532c7d2844aa5a1435ea54b1aaac209d0ed664aa723231a9546a024e8162a98b9b72d929e6bf0aca931508da18c23ec949d24296a4a5890e99bbe2e21cbb45c93838a393c7d1fd2f3bc13d462d8fe379df1725d9e2b4910a68967f8bd0d1913a5e8e2102498e25549734c5d5a8c89713d6f4fd3741d5f4bd2a590cac8559b7af230b0616ddea18fe4bc5e4a88a327d3a4a3a7e8b9de4bc354e29ca350c5fe874958416fc596e9e3fa464bd654e4782bb4f5392a51d648fa1b2e54c943f8a743a7e8b927073a4db47c10eb39d26f4649ba7ea7234a91531736e2a57d191f51725a8b93aa936e4abf52cecb7)))))
(br 138
(br 147
(br 115
(k 8 13 0x17aa123ce929ea0af60a6de4ff2b24c7b5aa5437926a281cd1ea510e47922a147ca99d92547c379fcf655e9250ab4a923d1f5149145afc928de5351d9996a12a2d51e4b9daf647c6f3cc4896b3b21cf6276959225a9251bcb553e96953997f23ea791e3acaca92dd574b82b526509224752c56aa516b311f998de928e611e7f5a91f2cd911024a8fec89cc5069a19c8192d94b54a92e5090e494a52563e7496a3a4ad2851f3f8ee761651f3ccad2ccbf4942fcb250d6c294c2798b33796a54cecf614d25dbca6aae5fd8c97a7e5fa928fd4cf309e47a6e5fa3e79decc4a7e2cd535ecbf2d6df5b0b5c4a7e5fa3a97d2d16a311755d4a4895214a54c7d7e7483a52e852f566085a69d25d0a3a6af51d5085f966548fe8b0b242967170555987e3f8a9dc5798fc952abb)
(br 139
(br 146
(k 8 14 0xabcf45f7235795ac759575534fd455c495ac64f49d62d45b885692b2b15929656ad90a732f6f2aed24cea7a17950d5650d7777ab9592354d4f543a48b323d2150cb75e869514a525ca6ab3432d45facc20c972aeaea493daca3e7741256ada9aae84aa44b512f269365196aa5b88a316438a148bac84aa44bf16a4db465fa77595985293666d5b5184da3d2b1bc8558d227315a4a94e10a4ad64a54797f7bbccb50d)
(br 134
(k 0 0 0x0)
(k 8 16 0x9196aaf5f22c7328c87a6a86a7cac12a9128eeab18baa54ad05ff0da5bc966b795759ab96ac182b381d8a459f3225fca6aded2de57760591acd5cb560ebe1465a92aacaeb3b2b24a8acacf7f4788b2acbb2349da94915fc8e862d5364396e918feb1ab2abcb53f28d334b52e3b8e645926509464690ea795a52cadd3491464aca35296623c9b2ecc3292539a4134a73cc6f1d6ba914745d91e53af43f8c39cc7f5f89e429d24d91626cbb5145f917574ba95420d29b26631916bfa94834745285a909168e946bf30c798bd28d3661a668e95750ce94cd4a908529fc4f25ca33cc91a5aafa7e279494b4e93f93f51a6cd2a75694d2cca324628d7e8ea8a4b30c5f85e6b3572f6bea1cac429663797e48a2c478fe5f861a848f07350d7cbd48eee21d2f12c4ba44734750abb149afa5ea7a4617d2f4fcb756e8696a6d2b3d)))
(br 143
(k 8 15 0x15f2ac65234a0854d79afa9256aac95031bdaca56cee4aa52762f7414754fa18c2af8558828c91a8b20c9553eae08b49abf530ce3fcee4a87028d0e55c9461174ee10e771354274902055a449b28d65aec941348737a857a3a56a2672b23cbb07f28e56a0a4a21d3724aa6d7d1d504bd4fcf62ca9294d769107999c92a8cde06f1ee9a973cc791dd6a9b2564ccf348443244de2b8510fc4b53e9b2b21d253ccfe3b8a5829cac770eebe5d5db0d2ab7266928a3458c1a8d674d96acf)
(k 8 16 0x5f96e4aae25edfd8fbdd24559762f4bfa3c4f53853a756d2348b2557f19019ca926e67735396e9695d4f4bd17a55a9e332f0a4a1d3a5e8bd4a8e20bd1177f13d56549c3c76ee8f25e524a13833b564bdbb855cbc5ea1d367f538ab09da9cabbba94464ad5392aa7a7aa0a1d7f43099cacbb26c29e4d968ca3c8eec324d2a91861a5449a6d6a284952745f53d2d24cb98e25694628493bda2c1599ea9451ab49524e922b418cd2b596a6c08148d254396ae6a2857e92b9a5e55cef3d528a14eaec0c77996a921769d0bda0eb35f5bc6f3f8e6a59e8a6a559d545454f450922a50a51ccee50a76333b53bcd01494cf))))
(br 139
(br 122
(k 7 14 0x2573325c4ce56a72fca324a1cc875194ebb17655d2f23d3b191a6c7ce95189b955ada2d465294eab91e5aa933b4acbb3fd44b332c5e54d3aaa24790a21ca51d55147d2a4fd5523ccb4bc256b2aaccc9a23f3f2a6caccca332d5a1d5512ed1f25e998e69ba8d7aa9)
(br 97
(k 8 15 0x9e4dcf4594aa5652a92a8a8647aec52496a773f2955a5d88f091d0d332cd3f9d96d3713f55cba773a52a7f02ee7aa14e9434b5253a4af8aaa4a6e74caca191e2154229a57cbccf5632752d2ed651d8faed2ab722c32d434d834cf5434e91e3a95226c9120c2675f9ea95d2928b74cc7f0fe99a3ebb25a3a9424789dcfd572ec5b3a4c626c4d976850bba18a65b9365b3fd4c3a4fea281fc9bac9d35f5465a23cbb4e4a18e9dd11133514a15497618d6e65848a8abdcfd334d85b4fc9da6c16c9a3c8ae2891e2c8babb3fcf52a97)
(k 8 15 0x274bd27a5ea9258e869ba544cd434feb2ad16b99a5ea1895524a71fc3fade9f9bc8351b3c4353a5a81754690a7aa68a8a8d3dca9a41fd4699a9246a7b595689ed448fa6e86dec67d0d2a97286a884790e4b936a1aa85e9648f0a1a5cbf2e91a5c6bea19e93a11e8d2f44ed7c5ed0e4a55c4285632c94bb32d330cb5653d8f997254dd2e47a6c47d06a497a55d494fd5b511965584b8fead274bd55d4650891aa28fcf4a495592d74bd5dd0e76a52dc9793628d5b2764ed36a7a1a6e4bca8c7d4f4857b4fd3705df063e9d85dcec4baa2c090e14c7f23434a85bd0c4ae5e2148d5fd5b26e8656d65421435fad65bace968256b2c8d7c47ebe5b97e50ce456afeb38c8a54ad5fd0d47630b78f85f936aca56873fa49394ec8f95150d5bb9a933f16eb98aca5c958fa77339ec74e9)))
(br 143
(br 97
(k 8 16 0xa6a3247a4b3303ceb296aa69da0d2552952151a69e6b54653d2a52a54ca6abe92d2d5a7f054eb2a7d2c871ec6051dc7cac257af4cc7b4dce716c0b6b512d39c593d8ed2e9b3f4a9d2274b50fe3daae9994b05d4dd4fa6cfc874ae7a1fc5710c9faae43a3a7b0ecab8f65ba9a552ea6ab242b022a9223c8ca79a3a3b8a9d653d3d8b2a3aa7d4c774383fa973d4844f6d673a473f504f32662f34d504ff530551feb28e9ea772ea5576b7)
(k 8 16 0x4cece9713fa087721c1ed2a3b9269792a94672d4aaa9222ca34cd3a42853e9a5ea6c815aa7a5d90e0b55e90f5599add3b4a95a52c745488cccd6652a4a5a85aa54a112a489e6975b82fd22494f33fa9445a84b32a41eca63a6325984392b3d54d53335d8174b5a9cfcafccc5ae66a988ccccf3c592c832545d5ec6f1c481b58fe5694d4e519272a6aaa7f1bd379996b63054a32a12ccad20cbb99ada92a1c20cde26692aba4a96b5f3f81be9b418c8ad54ced46f5))
(k 7 17 0x4b82b4fec39fa9ee704f5a32eca11224096a4a95aa7af9fdce5bccd432fc5f8bb2ac4722d0d274ad26d4e5acbc9ea924f52a4f586255012b44944332cdb2eeaea581dcc6559268f1ee769ba9ea1c951d0915da5e142631ecfea79fa957e10e3faed2f0a14a90e3fb0cab8fe52d3f56a8a5ea2cc491e4aa5e9da7ea7ccc3994e6193d52c7330cf34b9253a576b71574bd7a619d25fc65cf23))))
(k 8 18 0x17a56a7a12f3f104bd4f4bb3be4b1703a9f45ba5e55a764a918706476555e7a09517c6f142a75a57a56cf44f5265353d9d97a4f455d5d8f2ecb08fa5d93aac922bd1de25c8254a9cfa5f90e2acbb0b5559469b7693aa6a7a5ea451e59ceed3258bada74965514b29f4247433ce8ab2a9ca6b3a29caeab29b5844d15d9e9f4915ec944f5234990a50a7e8fa5e5db54bf8cc9d0123e9389b9573a63256ad4464b750d1f8c8feb79568f96f57119aeafaa6c9d2e127274b55b252ee2e88a0217b143334d9b621c752aeb222eb290e9bb1a5c53c47d4f23e5b594aa02bb09347e4a3365dd05239ea03276a9dac313709528687552ec2b4bd9fa765d81f56ebd50c974ed2b3d49d2d8ba031d)))
(br 93
(br 127
(k 0 0 0x0)
(br 138
(br 139
(br 122
(k 6 11 0x27d272442f6718f96626d2748a8c2550e25525554a14f8de9f8f236b2d4ecbf9dabe4d94296d5527495471b266cb)
(br 146
(k 8 14 0x66ccb0e2659464789d1a5112447137a5c4bd225a8f21225ac8d0a90a229fa497eb693a9ea825ea22a18439c49b96afd2d48a926284da5cbfa0a8ca717e5498b119da9426e5a4e90a88ae4b70c52d49d025b1fabac6bda06b2a2ade8223e4dd24895ba7591214a513dc886a548a4d0d2d2b29fc7d6e3584ea3e96add1e952e5222874f4fd4129e9f98b3b12e5ba763156d27ec71f90b0c23e568da7e4f5494bc47ceed225a851348d1e49b17e42a942549d2935f0a72152a4eb464dcb51e91b897a27b570aca56ea5cac659cee4225f432cd3f57c1fd3fbf922972fc55d8ab70aceaca7cb58b486a65e89693a5e8dcbf8d92f10f7f30d3f9da3e8327)
(br 158
(k 8 16 0x16e911364289b2724894e3991ec35ba751108b65a9454541939169c8a490a8fadd4327d3b23d369199613e7111f4ccdb112754a55d2350d391e586c52225452f4cd2d4e4bda5b1152a7e4796e27e4eaf6b488aa331e489518f942a4ade3a54481244a321423d434294e23d4348936b748e4e4fc9fad2a8d357561d7b48c794e52d23e48a5c5b40a42508da3f8ee418f29c85b1fc7720d0b5761a5427d3a9fa5a4289508e852445069a42a768630e6d037decda972fe22b9)
(br 164
(k 8 17 0x59d0f43314b5284a1a54a8922509275a4b95445a51ebfd0d2a2a2872be8eacea7a7691936954fa144e850cde29b598fa729d4390a5a8811c49389d1fcab26d1dc0a0471aca7287629422474359c4d9274b522c3943b3c75410a1c752d0fe7749ebebcd3523409334fd8749d234b522a08f21754d506eac34aadd1114d4b9562951d2e45fe769595699a4e47da424f9bbfd0686272b492d59d398ed8cb944551505574fe3e4b5452722d72b26e371d49d3fafa8c283432547f23546439966293911d9cd7d3f555414b51b286cb2754abf)
(k 8 16 0xa6a9ea291b1b32c710cb4a93b1f02fcdb4d4aabaa88afa8d3a8ed0c8f8e25092154471a1a7e96a236d01425c946a8e04bdbcd3539afa2212a5c94779c0aaea2a725fa842148fa8a725fa42b6c8d110bdce8a34ce9a2e70a65d068613ac34bd1d5b471294b9445218fb1461a2225e8da15770b796b0d3b28ca54452a16e8d91a9d946952f4a5445422374d32c4cebe88a1572644b1a7ec35046194a5ea9e90ce4bf14d5b97e4dc74a5b1afea7b0f2f55ccb0c55453e88ae63e1231d294bf30c5b98121cc355d3bad92e529965fb145194a4796ebe81425ad67029da8290d358628d9d26c2c69f9256e12e9126d471f14240a36c3a7605548902b746c970fe4f91ea3c8a163a9518b5fa3618a4a93b4b90e539b4912fca55191f4851142ae68755)))))
(br 143
(br 91
(br 97
(k 8 15 0x893c9022892e7aa4212d4fc5a891b5d254ad4a10ba8e921104b527a6d09a8ea7a3ca052e2db214f942c51224093953525a58c54646b2867a3164206931b1e36a428923c28902c543a7449d4ba9a72c7a36123253d53946c25a9192b1e9cd66e20a11f9eb2d27212eae8da4e9d2ae3c8abac691505275a64a9ccf496a3aa894347712a0868cbb4131a44f55b56354e4a9cd2ebe142738a32d4d5217993f39d71286a9a66b1ae254522a09cf3d2569398a9ea86b1ad25a5551dd3f4b43d256b1a86b4d45020b7572be96ad33350846d272d377318f69731e832741df1ed181f46d69546562a32b43d7d23592c6998b6ab29d4b9072125a36a3a99a7a92a4212d3fa7f5967d1d142f54f71ea0827b2b49533c8a835f93d2e9a95)
(k 8 16 0x7115431274f320479c84464e9494909a53a6f2825dd1912e8cd4e42b5136534a9c958a7496d52490c953a8714c4a8b8cb5773cc6328c7baf9569091e9d242bd2342aca323d3a9691a53928449dc8116ca111b57e4a2aaf4de2432546442a82b695f929534853352c646bf1ba6a54112634bba56a91142b498a2c69f93b912c696a551199827ea5a5aa8d34bd4e52a915ac747494114b96a44bd928e9504a091b52d229528d6af5))
(k 8 20 0x14d2ad2b274bc8d12747a1ccb13ab93cc545468883f9663692293a1e9e141444f28da7e18d2f3b4b55728255a5a3190f272764aa514d1c525b189d13ab521d4646865abe872ae9e1224d97333444872228b0a3a8922b58e846e9a38ae48514c1be5e5f837d8cbf2433f518a326ece770a8a8c85444659bca12d54a4452546c8d1ac1b546b5275729721e7612e95224171afa549b48a432528443a3d869f23a969365a95916949ef295a6afecea155d0a6a550a912fd3328c18695a6a72a1266a59c6369eada0e29b2953328c952ba3697e912668ca9eae986a1748afded273a54d0af9e4e34125ab891b54d4b3cd7e914ce4ae7))
(br 147
(k 8 18 0x464a112a52843c6589174b953e46bb9460b31bce2a6c6496aaeaea8631ab3259d94d55d2d4ecb31466f97c6c15f5254fc0a4b2d1b5223c86d0ee910daa15280ba6923c6f96a45211b4b92956a245431232d19d4f0de14240a5a6f48ebe634848f4ebcc17b4948a55214bc4aa9d4f30e4637830e934327e5e8e319256b392b48d2a29c53a55418c8565235f4fd4192c6d1e053935232d1b414e9153d2596a74712924e85aa457953e5a95485d22563bb0c429d230c6f2d5252acf3408e3492f58a27446cde5257a4a91a9131485242748f32568ca7a79a3d2ac350adc495491234ecda488de4ea84c58d956bf1422d49128636598b392805d2f89a37966915ad253d4cd251425290e59a5b4f74b9d01)
(k 8 14 0x52a9c6f3d94679c6c5b1962e5018d98a798f34951d07f2249d285e62863665a7ea7528566ab1b5bcbcc309e9febe6287497e61a83574444aa4a74a223cca94596e6196b4b4b6db4f0c32d4914956e2dca12d5d33f91a02a89672a4e91868e93e5e94e26d4d2a49f2556a3a4e2aed44aaa96929255fa5614e9f1e6bfb39552fc53c648b494e99f87497e531d2b514674a9ebe910a730ebe629062be95958bd2fd5d2774d3a632a144636e7))))
(br 139
(br 122
(k 7 14 0x1377959d5f49d471d09f518fe7794f310b10ff511d54e4fa8cbf32e6276aa5251124a8b2aa98a5c9de2c6623f8a726cb927d25224fe4288292952588de4fcc49551ad428cb14697e5e9da2c45f96aad93e122732155b2d49f2c6bea348e624c533635513162345027d454db3aea2c448d46aa93a4a2a25493f6f152bf0b258d7e622be77dc5592ce77d441573fa8d12358de419df312c50b2d)
(br 146
(k 8 18 0x254b92fc51ab31d146aca820c34fa7ea7adc9723eea9d534548a92d539519aa136a341d1d4e9da90cecba93aafa721467f2551d2c4275863990e8f0c347411e3a4dd7c7e9fc18b527d22575592a54d6353928616a8f2cd434852e77da46292a3fb1b239d8489729d9622d49d316b35d3bc262b8d0e46c6a9abea4e262bf97fb0e0d71af9df451433bd2f21aba144f9065396e479626a9de28c1314fa8ebe54b2e53a94ed1de4f96eadabeb1a8a91b8a823494a95ba8b727c7123cef0951bc6b1e56a3894a4d08753ebe4d9a15aa16b2262b73be425fcb448ac224a464d94a504afa3aaadbd5b4c4b7a7e27d272dca1cc6bf83518526beaad15390b5da8f24e96f41474ab96a3ca73313bc2dd12778833bc76d7d2338a46b226e42bd)
(br 150
(k 8 17 0xb12fd2f3bc48a0e58ae22f32b41ea290a22508b53bd7355058b125397f1d566bea7aea2d4bd5b8b55d4ac9466f1625092a51a3cbf938246cf4f83d24428bd51877a34a34da4e5f9626194a16e5f94a28c51add0b5b3545a97a439aa6196f53ea25f826ad51e52d654f28b672fcd5af82c59d5b946b593d245a94a6aa9ccb44844a1417aa3c2a944d1d4d52c4bf3b4e2354551d545555270a751a9e4f9aab53bd7331)
(k 8 16 0x15f445212f4ad972a497e88c8ca0cac57c8d48d0a1b4bd2356e658b3a5e5c9975f485234f97f3110a9db54514b5554c54ee6293a425cbb42f4508e22e50aa6d2656254ef29c912952b13929cb513a5a94ea398af4b95191ea292a6289d2d585516c238b1a28a9d508c523ccab0ab4b1aa2add7a588a2b3e58e0c48b0b31091a8cad0b49afa762fb51534a1cec8f2844d4840a598a8689524612846a2498abd15f1bc835e92e5c8979d862ad24bcb1256a25cad545a4a16ab1d))))
(br 131
(k 8 12 0x276a29292298a965acecdb4849aa9643a6636922c3504b5a69254c54b274892d4b9ae8b92442d71924541a6abac390c7c1849fac92aa7a6236cb95a94d2a2aea629d244b517491c8586850952e54a5a9664d8b3ab2956182564661abe6353847d87674c4a74956e49492922b920d5529c9504d93e9e55c9b225212e4638fb0d0e16b5f2628529c24a872555552887484956196a296909b4b55c8872d521989353f2d)
(k 8 16 0x62a3f2f26627d2b18ebef54b50130d3f494b549cef1255f96a5e851ae4b70b761a83212a45c98630cb95fe427494ab51865c851ae4c3a6a5e74cb4bf2f63e13a968852f52d489733104acb572429373b77861cfc8f17c6d2fca922cbd13ba2afab28a6ad49d4285a923455ec945abb51f04896371929e66da5e7698611f26847a452a51a5eb736ce93bd6b2d9385193698916509628d3a49532c4697aa69da4ed333b6ea748510cb469464aababf2c5433a68a92a44446ea5e8e2429863688d314bd1b69a7685ea6abca9c952c46d4ccc3a2d849b314bf134b7214c322d112c4edaeaa43fa664a853662a74cd81254e91d3513b4da18699946749db511d331266a29464fac50a59c712fce914e74a4b3b22c518a3b3a3e42d34ed48cb5eb19)))))
(br 147
(br 103
(k 0 0 0x0)
(br 91
(br 72
(k 8 19 0xf3254645d214246a5d267e9697a46c974b4de2468da14fe97a5446e327a89d0b890a9fd349d2f5418c852d8d31b4d2db3a5d1fc2b4b58d318ca3797a322632da16931b2ad2a3c9a22925ec5ce725c9792a6192eaccb41343235739cc69fa2e7f1e46f0d1dc59129aa0d2cc65b1ed2a39c6e4a8f1564da360ee794492e7a9415b4f50c8df52daca42675715ec951d2562969d4b58658c5599d3352d2e7a80c69fde63292d66374d4ac7c12b20c9a1e8c4674b89d4d94e19d4b1e49d4a91ae9)
(k 7 15 0x46ca6c7d2528c733152f11246ba44d23d3a428ee41a2e499521452513a3ca4a2a26345e3681236a68a246c29b1fa8a4a5b40d2d2a0531df065b6571f45e4225a97255d2c32acd125e7a97a448c67485691297db44abd4a1b12bf9eb493a4a2494632f4225813169a0f3495694b23f5923d2f5164a413d682125a1af4464ada6afe7494b4dd4114db6cfe4b1f909a29b))
(k 8 16 0x51d0c2cd22b388f2953f51d2450cb3488d2629724d95a14b4151847a7eb1cee43253444b656a1a7e2148d29425647dfcc609a7f1a49519d669fa448ba4ba49295b25a568f325978478f646a44ad105d21d29ba4a3b9855b4bc8f2549da2e97a4a8151b9c4a9253442551b0ba4e88aa1a54c66f2da44934797211261144d14844bd1748493a6a1692ae48f5191b49491a5ec592fa093b6b53f606434316da19411a297d4569605215189eb923d5a4849d2345252134a5e4aae292a321ba6ca527609b2d5153b2754d348de4ec6f4991e9174a9cdb)))
(br 141
(k 8 18 0x2bea315a1a8c25c91ec326d370a511c5c99c2e54a4a95a28902a39b82b546b930d2f3b04b51d48aa285234adac85469295b0dd2172629855914b413a481519a2056a5f419da6ca5344b908f4a9525c98aa8b0c6893b544c542c62a4d7242a8d3e28268cecb9069aadc43f936b92f4de2b926a32448f294e953c5c1498ba6e954895f0c5a49128fd6447d17b490295618d6519a2b70afba4a912d5152a9c912a4add22565174dc2b3698fa54ae8c252ba4a491eac85e657694dd492048d4aadc0de4eeaa5d4dc899792aa494945dd2a70594da3e479524f8a72c7172f28faab3b14e4a9cc8f40a8ea2e7404cf)
(br 81
(k 7 15 0x1513091eab84228a4240957474ab951a6b3a90a4b6306d568ee4fd375469b3b5cc7c908309a29fa3e6291e999be7634497529d242c8b3a49b282929563595b434ad254b4fe15a9690a394da169714a10210d0c4ee42a89a2ad13a68c94fe24228d35251858a9f5cc5ccf16e4952f2dc9ba9351309525441b557a8c5ccf604b740a02f5)
(br 75
(k 7 14 0x4842b48d254b3958e952d4122e4640b9c7a96e30c8d2e48eab499aaeb7ac8a2963abc94b790bd48b2ad43294b94fc4b525619ea91485d31742c7a93e8c94a5c83ba45532748d2e47aab4c8d354b544a5d2522235ea4fc9d45d535a427481b4a7e96d2d86b74a93f16d5658a10b5352d2a2da95a9912b4d3434a764ac32e6423d4b19ea9f9511b48b5b53f3d65ac3295d31f36ccf)
(k 8 24 0xe726d2b13b5255a7a9d223aad3a56f1740455d862e48d56a6e52a3a0a4a324aa3a749ac4a9072b16c96a44831e5492b441aca3b4b8fb0cab5144b1cd2f5b94e159619215c8b95391e8eab42bf2b48586b72b2e98b892a3ce927d01738485867391f251374ee4216d90ab2b95fe2e468b948543538c37391ead42ce905363e953a52f0d72b56dea90a2e242306631534a95ba78f9ce9196d2b1218f91e7b1230c65669a8ed2ce98f9ce8b9ad8655a16b736e7e7f02097240ab45d4dd868e84fcc54b5494958653ab495121495865394a4aa3e2e6da167984698aad3a42058b331223cd8640d2cdb73a2ccf))))))))))))
(br 119
(br 129
(br 122
(k 0 0 0x0)
(br 132
(k 8 13 0x26e639668fa5694cc410eab3dabe30b4525421d353dabf5550a1a2965894b2c53753484870b1484ce2c58e234b14394f3b099506ca50a569aa8b2f33e631b2ca11a87aa8874bcfa90a1a9a810f213add53115d4388b5527d0d242948a7d2c9faaa1b3550b04b4acd2b49c599c4974a942609274d51d1f5626795f4353b46c5aa8a67a9a2354d1ee77611f642534829bc8449d7d532f5274741263d9ceea8fca428729486ea49a9aa2d844ba7649c365ead)
(br 142
(br 152
(k 8 15 0x26abb112a7aaab326cc71632513526d7626ac296369485662ec2ad3558a524da5eb3224286d2388ab50d2f48c9d31d29a48c1dbd534be6abf929ba852fd21a4b0aaea6a5aade869218d863a1aa722ca12d4b3978c724b5913392afc8d93546dad5758e5a8594ca7d2d61a94cbed256525284b55743e92b2855d5d96a13d664e8c72cc8b2ed3526d7f2faa9ba9907ba849b2c51b4285fd4e4a21d25214b11429290a589dc21eb29290a97a24ac90a31d1b4a65e58a6ca9ad60fb6b54e7e978735453539676bfb48874fd474ed7f5ac774ad571424b90e2651b4d9672f0e25093a92afeaab7)
(br 110
(k 4 8 0x56aaa97a1c7929d5901e692b15555a40afccf)
(br 134
(k 5 8 0x15a2e93b9192d257546d5912f46cb732b428704c9956e5aa5f3b46e52a4b126560d5a918f721)
(br 146
(br 160
(k 8 14 0x35452455244a9205234d90a0a91fd7c839365d9852a4409aa639776959cecfab14a427691a1542589022569fd7cbb2a44fd4240ca45098e6a96254b3240cecfabf0ab46e7e3551b142162b3acc9742aaed64fd1b185429126141c9f9dc5b8b3aae7e63a0ea7a3769af9076146a95a54b0abf08961507b39845557f27306a4a0e52433aeaa11aac1aeaa28f3795f8df31cb75bcb335732cdb16d0b0ab78df55cfd29b3da6762eac1ddcc737c568caa4912409426fafcb4d9e468724659aa6c1a52cd)
(br 168
(k 8 15 0x5bafc1764dca4b3bba0e9fcbc5d8b72b53609b97ddcab2448759aa6958b32b4bf15ab9a523ba368759e7e1264f96f2f54d1b2fd3f21e0f5f0992aea628aa1998b14cd4959a0e1f4b382fcbaa11654f10a3cab556879f885116838f622cc71ecd559a1c2fcb7b5881459765ad4535440ca5667d4a4ad2dc87355552fd66a98f61aa870fa42ca52e9b97da463829d36c71aabdace5e55831cb3af9f42b53f0abb59236946d666f94e3ba1c9b5894f20f2b2a577053d156731ed68754cb3a569b5fc8ccd)
(k 7 15 0x66a875928aaab82b4a05992d228a8da879140ab2bcb622c8b719b692c6b499a94859ad291d8c9da2e469254a6aa1123afe45024eae6b4a6a0fab3ac95a83b0ad08b248c9f9aabe9164ecec59aae959769fa0f5f0ca538f6919665da6cab33431f16be93a3da1e6aade0b3afe468a938c725ccd166853546ab633fb4a1e92b1)))
(br 164
(k 8 14 0x37cd51666fcbccd0d5ca956a2afc63a5e0ca3eaaf455bcb56152b5ba1f210b32dc79574b56a99a7ea6b411aa2ccc757d291cd264c92ebf28891a1497a8632a463dd1642a0891a7431e4659d144e966d5588918de512dd5f24d2f51d5759ab662e46c2c854112e8f96653956b137d36514ab195674d4d51fa83a8691acea293a8b31d472cca7979445fad341145919232ce5ec2a872113a91865a28e29a859d14c797a86275aab143ab45d8bf27c2fcb13393ab7a1a462152902fc8a932cd5a5dd165e3dc9d1cabf2763dacdaa13ad503d5743196e85246afa760ebf2ecab4842fd8948e8a16e9193b5fd45ab2f4d8428c2b34fc8905bd15295682cd5b45429ca4ccbc2756e3290a7293e3d9062a3695053f1ed66d54399aa1)
(k 7 13 0xb3a1c85072a29ca6b692866a9365a94324e58b550f4118e5985f91cc72a4b31650e3e82a92cd518c772ac2aaba870a94d50e3288a2c8fa51388459669d92655afe823084a6ba9aadd4f1aab306d599ad230a94fc9d565aa46a1c1165e59a7e91936812dc9f21c595746f4fdaa36afd4355))))))
(br 102
(k 6 12 0x355672948410a5ac85129fa47492ec089639769f97e93a9a0e4f8b29b4fd212744d9ed072be948ce9faccbb5b8c72d65e93f4141cdf4a64725)
(br 126
(k 0 0 0x0)
(br 127
(k 0 0 0x0)
(br 77
(br 152
(br 146
(k 8 16 0x16916fcbb0b4b1631f243370f65b9624f8b727c276b258aac448e683264f25897a4aa724fd2e37532fc1329521d412c5562b258da66e5dc3592aab2f4872dcb12ce961ed1b2c5372ed6590cec94a8a63969514bd5b983264264ca39aae4e8af3749d4d90cbc15c53b0ab7a66559ed414a81f4793d8c66090f6747d6f506969784392b6912c5a6ab2f5996215c7927c8b137b49566393a94a82a9967bfa1442a5e4cb062149d2ad83a4b057f23)
(k 8 15 0x3ea9a42b0427f1aaecbc4d4ca2a90aa6b263c8fb235142ce4fa1eaa42a8a1cc9f18f23a5849eeea9aceb4d565e2467b215354bc4caccbb4ac6c29b1b2d4b19d93e46cc12d65e2ef3b51c55a36b51595b6de97cd497adeb0a8f455b8596c2a29574746c5b9766390b355f56d5251ab2cec9aa8ab2ac29d8ae2ef351776559d332f49e6e2ac1947d4de72a6844d866a9789a3c96ac15140f6318ae97a9cab63c6e4721))
(br 157
(br 146
(k 8 19 0x49b1c9741cb121c304b2ac97a58a924badc2ac876393291a0e6b16e53a4e9bade4a9072c7413c92341c6b1fc9729cbf3eadaa295693a4741cbab25dde4bfa461960e1152f41c4e5075fe967b6397641d235a54d57cbb1766917749ca0d357f90a536d243452c8485694a696a0a467b1e52f41c54cc76092638a524c96983afc58a0e9b92ea08c15357f90adc2dd82bb3ed9c2750e379564991b15699a0e49e5d295b976a1059b095a48e82177a590f1b355754bd8241d6e2856d56575514ab5f97755085499824e435a5e5da66bab049528aac9aa97d8541aa96755cd52fca4abe83d052f94962b3)
(k 7 13 0xaa95a8d9665bc1c6aa6a2a9223e91b5d6aaa2a972316e558f69ca9aa796657d23c0ada9bacc634a52b25e3da465890a4de8aa1b08429563c91ac12d54519560ab659a9ab70652654d97a844bc7bb395b5356e4a4afa6f2f53566ada4c8579))
(k 6 10 0xf697a1c46d594beaa95acc1eaa42a6aa2adabf2ec51539534b547ca1a4c85790aca54c155a0e5f97617b5fc1d455ce5f25)))
(k 8 16 0xb0acc3cadd2f10f2350c952967ba56166a5a354154d6e4ae352354410e6d1171a5992f21d422cd2b614aeaaa2c6c4ed6e5990a50a52166a7d2c48d5329cca3bd4420c9959da66a21ca592d7a0638ca8dc8d3b20d6610c8955a152b2543403dc6d2aab24c53a76bb929ee97a4683a1a091c6e5ecf2150712543676bf0a6daeaaaca6a123b396748523b5ab58e554242b49ed5ac70a1ab6428690d92afe768da0c20e361ec975552346d5a26292a87215faad0f27))))))))
(br 133
(br 114
(k 5 10 0x116994644b532bb27cb741c4852683abcc31ed23)
(br 99
(br 144
(k 8 16 0x2ac276ad2a4af5babec32451b286c2aae9fa6626a8da72baa7f434cc998e9ed2505bd0d164ca3699861169b9abe85498b716e4c8932dd0b694d89916e8da7a30d6e3a2442c4a75648d928c28f03592abada676ad86637adcab61a24d70d71dd2d22e5e57a868d85be8735114552552d59d1b8ec8c57a3e5d85396257c949292a91061a542bc939c977251debe9d47857c942be961d47b558de2fa456e4e48d89358d239ca6c9cabc5d8829d4f64696e53a44890fa3b94e2673952d2346d5e9d4c84eedac1ac52b9da569792699b069b1ed1b35c9109ab2b4b5953658add232be5b91e6193b13639926b68498e76d244c3a1d7d0527230d134b92a4609149b075f48e36af42cc4dd)
(k 7 14 0x15e859895924c8948cd58ea7b5d3d49d8abc749b49a4624a612154b5789b2dc8525e3ca4c9ea969292aab1ba98aed2210749ced25126919bb1d3d553511ea4aaea3893a9b354af3d49e2250715657c8e9624c4c67aaf4291d3d5525dcb449925554b94b676919374953d4fd3b8e893244a926dea0a721559afcb51f13b97aa69e95396d54754744ccaf3c962a985872f5f47e972514b4f55ef598a0f39))
(k 7 14 0x9dac4954854315757d3baaa829bc74c69d355215854dd35a8a4ab489129d174dcb9474acb1eaf9c88509153836a0d5d14b39a6d1d5bcec3196931ea7d2d6e4d55f4962eaf90899b062b33962b0a9eace2453326e4a429e457d0abbc849c87f26572a590a4d94e2145b97c7f1069b9ed229596cc4dd)))
(br 105
(br 96
(br 80
(br 102
(k 3 3 0x46d2d4dd29)
(br 144
(k 7 9 0x23c7f1f4972a4bb12f2287d52e6294cd56125e989fa5da522c35d15c4fad694d2cb9aee8a46d2b5155698a3e6fd8527436ca650f647a5694966558c32769b94351d3739a9f2f276d691f8b9862577f30c8d97d16c275)
(k 8 16 0x5545969a4dabe96a82948b0ca55537d571f06553935515ce95936a7c6ca1ad6aea8a6f90a5553526d2b2164e0e6559d49f4c452d7ab9945aa9be652162e7a899d1442cc48bd549da6ea195230bd47aa8a3d57a7ed2c5fc8da28c68954527eaa7aabb598da1d0d05d9491f50d4b4ac7fa282f4a929ef72953c30e3e1529b969855b4ad94a146510eb597f53d378d9eca7082874acc33a8aea3d172f4372eccb45b0a6a5746d23c870ba4395d6155f50ccb6555e36b2ac6a1ad695a965e97643d1421cc2a2e9b4ae369bcd66215f4b9164797620aeb454cc6d31aaba6698a5293aba266bb1a4a71ec9f23c87a28da658684ed4b2f4a925e8b1f12e0daa798c6d4f4ddeb2f)))
(br 86
(k 8 16 0x2d46f1d4a95647d5150d2ba3aadeba96a548592048d2a50d3b92f3b2e6ae8b2868ea3ea8a2ac9b5ac7c4da824faf43d9662f875478b61ec6f4d8baca54545c29cb541a2e7330d4f2d527baabf3d083a2c367608fb0a6ea9ad5294344ad534d8d261a521ed5f47a967ed163e15fa2ab6b6a9aa9c7d277a8bd23ea6ad50d4a426fa186a569ea860629b30c978fa520cf5acfa9b2052927d7b4509754d5d17cc38fa4ef52ecbc8687b30c770d29392e3bc345a892208caa28a6d150d34d86764f56d45cab4358508fb0b5294a97458fc844295522c858ba3630c4d92e2ae364589aa6c8b25c9c92eab8bd56769087ed149c93932a9a7e84d91b41534974e4ab554863eb1)
(br 122
(k 7 13 0x14d4ed2f1ce7a46d0e408d2c73e89a458aea91ac153266e73b1ae5ea5902b32ec23c9e99b614e408b4f49f459d8d661cbe3e2634b4f4a93340ae969e99b355657d262ada3eb3cbc59d3120d2f43a6a66843aa498a0535574b59ecee36a7)
(br 134
(k 6 17 0x2aca923e0ca812a55523c8da1e76a708daaac0acaababa94a66939967a54a3e28a9a8d654a045d9175d8823d88abd21c711a51f23e8a9a9f48d97a429b)
(k 8 13 0x55ac553041c8af2a99dd2f09759936bd13654d5619ab14bd4e48459204597029088d2c7223f8f85da6c589458b90ea73b836a644ee8a8da5f65599563dd1722e0b029b5e9952d10e15745135555d51733487599531438ba6a8795d1b28a63a369a90f2f539d44b8e6338ca3d87f276ab4d90e0ab2ba1ccd47a149790e4f8ee588770bb2c5364f90e6546a5a4f4a5a7b2d2c4a5832a3655a6d6247dc410e39a5ea723d02488379571f21e97855a89f06d32acc438769e8d69b4289dcbd2137a8a42a5a47c1dcca21d029cced629b08725e7631cbd28a4798e6f21e5e13642ac49925c42a1e2eb30aa89a479be3e555214bd852368bcd4c79da5aa710e1ad1f17443a167a4ed1f9082ecb63f8db3b22d351dc8558aacfb31)))))
(br 141
(br 103
(k 8 14 0x27b555d4ea408f2908974858aa92340eaa91fc8d4d98a5593eb32ec3a8ca1b4a93e8a94d8a92ecc59083292e629843aaa50ea1041a08e29da4e1a4bd3c9422cc51497b0aa424c82408e28fad45992e4daf42f8da5490ea1978a92d48710ea12eaa691f1a545316c33b908a0a42a92052747c3990e4d93b43aae93a8a412048d26d5293262409663a92e4daf67a8f1451c68293a6a28279102bd2d67a499420d22048f5e8a29a49b24c9e5ad844ee8a628be399454d9261a49f25c3e93ebd3cd044b98a1369749cb327a865e1422a96b5728b1f314498a147d4124d362c34553d8134cee42ad)
(br 152
(br 66
(k 8 15 0x9b2cc5545c6f23c3eaf424a6645d4d21d6624cb345c1c4be9f10e739bd6a508691ec4527d7a950b8ceeca2557d51656a6b0613e55a4e508ae57d4c5352abe9433b8cac48f90e5e9355152eab9692d49751450d5ea616a4a922a2af51f28557558aba5cb533eb4936879d8a173d2c48936498f23e91e09717d2a479369f1bd765084fcd4bb114810498fa4d2ec97b2a55627a88f1bcbd0939bd268ba767397a5da545ea6d6a19c534992f49b45d2a46a7c4193239a2e6f0cb8255bb4a1d672f1ce8bced2f26cbb2d4b345c8f16ae725e9dad2c52cc9b4b96a938b573a2fc11d90e4a8731f487162358f64b956950993e90e8baccde13f193154b25e93aa6ab8aeaaf655f4b24bd172ccfa16681145334a89927d17628cc912a68caaeb4a2e2aebead385514c597d444d8f6578b34bc9b4b8353150e8bced7b3d)
(br 76
(k 8 12 0x1763f8f2369f55d2d41e502539ce63a6e2e9aacaa692673a84b52cca75792e7aa6a8d24e7693a1c57942bd2bd57244b516a57c7d3e16a4aa4eb8d355d738a71b473d555d0f5699dd2c615195966a4694353d515362e8f89aa34b525677210579664ba7c4a94e4d96a1b4b5aaa4c5a97ac0ababeb9ea613e652d495235535f4c58b94b2fa8d21c499765797a4392a7b14e4bb9e773d2b63f92e328da1949f5083e92a9323e4a92ec53d54e4d4794ec910924892e53d957621d690c69cd425ea3e954d45eb1566127b2a7ab4a6a5120cc516733a768fa2eabacd6b2f)
(k 8 14 0x27ce70d27392e59ced271ce1365d5367693a1c2c3652353757d359da9b211355052b5e8af29cb57386d2554d24437aace75793e599564b93648a82bda98bd29cb514e4d98e9321ce79dcf437a4ea69272453729c975d90e1bc87599ea242c29034d2ec39a733b5a83793e43a444993693ad41753e4b893509b57b2f0a69f57a9a8a6a6a7d0f2c5578af284a6ac418ab1142951e4c6174795ea7c2af3d314955e9426392726c911e4c757aaea64e41252abb31c9e942a593641a72af73855cc75996255976954dc585424d97a3c922469ea24361628f42ec97aa98a176b32ac5d92eb14f52a7a9c67618aa12525d91a6290e31676b3145a695d31676b13d42ecfa1e9222cd4d4f53b4d58526d2a7a8f549c62a6a8c9ea329b5423caf65e7b)))
(br 89
(br 157
(k 8 17 0xaf284690a73154da7a7a9518a9c94eb1334568b121453a567a5d51d5145aa55365390a479762f9620a91cd1e952c4bb162853ecf423cbb2c6a62c67b199799a6f0b6508ea6293225c9126c731bcc70b6a74a88b9fcc729c9758aac4a93d53e66668e65a5195542497695b381a52a6697757b4e33aecb14bc2df6b3384addd2f5d9fe6e11aad25430a9a5787e26a7b334e41f94597b1e13cb2b1ea91352b1f639ecb28999eca72169e4cccba86aa5bd3329d2f65c1fcf61a8e24ca6653d3d8a43d3310a1a72a97984a78c8c518a7b5843daf47113343cb12ac4aa1e99ace3e93ee637a167a87)
(k 8 13 0x97284a089e8e85ea7c9721536bbcdc0ca615088cdd4a15854b07d5ecf50a8731c8f8a74a9626389723cc717ca79e8a1464a70508dc975690ab131494a3e99a6a2b52e3991f539190bdb7a3e53cf533aba553f5330abaa8a1cc4daee47af67a0be3990b3d17a58d4e3255d1f0fc47d4f2852b290539cd2a4898a9915b39af53e284731364fcdd538ca7a4669e6283faf66e3988ca6d293147313639cf6ae6727a8cb1cf65856b4648f29e8c8338fa811069ca467abd07b4a8ea46a8a42a32a143cbc10a6510471c2885a795a58a4223a8548442a9aa2a84ab92ab797aadb08a1a84c525537aa89f21cad1813149f2099a43abcb11c42a7516044ad857a569623882f95e99dcc9f3346b2666faba167b17))
(br 75
(br 180
(k 8 16 0x25e43a1450a540d2b156956438a14ad54aa9622f51f1e4ab24c4f1f5552c55a439334dcbd242a5ab2bacecbca42b0cbc498f23595e909fa5385e9843124d5a7317a5692a4752942aae9ec5176ee3ca9a2b8de978853f5364c93e53885484455e45d2c55ab08bd2b4b145c4d89147c9b1b55656a152a2548517c992b42457a4994e289632f0b15792a63d4158495484b1558ad4990f3b62cf4948f24392a5449529e7af5)
(br 166
(k 7 13 0x1334ed3759545654548da23eb15c561505752852b5515a3eaab27595674d4852c42a95a428ad5896f47c6d29c7f4adde7617a63c9c853f65e5d52f25e9da6b5752ea71905edd46d3a90a6d31c7127cb121c73585214aa667ecf415b611b4c2aa8fa2553d5846d2a4e249d3321c7f51542f5)
(br 187
(k 8 18 0x30a9ca5e2bd29555392aec25884ed56978e63f9ec8d1c42c249a2a169ec503aa6485508a14e5352ad5547c8f161a2a158a49cac1353d8ea42cec2eaad1e47cc74852a272491f48d18491299ed170c2a287b27d2243af4311c45cca6a0a158a49cf4978ab4bca94790e588351353d9327527c85508b131c6d0753daa4ab29d2b1912a4f9422153929e6a2a5392ec5da9e76f53f4308aa8b9565392a5884b284b1249260c550924794f4932c68a18d30974ab1ea79254b13f85e92a7b39cab2c58e22e5d1f47924c26f5d62a8b61255352ff192ac5149f5792b3d909faad)
(k 7 14 0xabcf49325433a7d315459ea32bd07d4851d27e7a439621749094d8aaf0af2f51f5555ab3890b14af55d7c3151f29c9b5888fa44c74cd2a27d679ed4c5095a4aae24f66ae72ea31dea429fa15abd26eaba84fd0ea508669a9eabaaf5294f4b13d9fa9b093629ea8c86150a1f66464f5285353164e4645e8ea949fa49a844987b24ce67eb169f2f))))
(br 61
(br 173
(k 8 16 0x13993a544f1ad210a147919584549751e2790a1f58a589229ccf55e5731c579364a87d4657a2a57f61c9149c8550a1c284b14d9354a5812b42c4cd1db029f5798e39aee50d354664f5329e55ca6cdd4215717d2a56a4c8709b478d64399109b27ea4914e4fabd9e89b2ed57099569625d8bb47a4d1f2a6bfaeeaba4e43a8499aa663aae93af63224e56a3c93a3e9f21d8b2f1525e85b4ccc75685d952951ac871351ad0eaf335424f44a8314e5551f55235b1c579529143d36e7)
(k 8 16 0x505210c71cd274bc874cc64a91291f5525ebd42bcc2668ea63af25490a3889aa4297962655545798e4297a555527d8c8bd23ea97aa6c2a693aed215551f4f80946d49d268f19d2121c1369338a42c75483f90e63cec4dcf41fc859d9764fa5f19588bd49d4354cc75551f55a54bccf5675854f50d555dc47eab2731ea690833a4e934cd1f978aaa6d6747d4328b371692dc9c47d1e3ea66548aa5753626d2a58b1e765851f10571255cead0851951f8caaa50d294cd375551f52dce0bb4abd52f53c9ad56d25a4ad55c9b938abc655549ea6a1))
(k 7 13 0x25e9da3eaac64df3d4548cd4d52110e908cb3b14e3aa6a5acbe321068713ce26689aa92f4af5e5ea8f13e4847349824e739051e428e738a4d521ce288e738a3d4e27d561f562950ca12b5521545596c293855c9d3511e5593e9aa4f538c866a3c66abd692f5eaa1))))))
(br 111
(k 7 18 0x58a425049f8ca5ea135c8c96247d294852f508162af62c7c8743c2428cced538fa6a4393b33b533755d4730c4726c8797a84d7ad9ee7b4acad0464ba9cdde7614e58b147d2049b13e5e94249962ad97850a324d9565dd5b4b1429e9565698b3b8b9ee4bc5697aab29e5697)
(br 86
(br 103
(k 7 13 0x9dc9d411c4f33d0a0ced6aa2c843c8c2a0ce450879514f63d53513d695140dd523fa85361ed1f1429a8ca34926a2a3e3ca6e6612640b4a7328440aa5270f6971fdea399264d890dace7a286394e3896c835a93c28a373d8be338b6418612844ccc262a5c4091ea9b089b8e6b0d1529316425d0a2a6e423097a7a98a3892e0e6548aa5a91b7b0d2c5a09e6772f)
(br 89
(k 8 17 0x94967416a6bb9ce9f2a4638623395e558af2ad3e829cea5d0ca584bac51d5de7673ce4a5a0a9ba76a99211334da7cab4a8ae92e559fca5a148b5895313b5859319c752d5024595695184a59452ac9b25e769ba66b19c82b86f2d69f22d774a473259634b54d3b0feaba1c5c23d174a6c25a51f414b5a998e7387d18e9b35c8f97a30962509cf5350c8fa8e63ca51f55cb1466a673873d3d1947c8f4e59f999ae7bbd84f942a7a329b09b3f91e639ecd739ed60e65b0ecbd35c97066c191fa9957949bd3731ce72ae339ce19ce755e529b8f5639626b9eeb609b3fa671754d8114da9c644dc9a6baa6a2c7ce7121aea8aa1a3e7a9af29a58339fcb58d247962268c2c7026b1d1fc098a27a4147a8a1d45521545316526f119505854a4c25092a40b9e772f)
(br 75
(k 8 13 0x4ad1747d3b52d05276a5a0a712c42af2b4ecab249ce23aa0962ab39d8f5b0abc648f556a650a42284b14845553d3d9eac74ce763d49541473ce493296998f69f8f9294ec909424a9cc2c6ae4997a428b14eca6ab8bd344994b3497a3d94b5355b4d8284ba9b0936b9265299a760d28289e6111c332844d8fa7a984a9314959d9325e9ae7b4781fd7a611c495a4c54d3b53d8aa13989d93badb0aa7b9d212c42a4ea3d51947cc282a425881eaa93a9c47aa7a8c984b19d9ed8f2f)
(k 8 14 0x99d64855754b5ec9dc8499ab238a8abcac273a9739414a9a429eaaa17940b222094329486d20814a962b8a6a9e9cf334144f6e68c93baaa6a7aa0ac79cc9c9382630c9b9489f23c93987531d50513e479af292da6e50d4b4ec674dd27175416c250edb299089935c731195e9058fa6a7aa6c5e8c28f9528f63cbca98aaa596190a8a428f22a69eac2c0aaf7b56d4b3d65250d3b3d44d894d2e8e47aa654cb75717a579ea58cf49559cb162d4355676095408e258ced43416b6c71199da529aa9682c849ca9e9a9439e9ea9d93b4f473a779f52ca1aacce4e10aab4cce74bd334bd5748586429ae4864f5b2deb3b02aea425652193ced4361a8e73ace82a5e5552f39d571cf33ad92f59d219d9052577a5d1ea2ab5959d6f9da7a4cd452be96aece490a5e55d215152fa5a6616d4520aaa956a2d2d5b4cea673a7e3f4d))))
(br 151
(br 71
(br 89
(k 7 12 0x14e63a551f21cf50bbb0ad67a99e2793627b1950d0d43ccc8f8be1cd7637c651f4a47b4a9ce67d4ca298a349315047aa8a4da627b2d52127a633d235534641f473152a9484e6a72d9bd3707f6398a73a66549ecbb4a899b1ca9314cf16a5490a999ea67a6ca743cecf7)
(br 152
(k 7 13 0x764651f3d8b64da449333c3d5452e98a678933d4daa10a9a8485b28afd4d0d5157a9b89b594971bd0d9d9cabb0da2ec5b50916aba3e4a8fb5f0ca4a9b53551497416561b4ae87336a54bb25c8743490a1a45b1676729eaa717a4ca0a67c651f3d428a6ea6909164e4bd12a4d9331929b214367623e515149ea82a2afa9350e56b5)
(k 8 14 0x939a91ae335b3d424cc350a4e54d619ea6f5158521184f5214bd2840413790e5b538c249aa6333b1768ccdc5721d2750a3e7a9369ea32439ea952f49b514e55488cc9d3911993aecf731c24e7a8c90e585574cc876293672aa4c3ad9ed2b05d29e7612a62cb51f214f52f456e56459ea0a6c53d49b51676a937ad6072c64f55ea4e62a842849b5151925676a93da5c549163e96a2a50e2a5362d4539764dd84728daa11f4a9a98a71b4f5314bd0bb2e90ea1141484a6a91ea20ad676cf)))
(k 8 16 0x1ea951cd266b93749d214d4c75f536b5062c5c6749aca16a9b37aec94a6a2c90224d8e73a9c9ea327a86393e18ad52907349d26a7989b44c4fe4387347c1cd42419364292230ca53e63961545214643d5264f9191f4f54dd6d5212a7ba7c6b07f39a84835d9ec584c725635a4d29539ca4284855298cdca704885e9354a624f9762a57a42ca58a7a88ccdd613d5293144ad353957a7350a5c439ea11fa5cc4973d6fea1836a8505b486b90e26a54f59e8d71ae4d9766f1ce9d9764f94e6725c278d619ca745c915daae7392e7b9cea61420cebb47d2a7ba7d3b17a3153126a329e9ee879b84dc7d3b4c4a725a3d934875ad8e06527ec2a1019c92bb4f8494393bb4a965ea3e6b937859892d2c2c8dd4d79ea54912661ec5ea1d22c50a9d6d4ba7a7a4f50e459364c4914ce76f539652b3))
(k 8 14 0x11f52cf743d7154482a3e87a97193d451d5393a1e8fa767a855cf4f5244e243cc547cf5b093b54d8b5546b47c5d871549569552cf78cd6c45c4dd17a9a664fc653b3e9ea2448f55cab073416ae153611e47127d237762a5c26dce2048527cb54a89f2354b4ed53488e24ab1533414a1a9655ad657895aba673d177a5857ad53b55ea699c662e7bacc4de2e05aa062eb324e7b4a9ea5853ba5a564cd2b54c556a6b0b5abeaba6297b179e85596b534ad7b57c55c5e0b31))))))
(br 121
(br 135
(br 146
(k 8 14 0x15c971ec8724d6b1334ea5a9b50afc2f49d19d1f4da964cd3f54d711cc9152cbd4badd1b2524fe36a391e498a1165215ed2946d33266508a110a812ba5d474d947535531695644551ea694a84a6c848da7ea5a8f413dabc50a9e5ad5350cee6397148541094a8545b8a834f1214ea6ea4ab2949dd2149d434d3d96e4d8a48b24addc2bf12143915ed71bbd349b59430a5fa928159491b88409dd592f431a6c9550d4c12740d4e5aa4a969faca5f9534a53746d43414baec319764da52254a0a528515459184bd282b8a528112250856ea26cc725a9f8ca50936bb282aca969fa8b1baf9411849fa528d2523f9764ba8692484c752d1b2eca5a365d8bb26e82811769490e8da855eb3)
(br 144
(k 8 18 0x50d0c1498250d242051b5997e23d3b57d5f3d26e5dd375b9812ed3f4dd7759a544deeea08af235414782771b9eadaa6abc6b0d646d415353f14c6325d4b1ae7ac74dd1208d2cabd4948cbb4d89eced574b5494dc46d264a92e2253b28257db44b85318c67625273d639a418436abc8547a3566b50a4cfcaf24cbb5358e6092a4ea6e51c63d251b0d68dcdc31d4b26d6a57865236851fd3759cf6c62bcc10afb090a2cd8e5b93260d251b085638ee4dabd1228a465f9768d88f1fc57994a3aae57a3685599833d2545a96ea4967379dd944f5121275b52d3b11f608e64ba6d495b82ba6c93535415d8f622446e4648cafa933b49a8e695056604e4ae81bbaca9b2cc692d48724d4123ca1a7493936b28eea18e6598f611f474a434b12d1a97779ea255f45)
(br 150
(br 93
(k 7 15 0x25549129a7a86a13da8a5a93663824d2247a92c75996e4be042449914fa9a8a81524ea2cc9726d6a5093b18e239423bd3cb725d2b6104a4fb4f56589585365991497a2942b2969614a14a4206a694d250ac115e514b54b8c29451150ab2b054d154b52cd3626c7750859a8eafd3d2723cb52dc9b25d2b41)
(k 8 15 0x38a54d62092683ad454d374a4d524c352f542bf1364c93a48823c9d8f97a9b4dd494b982b7142205128d8a0a3d1b14440a24a1ada922252660860947a78eeaeae6b2913534a54285102268eea3b54f6103815841557a468f25088b4110215c8142b0536af1290fed5a791e21c54e7aa2a3c954d81ec872bc9b4de9e94941a2a044aa7a4492e58d2225cb1a8a912d6c2578812249551682c709a585419e92a9ba3eb618563a0f431aa5bd29bdaa631d292dd3c9b23d370916391e6a942408afd3d3741c7f4ad84a394720536594bd61431d1a409125ea534149cf6760a0e144d244c7272a0a56b6b78ae92b6128443d05274f15325d6118eab92f41baa8a0c2aba2e9357cf636b3))
(k 7 12 0x5349126ca12cd1f2dc505615c4c19d846984790c4973042469daa781b6a16924ec9f9774930456d734fd5d5788916566859edd42768d51c875784a93b59d754248b557126d3d46d5baba928f88903ea0536c15789d0ada369b6093aaf3d89d23e915244b93a8f94f27a8f8fa59a04b7103494db06a62e46d5e56d47c975768345))))
(k 7 15 0x4288fd1555579422145a4ff4f44a6250af2b0aaaaf96a5646e1ac130cb541d051395e9629d8414f52b1c491968b11c4812a3318c93b2f49317a9da5aa79ee46053a46a33b0852055f195a52b0a5a8698a45412754e4eca71cd3157cb60e5da3660a42c7))
(br 97
(br 135
(br 157
(k 8 17 0x19c4f2eebe3d91e9b95f213f46066a0e63398c450afcba5a254a92448a7b6a902439266fca4b4a824fc2ff834d90aea94842a3c9d154b2a9a93a8aa394ea104d5129190375b6ca471195827ed24a0842a0eb8de459525913f65258855d1ec1909075352a25a4aa9b4125ac2aeecb886578afa6c8426a26d0b21478cac1354578aba6aa2a3c656092a29daa8f9cb2944cf423c735054e4096a54a864a942f5059254d61acf62a67d2a68f1951f3d6725e4af13a4aa3c5d4b28f86147d8d4b4b53f5e4f55d4b16392a89a6839a3d814e46383b52533b0cfd2906b11e934cd0a39dd5667e8a911218a9cb501655e8f224a93092b611759a8af1333da1c8f29c4391e4f54ee24cc4391e33aa654d75598860a915a1c8f29d53b99ec4695ea9b021158d2a4c26bb0a860f19)
(br 149
(k 8 16 0x14231d6e4b56547c945097e24d6e54a3f2950c177baabf251d4893d692c188129ca107f2ee4a449ea1a48947c6d3d54e10a3693d424fa3e8224a8fa6c9f29ca284f53ca927e4aa122652c137d070f553a4a7e9615252531c7ec7d21125d394b9ca3ea18daafa436f0c1408e6639be4e4f50e663d252147cf50e2145164a6fa865283c8c253214b56e4a582839c4853048127c9d2fc16ec74d93e890715ba547ea4a949640da44ade824e9623d5827dbc8a2c95073f4f5a189d27cf513643a92afa7e99adcdf8f84b642308e26090258925224d52553a692d449d82304bb41c6d2556e2556a58a144e96a428923ca5a3896244824f414a90a4e9032d2c52192a4c46562398da4a96af54785657b5852941d3329d1e498c124ca71ed3337d273550e4f0f60f64fa3d21609cebb25a90a9273a529b93a18952cc9be839cd434d)
(br 145
(k 8 14 0xca8759c448ca7bd253914347bd49514229c89504816083f21d1e94c95071293f6c25956f4e53354ca2acf2992a0e3a9291424cd4543c9543a48fd494f5205530fd9e8875855392a9b3941d2111db098f490a6c954959d07b6b0329bd9ec2928fca5439e9fa253615092a7a8952fcf512b410bba3e539ce63e550f492932992d2c388f62167a328242a142a6b6154ca71425866aa2ca465a4945304a2a8f1f4b4e719929e9a60a74792c47139c8131ccc8f263a3d0f492debf8a4a3d455ace747f4ea586394eb5d8d6d5169b4110a296a2d24812a4a70d632a931f60ca64a9b)
(br 161
(k 7 17 0x1124ac85333f51d09f2849d2450ea49ce4a93a48aa64f8675ba8b69448895254f3d54560c944765a908f56084854949e8e875656939d3f2de73a6f4d54e4a4851d1450d65391e87145822f7394867e51533a6c96d67b0639833d5264221c63d7d4153545929fb4b1493d4a13d847b1ca71219ea4a7aade7e11e90c956152447a84f560aed07)
(k 8 17 0x8937cb7a4ca51d3d494a724888f4a58325464c0acb070a94a982a69622c48ca5a8e9ea2055392abc9547919355534746a9fa60b22b6ae6a495392ca54249507096c95811d539a3a831910796a9ab6ae6a4a3a5255392ca5663d5251854149d1d3d51941c815792a8f0a4a753f4391e41d273d51d08994945a4c955e6fa86d67b0579ecc759962488f24ea9a4a4af5b9ea524a4967255b52747d3d3d5826fd2c08fb9ca4b12934d92893c944957594a829aa84b73d582bb14992a525087b4e69a8c847a9294c9539599290535436d1ee52a28cb492dd394f4fd0d0ad2a149cb7536e68fa9296c95829b)))))
(br 122
(k 0 0 0x0)
(br 131
(k 8 16 0xa0c94ad3742a6822d632aea4a6095550e5a16a54a4cad2ac574cc56956928fb4911e44a5b293ccf425a94a32a723e7691aa237cbd311363d91e3489dd45314e9265a491548a0ced514ac9b2824793a48a628ca9caaaa292a325394398922ab96a555923e76ada664f9725593695a46a494204ac9f4993a84b95f84fb14b95a462973235467a4f547284389024293aa8a6caf2850eb9a460b2a15f973331365c9522ceaf96c8f2e4ab43cee32df)
(br 130
(k 7 16 0x11949937231394c4f7252d427723baa3e5aab44c5194de762c52358ca79593649c5bcf62f966a7a142c50a4eadf2b9284294e3bcbc8f55d372b727525751dd4549d595b54d49497cfcf72b093dd5399da5e2b7391dd2fa4c8d5a6ec848faae47cda4a5535146d31c508db272d42849155a96b195a28448d967e5ac7e76df)
(br 127
(k 3 6 0x852752d54531244c1)
(k 8 16 0x13b5aca0a5290cacf72aca79212c52f276567b47c6d0b6ac722276a395656ac63e2fe4a18b3b2ad2551d2d3de82978a1d847d4d415eb4d1d2db0a4e7bb14bf90c8c2e55a50955172b58f823ea4d8f074d55d2f4a5472831d08f21d75379573b959ee1bd4b31ca8aaa48962b905cdce72c9a96297559fc7c19536428a123d6747da79fa5260d75adc9ca08979948f53d679d8509732f9fccca3a4eaaa82949272c5759d8754848513a5cd3c328ea4e90b2752e9a8ea4a1dc831d4852a4bf2522fe9e5ca867f2b394f615eab4a49da3e4ed16b113a874858e579265f869474b15b521b092594ab442aea489292d67a0c5d968ea6ab6afa4f3b90a3c1ad164893a47840d549d2d63eae9cab92429497e5ca5e4bd3f25e9fa3f774cd0e15516475494a9a5a438b2ba216425497ea7d8529a392993a864719))))))
(br 93
(br 127
(k 0 0 0x0)
(br 135
(br 141
(br 140
(k 7 12 0x58449aa7795349b12e54d374f849d35ce2549b4ccaf036cfd4d484e68f5bd642dd2699966494599362b92a50a4ca6a7e4aadea74f1735655324c49aa6589cf799aa822ea4a9ce7b09528575cddccf69325d411363591e63ae2b09cf53a688f0955397354d4f639ed673b)
(k 8 15 0x14e4b86329f29a9a7d370f629c9790a6a94cec958af12a9aa82b8cb5459c82fa4caf4ee5225ac74d4974a49695e9f4dc0ca7b26c71639294ba4ec2b92dc4a535504fa1331d4fcc1535352ea4a9722dc9aaea7d49ca6a62e260cb44aa14992bca64991d2bcb959a9a60ca45c68a4aa3b218b8256eab3185ba98299b432d12659a825396e60ca54d0bbe46aeb294d25d2b219dcf46392e2ccc114e8d18455c9b53840a54a14bd4d374f94160d432834d48447a5c478864cc7d4daeec15b8b8ddc25a7d9caae50a86c11cc930a2d4c8d476ae908e229f2d9cace2f2526a9d936f5))
(k 8 15 0x12e4f88f58527534853f39d4312ea1848a93795ccd48524295594f51eb433dcec11da9a77752d565ad9eaa6ccc096d4f427b2654957d174869a0ae5327c50a4d3f39d2e27ca123c9b98e96a8e47a7eb339c534b3a4a5a2ea96e555349e8e9f9ce7b99c944a9ea8c8a1a9c9327699a864aa3e7e27e998fa389633b195338c848af4af2c64a8f3d450d8b4ce9e259434853324cf59da54f64d83c94c9d0911c4a66393b3b2c44ea5b333d4934badc2dc9f53e4a7a87d136b71ec9f3d449cf6a1318a9abe5388f485429aa7cb739e8626f212dd53565295154909aca521031db4ca4ea529ad24f6a14e4f59d805b66a9fb0a2ea2ca4c632a86a12920c72923d6550a5a31651692968e28f1dc6353d6f253d666c1))
(k 8 20 0x11904eced295b88f4e4854f637311315b982af534049d4c6996ac650cc636a192e578974cae428676264af276b1276a15c8579733b1720b958c9e769b97e5bccce516324d219d97e41d363292a3afd26c7289518545264b314f72a84a98d8609639ba4cb325c832a4952645d3065f2102364ec190ccd5345c1574bae6c3a2e334de66598a91524c8332dd3360cbd7a4a8f231cb71bd314844c9394cd753c8b790cdd271b4d81cc6319d6aa28e23082ad1f413c94550c6cbf16c775cc34f5)))
(br 89
(br 141
(br 127
(k 8 16 0x4c83dcc5411c672952049c90e978ca254555d5194bc9927cb51d4943a92b393da44ad25234a5a47c57a3e4c922968e33d9293f23f295d51d252a9a3e0b634e067a97aeb2d2b52aa90f63092291a3a988a946975465531fd2a4b56b2c298ca65e515512831d0606ca3fa565aa2cc41b52d1fca92ac7b4392a49539474ab23b431531bcb4a935a467a8513142955948ca4e5312364aa291f545622caaad3cc2aba14f4f26d334c68b2954e5ec1)
(br 135
(br 140
(br 157
(k 8 14 0x153137b8b4248aa75965d57614256ea54b0b61484be8b0a163e2e775498369c52130abad04b1479211954296a6a9845a9aab9cbd3447d774795f163755351f4ccc0a9ac8a4359b98b1175aca34d55345dd1e9f9422ea91c0d4ef22ef535355757c6a5a90a3d88fddea6b7aaf852c53912250a7247d33a9a4295b0cd430b41908e26a92124535c08b1197a6a96c2aa6a7adf4114f55d6e4996a55ca7adcc0ae6ab91f5342a46eb3d)
(k 8 15 0x35a3f4d4a456e5a5eae67b0279b50eab88239525a7a4c949675dc874cd1e9c9aa2cea7a1d5725ca7395073183953e2296247e826a98c8d5dc9a93e58e8292a529c941a7a7e935bd7c14e7bd8d1e3d94257abe83a9e2148f41d358f92e58aeaa08d69994e7ba0f633194f41d779486f17c9f09c7529c59cce63d3cf729ac09eea0892ca69e851365794d2f5412bd33b1abe8f4986d4b5332662ea4a9b41c5e561c0a82a686d57d3347d8c5ea9a6aa4aba96196d3d6f53))
(br 146
(k 8 16 0x5cd2657d7cc14b5712f42e663a99735de8a9fc8c318b792658d654547c5d1f044a7d655dc1f4812572b4daf8a6a4d3d55d6f5662e9f8f72108fba863126609424491e53abd6fa993d635655345d70ed3aef4f516468e85ba4d535957947d4562d6fc2afe5957947f866358d77143a9afe06324d128d26d535ff0ab0a3d3fafd04b9a3e53d455d4ab96ea7a828d5febe2e34f5362e9193f504287275947c5c5671277345d5e5d54d47d795c5734dd1447d3e3d91f5b98e2147b194a12dd277741c12771566e6a0d3ea729)
(br 158
(k 8 15 0x605592ea2eac2d4cbbc8d7a10a5ba24b9254cb95753d532170a5baef759dd042be2e548246abaa653f0a95bacee831d4d44752696a3ea2a6a23a934b4a6aca9c90a177b1dc54d53d3f44abe462ae96a542bd0a9ca9a9aa262e2c2194b58e8ea8917ba6a3c7b2dd1d104351d49521513419dc841ed4136a0ebaa3a535415857549860ddd9b10a9cc75358b8bbd14d5505755864623aab982aca6c9f47c31d6e91a3e1b4c12157541d1d4f85f3dc9749ddc3692a8e9ab4f14540a6a6aa8260abea623a9126ac0a5a8ed8454e8ac15045dea6144810d5572dd2a0d424e8224cf637a3a8544973753567729)
(k 7 12 0x13b14dafae2248f69dcb49a8a7a55715053596a8a8fce4a2a765b8b72bd3ba7942baca4615459daa69188f53d774de724ed232dc934add4a1cd42696347d593957747d065a4d4e58f8a2b7205235d47b9493b1ed2313bcb90eaf9caa9d3d1f31cb53f143535359194f4dd1f24e772129f2950d8507))))
(k 7 16 0xc0ced335352398a3a2326b5aab21020ce9513d273b5485aa473d579623e88710a3f90e34a673d27a21d4b4b64aaf282a890e2149da2e91cb4871a47d9e89f0d632a1d174f55f312c5825cc1c24d0e358d20f62dd048f475520a934a7f3b04d23d52928ca4591a44a6d31909392e6b298e871cdcb0d)))
(br 127
(k 0 0 0x0)
(br 122
(k 0 0 0x0)
(br 153
(k 8 18 0x1399d9caa1a4a568931a4954d9730d41c16f610851d5451ed1e8960a87492853b41e5a9c90720e4dc25a4d3dc1c9724c8750d84042d86ea728cac15151250d2652142968c1dc5b15b41424ae066a5489596d8677078c847ce52d5254d53d3f0a7b068ea9b1e2a9262b2b698f4754d5f2918231c9735a60adc5be2cc62bc5b56957d232bccac1948b3c8ca4a3e96a9a9495f53087c5a463db369691a57d1d1e9b0a11154925cc757a0e5b84b96e6326ea396f2941d834b92c3d05)
(k 8 16 0x9892f1ed5a48da59512f8ea630d3044a4ca29d29312a5ada65a2a8ea6a5a9a89ddd54b1954594a269228b395054d4d4bda9e9cca5631635151e135478eab1d84a5d15439094d5853b13b47dd652899e85eec260cee0e5854d2f56f54c51d5e43aeec5acf29474d70a9d85499ca82608c59cc5b3198b5ecc15265258d6d4e4734a52d62cafa529cade968b1a1c7b2bd2da3ded1e9b29a2f51f23f615bd659cac62054531e92b484bdfd4f5865228e8ba04a7ac32960d2d0792c3cf7)))))
(br 85
(br 145
(br 126
(k 8 16 0x7d58c642a4631e5623da0f3d16d1f562a13dc5893e7b902a894345044cf4bf284f75455e5e93d8fa5a2bd0705addd1f45e966a917354a158c6676b9252a5aea908ad9624fae6af4b53b9e9415560e4ecaf17ab9244a710a2c55e9b9522c4855053d2a5652f5225c9aa8f14b9ea9a1625f9ef8b31eaa2bcc7214bba8e6396242a965c6778b4deca6a9f43a8ca3dd213e9229fa8290ab69de2d294deee5950a17e5053b1cb6543e2e96589aaa18cc9c2c2a2aa6a8cd599574d59c8af5b5255052d5f9ee13938955938c236a1caf0da54a4e9c9f4b9151b2afca8a829ca7ef78c94349d474de431d)
(k 7 14 0x2c50e8b9254a60e908a167c6c183210a096e771b4d8e692a862b54130448a8254a3a56c434ed834397a2f52b1b7f83dc845ae4e3da766e8812c52156ce5258289e89505941cf6769b15d9da5b1d0914acc496a5225aaaa6e925783eadb518c8912c6632783b1c262c15789dae4912555515548cc44b53da09272d4c7a4898a548f52457a4e4a8c254922a12ee588ee39dcd3d4c55eb9a8a371d83a32f7))
(k 8 18 0x838ca3aa1a622734d5ad5b4c60a608a8ced57494c14b53183a42c71315356e13b51e5a1519da5a912d6831d8398290bdc3dea65091909cd4e2e90d35439da7e838a49434d1479fa2e29763a6c654327b079386f20cc758d432c423dee52642852930747e3afd2c69d849a724bcc63a6092d1ef1d4a414273574972e52b52def31464a8a8205798a0cae9ee9348a325688513d14c9542d4c215279e9522b8a94aa4d36c707da9952c1835953254b58249496cc5295098a5cabe0e27331264612b4712a4a108e9e4751fc611c4a94992147d8250a6cb98685b90e2eea0d0e5298d2c9ea3eb3a3a2f4a92749511f4892a3ea62274952447b504d685418a0a44992b4a72a422682b288e8f62e89a8342a4a9ca467a6b12d4a459214a93d8858ea1c2d92205394a7e1b9ac894297a95a1b1cb17f9fb1b))
(br 126
(k 0 0 0x0)
(br 135
(br 91
(k 8 16 0x4a5195dc2454194a3b533d458a52908bd5e4932c6e6274b1254a792b19a9a674d11f25465294ad4f165611aea6165212bca739c6b39857abebc9ea7d58438a421ec9f30a3d26999535053b5dc9f2c4f52e4af18e4f9ce5895358d214f53b39cce938f9534f52946579a9a3e7aac68ba3a6348447a3a9497235a2e998c6af85917a2cddd17a99cc2428f9e92a8f8acc7e327aa4eb6892329e88fc652d4e5295855ba99ea17a31a3c571ac359735b3994d496669725290a6611e5797a538fb534cd211657747e4ac1)
(k 8 16 0x1f672c5a3e712449983e94f530ae09927ddc57a9a674d08f1f45729d1f3d6a6252a0d4c8139e9a894852602d5324990b214e6ce24d334753b2c69dace8ea66b92a51f3d1674e57a2c90b2591b1cc1153399ce53a3e1fa6614d3739d3e9d8bd1212f4c29ea14791532d892a04ae33a3ca739c4853e5e902479eb5b498631cd334b8464e74994ea0a534d56d33141929724f91ebba32934ce9a119bbb1ca727eb753484f611729d35a9a673d117a9a6725609214a442890ab777479214a6cf3d3d45dcf59ca8250c9646af))
(br 99
(k 8 14 0x14b18f9994e834dc968b23e92212242cf4c698c8d3196e0cd68e9222bab61826ba993b1e5061674bcecaf4de66b71314dc5a952799e8b72a4814aa4c969ea5e92e99a726aa8291a8aa92dc91d2d534cc60a663a96e4a57a7acbc08671245525e96e595559ca54fa5551d494e712e1ab19556968e98c2dcbd4bccca94a4d617a5396e31ce4faae9820b75ecf4a5a54c196d4d3315e2bcfa173832f49512aa74ce5b2398bfd21242097ae69ea5c53ee627972333487f3b0afcbd3d4667698af6664f434a9e4c92a3ac8527232bd9185b88f3a92b4129d212428eadd319ca467908f98a42273375cd6e9d11da091e2748f90aa5270d)
(k 7 13 0x2ce9757cc7292965a8e244a7a97164739992258cc43c858cc448a2e3f9f4a12dcd653a2e3f8f250d464a96abc12fa98ae732da6658842cc42787d54c95295790eff48498aaa9ca8a05baf8b79988bcce668ba3f459cced694d5232be9ba6aa2812f65a2b1aa191cc65e9284cd23b2a9aa0985195254f68b3b47e430d))))))))))))
(br 117
(br 131
(br 104
(br 87
(k 8 16 0xbfcb4f54dc674c55e54329241cc62a8f8832b698a93955fcb32e9acab2654324e5b4b4a494afacca7e9aa9622f7d4a5652b5711655c5292ed762a048cdd86419dd49115b8af68fac29fa937f96cbc7e95a9693a049c1a2a19df4991d83324c4e95a269d6921323b8fac31ed7f25248932568fa55a4cbe2cb313f4948c0e4686b0ab22522fa2a911d49d294ba1318a9223ea86aaa74a53f69fa90f6ca95649a2a0c2411ac5d1f53a54df50721)
(k 8 17 0x27507211bd294dd512b4e91e4b3254b508a97521ae8f23a495484793e83f974792565a56aac74b1e8f8fac6d455955e523ca961269515f45c914ed2642306abada8d274799a92f524912429d1e56d8a8ab4dd2f25e98ada9d126559024c91a9596aec20c8f45424d2296c848955b7c3c8556932f0adaa8aed555695989662eb5d183a8cbcb3948ad13baecbcfd8a83f55da1c7c55952932cc56966268fa429267ed264208f2f25e8f4dd6d07335a6e99986ad2ecb689a5295a3b9261e45f448934cd2aab24ea48ab5548f2b446a2e3995a6ba5a42b396b1ce7))
(br 89
(br 98
(br 146
(k 7 10 0xfa11a3c9a42bd1aa54242692a5794f2ac731e9267dc68449f42ca1c935796e69a34a9aecd455d474ee3e3f8a3a6a9da831f1714babd0e2831f23ca8aa4d91365291e1750eafa59b31fd2d29496aaa9aa831f3664317)
(br 74
(k 6 13 0x47d5699a426f4ec4b90e7d42496ada5ba676d57493364de9da7a2ba97364933ea13292ce94afaa9a6a5b8fe25c42a3c871fe5a90c5cf3)
(k 8 16 0x5895e9691a3e9d32942498a7e74898d469a99a76a59315d54f535333a5298a9ea52e5b1740c2be2a10a408df594a47d424f24b4674fcaf47d174248fa623e95e8aa2e84d9d0e2bdd22a47a8c242a128ba5c7d58cd41fd2e7995e554429533d4b4b740d1794a122baa69d2aca9656cc53d0da74a2a84a2f2940c61a3e52ce98bcd72212623986af34cb71294f4934b55e15317424938f88b986af2df0e531294b51729493224f21bc8f47d0e74aac1f652a7c551f2a4791b53d1f66a8492d52d4f1dc8f3a62e7f40eda714842bd5f2391e44a9e27ac35054f426a25b857b0e76193578cc908fa9340d3b13d4848f09ee281b0c07f42a06973791eb794815157cee2a53e5a5ba9b4b22b218b9e737)))
(br 108
(k 5 9 0x4f92a94a9a61a775509f47c4fe97518ba5325334f5)
(br 93
(br 139
(k 7 15 0x4f93658db4a51a44d2a2a59371f23d0e4f9632d1f4224fe578772bd0629351afcc5292925266a9893e949061f562f54843fa829a92b23c7fa89521f642234504a95e63e8a88d2a5153fdb49dcd4a6a6a39f062347d5252d204f25352d1f454a6a8d43d4697252a24fd334696294a424d465662236575148529ae892d2d315d45764abad44b14a6da13146a3c2f1cc9b08aa89629f1fe5a95)
(k 8 16 0x27b1f4852d1dc954944ac450f23ea196a87b7ea4888d2e4a4fe665a53d12a6932c9e8c223abed7350e23fa7e9292a27a7d2d5258888d23eb54b4af4450f09ec7d0f4a6ba4ca667d1844a67f259acec2a48d2bd31496520aa388fe87043c948eaf9a9254f49fc442d5123e899c7d2a2973f92cd676930aaa4b514855f3e93b27f514852543c9b16a66a424c8932652d4ad7e52254b522257d339ea969081e8dacb4a9f4cd184126611e471254b54c51aa5912308ee9ea1c95265293e94b4a43ecf67666c966a9f08d95a9e549414ed29252a0cfc4a8ee4fb22b6cd63e5781e6da99184455247d574a895ea693f2bd4da5a5223e9553c3ca34af9ecd64ae727e57a823fa1ef3))
(br 88
(k 7 17 0x22e37a5cc14145550594a5461504e94447aa0a90a2a99d3509938aa9493ea3a0a8b9d2ac86345c9b525ea52869214e74154726ab09eab6ccd171fce94452a84cb444529105124442a52e338e64293488a0a3d4a84bbd6821687aadb35445051866674cf41fe2e45e2a93a129ea4282a22ad0a0a1e528b89eca4ad41495639a64f9f4cd)
(br 73
(k 8 17 0x27a7a831d4ab696a7aa34f25a9ce4b8fe4f92a909f5eab28e2908ccafb9bb0a92b8b529dcf64b3527e5a93f1128215f2ba5ca98887d4b4f525a46aba4f8fa88a542352a7ad6492a67210c9c6e8eafb06998a3952429965aa1c548fe38aac8db583ed452524b3349e773d9ac7cf316a418fe3889f88a8210e5a91a3c8792167a8948420d6a3f8e2e99ac550513d415127a9d26589fa42659eb2d2d5250852266220ab2749ea9296a4acf49a099b293e953a505484a92d4f53689509fa5a794c5124aa4a7acf4b548493a42e9469211275753f4495e3f892418e24a9965acf4fb29)
(br 68
(k 8 17 0x136872951b07f8ba7a2add2c71e50527c05326c5d11184fe829511fdd247882aa7335449a93ec34944695a2ea36968c6afa0a7990442cc4494fe3ccde4788d9a9a67a971ea5b90a3f82a26f4bd2531264b74b60a07f9ddb44aa7f2d74a4a28e96a5c9526d533cca3a7ca7a5b3b4fc2147732cde135867aadc5767f259e89f3cc4b94a4fa145293e7492b3b66ca4137174ba2257c41abe46cd492cd51a3695a4dad479444ab39c546229689da836d16d98a4a26c8d58e5b518ba4e454793d5414ed495b52d9aa5d0e638a4afac88f299a82136c72347f1847796ac22d4a0d464a7ac5d11a588dac60fa7926b5117b9ac6e7696a5cc10c2378791fc853e9829f31c9b11b9d87918c7f1f66aab1252347d4bb9e7a4d59b1f)
(k 8 12 0x135b5c95434444b95256aa219d054b03ea1ed6a796b94a547d184ad3354bafa669f27a9299a3366a56aac9899a9f504c12aca552cfa5685b67a9fcd52992cec9692d99a12a78ee3098d4a6429d821c9f57db4952a2529555d254a9b6c952157d09a5c5c43a7a14b4851a3cc5c54a92c49c52992a0a08d8ba864dabc974edd223e4b9d2529a66451a479374b20cd357c5c13eaf31c8fa5a429e9e6614155b15)))))))
(br 98
(br 74
(k 8 14 0x12696a1d2f9a8468965890e42a5e2ed34ecf312e25ea5d74974cd03484fa0a525e7694cd52f40e4a0ee8193a6307731a1c8f8baec495211f4d3949e613a8494d26998ce6990a7d0dc55cd34e90a6f1a637a664293b4cd678fa5e971338f9265da1290a4a494368f24b90b1f485273ea3e6a6b8e918c7754c4baa647d5c37a5e8fb4cd78baac10a9124d319684b53f6153d10643335cd3b46c14d294c4931bd3a4692f259a971545054d41fc8f5b666a7cb62eb7)
(br 84
(br 146
(k 7 14 0x5d25e9e93ac31acad34c12679176766992155a2e8f0aba4c730934ec699a94d175584d67e97a4c4c65eb6a7b3b2458669a1c4d4d29f8f220b2a20661a42a7c5d3508ebda5681cbc9a15331c5cc34255a0ee872626b40c9da2e1f986978c34246f14d0e694a4a0d2d675e6da90a5e9487730d4a849e53a0a5619a72f0973ba6e98986087204d655a74971bc9ba9c5d032eabd05)
(k 8 19 0x212a0a9699963170aba7986a09628ba1335092bca66a0a76a8a632910937a669d9be0ba55abc1d436971cd867382777997c545353b3d65e1269f91eaf1ccd358ca49995e61a828ba133515a7e82747920ea4df29591aaac32126a0b5b1be5d8e69d98684a067389b1ac871fce72c4df4862e82917379cf534ed7350cdf24c07929abd2ea1926ab40c732ec5793524c754bb0d05426b637cc321212f1561cd4e7069ca56261a6b1740d05b697c49e52186499b66aa0a120de2ec550937ce7a584a4ba61a123487b5d1354a4bb30c9b4d2b4fd4380d398c5e2b5d3d53513340e2e9395a4a52b4d5874d9784d63e8a9ce6f2ecdf13b46d0e2e92e7eb0e7a829c453ce74ecdf12131a071757890a6681c5d7625f1546c5d45c772452105791c5f3ca7a2e8f69708e0bf5f276af9aa2e9f8ba4252197a1d8737))
(k 8 19 0x2fa748d49adcb107d4995b61abca79bf054b40eac3505a94154f578af2151f98a5a186bb35cb713160d4d61abe4b2f054cfe6b2c4619132d5b89d2447f52d5747c4688999a6d766b8246435b4c435a0aada43530bef312e3895a749221772f1311ae5f373a51ec35784e89d25e4a48abcd701b57aace711f13f5554d506b72141463d29ada0a6b5781f096cdd3f4c5419089dc55254b696af0fd7625c27715a595b90a0aaf4a4dfa998c14a4d93aaf17d56f3015b15b6aba38aaaa0a5aafa5b4c135a7cb5772f4ba7e0be97558d6ab9d26f90e5b95a3f4872b490a345690e948bb10d1a7e833121adaa29daaea3a5c377b15192a2a849fa505474fd814c4853f6425d2442c69ab46a992e6e29956748c64dcab0fa529225845992d6e434f57b0cef17024a94cbd867747c631ac9b5295a4bc4dc845d2b56d243255b9cf03)))
(br 86
(br 138
(k 7 14 0x1e65ba4aaf5049b47d4912e99932988af44642a4a7cb534c848c30c395abcb732e5e3faa50508f20c971fd332d4af7983a6b654e6351154a527b2d28669c7c30d1e4c936418fe4f9e6af97962c725e8283fa5ec734c98905638c24d96897a623196290aa2c734e3e294c32a4d72dc276ab30ea25bcc4558aa989d24794a6b9876d34cee10e6320c98a5e6bab675294f334c4196e699fd5f17)
(k 8 20 0x92a22b69ce98aa4ab4151b4b4d32422ac954ae5a9289092b25889e669a0a2928893144472abada95a7d21186a93ce7a9d31c1273e906cb25cab414cd4fa124a98e3d62eb112baea827d494a94fd3b4cd3e5a89f5792a699566382a6632b4952d2ac49a86999e72134ca892d4955658abe69b1e5e133559a697cc4afc844d8a5db5494c49b63827cf33fa0d5e52da72d046a4297b1c9d13a30ada35b2a43abd07258b9cf1f097a429f3e89f928b6c95213356e499ced9))
(br 116
(k 7 16 0x1d8be9b1368aabcc309b4d55e09ac7c8f54d2eab11f52cfea3906af3b8da5ac5c4e9265891e1dc3e8ef2153d0f5da54d78aafaa0aaaae976a4a9a3ea7a828968fa8955a4211f155792a22e7f1124792a96c9d62c7)
(k 8 17 0x11758a4aaf058d8e2ea1aecd30b794a3e5889faa299a673b57d714a47743d514b66b1f16ea893d3366a94c944c6c6a5a4a9a827ea32d08db3cd53f2c52999c5d76951274ad3e15e5acfc92a624f982c748444a865ba56528b89696e95c5cb6855c5d133150c93484654f62a27d2131c96a7a9fa768ba52952bc9358b5d03048a06829622e897926369853540d7689162f52bc186a5cd53a57ce724231a4c9d14b4864a4ee7a7a93b335d8f5266a8a6b3d41562819f53e5a88d5b4b6cf5294bc7936509266f535c9d548b136427a9692e4fb39768f8b7379af3313e7390e59c2c8d634a756e6bc9439d364f56d4a4338c648886819275d1b49d4f881a7ce70b3d266a9ea0b33589f52acb))))))
(br 128
(br 107
(k 7 19 0x53c9b1de5a9d94f4293e3055d1f49d57a649fa6ea3aa22954750cb9ab813aab4dcfc558d65cd3e5aabcd56525c9927d1d4b58551c455749b204544fe4da755f2524b0f22c59946265255254a5783cd5e9dcfc968fab2a9248c8957d3cfe669472bcb312e59a8e4f55e51e9e6327453d1d5194f24aa7a3aaec8c6f5792e8a9fe871b)
(br 95
(br 133
(k 5 13 0x9e88e9d8d8f64da3a57966bd1524ebf52947cf5)
(br 143
(k 8 13 0xd32f0a556c955d5653b1e71513356bd42964a97a065ec74979e625e43cccf38a9ea0f38a92a9d2e492bcd334ea5a8ea94979e6bd3d6a27f2527a916ac9828a896ccd455ed373d48340e5e18297a74bd254858ea6c40e4a8da5e55d1d40c4fc858e8c14cd1d1a52f4ea0625e2293e3acec999b2428f71d56c96d27aaa49992d4765e3196681ad679863ccc30bcca92757a7a877085266e6313674bc8754497d5e6654503266819de3a9d3ce4b35)
(k 8 16 0x16d51d5279a6b2525f354f5372749b79a065491656af43a656fd1334ec714b5352b65e37d3b2f4f326a37d2542abe7998630e761fac35797b2f95a83150a9569369a826aaf97b0c855049793f9d8a8aa4954d49babc9576998d63c92e569532250a4d95228aad0fe9d26c47a965a30d5edf2f6571d043528d2929e628e8b294f34757a14a2f515b39567995f2f11d3ce5e8aa4b470973ccc353d2b97d7cfe04de9abeced4b254c430d3197c545293a4792a378869f92b0df3fa896242c75527ec6ce7)))
(br 143
(br 99
(k 8 17 0x1234548aa621866a9b5ea8a993d51d02472d1549bb8a82a53d55d25ab6abaa0a6a995cc94c104d97ac19131d24a5491e2e515505252bf454da3b2f9985062b2f1514b5315254f4765eaea6c632a4ae845d45692caae89fad29ba8231b8985364c55325918a5a5a92a67412ca588c0adaacd75872c447ad2acd062a505ad53ee23bada40952b4abb6592c8d215140a5a0a8a47ded214ce2a28aa78755c8a69b9694f50569485450a8a5b8b515377192cbc22d7a2983ea7e7aa66bd308928abae984c654c7686ad)
(br 115
(k 7 16 0x5e91aa895a48e5ab78ad4a53b2f41fe5a992da96c26f69a9515052d424753069da3a849743aa8a992b6baa3009b30d457a96d042b43a8c24491e548ff93a8a8a8b25a8aa8a5491a9951a672f27c1a73b2bb2d51aa249a8ea093e9aaf644aa25292a339a694a8d3f57535598b922a954a45053ba1a52995d9162f69b545334ec8f24ca2a829d92d5153ba18b8d052fa8a8d5b25)
(br 79
(k 7 15 0x1de5eb9a564da64cd09d4846526d325295666c948a88d21c5b308fa47936a53349934e4ab3304d11498591a55932a2ad6a0828d7cab2549920685d165e21d5d2549dcbd41345578e9672a4afa662349b459524ccbe2a668ae92b1d294792469daa28d14f9195b9790ea5848d5f715955d504875b51daba6c1ad0320ca343aa64aad)
(br 87
(br 86
(k 8 15 0x12f0a091e164688d3459591a94f315f40d433ce5ea3a174504c9177191875575214dc8b4d85530a6e33a14a5264919167521c774688585d942a243dad16a09a213fb2a2c7d3455d27668d16871d25e318bd2958357cb947489a195f60d7321cf311d1d6ba909e6a091297d0c11dd6a82acd770e97c8d163cd4306146a828928646953234cc54a192605751ef757a58b6047d3acb4343a065c44dee223d0d03979215c44dc8749aa4a2a425951daed0e76545834bc97a628ea050318340cc646a7650d3bb293b23e864d8eea3ace50cc6a8e1d03c4d745c8f6a0951528a7a7f7725ecaaf6b6d5d360624084798d3bb69851b7106b43ae23e93246aa64725)
(k 7 14 0x9283f8c646a649b246a0c951b3cd7284c54545215164a47abe2651b071468fa11a8523c993b88d1549944a5b25599a2a5236518812154f4bd9534cee554aa8ee85454e91d29b9323584293197a8cf3154ef355c8a63a70aaa8be45a147525f15304344850fa379a2573e93a428d6919dc75aba6f35475364391b5853513715c8751c3618b0566bd))
(k 2 2 0x4da5325)))))
(br 135
(k 5 9 0x979835f494ad0afcbc7d5155a6088faba6e4bcbd0353d2313e4ba46a7db64a9b)
(br 115
(k 7 12 0x152c326d3323c54c74b6953234fd4f2a2b38dea78fe0eaaf2128f30d379185351d3b4dd3f56d332555b430951fe8ea6a8f5152c7f4fca191ea8a6aaf8e9725d94f2bcb926a2e4ada1a6e99a9e8f22a9ba6e4725152494c38a9432f53591ad6a0a66a79732f)
(k 8 17 0x2c2429252f5152649754ab5350bd23525474a512142e86ad2ec6b91a060a6ae53a5ea6a61c551d0c3988fa799255058730d4f25e8635ab6567703ba745c94a8d1c4a922cc38aa3a688a7cb52550d23474991264c92ea1aa50b56a3c1acee498ceb91f448572aaa8cc125ce95ea3a53ccba3b434955b3cc49656a7d5d5f25c85cdd5a81a6c1354c94a4dae57a25a9e97b2f3a62a84a3a12530e2a2f492a8299a5a9ba6cc38e9e72b15eafa9e4789ba5eb7c551d53c18d152fa0c8fa192f454455259ba7aa4ae65e96f4848565d25a1a9e614dc8d5ac70a2a7b718a94713e61946a3a87159da8215f4725a44b3ac78a9214a3907a7aba1d2f0715053735cee3a4761674b7cb3))))))
(br 122
(br 133
(k 8 17 0x2bab3c7426bb16657540a62a4ca56301fd7b678e81744340af51d236535148c5794a4c972918e659847acd132d0a9e4d3f4ec75a59160afa1d6c832e457a52459fc571d57e26b9d47d915fd5d20d4924d37166a18abd0d4b5bd3d48cd649a3f7106326caf2351232e3b93ba7ca48b4c44eee2aeb0645951b7c7cd75b11f96a7a12d5fced4a458bf20c94cdc4dc7d7a469fd473927a28d3d4a5598f82b62f319ac7f5fc8b45d364788f2f66ea31f44fd5324d235cca34da8e4788f3166f3d5780f6a52a4fe4f917330f654916532bc265719b857dcd3d60ca9bd916a18524fa6293d264bd476b783272acd0e7e4fa0ca191f5751547531af9351728ea2aa4ced31b39062544f5535ff46428a73b22c990d19753d4e5554dc4ebd50cfea35fc6cc7)
(br 138
(br 149
(br 101
(k 5 7 0x59c4cece8f1bc2c4b3b3a7c8f4aa52aaa9a3468d27cad58d3c08d58a2ea229e7526529475532f)
(k 8 16 0xc72cc9da664fabe3f88f2ceafa667f3cd644d96631c7f1e51e174592f4b324c9948cb557d2c5258e53ca8a3c9b27d16b10af4da4ea8857a9f4b27c57a6649d9d5a53caf2da93a344491a8554452d12ad59821c958ba9e99a76b348c2347f26e2e94abd1f2511607f41a3e47a9ead2d47b24ea222cb50c1a3c8756cfec724ea2b18f21792cd344eef6a9a6292ab67f55441a6e3f90ec5458c7191a8ac62b6aade5371d591a6aea7754ab5861d47f1e55f494711ac4995324cd65e95231d6353d07510932a6be41a4a15d164b5204ba35926ada8a6c1ac838b96a48c9b0f235a0d16574a92c638a7a8b2351ec557cbc16242ab4fe3d932438de09bac52f62a2d3d55d1e544a95dc830af9535ba98f62c4c613f172d4b149a4a9b2925e8acc5c56a7aa6887ae97b2f45952c55792b1b))
(br 139
(k 8 16 0x31c96abe93859d1e4f9465495e7924e92b348c96a4e2b32d505674ed674f15d58a963ca92368b2322a4a3d8e4dace28c9348c549268f20d5f3709b2ecaf47c8559861cdd4f47cbb1a9a8a4eb3a58b8ab4930a2a352db6aeca2a5a2e28da893152e4e47acd2a1868f47c8fa9e9495aa6d452714d226a257a52988238cf5b0868f93acc3f8a8ada895995a2ce8918cb548d5e9b51c945265a28cc524e6208d47952b10ada888f215625e95258ca948d5f26eceaf9b92b1b0c328c9535862a3d5ebd8c2bfa4c47a8c731dd5326219d9da63513f94d54857a3ca088b2a46d20459546e2ad2958ac39b88d2b4a95463e9389bab48f151a9840d45464998e151b1a8c93262b3ac7539b952af1cd372f)
(k 8 19 0x4dd04c59b83fab499afd3d0ce6990634c773fa8e3f2f55c8fa624facf515353d6998a5b89e8924ccbd235342dca6a8e5e9ecdd3629a9da8c26c7f2a54647cc541a2cc4ccd7f1b2ecb3116a89a622d5113650551574ead3569415c56d235474ecd310e25ed39d936a0ab49dd764ac732d271374d8ad5f82d4991c4b749e5ea2a829ba6ca6a5e15597d6cadcce36bf5e99613f252fcb152d5732c88d3d67530b3b2d52929412d55318a31566266794b57508f5f9625993691b068b2d55b4d15ab697ebac444ed16a8a5a2b69da24bf4454d59c964e4f41649f23c8b5fd349b13749d47459065a93665a66ad26e4cc5926c9f54d295f96abd2c63749)))
(br 98
(k 0 0 0x0)
(br 135
(k 4 10 0x11f4f4711ec772dd2a4fc794d53651aecc3)
(br 139
(k 0 0 0x0)
(br 136
(k 8 17 0x244fa26a4e94a9e46ac49728c2c4fa4687d93a3a3689ea4d231514cd5a49d3348c9ea52ada668b3eac4d39fa7cbb0a64b8f24cabe4f93d47a4eaa9765f8655b47916a479345911e8d246ae976a3a66afaaa9384cd3da6abe4da531b9aaf6998728f5a8664193e4d8eaafabb1b25228f332d69a4d8ff27a49f562a92521825497d3327c8f58acc2cc9b22c7d5a9229a8fe35e4f88707f5496a399724fa56cf5f49c2cd1a3aa5e3e847a54875356b29498a91d4b526c7f046a7ca9af8a99f8eb3d0bfd2ebe4faa25aa9e5751d50c57cfb3d2d5519fa5576235512b41893f91e43d74fa94aa223cc4a1d299988f49c4f5aa546449a3f8b211fa36253d5451aa488326c46eba999fc948c691a3cfaa915537a4e2ba2aaea9ed44aacfd274ccfe27b674a54f4cd2747a2c568a0cfd274cc0ff3faf9368da6b5d3ea7d632b)
(k 7 13 0x4e46722c9f4f4c11726b0ba9b20d3b97a86a593ead0c1a7677a1a6226c9dd9d9120d3d566728d967033b3916a5a869b20d3b97a8c295824d9670ea9d9394ec9d8f6612044baecbd5ac709526e3e94aa691a4cb3)))))))
(br 116
(k 8 13 0x1214d5492d4bd2fd2b2bd1f0a326cab94a76a3a6a2629d4dc4c63f352957b0b45d5d2dc994fcbf2cd7a28749928bd2ca9d97a4c89523cbf4eaec929435145e8ee9ba0a4e46c7e428b85763f4512644c5d3d0852d67a9297623526b394c3cc726e4d93d2cc6d13f96a55654bca525e932765231d5d444b35892f2ee658df2b46e9e59aca4acc75749d97a2cb10ad2c58e5994f2bade35a5e38aba8b2ce564ead62b05)
(br 107
(br 146
(br 98
(br 129
(k 4 9 0x31926a52fc1dcb620a52911653a5aadc7d)
(k 8 16 0x4193ca5a47491f56d24c91ac6b6cb49d0932ae929d96e60c9161d3b49d4b048cbe9e3f9bf2d24d475b51ca4922a3a762b69326c872454751d4c9591b4acad52571a38adb2a622ac55d252b51c4bc9354ea2af8baae8117225e49a725696f5b2a7659d8912fd834fc830ada3b16409222b96eaf8d93949c8f58d3f9d9ec5724c57b1e2bcbf51a36a7d4d891bcada7e348de84cbe5614fa4e0d6d25a6f95a9d8774aca7cb44b4ec635196e49d6d47136558a7a76a33b8de1bea3499474ad5f538ba2c54c91a7b2f5dc48cf63790e28d272baba368b85a9562a87a48d74b724c4d8ee5f81a736a325cbf95a7497a8ea78a323d2f95cf6922d4974acbf28c31906aeaa6b69f4931213daa634a5e8ba565f8930d22c91f9b51a741a63693aa695cf67602465e775196f174f424d46c4cae5a95))
(k 7 16 0x579f415e7d9a9a72b2dcfd4bc4f8b715757a934f9aa8e9f34c9b91a5e2bc55d474f9368dcd51d4ecd39597754c97d2453cf6a9cec17248c8d6e7ea4e3048528c93a768f4fcfd9aa7cd32764ed3f2fcfe9795ea485fa553669cae7a9d4850f45c4f84292b2750d35335664da4649ca7a1eada6d435a88ead43da3acd1d49c99a228f6518ea2fc4755b4d67e93a8690a528b9dd3ab69956ed9))
(br 152
(k 7 17 0x48d2711d27a97a3a934a8fe3a9234fd094eca5494850f45c28eb5958deb598ea4a4284a2e2422be569ed3d3b5acc724d0913b8e8ad49ced4553c735bb02af93a939369a9a71797c542af235aa4245a5aa4a7e56a1248d0924c84916a6a42a3116ad9592d6443f8be9fa5a57a12ad095610fc8f2dc48551a69568a94956c81276a48ee931b55a69cbe2ec5)
(br 149
(br 98
(k 7 12 0x4bcaf14348d5b45cd315e9397a3d031747f1d47b29434ad4bf4aa42818934251b15e9cc5c8713d8aa422366924e921ec9357a132f45a8c54cb146d2f4e62e3da1215e969eca9a36b6ac297a731742497a4d16ad)
(k 8 15 0x4bd394447123665d3d172468b99a589b24ead49da2222297b05262bab36c92f46d114262a8b88ba12c146c4ed093788a3ea14cb5889d3648b2228d9474f22b170cb5893a4790a38ada6cad692950b6c76128da9a90ac288a92938a6a8d1b34e2e53c934ec36a3697c5d2104fa868ba781fd02af4ee2eabdb4b516a4996225aacd7d1b8bd262aad13e5695e599266594624caf34e2e24c8893e55d434252a3dcb445e36979a69d14f57d164a93e58a5e919268482935f3fd34d34be2ead8aae44f97250c9b4bd2a274af3e95f4fc4fd125793e0a9d5e3693a7ccb22562634bc255624e9122b8ee4e8ba3491637a555b31c9f97a6d6a08da14ad56d63574b4af2e4cb2221735732d6294cbe133d))
(k 8 14 0x4844298ab702dd16c531dbe4ca4c28c4ed74b1276b534897cf52d2650a53c57b149937e4222c7d264b52bd671b09ac6d2a5698e9491b4bcb731d6a4cc8d0f09548d571bebaa6a4e4c8fa87a9f0326a5798e6092ab68aaada56a145c92ab695a932bd6e13934927492b4af5b6a26c88eaaa96ab4b90fd53d4d3496e25aad10aa695b1b58d262a1be692a64d85dcc6a3d8d5345abc2e54d274df5cd6e4d8978ceaf56c95a9a4d032949d244b724d6d4a8ca568da0ea5754672225be93364b70ad49a9f2f21c9b0ae318cb495549d3f4ada8f611c89db88da439a51658a8d8b17))))
(br 104
(br 143
(br 126
(k 8 13 0x4e53d2ce2bcd656dc5552ae7a28ebf31cbb2ae6ab92ceabaee9da2e52cbb28ebfb88bf2253d2d48f55d242fd1655cee4d8ab6386b26d5731ca65dd1d2729ea4267d4728ebf9aae4aba6aa394731ca926d595fd24c7432fe3592f4f426a969de5e1473ddc67ab95fd5e55c8c90a4335595592b4bd358ee31c9b2f4aba4a3a48d9135abc65314bd52cbb2ace215e5697a5dc859348c97a46bf9acbe930bf48d3d31ab617d2314d494582ad7f4913d231435fa465596ab92385f8de9da96632ac5756cd1a2e4e90cd52d475394f5595fd4f2ba5743f50d7e4f6477714bc9ac6c3d9cee51d79585551879d92dc09bcab1559cb0e4298a97a42ad93a96d2e2ea3)
(br 142
(k 7 14 0x52c9fb1d3d2acaeaeea3916a89474dd4b5fa8c5f9260d63fafc8b528b2d2d3d0d363a7a55a555a17f351151711293a6e4fa2e1fc9244b1a3691f852b4e2a5044abce2b50bf3f9268b8d65d96a9551ce567)
(br 150
(k 8 13 0x2fa8c9b1092e5472f46c6b10a9a94a9083b8ae8ba6a9bcbd3209138a94b94f42f9a32cc8b3586b2e5313ba1546af067a19664ea369389c8d23593b431ad3959d1b5ca143f8d62ee7f1aeaaa5038a36a53f8d29551afc48c9e3c9a68b879486362cc892bb7b22636a19167123684a628545d0942aba3c86348a2e989133951859c6d2718c44a8e42a43475859f68e869887b51c938ceab4a6362aca3a4e989245298e72a35fb14c7166255a63594b50d214bcbd4f6e2a1a728b8518f2bd45d37c28b9564514c6ca85047a8cfe909322647122d1735a943c97a529261ed17139ada2ea1a926329546c55784854b4334c954f48506342a5e4a8a54f571255552969e87f65546864f9ad8ead)
(k 7 13 0x10915669a54b9131568e25aaef3950c7146d5742a6e84abc175291a546a3ace93a36a32cd0a9b8e23aafc25271bfb464bd21a493946e6ea1a62286a346d3f14348c8469585315fb14486362369d4dd463891b26f212153a38aba9ca8d7e4693d4bd6a4c91b2cc9b93251abc4de369795551d435853949e439346d46bf5ecd4c7))))
(k 8 17 0x15a8ea5aa3485664493b1b1152f69f2f23a2425a97b5b4553753c13ba553eb655a1225a8eab7759ba8e3614f8bdf49bafacea86a3a9ebd574990bea3f0228d7a69d3d3b2b62ebfaba1a6d6af45195a84b375d9bc565e9eabc13d8a8faa491a8f978954f555095a1cb52f2871503ba56867525e47547a19ad5ac726e1dd5d26f1b1d4c70c79dcbcae8af448afb2867692854dcaf8d95d5f58959cb2a769ba159d97a762a9c9154f52715d8aa5a9ca4e5595d4f5674d65e34a8c1572d93a5e9d95e5752d9bc6d8a2747b2e4b32ac9f49c97a36236b918cfe938aaa0c8b12f2da6f354cd2d474634e92a9929ea0a5a9ea729a845551b2a6b4323b399b8d659c0a08ee5d42a9e5c9325727ecf155244dc27d3a3f92a9928e9ea6e93a17273597a8d7abf))
(br 101
(br 143
(br 79
(k 8 18 0x919d97e589bcbb49c8726a9903ea8f35425652567a2fc97a7a5fa66d393d9dcd64a26a890472fc4b97e11c979ecd523459514d52148d32b92562a9d25eb19a7a5a7a84834e77559f85b6433b4ac2769ea1d714be475d49d3395ad62da9eb36a0ced2f2e6428b4241fd0e84b5a979725fa42998a92a153714ec03fe550eb892b5191a7669a4f3f16b93a66b692716b93adb3328cb358e764dc864aad057541a8af3552555a4e8994a5212743e9165f8bf2be41a4e5fa5e65146991e4954eae66a292ad264412ec9d6549112748e9224c6f4bc9baaae5098a8451b4339949b136438ca7f1152465554558d7b48d3fa3a5e6545ae4350939a92e2a53f051e4641af68b3f9968a699f415c6b24cfa4ea567abd)
(k 8 18 0x892e4bd1525e8ce4b9264490f2304f5491e4fd8ac8e8e00631c6db233fd762aaf96aad43843ab48925e422569f9fb3d2c44ae462b47d4b9ec6f5484d67a30a343e8e25a896278d633906af851e4b4b3fab4bb59abc95013a3dacaa296287318874357c832a55a10f152b422a8ecbd2719c9da392e058d7525459764c9354f59faea2c9949521a398d0e9fd0c2b6ee9790eaf8ae37a57334a946031c74fe4e843a667f19d3f3dceca3048d0c833f92eb3a664e89d2447d26d0f2f5e9fabf))
(br 146
(k 8 13 0x1034ec9551ca90b7818d69da8661ab42ee7e4695a4f9a654c54bb26a549a69d95a064f410395cd4a94ee3a4da746ca8e99a2aad5f89913a8eaa4870b3ab707034ed294556f2f09f23c8722d3a599534bdb212ab350d6f23c874bc569364991e2a75523d472b53b218a89f0431852f2393e9f1f4451fca918cb76cab48f4749796e8ea6a0b641a7cb716b23d3e5b987679aa571d998619774ed534f9372b25e9da8f218aa757f27)
(k 8 16 0x43cf41529d2d67b1d2e426d165c90e2c9522e51d2964d90eb8d550956c5423a9ed54b997a66083439164d58755504994cd2713e30c794f8ea99c9c9b1fd725492b154e851d464d92e54cbc8727c1657230a747d5e85750e4fac458a541fd0e4c80fe874f5164fac4992a6ab1d2f49e85e63a5cd448ed0eaa21ca3a7c2769f1fd7721eaaa1916c393c54d956afc2ab5d4b5215e68e3b96a9f89f2fcb54497a2cea4a74bb04fabe9dd1d624b8ee5dd54bd14759caaa7d3a09d519657b152d572df)))
(br 98
(br 143
(k 8 16 0x2153951af4b303ec965f0321c8f3f41dd438495643831a5f092ee569ea4a4aa929fa07234d428a52ab49d5765e5d91a0620ee419e4a51d57a4a8772565aa30a794c5e8de9bb1a5626ebfd14711351553d5b2f848bd15d61541188a595ca520d7a4890624914bd2165aa308351cbca92c5035790e4782e48114cc6b121c934848313721c9341cbcaca4acda960a49524f21d26776acb997aeca2ab2b0a7661d3756692a596720d4b1dc9b9295926d67077ac93737306b9a723b95eee4b85c89195c8718d5b1bc9b2f824389564be571bc6326e6e8b58889116ad057a4952a2a96acac68326e4ba6c614adb1ab29d85770a56d6da325d267797a8dbf17)
(k 8 13 0x2769babcc35250940c4f52f6fa6a5b84dcbd294fcad81a364ac8d2149c1dc81a9a5ea5963034e6e9296a8d573792f4b5455247d2254149a5b21574a94bc90ced2324251dd567b99764da5f414a66e6184da0d574ed5330c54e92ab9491dca54b5874b03b9bd764594955d062f6aeac6a8a82a59dd872f2e24dc8f9d9392269260d1559d291650a59d375793b23c8326d53494ecc34e5234b57305aa2952a495d2a4b534818dc5492a54b9d123cd9293192d1e48b25c85619fceea395853546c30913fa5e9fadc5ba7e3e95ab320e0717))
(k 7 14 0x9c85998d03929370f57d3b50d2f46cfd0a3d8d3e43ae6a1c95414ee6a5e9661132f0fe106c755db5370a1cbd8eb994699c95fa555395155b4d421d3a569520a34c9575106543956ab946ad97c96071d)))))))))
(br 121
(br 114
(br 140
(br 97
(br 150
(k 7 14 0x584a72d7025792e63aab5b47caa94e14e9121495559168fcc42be4e9b97e2fc9198966244af2345f2d4b3a7c4494a8e9caaaadab2254a7a7a8f2f2fd2950d650b347ca72bcb722e9e2fca731483acd4d85488598912bcbb52c8d31d4f2f2fd1fa8853cbf1be3657a868fd4e6315)
(k 8 15 0x992ad394cd374c4c129c8ba2a2cca72de625aa22a2a5447e3629cc14e53755a8aa512e9ca968fa5214eaf47eba85a6ea29f44c54f604c19496685a3652cabca55b46d2747e2a23697a871542c554a52562b4f4dccb49efa45c77304b332c5797e8ba5e8fca465a2aa198259a372731c14e613062a859963e87f3054b4f18147cc1596a68daa2888cb1966b196a794cc537ae8cb4552f22ec72cd1f42eda8d45cc7539165d9465297ea1a6685a6e08ba8c56d7d8baad7e9b90b59d5d0a56cbb53cab0ab5f916a598e53c5d27515292cd5e20c29ea697c6d6d45d294de3f3d))
(br 133
(k 0 0 0x0)
(br 87
(k 8 15 0x4d4a760997174cd2f2cc59b3c2950d9990ab78fa9594b638fed8946a894a730a8a255d2957eab32e2f5b0a3a984597f7f1bd5b9597f5b55b31463a3c25271435a345acc31c91a5976a797c54958972cc891b50d4d52d889834513a99922a3a86a5a5a12bbfaba8b2756d56c0aea3696c797a9e2a3e8bf50d1f235a33232b09d2352f4791216ce642a3c9125c52aac9d3ed6d2929ccb8bcc4297af57ca2a9699a86a5073a992d50d1659a5eee26694a8aa711a449228b988479534cd969ecc62e6096b16b52ee38d274bb4ad215762b27)
(k 8 13 0x22cdc8fc54968955fd5b2fc948eea78ad3c4b696b2a5246ccc7d15747e7a538e6658bbaad61544a7234adafd466594ea798a53d57539693b1712265915b68fa46d532b717625654a5339e8bf11b54eaea70ab276aea8c5ccb1115fcceba2ed3a36aa25ea6e8688b2450d2755199c451b48e8aa511595895cc49494ea5c5523488bdd3c90a52a55d811e93469554f452d756d97aa77329e54d474a55148a8695cb5669b97a11f4bddd3714e4793b310b7989662a7315dd6f57e5a9108f57d4fa2a5228a22d3a50ddcbbaea959727))))
(br 134
(k 7 12 0x4bcad1b4450b2569b9374cd6d4857e659773b0612267614fbda2cbb56d663e8cb998a0a9f4356e56af2763b8519fcaf2fd3b1665fade5aad93b15d5047f41abd67459423e89720d43a0a9ebda665fade56ff0a1224a55f966afab68d932cd)
(br 138
(br 97
(k 8 15 0x29f2d4e5294eca72e64890e5b95f8d5ec8da9cbb32e9e90c9ca5a9293a7665853d4c9398a53c6ccbae85fa05734ec652cc5b70a8bb1c9792f52c654feba9d97f290b1294a342a7653c6d1a18b5594f4fcb757cad956bfa9c5cb34ec29d273169e235654eca75fc6e5b31077a795e2aca515ec59796e93a36244a7aad5d31527262b898293c6d2159825b8b3f94eab18b1b18cb72e53b5fcf44c5294196e5394b31c8b5794f4a5962aaa7abcb31953f2e54b1fca4b0298b5a32d4953e9a6a5495455596ca53d9389fa52a592e4ee5ab129418e911cca523512af131116af6392e32972b32526384a7033b56d4b2ec489764bd465a1235345c7f31d5ea797d0c96b0abc8615172fd1b694b6622df3508d314a74d6babea735f49c596a69acb636b694f27293d355d2433d1219d92f9ea624f49532aa1a7b4d4bc7736da5731f)
(br 167
(br 102
(k 4 7 0x2fd294c47f57cb72acb3)
(br 92
(k 7 13 0x18a2f9aa25f6948e05275252925e349aa35481beaa6a692746cd526cf54b272aca4ea49aa49ea2c549d555253b2dd5325ea9df54b9e88f895916b750d2fb4ac555a6a526d26295a4e51922628a11a46157d4b49d292c4a9a969494f315ba5e9d)
(k 8 19 0x142b32dccb011e368b599515d9972d29654d968d94b04b6a632e359da4c6d6d4f5666a92f5a5535945b956499aa9499693a7517156b9a36a5a6a6aaa73d2ca8da923698a469668886358b5928765526a66acb66291024cbc9d54cd525e6a9b54e11a3ba7aa9cc4a15b4ab23ca7265662ad9646c4e917546aa57e7b315fa9454c4689aa9885398b752d2f5fa965596e3b47d6e2e838ee59afe4c9160b396cad1f41c5ce5a4ca96b29aa5891a8fa48771bc56d3a59d7d072a2b698aaaabe94a865da76bf23c4ad2d94acaada5e4e8de9da2eb6d2cbe22d170b397ad6b7a764d59d1b465554aad3656c712b4ecbb5f96d49c93dcd3547d4c50b545255da5a5b293893147d3b49d960631dc6f5187322d8e94cecb35ad1749ccb35454cda1991e94a4e6aaec2743794ad2b79aa25f074a55f2cc8b45d4363d2d4eaf)))
(br 139
(k 7 14 0x16e5fa7aadd0cc50a12bd6f2b4bccd4b4cb096dee5665ae72747c47ea6ad94e9495647d535fd2d958458d7434b497a8646aa646a52834bd7757a6b2b3358e3b88da4d1f2375f2a65391a8dcb5293348d956a9a3ea52b68d956b92a62b7533165646a522a6832e5569aabd7e156579272beaaae841afc872ac8f47ed3534a59731)
(br 83
(k 8 15 0x4bd1b23e83aa696a229496d2348fa1c7312954c89175165da0e4eabe5e47d435948fa0f5344529077248fe63823696c71fd5f2faecc435883cb58ea9a52658d51cc9d11b1ced24e9771f24c7b46ebeaaafccb5296eb4c7ca12049d28cc54bd21286c72dc61cbb8fa36bf5c8c39b52114b318bb2471e0da9d29428cbb1fd214ed7cd58fafd290b693a46a9a895753da192d4d56b52e0ec732d5f3b2beb9aaa1ec978f6bb47d07544b732f0e9e8b9ca5432953d46cd53f85ad77a1a635541d3d9091b0968da874b57d6b32d1f2dd3d41d2327)
(k 7 14 0x46c0d258ae4af8f98f3b32c969218fa8650d6f2e4c6a42af57d665cd972727a94a3625e5cacc5cc7c6396ebfd4d292e55e8fcae622e4c52549d2eca59d9964a465888a52a52e5677b2ecaf93d74cd057add4395aca8da0e9784f63e63906838dab906d2356d5087741c6d5cabe766592115f8f92183aec24692b6aba909724be7ab332e4e50cb766a64bf)))))
(br 136
(br 152
(k 7 12 0x2663fa9cb34a94e5f98a46892c32ad69a9956a2a6618a52a6853a3d291b47f46abc22537296b4d3c5dafce6297354cd2747956a507d5bac69994e9b92745c8d5287d0fb275a4bf4ec3eccc99ad31757a7499a9e61a532d4d543315292754526aa7cdca794359d4f999569fd2ce64dd174b85294e730fa5396e8ba3c585733168a9ba764e91)
(k 8 14 0x4dc9b92e2aabf1f05d91a9d8fa673b45c999664b8974e97e328dea7d1489155298fabd0b12954d3ba1a42c0ade4b95d4a63e8589142d6d22c45d2c2946d53ade4ca7e55916732a25456722d1fa2a1646a5e6ec30b99fe6e12d4a52eaad84a50a2d552d1fd5e8fae647a24d1bb9375754f5cd4930c96a924ea449baba4e89d346aa4aa9450ca0daec254d4130ee647d534a69e68d167e03fbf91f3713a8f98f21d6f4fe6e234b323d5f1222456a399168ba5ca2a3e1fd1f29e6ec3d4a8e892868fabe254a52748f2444893a47a2e97a9a82a3857d0d1f0e65394b3761d8450f3643922afa664cc8f274b39bd3e9b27))
(k 8 16 0x8da0a9e5387b4ad4fa184ba8c50506b5af62e47d91a5aaba9e8b5bc7cab095d466252e4e9781875d48e6aa8cc4ff2565bb027f98617261afc772dca7a5d0eae49e5a2fc5cb22378b65f9574f17e6053d55cff4186edcd812d8b929d4f1dcdd45d0ca68a8d34aacc5726ecad5e4acff0aba9e8b7fac6b730e3f1717e8faba2fd1f4696612d55d3d8b595732bd3b47ef70f024e7b731555d5981fd06a55dcb729c234ee5b94eb3619770b1939992e5d9414dd5f48d734fd5fa0aaaa4a6a9bae69198e4e47caba6a24caf53a369695b2e454d2eb78f91f2a663a9a5b4b43e93a8329cfe5baa6ab46d7f318ba76166c3275072ee16a29ff21)))))
(br 102
(br 89
(br 138
(br 139
(k 7 12 0x24255cf4b949e96a18fec58d65c83bd0d3d59d57494b4579262e6a7b1cb94a6960afb6cf52d172c4a874912dbecc529ada3455aae9895e49a9650cb193150d3d2e55e96db6b72f159968b691ac49832d49d4b1dd39a4893c954f3052d6057f25462d7553e7aa6a5a94d6d1353)
(k 8 14 0x4a4989aa5da873f49c13bb6af729469295d54552eca93d246091a938a13046b56d125792d49d775327e524fea9956359762ac9522702b8a4ec726c7f23d22839494f49ea4c9b15a4d912ad8c723553a1972af41e42b5434868afb1d0d66529b28acdd5214fcb1a7e86d7cb1886d0eea4354fafd95423c840a1abb2ad275ed3f4c65a6449fa52b2cc424f735d91a4e53f4a6b7712b6224a5a297656cc751ea65c90db2c855e157632e34549cbb434b9159a1abe28a55a94479564da44b9c49ed290a1d8f22b8a529092931d4398a9f650b8a43275dac65bd4c9494f4854349d4b4c4b2ca526a9a369325))
(br 148
(k 8 15 0x5d67a1853b4b692a7d049517649819c775b2e55e087499849125e924aad4a997550867185411fd315755e3b9265654f54d6f0ca81254353cb3253cc25092293a4c94cf1aa8b8c25aa4a31c773052122ea7895284411ad8f5b04715b4bc76bab1cc11de7b3b499173165048924cb9ba844a155f3d254a2aca9792e5a859682a298455033a3cc248ad5268bd250d175b986791aa15053157c95376d1121136512637a769551475a088baca061a4dee4a9346adca9b4a6aa9ea295d123a0abaa7a5ab9a5f494c408dd0ad67a5ba8a0bae86cf3d5168297d2c28b77245415aced261679ea5aa2d04a5255734bc49a42b53557727)
(k 8 14 0x4dd272554507b21cc74dcd596a36b504395e8917d672fe865dd65514b9112b2a1d1b11536514ff1020f6636397225cb957d0c2eac6d244b6ef5353ee6aec9ca4a8223d1b44902242332925ea4341114c21124288a48a3eca9ba388146cff31c24f49ba8ff5b67e52497d15479ca14654dd4d653fd5e8ddc4af936a4a4e49d4d29565579fe8dc84a9ade6395331d274865a9ba37419ec94a2a8613b26ebea4d6ca12be5a9ba3657d435b5454dcc229495285430de8918430ab2a2887254893f8e2bb46c5b95e224509868e9b92b3d17)))
(br 99
(k 8 16 0x24c9921c2ee4a90d0c3d9294984ea427b1a5772709322532518d65d95a55adc4e93b17651927294c5339384992a4bca49d0974ec734c57a498da3b88a34aed6e13b250d64092a0d741204f7290c281114a1578ea3593a5ac540f699a3635a764a142b8a629d8c299abcb58ad7c28e999ea8adecf65192d5d515275772722a7a82f46634aec8d3d4af24d12b7a7a3c5692a17d5e5747d1dd211c4955d94255c1c25d314e8fa4c8aa4484a4f64b942a5a4c35a764a6a82bd46991851713224aaf3da2f2f0991851757857c95714a49950d6d498a82ecc69d057ccc5b2ad264b41ee8e4398d772524250a2e5792624ccca925b549596629925c49a84e22bd492e51753d3b1d49d46c5686bf)
(br 94
(br 95
(k 7 12 0x28a50ccc52536519328dd044d95310b654bc8d1ed3227a8fded674dc2aa6e67db447c45b6a6f4550e832145c989454c692bda365c4a9d04a5143264b7b1a9aa0aa74b2ac40a6edb212629ba37334e8ab0fe4b93a3087f2dc9754d129b8f89f8a0adc22d1ed69b46d9f25)
(br 77
(k 8 14 0x32e4cd12a988b254e8a2609ea224c109d9f8c6673d42546319c37a764a7aa925ca5ca38fadc8d95351416a971dea654c4b8ee5fa9d151ba0c7c5b92e2ba62a6945296ba03b5b92f4546e835b90a66a793b4151d4f4bd6749c5739c9895b23d3a204854b8ada9e93d051252d144b912738c31b1ce2dc9d46d2f39d12528479f4a52545918c851120b22f8cc4a428ae811dd2f5392aec306a691a765b5454ee429cab2738afd65672f2b3d14f50e2448fa20455254ee5ec95a38754b9eb6da092d515794cc54e72b2a5e96a8a9f95390c94495453d4754b823d1c953049d1123e8ea97b68178df536dcaca76a2cfd6e28e4bd958523ef5bdd06b65152d28b334f5394844868e5b9023d8b7594e63f89d4bc9439c764b8b739c73abc97318751fd8d304553d5334f5653bd0686cf)
(k 7 16 0x1125c98236adc224a55da664b8f6cf018d2e73d0cb52957b5dc931fcc14c5124a9cf275d855a4ab739c868e750902165534d3254ee42305251c47aa84894fcafa0a62bb3ba371f1214e86d2ac978f8b6a793f54d3712a2766eb70eeb795e25c894c49d93a7e0f2971379f881486a6891dd6f255d9ea8f)))
(br 134
(k 8 16 0x13b2b53f12654e7699976b709929497254a110e7398d765685190e49a54b92b45d9dcaf5bc7c494994cceea082290e3daecc6264c125c2746b3e8b2915333b5bafc3885a57122d165e9da465ca3ea2a7af523ebcc55294c82c789a4a76b8c5450f13459985cc7c9684512675c2d6c2bd2f5b539226b68fbd6821712a8fa44eb43da821949d4a6a795129276b2274afb8a7e909764a1cc7f304b6aecbd8c6b3a1cb70e2e70a0a5e473068eab8795b8f62b497575cf4310e141239e4875daa62b9ce0aa811d44913d460fb413053354d2f1f4a8c1514aea433b15ce7121a2932b092125d2a389421c49525d835315a38932494b92b70e6085ca74991f4ada286096e6f1f4bb1c4994ad04264c24e8ea9e89d277652bd3da0a2a624c38a4deecf2f57d419985b9cc7f28431abca516522b2ebb92d0cee9b)
(br 139
(k 8 12 0x6d4992a579562ac4aa4a779ba8649424b4154eb65aa5aa4ca43b92a92a920a277304af22a4d4355cb9495492547746c5536b716d90982a0a6296a66131496daa5af68d949434f571525532dd4f4a455d49a1aae2a15f6d0514dcf54db6ca4892dd43136a1932a08fe5b824d6db9a829b2de52a4c94509263f9532d85b54d29a5857cbd77558b94fd12a48b9bc91e4ba34ab272a6a664cc8f25d5e96d6eda276872f089c08a4db5431154225c3723d335255f534dc5502bf)
(k 8 14 0x5151f4a4a4a626ac54c89762edaa268aa5b93d2ecd5234553ed7414d44832a24bf30722c2a7e0b71153656d6edb1fa2a87411154da6e0aa9b1acb91dc5115b14d36898f89754cdd2254d2862b6afb994d54e925bc543595e8d85ba24974d9571f5f8bf46cff25aa19125f95e7f05068ab7a24452763e9badc93a3e27485175154b92d285129b5dc949b85aa6e2a34893156770a63e90e1dc8932ebba8ea1abf6bb19534fd413049d9d9ac5ad3a3a9325a9129b8f849d2e4c96a7f98c96a86839827f09d9b87d10e3bcb4452d53b16a929333f8f982b70fa3a8ee5a84e9f4871d4992dd6d291dd3f2529f8ca5a9331f5ba6d7695))))))
(br 99
(br 138
(br 122
(br 149
(br 91
(k 7 11 0x2da3c2d68f2756d571862b54719b067f4196a59817ce6bd839ad4b74722d1f7f07529cb5224b5515c4aa5796a608478ad92cff7b55c6b09623d5b234d657d2d875f29a18683ad8610bec3a38c31145b0a296a777f08b92a7639895619dcfe5a8972340565f0fd864b96b5f22cd73f095284de2f95e3982bd1e489ce8e22c458be9fa554b35ab616a891d477284b32546d22d274f)
(br 140
(k 7 15 0x969123053349f22a98aaccd7559a3916d0b32baa76a6cb52a21461204952451a86ac4468daae92d1c48d47a1aaf0c341a9e2349349c8f4bccf29e93aa68b4a81ad6249a14650f46129ab2aea9ca364ab32662f9624cc0beb11bd2b4f4588b55d5b11a3fa0c4bd169990a956199ead)
(br 147
(k 7 12 0x3068b4cd5a57d355f2d4568ba57d4f4fcb52be9a512cc98aa2a4abe4c54d5e4b554512928534fe9a5791e9da2cc12d56212b4d162bcad29dc9422d62a8ad4ff2d2feaf857cfead30699ac46f65c46abd06a78afb12418de4495e5759c5c5895e2bd5f59846ac46d284b511aaf47925284c11853d1b5332d68e0de47acc47aa2b52be9a93)
(k 8 15 0xbe99a1a49ac41424b8bab47b10649abd3b096a451e49ad42629dab4b52369696a4488635ac51e102ad0961ac55b4ac52ac31420aac3588da48849ac4915a84c57d61cb4b55982f9ec428c2598929fd268f22e2365f618f6679269793992a0d5e8d0935792d58a9a1623d8da8f5a848abab15348b24c6d0489ec6d47926b52840bec322d2f2bcb5479421848ba84775948925d06ad3f96615ea79852d2b4ad906c58e243a9eb10971c4a1a6aaa969b4a11cc6b22cb51669122459bea4a56e14389122a93d2d4da2c81177b1ccb54fe7a45244555895b710715a9663092256d251b51))))
(k 8 17 0x6b129a5a353108da591657cbccf51d3b2dab3b1622d3b8ccccb7093a594d45aa6a3c9c11692dcef69d97bad898b0c4eede2df6d9fa5a56ea3251169dab6a5aa34f4692f57c2a33f5bed6a5a534f14f4fe5227e5f2bc934bebec9cfc6f524a34bd4b2bd4f4c6a35b8b96e11a58a2d4b1ed4717fa588eb5abea3a4cbb0578ea8b2e34b2b894a5e8b16d8ba934b53526a38b51bca15dd3e4eb346c8c8499429e90e57a1415ea5db52d4f531228c28d0af24ca32853d428a32a2afabca146c6e4a5680df294e6da98a341268d2b6ce1b49128565aec6549998af2c417d0a508e67f2b4adae2578fe3981569f5b4cc733585d24c47284a38da362ebf))
(br 107
(k 8 21 0x48e9283a5ec2cb4b116a6d25a15b4f5145257756e9e9fcf5018d825cad5a8ee499425fd24db91a620f6208ae3495ab528693231ac9336c6f30c8b4c42cc972c48f5aa622b495619425249545caebe7f0952b5234feae624f69892b4fd864c53d4fe5e80cd44bd2951ebaa78e283a4695846d2260cd52b2c45892234a756a2969d5b53d2b4102ad2755f1b48cbca9e318e29acec9353c6423293356963fad68da5612ab32e4af172578afa79ec4e95e4a95b2f405165883d891204a122d7b4ee32989b69d15e8ca9e98a5e58a5aad24d4e46c8b25697a0e8cced4f11e25f3d41d2b2c5222c53aaf13dae92a95a6b2d4056a2633525c8f20c9512b2b2de2ba5a41ac45fd2b4b95a1629893196cad2a7f29d8727)
(br 131
(br 97
(k 7 14 0x59cad331ac814eca12455b24e4191aad2ac4b53b156369024bd6c9a2d5194ecbe2b4ab2d4143599a8b2b68da409549141a2447a4ea4aecaf1063789aa453145e5a578911ec612bc408693094248ced1a5595d24e8ce049795e50d4996a44ad26a46a4e9da8497a525791957d5d264a19d844a848d16da794244a465b51484aaa7)
(k 8 15 0x45c96aac9d4d48d0a8a8646db4da1e93a2365aa70b12751e3b9324994225ea7d2d5f2742929acb49d34aed4f2703b923351ee961fc7755894a2e7f4641664793b514ca4cb3a973312fa5a9e620e72b135142489c5493f93a5ac8f4985a93a48a9a6f5dd2f24c8f1ed4f4b9388ce042b62feee7b3f9661b43693a2688e8f244bf49a6415b3992699a7f6d1ec91478be5cc712c49141ad4999ec4b1fc6d1cca1274915f9662d5911cc8c8e777187aecbd0638a3c734d571244771fd6b131bba0ca7986bab5a9249899236624e922588eca8a3293a629a89ad3d1e7ba5a9e76af))
(k 8 19 0x14e4bd2b50ca707b22cc5127f1179aab471083508166551a656a12c56d304418be8d93251a9e28490a365517f496568d98566999558ca7290b2e9ea375f5e54f3b46a8a4cc53966b9a573b03facd434f56c348ba469f8abaca4fd2f2fcaaad9a8a7265350b30da4bcad6e952d2a792316c34a3c6d1bc5f5ba752f1c44ccda95a7a2728b29c49588aa27e4595a59d7d6d5f6422cd1b274156ca9ca7694a928b12f9c8aa99a46a4a528de0491a568d93a9292ab1a7a361ab92d49149cc3))))
(br 122
(k 0 0 0x0)
(br 147
(k 8 19 0xb8d2ea2af13a29c93274a14d4ad14b53abe6630c48a965a93a16a47d2d5ea79ec852d05f59d5e244b16fe5a525715453f4bc9bd74918e661a6ebfa7f2d9da422ba96986910c396ae2aaa6a90aba4c92a5993a8516c935dca46b56b369195156bb8a6296a4a25b25466ba2a71946d6b5cd3b0fb4d29d1b4ecb38cad29fa5a98939464b34c54f4ae4ab148e8e5742473f4ae6e41a4a7f2e4d50c3664da4089beb69ebca4a2d525b893725a9dc9519aeac460ade9da8a07d5aabc5a8fabd30ca124cc616a3e923514c66a96820491276365892769aea9e7a29e9fa6a4a96aaea5b4b0b52755e91a5b1b41c83a5a9ca465a907aea6a9fcee530545d01)
(k 8 17 0xbd5152b2e48521c244bb1cc7b2bd4e2445453f21522594735795b3313a918e6a5a2e619762965595e9153cf66280c1d3b145a194e8c94595a6629ca1d153312b5b8a3abb5f50c1de56b748e765da74615cc3406d4ea5a7f3057a5c88ca4b4f4d49ca6ab31354ed474f67290ae61a5a922618598fa2c4c129c5f4f17abf19452525194ad2ce8e0bf1f562ac94f5d56e6e0a124562808fb4929c9d30cb11552924582598fb5da78083a4df4faaea4ab112525a75392f4b596653d01ac9873d9f9fc3067a9ba8e97cd453d42578aea84c11fe7a274b53365fa463ea8e852bd62274b555cb329f2315a408830fe40cf57ac153c660b1b))))
(br 96
(br 138
(k 8 15 0x2be4d91b5f62e308debf22ea294545d5a59abc9525e8d9294ed3d46d861a1b6cb51b1a4854ed6a2bc2fab52d2522634546c8fa86c34bd5a959a93a2d5292048b296938978f68b156be95958a32bdb7052360ff1b57902a492ea29263896e153998838da9b19284b50619fc8ba2adc934a927096d25515397f1b47e2e15f274f48ca4e579762bd5b452d566f50909a51f53a7e0ff333b93f2a8f76d1146968cb714634a52a74e8e21dca48d62f90699a361463b1dca7a3eb750d2d34a2d1a6d88b28d3f2ec7f21c458de774a84cd1b20ebf1f4ac57c9ddb4554dd3c47d2b53e661190b5368da6a81539b6ad578952bd490ce4b8b3d14a10a7aceaf94d7e4dcecef3325e8d92e0e69b1aceea70ee4994e143ab9dc4a882a494f1f4d841a34a1a5427f1f4acee9b29e7617c6b2ba9546d732923ba36afa6c91a9e9e8b36d4b0d)
(br 122
(k 0 0 0x0)
(br 144
(k 7 16 0x1174cd3f54d2f4dd7b3151447c8fa3645a55365d93f20d4357d5d272aeabf332329ba8657abaa75294ebd47c77574ad08345a8ead94e9d4f501034d05122253d5750156abc8dd7d234646d2bd432754e80a968b0d2d4c349cff)
(k 8 17 0x8f9672b2fca709745cbf95a4e578579424291b4945d2b46567292f41fe7f96aaa8ba8a59a6e528dd294ad595450af42a62a2cb6a3012d53512f53c6f1cd4e9fcf45395996a7ea2c7d7a589660dd294fedb29c9b04bc7cdd4d96625eae8ff3d4dd4ebda8a5201b52b458fa7b2b29c25c9b28a9ea2d4f8f8a9d153d4dd2f53af4db9391f10ab34f44deba26ea2d763e598c087f36902a2cf5270895a9474ed391033d224da2bd1f3fe8b5353af6322544ad164a98666d192049744c7c4a9424094a5684147d474bd451fd7aa79ac1426e8e14a45c654e438a725c26d352f93525d4ead0953788f97f194d4c9a6cfa26d1915e5f1a54e26c2f63247d234da9d0145a968a21c8b4e55d1492570e9197e9b2bc9a839a73195754a5195f28caf079a28aa9a94a5fc7d574da9e7629d5b104954d415f4553c65af0d))))
(br 127
(k 0 0 0x0)
(br 93
(br 138
(k 8 15 0x4fc47a54a52be4e5f84dd7d1914ea489b5cc9c13b7b4c95d53a66a4cc60f213d448ca53d28511465ce2bcb129429b4f32e52f54f64e409729784d2e4af53c7115ea7a7643a6b2d0a3d3d2f57a42214a7abd215ca326d0714fd4f5b52d4d842a3c8724d7252ad44b50e4c902908da4b9721326d0cca521d211fd5ea783a36b304ea654a62853264a79d92e9a972a528a4eabd319785397eb909d5f9165c89d1b4991fd4e43a3691a952d8f92a4ec1b532b95a47321e0edb0814842ccc64dae450936f54a962578b92548f022a064a2553304e6676da7a3ea1a43259d879285729b4e8af21c8b1bc97123b8a033539c499320a12c4da8b2652a4ec6497a7ea184caaec090e58cbc7946e9e73acc24c97509ce58a02bf12e276790c6425096273a6d4b0d)
(k 6 12 0x1312749ccc45d1b63e50a444da6e9aafd3f30c4e97a9e896966bd2fc9d57973010b92f4a53c84ed4a30c842fd4a4d91e4aa763285c34f5))
(br 109
(k 0 0 0x0)
(br 89
(k 8 17 0x8dabc8527627ea492e7f29e4e08db9ced6757c1cc509fced5e939274d51a2392e95abd3f57d1934892a9253ca4c549d5d11711b2b5794693a3dea8d9725251b26d1903fa94d72e64e08f20e963da9c9925c9b4ac6157c1ce3510ba8c90a04d1faba53a5e2e9368cc6cb99e8a8d25434ae5a1345d25a2e91b29515ea91093153afa974929295abe4f2118a53c57cfd8725e2e9d8fe6b87f11b2915eb94b4538e7a68af24d1a96a3e4f11)
(k 8 17 0x175364695b51314448a261cfe1fc526a7274795a49abe7ecb8d6a79263fa3e2451e56adc9d9ce4e848a3d1f125226a6968feaf5cce793c44ab2e4489125ca225693ad705ba3d29618d24e94e5c93f53cae94e8f4b495a8634a7e9d15eb94a64e2bd254da9e56a4e38cac46ee25465e4a69e3fa9c53d2939b2d1f18a38842986b129cba444da56893cf52f26d1b4b4a9afe65cad1fa8a3dea55c5c9da2e194a28d26d234b9256448d232a764f2107328dea2e842a5a4b49d93a932b2e426d4ef54885a6be7f22c458caafa5ab71cc9fa36969229396ed72364daa61251a46c691cd4e93c5d6290847d86b729cf52e4d70a71ea8f24d45235292e6ba47c8f53cf54acb945c3f9223991e8b2a68fa925c91e62cfe9a23e5a27e4b9a48f1fd1f23e95aba912e53b2788a5507)))))))))
(br 122
(br 141
(br 101
(br 114
(k 8 15 0x28c9729454e625da92479120ed2ea719453932529469bc54b4a8693a6a329228aa6e998a7252ada6a47a5e9731693a8a9ab04fb7d11297aaa31a168a94a9385394b1914652d7d1749d159885d94baf194b51635dd459c83fd7c872266383266ada8a5ba9697a6aa73ed7498acea39324dd394c5351324394e9b9468f262adaba5bac32f2fcbca62b3d7e9299c74cba4e9b9352a4a32d5371234345e6ac598a5196abda8e93a869ba3ede2f93550d2726661a6246aa450d314ce2e6194ea55f8549823298a5d96e21d6a4cd37539445a93558c6345d4f555bebf4d)
(br 84
(k 8 16 0x37a66a72dc2f8e64aaa67fb391c4a8912dc8b538be122954a4fe58cc4499a2a48da4a89b519628f15a4784fce66f12c7f08d2f4a851c5cc34cc4a8ea4ccf4165314a8d31d186aaa66147174cceaad8a8fa27a4d22cbf12e49916ad1948f052ca89647a3227b951551598a545f9324582bf67b2a54bf999171d55d4d67a7d538a74cd312ba8acf5451fc20c9ea468f2d9334dd5d3f9f562c1097a4c97a7aa79ac24c516a45c7f57d06539223f8da388b23acfc9f5189ec5c8d5751d5f89b1367f2dc5f22ebf22e9f8de2347f256a294d2c9fa8a5197eb09a73da194b28c4cebe8b93f4d2fc1c46d1cd2a8ac752914e3c9462c92a36a344fa7e2f9a69acf66256d2905fa296a91a66528db3d0c13fa2e94a545a8fe4889fa2d5d27cbeb10c12945f49c91aea525152949c918ba66bf3e98abb)
(br 104
(k 5 8 0xfa94cfcdf09454893fa3a468b14f62a9eabb672949547ad4bf)
(br 79
(k 6 13 0xa34dd3d295338a98a3ea12bb08d5751748ae48f1941fd1549c6f4a895d9c93c54309163f92e8a9a7335691522d331b53d34d1e29459d2a5fa6a36d3452cf4cac1)
(k 8 17 0x12621d8a47dfdaf186538fe2c4c549a673f2a294ae32f262629126147d0fa939faecff127a5a5e58a7a998a74cc8f0fa47a6ab1264fec11122933754d2b4bea29895b17d2352c939395554436a3d7d6152f628b514b54e7f516253549c54e4e9ba7a99a6a3eafd762c4bb28cad49d2f4cd83172a25b9279898524cb1479674c48f8b9452a2a197f174752b15d4754d9396e35c5460e862dd5126c50efe4d95cb12e4733fad4ff5d95d2ed631959d4b4f5692d49745447a8e4bc9c9897661acea1a7a2ec7d2b4b1bc8b54566659cbb1f5432b4593fd5f15f23c75c4a9ab1ae9fc22b312fc471f52b50e4e9994f1708ba8d763e95a266ad1f5620aa36abb6928ea8d14a34f49ea3a9591e8cccd4f3560a54d3)))))
(br 77
(br 132
(k 8 15 0x51a9c3d1f4bb21ccd152568a34f4a51454e0a2839227f43d769504aaed0a4795a4399a53a7c0b0984814c5463bb39224fa3e3b2049521c6f2bc8f262309fc6b8a85120c6121ca52457612530a94ad92a9ea3e98922bb23d290508eece9884a9fc81132409466f1ae3e47c56a69aaf41e49549caf4bcf61ec7d02b52e9ca9b5f4f6ce0a52f4f75f20c20e5e4aab6ba7f8f94621c952045092a5d12aad12f3a89e9d63e9892647d4c1027b2bca12b4fe549464bd29087c292a0aea321d535f24caf3ad9e2ac7)
(br 99
(br 138
(br 81
(k 7 13 0xada14951255f95260c92d6d6711f513095b375222c92b492ea3e9888fcbcff17e9f9fe98a768fc94a912fada3ec39c9d62e94a6235a3e298ce4390638857214472a495574a519d7e7faec61845ceaaf0bc8f35a165d861c75251871720440a347525531215872f34468916a6a2e468451648119c2f3aabeb67f896a9b5f20e3e89)
(br 97
(k 7 14 0xa5164b597d449e8eaa12ec494508a1a597ebe0ea5f1fc932ed259f91e97854cc489184a98c259534a12b48d54cbf5f1512c91d234ad46662508a89648c91246cc4a12fcfc98a3a1d9072fad93b45d3f4655f2629ccbe6e57d5d4f456ebe41cbe3e871794296e56a9240a6e9485aa152554d2f47cb7374ad13d23457328d23a85f1d4ff47e5a312066295)
(k 8 16 0x2b4bb2fc4a97650a3e9e97f2512a9e90e5fc5ca49314a9223897e13e44cc4a12b62f830579ad0a7f90e8fabea495a47a9624a9e9ac872a52f09127c812864abf47c92897ab2572bc97d451f9e8bf494d1556529c8ea27d7e689137f15f68a4b51466ce8f9395648798d6e5a253254648ccaeba9ea5e57ab28c9173455d4f49eaba97abea1a8d6d1f2e9ba8525e4beb65492a8f8951d4a8975392d49f0be10c5f0bf5fada3e6ea1cfead2985090b3d2ed1f0be7f9528b93e3f95a3a902950bb4693ebf21d07532924a91a5083a8a28fdc6a611a4a942bf2ecb79490e1845557e3592a0a29521c28afe62858b84f50a3a9429492a8eafca9688469a27b12268a14151269450a44a1c68a9a8fa556a93)))
(k 8 14 0x1352625aaca9ca7e8ba934328c518aea990e8c8be5bd6caf9869fa3218692cd55b98c7c7b286215863e902bcbfc1728955d0a6e846a24af2d4a9374c62bca507b4f6bab51d4afaba7b4fd6a6e984b71ec9f2953d5a97216a8927cc66ea144a93ea9306549225b90a52d3f5747523a57a3f3d0ea94a3a1fc7529a76bf3dce686244851225797ea892a5485a9e47d23a54a54bf2889ece4a93a9ed260268fd7e2b69dce50a5292a7b14a2be5785f2d4291a892a5470b))
(br 127
(k 0 0 0x0)
(br 102
(k 8 14 0xb7286ad96e4fcc54709f3e85ea6b492541eee3192c6ce1ec6bb3a7e959c4315e4b10fb39167c4a562bd175752b2de6b319ea9c5b92e95ac24c8be56e3216a8529ca32de620c67d1bc7322e2628c996b695a6a851239fa5648e62994f89124a48a249701ce464bdc4a128d3592ce5191464ca7214931c8c8914c571beb648cc57abb0a6d7cc34fe6a9d829ebe61b4250ac34d2655b05ecd4a956cae4ccfe320c32b85193ea7496bf35266631f)
(br 93
(br 138
(br 94
(k 6 11 0x2ea3eb5244a10b535a3e5094520d591fca907139952b59889248a641bad4fe248d61a8aa21a3e1073f47c7f50810cae249533f47d22a3)
(k 8 16 0x93cc4a1244af4dc488a250afc4c68a9b820c7e23873a9cc48748d7e5aa142e90e1e47f2c4912537f57a3a2c53d11d9894258b0e7f2b47c011988d7698ea8ea993120cb12445d54d7f4f4fe4a48d9f9452463e186af91a48947311ac3889941aa651acf7f2a651d7e62589227f4dc24d232894648afe2e95162358de2447324d6a284651cc790194f24598c289ce62b52453222d3124448a644a6a24f66248ad423ab53ca4ab89424884cd9c4f63b3147d2a43caca8a5662aaa8ea5a2445faba4aa4f632feaf9712555fad8af9653d5c6cf5398c5d0a9f05a93e5f947318b9395247116a095da6be5fd6d374fd0a51cc63a46447d4628cbf476a27112a5196a9107f27c2cf7f3fcf4492be2e9f96928c429873f2be3b3126962a9))
(k 6 10 0x3fc5d2b12545e3a1ad1f50e5a3ea448b9354c4531fe2e4694f51265223ea7c2873d4765243a622d296cc4914c94ea9))
(br 104
(k 6 10 0x22e24d2c9f4fd531ac3db897a8ba7e24cf41267e18d5e3fa8c5796eaaa624aae22dd714c52d588894e48f4c547370a39f8e64f9261292f4e67b22e96abea35391f67)
(br 152
(k 7 14 0x871fd3d2c51f54c5396eb89872f14627b51358fe04551d454e10a89162c513256a4a9b9fd871712d5696e9f8fe224931fd86398ff510935b4f4a34dc518fe498e6a72c49149e2e950a74aae2439629e8955254e5bb071d21d3d2c553958b18ba7c2b8ca248954ad1f25c8b1fca25196254d0e458fe4aab4a309a71194912c53d53aa41ccd6ad8f6198c61cd6e43946254a5234a928c17495399c54ebd)
(k 8 14 0x29d8d2b48f2a41ad6e518fe4795ebd4b451829d5f68ecead8928f9ad7b390a95192a2f5172bc7f29d7a46a2e4f92a7316e8f35d2429ec649895236e254a449598a5486b3148d12b27cba46a4a8f28ca909527d6e5492b27ca947d3692b124aa68a6d9d55ad91e629535cd91554c55f51d30c4a97ab795853d35953148556a3a38a5a48aa41ad12655254f51d38aaabd9c88be2416492cb435314952a563832f4aea5a5c62e2cb2b57cc52a4954e63b4b04dd1f175e7129ccf49ba5a4b6529ca7a2a4bd4e63a153bfab52527a8e97a4fa4aaf8bd9e9351))))))))
(br 93
(br 127
(k 0 0 0x0)
(br 131
(k 8 15 0x3cc9494aa29fa3f33334304fa35a3ea70c1a392309262948244c639a9d0fa8caca4a624c52d57d8216331a8c5ca1a66245629e88bcb51d29d3d25a9ecd5823e86e6ce9dae253cd4b750e526689ec5c99a7acd27a99b066222e958c333494a70a63094e4aeb23c9b44aa7e9584347d4e30b0496a3eaea624ce6b674c51f24c872c64a0e64a972a195eaf98a538b839afd4e91336a29f10e27e9947d29244b154408e419cc87244fe98c5d2a30a12094dcce6999a68748d4ea9)
(br 95
(br 138
(br 139
(k 8 15 0x15108512c87266b652d4d266a6962b8d6ce35515f10ece56c9d9ac7520c9548893dc55f1746b4c9621bc2a49a2e8fe4582e9fc552a52a596098b490914fa6641a3a2e2c48aab16351d4a9ca4755208b4f8de5324c832a53263dfd5f59c950dc6b2947f2bc3155b29ccc06d2548badc9d3e7ba4cafaa62564a57d8b24d25bf9a19b9cc548ba4a94a7b82caa491254e683428cfa3a9b9cc2312cc756c56c5952457b190620d6765c6b4dce663d449b8e51b47f2550a35ab663d7c41aba96a7aa4ac61fc83adc9d4731)
(k 7 13 0x126c50c3dce9298c9c12a3a469463b29cb3a4ebf946379254cd5f29c2149145b16e6731194f51d4a423507311c5322be38dccaf95e399828348c4ca7a8e91aafa8d4e2bb1923ab2cc4713054d4f66651a9ad1aba60a9c590de98ccc2f965828e8da3891d575339898a992c692a90418f64f91aa922cc54654e93b94286a6468f64f94a4990e8516747d3128676a39295222c11b678ccee66c7))
(k 5 9 0xb3a8658c8c45926938e6ad8db8355c6f29c2a6fe834755b608afd8d234ed4356d4731))
(br 83
(br 132
(k 3 3 0x30479234cd)
(br 135
(k 6 12 0x9f47c5eadd2d4ac9585c58145ce24889195d3d27c8960d9e928f8a38f90e3d96e95a549127d2398cd42c298a9b6708e4490f1f9a91f0e69dccd3ead828531b3ccca9abb1f56d7b19)
(br 138
(br 143
(k 5 10 0x186b1c6453552ae9ca9e93354ce54c55d2e7919f93f9ca62aea7aa924b0b3b)
(k 8 16 0x152488be530bbd64a9959ca1ad2b8b98c29899318de3b27a439ee16e990de7fb39224a9cc1823c8db51464995e837a969922cc5182872849154abc72a561be92a59490c3264733fc5cf72be6227b3b51c9559ca4c5d3b284fe4892aa595ec12762f46d254a18ba8ea2146bd574a14ac9551cf78c93b4ad474c4a109d8bf31438f2993dd8b7f27a27d1723aa99884697b8d2b75954c4cece98a5427699942bdb3ab6a9a464aa8e322f5294ed532dc4aa96c3043af6b6b3953252a6e8d529da8ea33f0a2489828b8a14f84cca3b3ab33f54ce53155545c5a146b3cfce545cbd0c69f04f8d6959c6529b98a10661a1c6196eac9532f48d5d4c6953dc8b8e2a9a5a7297aa3988b6ee02f692609aca12a5313f8be72d4c61d6d631699898a2629545cc1618d630531a9cae975f))
(k 3 3 0x26a4fd9d2b))))
(k 8 19 0xafa4b534dd334644ca2e458734dca12453ec52be46b562fa7a5b8534b3cc5498bd7ea6952869e860ccd3145e6a5bc3cf706393e72aa28cc5676a1ab628c9f2652b5ca124c499932a9933464538a9caa1ced474252a0c727d4243973352642a693a563262a7ab181ca954966229d4c394c7d1b0e7715424be94c7c13d21e6228a24a94e49122ebfa4e54a7258a528cabea1252a8ac646aa6becc549294a92662e284c31595d6a25b93299cc492a4eb9aa65faf8b717d1949e7e953dc1fd172c5394f542a48a49fd1717c8eafe057ce62756d3f519fe2e93cc53d4a9ef37061d66322bb59262e52f4549594f4f750a7251b1e771f8a89ba549721c5f2a46f57caf2e61283)))))
(br 105
(br 83
(k 7 13 0xaf0a3cbd3d546b683dec29b2f57cd5ad91f533341314699ab8a3ca3a6894c8c971473117ccd568cd4f55f51d836726eada1e2df4d5dcdb3d13d609475b41ccdbd898abf5ba994d494334924c523a690228a3c36abe92adcad16599a9a1b5334bd3b9eb06ce9527a23cad21d3327a43abea3b04608f243a96ce10ec1ada7cae91f0e6456768f28caf9eab6d1)
(k 8 16 0x16f13d5792a5b9461fd3e0fea38d69e85ed42518bac797d762a99cdc13f252e4819aaba1469eaf67f2a4126a6cbd472a43f92657a8e99d9e2ac727d35075468a3ae8731d49f15d7a24c4ef13155667b0b9ba3d070b725d0624902478514d77728ebd84a8ec8f2e5061ecec9485691e8318c3d5bc9f9da97533f8a323c6725c20c7159c671ae5e08321ced46a115d2f6a2c08bdb2947496e269e9a95083308e24ed29535534c4c19ea2a618e22d8768f56c9114c6b2865e1ac17e76a385f5cc6ba9c5450d8623c839d93f5d4a9fc152c349d2a5c82952a5c96a3c946c3478d693638576be9c88f27c939ea95290be17d264e4b535cc5a31f))
(br 131
(k 0 0 0x0)
(br 97
(br 138
(br 149
(k 8 15 0x3f92e58cbc4b8fe9280ee92c549516b8825e62a48e6b12528b85f29298add5347c25e5d45e6351ac9fd2a8f08ed443a85a2e855e5f4d18e3243a2d5a53a7a5b807f419243b97a96ad1312690e5694232a9cb154851d4b45d535e4fe8f2a423b3d5b91d4bd5110647a3e4b05d97a66a5d4cb72b2beae2a2a673d3fcc454e8abd95aafaaea68372baa69fe5e99c652ac114d57d623d88fa3a24d823aa524f56598aa45d2049891ab103aa35192250a8e9261751d5ba8447eb206d1f12a469fd7b4c65e464955253113cc11fd62ad41949494752b22ea3e950ea1ead5751b4c14c4a554d2b5f2bc254fe448c2508ea184651d52d24c3b255622c49316a58a56a28d2629ba920ea37ca53147d2ab707f4a82b46f28d1d6212646a553797c651ec7)
(k 8 18 0x1622c6a221cc4a4a7e588ca09a7527e8bab46598942a912f57d4b98a9aa4af68cb942c48ba528ccc498d6dcabf2d4c723c29d3f2c52f609512c54d25422eaac10d2544c55aaea5395241cc4a18b97e232afcc5ca0fe9fa5e954f45911746897d7632b4a7a9ca84f712a306b1a4a7212b492bca14bd395b89ed252f292b8a96bdc5d4da8851efecaaea51d748d8ca3d8f37139569515a91a9e97e4ec4ed2f52d5b5ba7e26e4acecffa892f52c954b4ff28ebf31096ac52f47dfe8ed194699ab6a9a766ea7e1539da5443a9a2a6a72f0a99748d4a9655c55ab141c658e2638d28cc7054f1a51e25656155d31d3757e633b535cb1f))
(k 8 16 0x2a4b191afc995845496251d0c1fd2a4b89a9fc2be8128e6a2be8eb05535b234c55388ea948b25420eb2a9286398ca36a8cc529d7f3107f1cd4e9cad299894a565a608f25289520cff1f2bca1639465fbfcb523c98931466560bec75fd3d375625ba7212b352a493264959314ec9563a3e3e7b89e93d6094298cd49ab9539099b42b29c4a3a7a15e6a329eec14fe92347474ce325893398aa428d82b095f988f236857e625353f9ccd55272c7c47e329e92d988a25b89acf51f54cad4f0f))
(br 149
(k 0 0 0x0)
(br 81
(br 83
(br 139
(k 8 17 0x23c7315f171a8abf5542c546ab5b2fe2a879355352556d5f42c5c54547a16af88f4ed7f3f823c6b56f1351579530714788f514ec23aa58315b3d24a13dc344f71cd2325eaa9291e0af496be2a6ad4954da89a27bc5523b3943290e61d4954b48d18dee9b8da0feb5346347674dec62eb679d9bc8756cb10693faae7b937b7b3f778a8438e67f2fc9ba8a35a7e579ee2ce92cb4ad58c550faf823aad4f57d4088a1bc2d4a8874ecaf5e8e6568aa578e6448ca8123aafa5483191bb8de39af4fe08334adeafddc871cc1b2c552336b9a3a97afe163c4b2b7f4bd772bf47670be90c204ff774fc964388d57d6d6b15a888ea76afbdc6913d29545239a9672be1731)
(br 114
(k 7 13 0x8faaaa492e7f2fc9c96739adc4191e509029e8319173123d3d32aa444c2d19276abab67f85f9fe47d2529bd894ded194bc1523f1fe77a342cff458e61bd5d5d5399da3e49d7c2f73b2a8e62bb3b4e4911cd6fa342c9dab68fa9a9ea6e9ca1763466ce2ff792dd1956d772d63a97aa6a5285898de6be8cd9c2bf3b98c7ea715)
(br 104
(k 5 6 0x2f5294c55f17aafa773754c3785357d3f2f4e767)
(br 94
(k 8 16 0x45821c7645d763292c7c285454fecec5a624d4b74fe7a4fd3554e3f0f4a415fb3ce46a248820c6d9da34fe77494a57b3881ad255313d9cb3a24a4a8112fb3a6eaa9c6a28f925010e728d1a8523f88254a04af84123d1f57d491ceb21b44522c29043438e635549c662564250ed2f574aaa6e8f92f57c2049522eceadd4d3f988458deaca7eafd9e92b72aa99b1247b2a8f95f626625ed3f57cff07fe255fb5a6691af767a4aa4a9a4a0d28b15957f22c2b2b6715e9da3ab9cfcb5a4aacaba41ab6bed4e624ed5f54cff11d54d529bb62b8ade92d9e9351133a99534dd7b4fd89aea9a2ba636771f2bd23ac8e6a487b1bc731323d95a459750e3f916478e6919ba4a9d4a90411545d15d0e578e671292ae9fe9884ec9b5551577bea462a4552fecdd743750e2695e2ad4eca4ecaf49523aca06cf1960c54bf)
(k 7 18 0x1634f49da62afc7c730dd6548e86ee56beaacc447e9a6ec644b4ad194759891e23cb51d154655344710c87246ad2c447b76cf4911f5567232a874eca5d7d1f9896221d5f2c54d2dd6314d9da46afcdc9d94b43abe398afa7e56d2c6f38a9a58d9e92b58aa6a247494fd310c5e2646989329fa733d57d4d2335b3fd3b04e67e98cee6aadabea9ac71f87aa4af)))))
(br 95
(k 8 17 0x2528b826250e0eb65253d08d4f7029fb9af71793b1645d8b4ec92b16a4a62a89fe8ba355d276a90524865d8bc9ceb1510a10a48a962e4a8f236852ab6c5abc3d84f3b359530b0528ca569494c9651f2b5314b4ea25916a93752504c64b272a4eac71735fe4e08339aa55f1548f3a8435fc45aa225ab9a548139abe59103550ba9da4645d9cfe14a56c9c75174a912a0ba93a54a922cdec69fe63178ab049888b50c6f2a5feb1a6a948e6454ae891235911b4e68aa77318ba32f7)
(k 8 17 0x1fe8bafef7304142bd12a548df3f45cb125e9284fcc498d45895eca98b857e631799b1cd18a9ef3705a94246a47174662a0c198e4e57a770b15d359ee49a66548c1d7d3b6895f42cafd2415f5f5df06b9d457b8bc558e4cc4492d2a5395292b0b304bd3de867fa3c39676395fe0e545a4a9527cff2e50694a1e9a9a216e4191f3b21d1949c7bbfd0f4d42993b63676a2a5a5ec655d535318a9ee7fccc8a8a6939fe22b3b4d67249c952914a4ecd6adb458f1f)))
(k 7 14 0x18cb18fb1ca920cf72969d8d60c2b3a5d4951e534fece23c7b3fdca8fa9c358be6e8863d8ea57afc5892a72847b941cee28e9ee1ef67948c68bad4af53a3e5f84a94a3a95f8b8a69ce4d6a9caba8adce6e35a5216a9cabc953de868f4fd5b0a5428ea45c2bd0b2d5751d8a8f2288da0eaa54a515075488a25c95d1f45142abca19cafd8e93)))))))))
(br 105
(br 123
(k 0 0 0x0)
(br 143
(br 109
(k 7 16 0x252b91ed335ec4692a4097a549b15ee96aec8c478de3386eb3065a29232f4b35c85c9e48b284bd0f25e8a72e45c97b233fd2cc714b3fa554e4c936338c24598e5ec551e1ecb34b44d2545ea5aa9a624aa8a4694e478479d495235674b11e63c55464a4b30ba46ad268ae29484ca543d966a2d7533a6ae50b2528298a5307)
(br 134
(k 7 16 0xad95d64e76a349c6695926c7123ca70a1145556f6afb0e8d1e471115348aaadac94a8351ce53d153b1b3eae8518f37b31d364b89b25c4b56326cc24ba8c71ada723d89b20c6d19c09eaca0d8e9715a4baba5eec24d97231cbd0f4459b453d84ba8f16653840acc3a8bd8ecea469024f19caaa126c970aa8a9025ecce4e55d5e5452ff15acab4a541a8e772f)
(br 169
(br 131
(k 0 0 0x0)
(br 151
(k 7 18 0x8f0a320ea29b08348d1621ab62f8d615c2ba8c6b254330a18aa655f4d9fc12c959d8ae4583052a46ab4912e4fe49812a6720ca113856198b68b4780dca160a4cad4cd5d5bd262e972389063f95ac312cb723cd60fea50a91c41c483bd8ba4aab4ea49c5536c729c638c75093212b3b56d8223c6717d020b645cec5ca520cc571b51ea58ae8aa36cec6b4c93d4eb3)
(k 8 18 0xa598eb2ab29514b5e856939524998ea30c7a0ac65d84a9fca758cc79dcf4cd12a7f2ce964f9524994e5c98e29641926951ac31cb329c29d674b4a93e49a3d82c187f4a4b929c930c748cea4794e14f3aaa6763f847acc7f4de96c15199a4f463895334a33f96653cec1ad8b28cfe246a759d2c932ed6f4d3444ca66688655d8ae4996f9ea4e35b2626cad15d294545f09930576b324cd1a5824c6b42d8e9552cbb49d6e6693b2150b22a4ccc34ed2b5915d5849bd0a9a99aa268cf52709915d333f89e938f214f3b49c9b599a2499874b3351e345234a47f09b9fcc2a5a66c98c15447f12c571ae2a66a4ebd29c9694e94a4e85acd47250a3c19760373fa5259859ca4c15ddeeb219abd5749b182bb24e7b43)))
(k 8 17 0x40cbd4d246a3a82b78f6a68c15348b296764da3c1466691e5b8eef64f94322a26d1e668c2999198b26425972a1d8c1844325d4647abe9192f50d61494914ca6e960daa304dcbe6e609614aa049528c690f4791d92228c994593666a3c5ed674bf0e37ae6767f09dd7d2a30531a2a1ebb09792aad4d84ddec4bd475b4989bab64d864543a956c8b2b6a9615072f24a545414a9251434ab053127c9b9e93d28430a6c4b2e55b1361828a984b925c4356a0e5e7f9d8ad9872f62c535414a9369c9395c5415fd4d5189b0f68f2865e2b260a9aad2dd3307b22d155bd2a3c9155755f4ce4a9ca3c219422d9874d972adcbcff3bb3b1ca70a5518a331a96d9d3d2cd270b32f54b4798f5d928dad1))))
(br 133
(k 7 15 0x96c8c454b3a7a6e057d2e5291a7693acc8f14e5e94b3751ce41445f56cfe4994616e51cc4754189528d4e2474b25b155742f6ba9187e62caf5b712b8a774718eb897b5d8a84b55d4ad9c2f53b3fa5a49d2e63370ba2951a1465bd4b8a9ad015ed3d1e0b7a795e96ae25e9acdb17a9698e4693ea314e4294a5e8db3aa3d672513356e7aaea4e4f8facb)
(br 145
(br 134
(k 6 10 0x4de2a5985994e38a34931feb6a32b624e5789a43d6d664dc9bd6c7129d363596693a6e3f92f5b2f6b5af25986125d0fada6d5a09b5bef6abcdca72cd1f2f)
(k 8 16 0x47ab665d9cb5ab6a5af6a2a232f06b57d6d4647af6aba0e23d9641c96a9a8f32e9659c5789e2fd6d3153e5ea72ce29f5959c494a14fd0d321cd82a5996bb28a9bab62676b5356f56c9b171b5ab64dcbd4ba98812ba5c575b7cdcfe33495125a9acc4a88b1f4754aacf5359a9687b04b75d972bd24c838b329a20582c5a4a4ec5b1ad2f18297d3d1ea741e6653485495392ec59a862b69e3f97b4b41c5190e35a0e4cd074a88392a99a34bd5d8de8da8d5352d204536ae92a72ad53d9e533511ebfaa6cb850abd9727d290fe8f54eaea7823cb3aed0c5fd724f929a1aa75729c132b91f55e146b95393b4a59751d53266b326a8aaba46a9d1f6715e4faba51a8e11eaf28d4e5dd3e4ab7853ae5314a46d2ce0edb))
(k 7 16 0x25f5327d5767a6d4f13b86a4a5da665ca9c12597acd8e9ba9652ccb29e56d6b52d51599972fa984dd4c446969993e66cd52613994a8c585664d88b418ca439424d8e2a324eb72f0b0d4e5e0a36399aad25c9f22c13430cb5469eaceb69bced9e0e65ca97534a4b74f44f66e949729c96f35334cb435772736c0609234b56e4aa744453d5b244cd92aed2d2b3299a850d664d94f292edb707)))))
(br 123
(br 101
(br 153
(k 8 16 0xc2d25355853f2fd175353159d5f2729aa9b4f15d4e51735a9aa8a4e18236a9c8d09e6153f97acce7454742ce989cca2315315357ba7873545615367e144751ac98aa34d5fcdc449464fd662a54b49c2cd52438de53a6aa2a4e3f9f4bfbe8a24c52750cb52a49face9b2907352946122b329d392a429cb328f174959caeace62a3aa6cc4a5a4e5293149ca235cdf1e12954abb854765e51d77087528daa5e0d7d4a42a70694a16b3304beaba54d369e8f)
(k 8 19 0x4d53f54c12946c56aa5aa8aa7894abb8d98ab72f474aaa625344ca2ebba9b5347ab6a794f26497a62a6ad65223d312fd4f56d4da2c9c29ca9265864891e24e5fade97a7ea29cc97b0ed64fc5a51694b0c8f4c563a7cdd0d1419897e9494d1f48d2d5864696a4498b8357d4d56d79505352a54b544a28fa5dabe5f841aa4a325d832ee7ea5a1b298b81cea6b0a6e94ab751434302b33057dc2917434b598abb4514a5a8c587361ac24b9f6fa516ba86cfe5e5758d435452a5290468fa8354aba86a8b172ee8688f4347f4def65255d33c7fc6a8a9907f5b9535bd1e868cf2552f2248d25cbb99e8f5986d57494c35410fa3da3d26b593d0c21a59cfd15949374a56d4364f0b))
(br 81
(k 8 19 0x11f106add0d6f47e6296a6b172e51d2dd394c4775363e54aaea4a522a63f8d6bdcbd3f26f1f5397e29d4531d355b4bf8b9725053b17294afd6da1b0c8f3fcb328610a448ee98d6cc12a454a9c730dabf8ba733328230541a4a6216f4122d29514476d698a8a99a87398f89795e8f8a92ddfeadacc59eae97ab69b937506728b23e4dd4d5f962c38a96a2fc4c6a61d531564b94ee8a2fd3127d679491f438bc8c4a55b9fa4648c50a1b379ca2e4e42bd8b96a6f234ed174cd510b32548fb7a7a9f99e27f39254851dd0254ca6870b)
(br 96
(k 7 16 0x4aca921d5f2825395299c74991fe8c8e65484cd5e569398f154d543115464a91ecc74ccb741a2a5296aa2ac33b4cd195ad4343ca98f8a5c5c6b1ed1d12f359fca90ec5b8aa929ca6aa2a1f3b53966c3024aa5414666e5a44a9424c92b539612565e95e4cd0ce7458b9febb)
(k 8 18 0xa0a73151f4b54cd43434464a92529caf68ca9cc78a8fa5acac50632b091f3152950d3b0c5a0a53152cd86a4a1e679434cc8692e21b19315164121aa158494a6ec3041cde469da52256a186972b0a3ebb022cfe8f56d0d29d5e6297256c532a54f4ad770a6ad90a1b9728695b57d5d6699c2e72990bdca56b62ece8fade282bf47d16ad850d05312a458a52288c29c9328b7f8a75ed6950c9912e6394253917415ac4690a549325098f39282639424cad31d14b5244896298a9c9994a3e63c56560a9a84954a69e4a54e4ccad1f3fd768791f4a4bf0a92c47f2555b5fa3f2343cb950d864ad232569a8a25c89996a7ab3149918a0a665a9dab2a8d0c50d5b22e466384ce55835a53f53cb94ee573958496a729f8ff4353c5f67d73584a749a2a6e87fd5c639ac2f93e7f88d37445cf575abdcd672949e16b7))))
(br 135
(br 93
(k 8 15 0x63a8d1726a2b65ecfd358ca2e98a9cc30c78cd35394349b9f8f24c9731f41c989825ba3e8385bdb60e57a933549d1756c4c96e39a6cff4f839a6c5f3057a86c8c9c9824c846582bd146732e4ff45d4e83ccc2858e4897a328f251cd53f4653b17c994357260a0e8ba9208925e82c7184912e412b254c64686986990bd4d68a3b92a0e228cb4612453f63adc6398692a8204b9c586c796897434b99fa8d37432669e9532bd5f29b3da09fe50543285194cca092a8c926a18b299ae450d19a9912a08a15ca622b9415dd3124e1b394c9152622f55e968d7452244998625c5324d3512e9892625d8692cb536c73fd6e4f5336a9195ccb748cc35b543355353fd832b)
(k 8 16 0x117678bd09945e870d4e4b92deb654a6c4d49b3068247a631f4cc282bd4b515436da23c4f51e9da3ebd26d0d2e66ac4859d3b47d255b2cf3154a9d071174548aa724e52599b1c3052a8b95e464d6c748c973044b375634326d1e54849418e664cd3da7b051f354542976745d5326e8a9daa4ff539411829d8da4ba828f2242873f4d94ea9a9aa90d6282894fc44a6cb152e868aa62136a1942892c48f9db1e3e0c19eac51509b194a71ccb74cd39a2aa4ff25a60a8a7fa6215347a867f1cc97224ff496663041827f96a3c8925c818f9195b48c952539368f8e650d4d7b8aa542322fa85620d73b4bc579368f8a8952a48f26c98a72b78fb1e56c3))
(br 131
(k 0 0 0x0)
(br 138
(br 93
(br 127
(k 0 0 0x0)
(br 145
(br 134
(k 0 0 0x0)
(br 148
(k 8 15 0x4e54f2fc136b7ab966254b728c589498ca9eb392a4e8ba2224495ce5172fcb117e4a93f4ac95c891757b0e95a7233d5c2fcb159af295acf3fb8c9511b6a34889111967f61cb727c93ad6922dc49722c0db511197274a96e88a56598b245cb358b034928488942951425f96658a22a946895db54131429d4295a82b749d4945cdb4d2732d1374949528ef6a7a4e8c94f136a3494915b89124b4f50517091505375b96692cfc92bd)
(k 8 17 0x57a7e9940493a7e5fb04166a7a668592845afd826724a9c85fcfc7fb9815632b35cc9b2329ca82bfb3a4e27e99c6527a7a8ca78b11ad4f95a7eb714ea0ab252582232bdae2a998ab7a6a7a45d490918cae2a0accc147e4a47ca119d471c4526ae8f853a66566d504c1176725054d4646d18255c2feae5267e57c95270acc657ac159dccb70b1a6a92b486d2f6834f2aa628c18c88d244a19ccace74544432d624a84a935834926d6916a9997f392c4c518b1154a82505118b9b62c4c527e9ea56316934d17a59e329e8a72f692c145d012824cd57574bf8c9195753d50c941825b94e50cfd3e518a31e4c52fd5226cc12bd7b3939a3e5248d47541162a08a730d4f1fcaf316934d1192fcc35c52b25654d269ac145d0113d2de824fd3355d5d286332504c9825ba333f4f946182a32fd5250ce4cb37)))
(k 8 20 0x18a734a4b31662925eacc48d256650a825e983252a68a5b82cd415cd495fc958e14163952a13166e94ceca9a4aa6a52658cb4ecbd28a94a22b331e93330a15892a988a9a969ea92734dca9a8aa3d351d60831e5aa2acca192a232b36d0d1199f96693a9699a6e13b61aa73f5058e8689d94699b1c28cb331e770d305379c9b6272aea6f3b51c42a6628299a628b0b3d057ab6a4e98cfe76c792c7c9ba3e9393747d279992b4cd3759e92ac82ff3b62d492f663895057b57caf82f6633d56567a8cad2702ce7b492f6574515eae28cc329c991ccb30c1a2a0259d2740549398a32fc56d47272356d63a633b4a45160293a924884a9572c4aba851b2949d0a515832b9294b4cc56c6b5556d5fd4f4ad1b29137cfb1ec3a4e3174b9fa562534b5753154e9ebf9cc9f65a1b17)))
(br 99
(br 133
(k 7 14 0x4aa6ca11ac57a8c2f946a49bab302ce7a754ed29474d6096cc49a94d6c9494252cdd1d5254686ce4175291d51e99896a3e562147b5f9ba2bc56e82a8a725d9e92ab79ba0ae4fa14953757f534d88f10a47d4d33035a7298dc5412fd0a99cb526096dc49547cdc529424aafd464ad494ed6916a17eb3d045f962b3dc50b2d37455c55e2ea5acea3d048b15757ace11ca1af9ff514ed3342cf56725)
(br 109
(k 7 15 0x8b9179fb0e9683092a35a6d16959529984aa6c3aaa5534cc8961c7c2f4a991ebd535368b61c932a4ff4cc519625497157ca911c6d56b0e3e2a257a3cad14661aa447d2b1fd3d2a58612f5b1ccaf23d4649a6e2f2f11e5195a05fa14adbcdcd3123d366181175356d44c32e697a8ea6b0e4998628ca52f696968952f48930c3a9865e97b17aae903513090eada9a6e3e99a3325)
(br 97
(k 8 15 0x1313fcdd4f2a65ea4946a6d456d49449682a8a62107512a23fcc65e9b0aed7cb747517609534758723aacafb5da8a4a2544a989aea3b6f25e2ba5d5ba3ac145d871062b62eaeb2226c9b96f68d064ad765f51a0a329c83226b4a858916b741ae651c6452ca3b6ade8c907394967f1f056c5d25469528c856d5d8ccbd3f5ad31495398fcccc8858dfc116b1bfa9eb75ce7e9c84d8ad8c8aa46a2d5f2a42a26095a9598d2c4397a66116b126ca95c44792a548ff5102fe95479fcb3abaf6c107f286ae11b571fd0a608c114b4a8ba3595e7f47c9426ca8a968d479525ec236a28b2bd5a304432b6622ecbe2f2b)
(k 8 16 0xa4c5d1f49498a735f272aba5e949fea9045a1ca9afb3b97c64588f64992524a3d9d4a12255e252a0cbd6b24d31524526767f92697a9b25458a3cc52f4ecb5a3f4153456eaeb6a9ea6a7b49475832715a4a95260853e324d96ea5cbd1d45a664eca7ac54b4f68e9daa6b596a99aa34d189a4a772593a5223575041a4b8797a962f92a969168f52527136548c3cbea20aab15454b4ce9298ab457d3d60ca6aae55a48b114d3a9634954b062f2b))))
(br 109
(k 0 0 0x0)
(br 96
(br 101
(k 6 13 0x9bade9fa8a5345467aa325cad8baa41754fae8ea5a93e3fa635da2a568e95a67cad4c66e14b4dcbf26d354947c9cff)
(br 89
(k 8 17 0xadc4c5c5eac6b6a7aaaa9e8ea9a8fad7274e48c952a5a732330c46666a096a465469fa4a266a494612b99a5485269cd4f8b88512a266af3aa9f4900ba9139d2d3d3a85a52d7a4a86b22d5b29d1f51adc5ed3347d16ada5615e8b10e318c22da055a28d1f55d7b19918ada2ca6a3eada83331574cca95896a49a9657a632b93d4c4fd6e5192b4fd5d2af4912a2ccfcaf2fd53a6a72a4c664699a2e2552b1494aeba97a6653d334ae9a75938af10a34ac4791494952b939867503aa2e2ea2c7b28c9998e4e08b28d062f9d55281568951846957d511e4a145c919234ae32afaa28b92b26695ae298d2e4e755ed140812548b51a3eadadcaf1592fd5ebd9574eccaae73f51c6497c9e46293275b57b5052f4e666ff)
(k 8 15 0x11f52ef639a9d02bd374bf14b5fa6e589bb2713756d7a5fa3e4dd554cd7956cbf47d5247ce456d4d5fa6ec5a760fe9fa9cbf5b89baa6a7a9c164e640afc653fc4dc34ab465254ff53a3d53491ba2fca99f85692a50a9b3747c9f8478d6812bc733fece1cc59c866e8e62aaaa8fa06b2a75ec642b4a153a3e97897d6c9fa96a4aaf5114ea5a3ea98b91729d47ab96a35942af47d330ee47a7a5aaf68bcdc975f408faf3599fd35494bd174cd2a22d174bc6311fbfa5e7f0958ca3d5b45959fec3)))
(br 101
(k 7 15 0x3169eb3a5e4ad531e46747ade2a46dc9ea9a5f511294bea2a2a5c235522cd534bea29ba534f54d234bc36a3ca962a2e2f4b42c53d16b1a5618b4908b4bf125898a61c5d523fa17332565492a2a49ba3abea6695d3d531535c6fa51d7fa698754eba8ea3e96116ada6717979a3270c548d2715128e2e8e9863fa5691cdd5d42c93a46b3aa329329552cc94a92a7a6e3fc9d1d4cd2b42ce73f)
(br 133
(k 7 10 0x2c6a7214958a6b39224aa3c4790a4a8ae9e93759d2952ca739a6c9f81becf374da9ea309b4acd64a48e8af94a674f26c4a4bdaa96e22cb75466286cdd473913d4d94b2bd6e998a7a52a714e59d4b98cdd4614f29d024493ea34a5662cc2e9173d26628d4b4f51633af485b8a66408f24a8bb2d04b66ea32cf061fe975345d2b4e533525719eabd1f25)
(k 8 15 0x4bc5b9ac8f4bcaf539122ca1a26c8f0d6479369795ea7434e28fdc45262e8fa5e4fa1ab1003545a054ebd5b85ea9cb72c53686d0497823d369da928fc95514c5330c54dc9ba6c9fcc6772f8b89795e92a64b154429a4c9ac3b26d1f45929495574aadc4c65206b9fa667f11f4bcd68b40ab44096262a9a98a6649494a5d2a9c91f546963cb22c098a4ba66814c492a5e57a9a9998a9ba52b145a3e56c314ba0ab24aa1a18a48a7a5193b4a45191aa905f2bd4956b1503234367213b524af40dc48bcc442d44506468f91651a629b25698a832792854cbe53a3eadc8d915450d22e122a895a9718a568ad174c529ea2af95af29dca44d91748d8aada1b4112e25c732be5651a7e93cc65eb3)))))))
(k 7 20 0x43423ca322d664a9ba19e1129fdc4cf9b99e9b13c5327c6f1dd1f24cbf2a6b6a31d47f9c92d5759d2551f23f5b0b5254914794696a9496abb3117e3c9465896e0bf9ca673d504b1131ce8b12246f1cee32d42accdd92c2d2f304db)))))))
(br 123
(br 101
(br 152
(br 140
(br 97
(k 8 14 0x29445a548913fb8a361b25d4a8a2aa67329f1b364e2073b890e8b9566cd854544cb4296872d4972a66e52895225571d4a4358579468745c5f226a631489a287f53c8b0a7aea6e968cea7a1e3617526a8b635544cc4cd6ea7248e75d54e528d0a5a06439567b143b291baaa2e5117145d3f514ba3497f1a0ba5b9ec3508bae96e489452a2a4928322c9729c872547f2dc16f83364ab4a6bab69448d903439455848729d555b62e9497cb22baaaadbb12442fce63591431872538f6b6a96364874e77e5f22e4896a4b8f652a2d129d)
(br 72
(k 7 14 0x4cd2f2257945d0355452f1b452ca6c8ea43a5231c6d332a50345c4fd3313706b8a522de2e73c6a345392f2d5031154522d1240c51286caa5a6aaaa0747286296aacd6829fcbc18b45adaab17c692a1275ba5e81a9d1714b33b6a74624a9d869621cb1aad0399c7454d475b926a7abe558d6a355fc1adeb2965a7ae3532ae3657c751565f952a5adaa2a4e669ba0654d038bcb50d)
(k 8 16 0x9994c7b25cbb2cc8d9268698a998a5a66954e9428b25e4b4f62bb1b24d0352e8286ad45ba664cd5b57e2ea59269791b2355d3154b2972da9a9c2d52696a068684e92a50a72c2d4ccf58452ef652ea63b9668f57c54d5faea6f3f22e671d116a7a6e5388d2a76f2cd5d4b50d5a82ba7bb8a5286cbd17a19174a45968ea9a3a50abeb6d8d0d99a06af12f50f06468b2d750d1b51d366824e4af1c44f2254b284d923aa2aba94a1ac10cf5c492434eaa999a3d294349d46ca919ea090eb6a8ca12246788250912a3d1412aa967aa64793a5091257cccd9458893047b15230275868da8e91246a5a7122d6a284751825a8973649d224b525557531c52f53886d749d504b6855cfd4faec0d554b4968a286ab65388a46abe4b50d15328a835dc1cce2ea5)))
(br 131
(k 7 11 0xc09227d2a4b692a448bca2a44a44af538912bc474af5ba74753eda44eadc71234fa26a5a14fc9cd52744952b5296bdadd3560e3ab6969ae95fbca9654a2a4d55f6929425a739fa96549775cd4f52ca18aa454e1069d1d47126a9691a892a56b3b13f2a65a24e54a96bb33)
(br 134
(k 7 14 0x2bc4b916b1a94871e50307d9998d99a82a96e54516c6352a064cc9993393a1d0329dcd77143bb9423eaca54a7e9d91b2ee8eccebe11da3ccc4be2e3da66aed0d034fed229446d3331687691e499a5ea1a36a9a0d849993b49c8ba834301bf16951f5533352a06bf)
(br 95
(k 7 14 0x14b15f236a5a7e94a451d498f73b2bd1722e5ba4e3da6f3316d248aa53a35268b93a45d5e9396e045a4e368d23d6d4745ba752209d488c6b715caea8b1712e4e8c68e89d48a4cfb531332b93549e3649c26b3b31922892dc25d6e9aa8a939373f8c6489f53ac3)
(br 68
(k 7 11 0x932baa6abe598aed7cc54cea687135a6aba93b0c2d50e978fe51a664d51552d336195d17127a596d97a2e8f14b23676418a7d4c830c55bd5daf92e9ba3b355a8634cd4b3eced0e10699abe8718e2e25c53c9d6d4e4b68974566ac4a9f691159aa4f3706362a4e45d2d869d)
(k 8 14 0x15d30e52b6a8a8e9234b4cc48a764d49549c93d758697c6c49b7aa68ba66509522c8ea3c828a1c9745c49a2e3fa4ec32a52a30d4157d451d5330b6a3aaeadca9a5e9cb3a668b91d5556d9da4f331e4914dd271d5695956da9e34fa9d1358da66b68a0aa6afc6d33a689aa4f1b4ceba8e8a094d6191ec3a6697a8ac516f5c545a6a3a99aba13bca8eb5d13b1d3eade964112f30e9654d1e15f93a1cc3127619222457959c57af94a9dd3636315172dca9895316763ed559b127a6d0499a764bb3654aa63e87d2452641a2f5f24e5a5454cd6e62d2d3b4f))))))
(br 140
(br 142
(br 153
(br 103
(k 5 6 0x1668f57c5a93b73aecfcaf4e6f2adac2b29412548b286baa5)
(br 85
(k 7 14 0xafc9de52f23ca112fbd85fa271657d532a54281b04c515f14a93a72c2abb2f3b94f5fd2f30c47b157932ebf96ed39395765e6ba9d6c546b6b9a72a5884a59796e9ba9e244c11fcadd3cb54786eb32f254ca969503a09be968c5a298d5f4353735e4871850337cc1b5e2d4fa88be9b28730d5153d5317fa9b12a3abf79112b5979c292a112309b237a1d4732e2ebb3f)
(k 8 13 0x13f514578de514dc9f8c2a73532baa593b613d8651846d47abe4ea947f498a991eb35ba6e0af59a5f6b2755b0e68f93aa5145b98ee8fa6f3f61a6452ca94793a27526a28711356e05a8db5138a3d452754a32a6ebd173ae9bea596e8f30d5fb09821ec8fa7eb3182b5b0d5f173bb8b7c2a7f47a28516d6a389a5291eafe154b4fe6e0b31b8df972fe9ba3ea58a59ad7a37dad5f0c12bc45acce68f93aa52bb3f17f53eee8f966c2a7eada6eaea3ea687)))
(k 7 14 0x13fb0d1d4963d4130d6b5dc6198f2bd67453269f9865797f5328a516a71f0a9bd96a5b9577b6349d1ccbdd759bb0b324fd5d246a6bbcbc56e5e1532d5829fdacdf5588f96b930c652a2d87372be5fa9e21d5f1bcb52a4a5122529122a29112353bc98a30c6f2dd5f31716ab9fc0ccf))
(br 147
(br 82
(k 8 16 0x47f2645d544fe8ab2af659286a9aa21c48914e369165d16a4894ea2a3645eb6aa99af49528e2ee91bd89e53961a993f2ee4796a9f97e9300594a364bcaf4fec2a2b0e868b864d534fce3551654897a5dd53596ab7b1868baa745a5a072d23e4a942a5a8a4cd6f30ca15ecd92751b28a2ae666ca548b98647ea66ca5f55ad9667524c8d1a4831c48f1ec8daf66c93423cbf47e666ca54a8a96a29535ccb520c7b30c9545d54516aa4aa5a26a66a1bbd74a788b986ab275772e6a9a2e61d1551a588d54c9d15352cbfbbd7445a2ea89172f5434599db413a45cce8a9faaa5aa870d)
(br 72
(k 8 17 0x2ab6d2f4634bd2ad6daa94b2a69b9575f2be5ab345c9992e8ba061c44cae239abeb345d290b332b051a16e8b91750d157a073a991e5bd0d7313c979862372f5855fb8ad6a9acd1740e5b77274fd050ea64ca9e81a2e73166a9aaca9ae2bca8eb5a2e8f9693a7e96b37cbf2dc632cd4331ad6a1a3e5f9fa5b8f61d2068bdbc8f2ac40eda7ee268a2dcab4bc97af65faa68fb0d0337d1725a4e97a54e2f431498daf6a29be5162f4baad6c674c505be057da9b12b8d0e5aa4a82a8a060c3b5a9eb09618bd0e8a25e1869d8ba8b432ac978e8e359d53d2d655713f6c246aef4b0da96941585796747b2f58abad4d5faacfccf)
(br 97
(k 7 11 0x12a5fcb4990e68fa3422cb7a29b23fa74ab4a91a5a8831fc874e932a2e353740d53132469fa553d97daaa5a3654f8115ea797e8fd144693a45afb6d44d6c6c95d4b4aa7e95d225955d4fd4dcd222e94d0cab21e8b3f0af5b4872d51a7eb0454aa227e55a52959691b15257a652f2968713fa2ca51ab3)
(k 8 13 0x54cb54b4adacd1733ca8a8216a4cc352dca917226f65b2dccf16686ad70222f5b575655bca75ae8b433f48b8b333cd268d8933e8a5447eaad2f2dcb333edb3340c1fc9d33cfdc0abab333cbb15da0ad4ab37cd30d4b4bd235415cd1f2b6a7b2e47b1e8fd4e8a0c1aadbc67436068b85a95e469124ea2e692ba7ea3e21ac147d265793a8bdb42dcab2c91a44a3e6781b5836d574cf3f49d498d7abe62d6e2f45998b527f530ab46d5d20a8ab325e5aa82348c14be665567e60aeaaee056d516a7171455991e51444af5827e81a702b5654fd5067e9333e9687))))
(br 97
(br 162
(k 8 13 0x132571ccc54fcab3f4a191b40e526289ad6e2e8fa34949172aa89ad8c0aaa5f25489099629568b906aadf5619fa743063681a2e9ba728198d5551c96a3f175acfdada165314a19496a950b2755e5b88fe6d734b5379f94b40cc2adcbf47eee819039fa34605039fa76527e903103beaa33f3f5475589fa2455b042bd1638a962f8b0c18ba6e3049753cb30aea370b1f8d9be11ac137d1f315512dc8b16b4a6ba96ace6681862cd68f96f5d40d553167e87)
(k 8 16 0x2aea33315ba8afab9a3f2f50c3184e46e49544879ba3e25c9798d8fe04a58d85992e9f8d68fa44555f4a523e62d1f52d76528d3f425e5f52a1699a064891b3f5394cd8b4dd7d5ed03ad94b25ccda875d4dc832ac8726e5585f21c5125f52691129114ea59fa74546662baaa94a576377145caeaca6094a48ca51a3157d46c46d1740eeecaada9718aa1aaaa99233f04a96b814fc8d4a4824fd8a949ccb51751b2ac2ea548948acc5845192245ca74a12a4f22445d513892a8d95691c5a965a7e8d93f420c972c94e4491ab8916a524499a725296d606ba7ed6c40d532fa8925d3700cf3a89286b1a9685aa65f2de6a41c09fa488c5cd4914e52917e53a66c5d757152cfd3b4f))
(k 8 14 0x50ccf56d3f2a6b6a5aa8a8286c5d3713a469338b91e8da66a1a1a752352a1856533ce26d2baa5aeeafa3627223abb3340d56459334e51eb6a975340d778b8389d48b67e2c9b8ae8fa2e37a1aa0a7ea79646fa7a6681a3f5323499a071733f52a885945a1c51e6e4b5615748d8b99e177daaa3174de862a74f6150d21b410bd33e735d8d88b917bba9f6d435395755199a850b4e6ee5994aae93a275634dc6f2de96b695685896a968716d5286d6093a62aacb742e667e97756cb333c4b852a355b56d554a51b778ba5a67a6f4329222e8d2755b9c96e679becbafa60c5d4333cb72ccc1284b333ca53a94744a5385aeccd0ba2a06af))))
(br 134
(k 8 14 0x30a2d3175bd5db0cbd654cc2fd5d25e45cea4edb686a0a950342caaa5213254d0d21274833ba662bf2f26741b088350d3328da24a43b92a3e8e25aa52a913757c2d4b3b2caee4ea722d56a999945997aca52890a36694cd7e2b95e5553f23da23d8b9a66b72662ed331add7ad65e2d28681a66858b3ccd03afabc99a36319a29fa8ea6a86aaa94bfb0c9c1f6be9785bd1d63314aed7c2938d5acdc4df1ad1aee5fac3418d8b0af2b527ec094ab6d745cd6b370a2ac78d9bac2bbb46b3a7f419d8b0add2757c772fd73a3ab647a769ba4eaf85faf3414dc2a6ceb4a6e5fd7e7e7d17e1c54d4e56154a82a52be671d)
(br 143
(br 98
(br 97
(k 8 16 0x52c5a8a354e86892a429e449327dbe8a9a1c8b10e892a4455125729c8da69fb1b12e2928325c6d164419f9163e9460993e95217a5c952448b0831fc7d3184898e9a2d92e52cfa4128c835150e6d35e56e961f45117d4d27e31a9c827bb083f8b6b4a96870fa9726ea3043d553352ea6277558babd129d236a2848d14a32a5154770a14546edf4d2a49dcfcb3b0848d249fd842fa63a489d98d61a6b0a7ec6c6f14d2ce726fd16d258d2720d3b1398b8899d96745051a74a759f0e5496641c6eaa2d421c7b4eabc8b1bc555154e966538b4a268a37d3ca2899a69fa8ea7e5488911718d125367e45a1c1069aad8c69f9ed3b61a58579667f0a33187e5995e871bc2bc514eada1b57151581a6a3a22c9fdbca343d8499aa654a9a8e8b52a48ec556d9de166e65)
(k 7 11 0x2823d95366d4ba793a99adca9a7e23753a7ade4ce7687454a354cb325e5e274975b84badd3708b3d9120f7614ea9f3b3e8b354d4b4dc1ecaa8a9124cc449f53f18d3b3b43c75171120871ed539d87b6d68a652a9664e92f45d5320c534ec21d06a1a752eaf))
(br 80
(br 176
(k 8 12 0x7118cfd1fa6aced4b5455f1be5e31a8222f434cc2ccca7d0c69da29fa54ebaa99eca318caeb54970fd13d0e3185320c63554f69d29676af09d3f56d4894b5054a2955d3f56d1165ea7e539fa875146a9222bc914ea6e529ee765b5452cc2754e9159aeeb1a0eaea7e505439d8a0d7551486a67d4cd6f270a7da54597a82598a51855f49ca92dcb399a6e224a8a82aeb54492ec5796b4394511283d74c6519269d296771d)
(k 8 13 0x2751b23d5f29e54d5f4ee8299adcfd4dc2bf4fa9a0e9fa66bb93f506767ea1ca99aa54d6b24d2216e5b2450e355372a6ae92e5f90651a7441ca94e946959dc7454d12a7a0e59ad68e8a9a674b50d6e454fd1fa31d14d52a68725cfd299063d94620e871ecc69d47676af09da1a5ea98de7e88bd0c5f9128d1b45b917a1abe8a83853d0e5fdec8d93a9137c8aa7f4fa98a6a5a8aadaeeb741e4e20e9350c6d17f7d5b4df17a8720cae9827e9468a9aa2dd3aaf17e6aa967755))
(br 74
(k 8 14 0xa63297e6a93ab74dc53ea6ae91283a6e99aee26f6324d4141d339da1c4793aa8a0e488afd3c8935583438b72a429ea2d52ec5f8472fc9754c915b9529d28e771d2ca4dd125ba2a9494d24f37545292b813b46c56dab1cdd5d2a227d1405fdb677152cd3f9baa31d4a4ca22abf58497276adaee26f3b5dd4ea797f270b4c747d3faa44b8bfa5add3ac32520495f9126ad746d9da9a29c8b16a539168729ea586948a0eb70d529d223545ad8c8b20f5343cee4e2baa6a86572356d0c0c9e9a2fcb31b6da94aba14e8d2dcb5a2994adae2a9b069da2a1f45d4544d09aa096e54a2a83ae8650caa5a2aa4ac7431814896ab394b27a6c6d1551916454fe3e8d23d9064b89707d244daa72fe4e1ec97548b4a729f8ca8a9b5490971a47d22f3ebf5ba758755)
(k 8 13 0x14fafc6d4b4ccdf474a582bb693ed2d85266ae93a94d0e8a28a49a35538ecbc1aaa7498a5a9c832ec1997a99a75374388b244a32d4d52ec18c973e97e51a763a26e948d67b20ca306ba9946ae89e872a64b9fa5189e9d57cec4ed531bcda18cfa5151a143b6a2a6d132598c67d2ba3a277355153b49d538d91aa728caf4e4bfa2adb55474b6a6a9da9a8e85b6d33b58d518a85395f3b4cd3f2ce4f370de609165f91a23a714a443a356d57d2cca2aa5d2fc17491a9a7e459fc4ee6e2d850e2aa33f8bea589da87370cd6f52c5f53851cec6149d4b5f98d3ac3))))
(k 8 14 0x9692d34666a12a2284d19693a8a8a9d552d1ec63454d157cec15d44d2d0bce95f493ea8296848af690ac6a9a6652cbecd5512835d3ed844cd3aae93b4cc9fd757d484fa68d25422d50b07d29d5d9da42858911fc952d50b48527730b51425a9a38d5ed379dd8c3e922b6a824e844cecb53452e2d6bb53aac9c53cb718d7b488a89f427aa64b54b5ecc691296769084496a7d2bc9d2a42552257952a10438c649a45425aace2a29513a7f0538fe635b8634fd5649a44b53e95f3ba4c7503)))))
(br 134
(br 89
(k 8 19 0x4ccc5054a9656935252d42c55c969432b525fe90a0608756cff158fa578a1b9b1e6ccce3a5d8af858466c290a6639a9281c7543106abacb194598e548e295a5aa55050b0b622e16a188cb0e5b57c959165da17733890b9ba9281abe5e9909bd0c62a865294f4ca672f2d416c2d5e8192b5849ca06af294732ee3a28450ca99ca5262cadfea333466866a9f33978b650a060d915263a84fb332e602e63cc499584faa6a4258a832b3363a8589ca663e9332d13995a4e85a2aa1535feb714faf8ae8ccd95aee63d9625a9274c4a35284d1e5332dd9a31250cc5392644589ca84fa399b2b7484c50d9526e61b2b54ceb626265484a5a7d7c1ec9949c7d2a5423994b3743c2948d3347d2e62db1a669c526184afa1ccd29543418ea171b)
(k 8 25 0x1a44593a20d612c546af17c7749d431cc15d58a0ca94dd468d93213968d434dd46831dc25e94ad290c556d505611255da1ab29b839a2a8bac672a3418c63bd3d2737d5ed13350314155855cad6e9b881cad46479fadd14a4754d2856e1136d3349320c9b906a56088cd5d3949c8e80fb1d8ca8693a4ca145c28d17469533b608cea53fd763fd4381851a54cd1421ccbb3e99a282c122c9523cbb28d271d40e36bf))
(br 140
(br 95
(br 145
(br 97
(k 7 13 0x4a455eb62692a5cc5d1f22ab6ad68e9723da2e08b4492a9d2e51d55ce442a968fa2e51454d16988f74b476aeb5a8a98ada4e92a5ca3a3ea2c7b9cadc9ea7260455eba9e98b412450a204911452453150537c6a76071b15e4ea968f8a3275723d8b5c7ca1ac6830e2a593a2cdfcb9948549f556fd)
(k 8 20 0x16d2f419da8a42ababa5da8e87174cc7d1462b77726e9ea96a8d95564ebf44a475576ae9caeab5956af1b53d2458245957674c147c8f8a0a74894f6725bae403dbbad72b2ae72af5184e89631a8d4b2ac56c7bbb922624b918e3e154a1275415d89bab695a824355abdfa8dd14b340c4e96305d956af256bac115e15f5b59d5f4ad5d54494a8b572ed47430bb518aba8c2db2b51abf13398bcc445d8299a06207411f6362fe9b9428bab6af026973891ed37c082450a508f69bded5db2a82ab7ec9c9c98255835dad371ec5057b2b2bebb12b48a6ea0aadfb1d))
(k 8 18 0x5454195aac2f53a55836aac7d609535f46b274a0a62c32ae73032ed0f0a9b045259ab74756b3f4456a63d982a0a3a16ba4aaf1d7eaae56095a094e9886f29d4a51c988a7e050abad4c215755195630d0573155acfd8d8b704596660adcfb1d46d272ae0658c8193145543a58d63dadcab43c2fa4efd15f989031aa924c6c2172a4a5ab89664b5231517f4ea06448fa6692a9e97331428e27ec6d872909ccc55b1cd1d0e6145c8ab68d578a32c65790247ab7578eb052d3f498842a725499b575ba822bc51a5220ca7142a525299b42852bd5b4194e7dabc74cd609beab9584a55babadc89294584fdada960576625c97eb68505ca14a9516b6a33353952cfdab8b1a5ca50aea148b2a497519fb5b8fd0d86061d2e7e091277168b98a4e55adc8eb060717))
(br 92
(br 133
(k 7 14 0x14a4ea9d230aba82afa167a23c45a472350c555da5a57d6661a154b1579eaa2d8a42ba85d90ab34fe5a999786950b3d29c4dc42a449f55ca759cb5758d92d29c471f48f50c5467aabc8c265260199f4c2931d4358be328e69942acd6f590a7bb8272bb5185f5ba6f579f95e1468d91c4a53a9ea3cc327ab78a85ba147716e7d46ca3174af047a4c77a594628c990ea94aae30add0a57cf5674f)
(br 145
(k 8 13 0x4f4b3d050ab34dc5995d2cd3d282276ba90a15165e92f574bd3149ea4236d0ca0b1c6d9eacaab97ab34cd6426a3e11f4ca0d3ac3163ada9623e7f28a98d4e562aeaed14958b1d1576bb94514b35adca361c7e725148fadcbb2f463a5631d9daca728f976618732bd775ae8aa3a1c5d1d11e18c9f5d88525c9f61823d5650a152f4766e0abb2a84bd2bca3051a154b316aba8c765623a994a517274a11812871250ca8a872b56eca173b7d463aa35c4597029f8514a517a89514a4914f49db8b0e3efd)
(k 8 18 0x29251cb41074b9fbf531a1b0c22aa2a6357115574b3586ae575056e262b0adc08559902b75e93a9899b15979fb2b042a4cbb90a29c8f27c731d4c2b75993227425565a7ab32d038e04915b89159af62a7ec6c23e564998e5d9871d0c48969b50a5752d476c2a0cc4df29497a3a0576c6aba7a968fad6c1cbc6354eb60718edb58161555a8a82c1b132f4e52d98aed7795897d6c11dada965e9896f1f37c17e9617683ab9fa5147ea8b3f2e27ea8aa0d6e3f432ad8717)))
(br 104
(k 7 15 0x25e9095350d295bc54a509d8a821636b29fd4a3ba5a5781fd4a91a2a57a14a19394553d51a5a779b9394bc99a7a523a9524a9268d96e96c54912ce8da5a35a954e0469523a8a349948afa6e9e9fc752dc59e92ada6e9f8da14af2522a65e59d5b4dc7529e369905255742a2aaeadc772be5224ca48a53f926858dd3d66c3)
(k 8 18 0x57cc50337c25f5b29d5e7ea8651aec988a2d7c40cc54b675735dd5e449032874b0b7ae93a96aa6a79fa0cdcfcbe3bd0cfda2d6e3e016d329d2063e9895f4340c40eb6a5add4e55b0c11ba4acd3745e4eaba726f8142b2c7d22a0b7e8a55a8d2f5251549c083ab97a9cc5d6e27c5093ea0d15fabb2cd5e819594f4fd4c54509ec6d0a3b95eb35956740c5756e51a7aa187ee256554541a2c7cae9038dab23ea7aa1a5f3761c8c0a70a3438d2b7aa657d6d7648cae5e9c848aa24dd7661c8d77524a77e9661029894e5e942b5a5659922b72ae071d))))
(br 131
(br 93
(k 8 13 0xb6cc5512be9dd04fd8e9f49795e0ab9796f2b8e82bd2d98c5423e5e4fd3ea83635ce921c6a254a7e872ac559515e48939dcc0925aa1d521cd6f6398c7676a724e4ed3549c9d8aab29189990b44263413888f4b44d24e16031d067a9896a96c8d0b9092f5057318e3eafa7e97a623993147d3e49ceca086d4ca623096b2314f3696aa0a42293212d647278e8b1a864fd25231564c8ee529024393f214f5fab9)
(k 8 18 0x3e84ed5e4b54b638afa4abe4ec54b90af2de4e5c98f2185a62930294cd53c547d9a81cd429d873b9adcdf149a9a8e9d94115f694857b5bae4a4aae57a761f4fd2dd0627b274d463574c752e82abad27d153a5a9d264c463245273f44fc26d25733eadce6bf8e863cc4934ec9f242bf33415fa99fc3f1bd4296a7a669261fc3f318b243a56a12549304892e63164a13fae50f5b89592a4fecd6709f2dd4e0a7afd4d6760c9f98a7a2a663d7e833b12b57567a4c9d7f1d4ccfd8d84f666a0aa62e733a48764f9271f663211421067f9896e4aa4e0f2248b220a7551039adc7f6ad1bd3aa29395149e773da09bf1d33428244c74fa3082bc7f488c34124e536664bc856e4c96a7eae646ab))
(br 110
(br 142
(br 89
(k 8 15 0xb9adc30a8b9c982b98512851fa8ce45ba64919edad954dd310b74e4bf8fa6e9e84f73eb998ab68b9adcbfadc7d374c69b4105bd363ebda4eb0a6e13db6e154749d5f9ca522a49f9575ed4d54add3998ccca8a929693398a460c299aa40c58aa8cb682525314a42d7494c5335b97f510a4d6448e3e42aa56e2897f4d2c5821615b85a52eb766cab1c6a25498a990c4da583a8a6f4f97cac286d69498aa792209950916b72fe9299850b67850a95bd275b97f49a08615616057abea7ab70a76052d5cd6e5f89698a58a52b7a7d252705bef6b4adca1a498e654b15865b4195abe1fc22ebea9a9a94a66bf0c54ad29a0a722eabdd7d2916c17455164413faae9e21d292ad160871ec735cebe55a846553ade631b)
(k 8 14 0x2e532b78f818b41a6ade5698a6e3d82fd726b20d2b2c4544a12c4c78fa6e98ce516071a8cac8b818a7a7a3297a2ce994ccc4952a795adc2f50360f12afafe36a309994ec195a7222e53aae81b053d3146c9675e48f93a66a7abe13398a14bd524a7224d928d8b1b5f8b9a0d332fc9929d2305362ebda3ca7b994691a7f3108b8fb1b50916939fc811424595e97985062a294adeb1d24b9c5ca4a52b3a7ea8a5a28ca6abc85286e74114dd2dcf2e5faa2a5898d36fe9fcccd622d2d53cad6eab))
(k 8 19 0x2648524487204b9aaa50aba40a0d29a096285cad4329d3728c9b9670e24690627a6b5bc7cab4dc16e5fce57b8fa6e17f890be4797f4156529a1a2d468b84197229e63434f418c6b22e3e57c97a3f3d26250a5a58dc4b94bc8b41a5231af74f53adc8f27260aba9485947b4598246a3f5d08516c57b2881a9d3e62143315233b0c59d88b42cc4c10a9314855c5231fa0afc24e62afcc7a0a72173a08f65898abf988d2ab8d8a1a46b7858a12e48f2444f4b15ba2c209223bae64e45bae2c0d067a9ba64a4a6f0b4c4a7ae65fa5e4e5731a4b9185af95f5ec3316d955bd3d272fe82284a1973394bc5b97ea1aae96a3e152b724441b88a1e9d7149c9142ca94cd067a1d5b9051d3cab3056ea798a531b59c5503))
(br 104
(k 7 15 0x51a94fd1325192f50d3d63a5a06d3adb53d4b53b5b88f56d6755d4351b0eb9a6e3fadec70359b4939da92b289ccee5a94a46b78a8a723c6f4fd237eae49d966aaa7a2472f5da5a4a56e1072f252b725e35897a9c5f56d469b90624c5cab623a8d492725ca5e834a56f3b49e2a25a16c83b4ae63d8de8948dfaaf)
(br 98
(k 8 18 0x14122d46b94dcbf0a39c829b6963683435c4a0ce676c323ca2858e25715ca2a5faa69aa5a48a6213b41a46b7242fd29c4c8a115b9dd05315192f7eac24f642b95d8a5aa69892f38eaad3677411120b151ced7298a97391612c481614719d97629a5192e9eae49d91bf4ad8516ab5b504a28ee5ba5d1528c891dc4bae6bebba188ad4d2f51539082a72fc83514994e90a4f5a9134b70ed734d9da5a7ec85871740c28245891cb4bf52d314be56b35b843d4c9dcbd371729195e5bce5762e56b6452f1729ba8339292979312e5419ca6f3b618974bca0cec12e8aada58673414c676c38b8b161451a46bb45c2c2b99da46c3030f161d8a69593b3bb4a9a9ba7e48d25fa13231d25392623b9065fa7250a748181c751b)
(k 8 18 0x18e56c951fd395c8a4a7d3954d86ab815d35ced86abae553334b32856e47983153f49483fd0494bf52d5c92a98921147312847ea42af27248d2954d517ea6290ae5769989ccec5153ba1c85354b53d4c4a9a7215ba6cec1b677395ca6250d151395844eac34d5ca633b90adc714a428b4b28d7299a42adbf5871740c3f51699a6259a2e1570af49a3d5f28d2960c5d492e52329691bf57657c1fe2aa08e2a2ac254ced354cc17240a1f23a69314fe2e293155853a98a1e952e6bcadaadabab4ab7415b62a98ae54504c47e6d5c81b72ab98ace47b9dadd6b3f529618b730c2a3295ba9a91a7331206071d))))))))
(br 111
(br 131
(br 109
(k 7 15 0x5da132b17e8aa2f354fd193345297e6690a4ea7e093ab90ab129cc343cab84ca5370ab4d9865d89ad0c9304dd44b121656acb162a8ca5266ced0b52d4da793e4497ea98e655986689511864d94a4dd262745b539a3872fc50e529a9fcb4a9652e6a9b9a6ae274bb5a4b3a24a193ab1a9cc33469226c852ec9730ca513a1dc61204b1276861f526a79da071d)
(br 129
(k 4 7 0xc3ac97ec54dc83524cd)
(br 105
(k 6 14 0xb95554126d3547c2bd224b89b589325441bd3648ac49b2453521d62308fe2b9865d9dd725295717)
(br 97
(k 7 16 0x35c614d6a22c93648a8250a74812e411928695cb53e8748c2467747ea22a291a0447a869f96957215caeca924c4384b8b73b4f4e2a094299ca5527f825e8323549fe93972a8cf51d2065656c5497296a5d6357c2bc5d9524393f3ba0a533d8b80f75924553234ac4ad194cd234fab68fae5173764282b14bf)
(br 93
(k 8 18 0x12243a6a35a32579533d08cc8d5e8ec848ea468cafd171239ea960a59e90e714dd5ba0ced298ba9e93ab24753325a56c9318c9f57c8d179097ec512120c9392690a463a9687d1dcb6a3ccaafc835252722e55c855ed10994b48f91a9252c9dac47320d3d48cbf4862e558959495654b466864b51999a1d2312322b354b51794ac42ae3a99a2e91c853e2472d25b1d4553323e2a27f4c9275591e57d245590ab10864ca5a4296293824a4e39aad5f2168ae4ff)
(k 8 15 0x1354fe42a71625393254c74d74b48a9058ea66132bf4ed051ae9226533524834750590abc448af4b4979aa42bcada8ca2f23588a14b4cd0a194a3a8ca4296c8d4e4e8a747483334285213367a58aaa8ec8d19639ae5482249347d6248ab33b35c50ce69f94e95b077f48c6a47c83245054b4c25fd051222755e58e4450e4682db6a61327f2449d91e792bd731d1ae9a9159da56266aaa5abf93893d552d2a641972a1a5b4b2ee579269f89393afc44c163b4904895eb9ac8bbd24d72bc2ab532f96a53a92938e94215e50923354ad3f0ff4993c85a2ab))))))
(br 143
(br 101
(br 104
(k 4 5 0x1352bd36578a35cd54d327b23)
(br 94
(k 8 17 0x126a1464a314244aac224a320c7509242b3a2ec517e4685fa929fd2ea6bb8b51674e912c5296b0a56aeb0aaa97e4fd5da2c663a8703da84b529e76d74345f9459b8aeced1754e96c2a0a1167b54d05082a4ea625cf76134cbb50947292a9a568bd2d616156925d514254f48ca5d16a626e47995674ac9d8ea8ca988f4de768ba132107b45c158a86a944b9539089d13a8328418e96aaced0e518329a67b47489295564e454d3b4b09da99133b2ad098b83d946628c68b89faa71d43d2cbba662949d8ea2e2948d2a68ea768abf9199eb9)
(br 84
(k 8 17 0xe23e921464a3062d2d2631cfcbf93a45172753d33c4f4bf1e4f64859e8b92e52cab2744fc9d589ec9e946971e6769b13a8b897274a9a7a6310e76678c533ca2aa68ecdd35998a3b148cafc7927658e8ebba6e8b92e232b098cab58f17459f8ae95cf50d91abc9da969fa56a789f92eb18cb454ad4f9189ba8f8359e1a8ea4e2c8a9aca33ca2a2ea9a9f239e9741c49b948319274747ac412324e8e8f1d49733c839f89333d3b45a8d8aa527651457a594f1fe460bf1ec5f49cca9d25d42194b52acb115caf17e4ba763245d272961c47d588ca0fe6551ca49722e9d62b0cd7)
(br 69
(br 149
(k 7 14 0x51e9e9dac69e92f230c5a3b0d2745c1f54b2fc5161a468bd4d239da9e5f92e2bac64da4e26ca125d272fc5fa475343a12149aac642c48ea590e5f92e41a84a5315869d2922a73b4854b4251762a6ab2ac6315234f54b58d1945d87292baa8a425353f938deb3a763152e28c0ca5fa2a9daaa3262b0ca5306a5b3e628329f70e52c8d0e186161aeaa26391aa669cee2eb9)
(k 8 21 0x5868f2760d0913f939aea7d4c186498caa550849aa669a956952505194fa0b12269a9ba95155c826ea529c8258a4cb6a7aa6d4c8f34c49d87479225cb0d8b3b27a9b82b97130a5fb36aaad2a8dde7e030f0e58d77173d2c2b8ad2aae0e8e3265b571c5cf569556a7235ed5b14a05895e46b9425615a73e14a46aa6b9438d3315494d8cfc8d4d5a5874ba29ae06f21d4a33a4282b14295534dd05284c362912af0a55755558a3219942578509224d8d2c54646b61a3cbb18a5091a1b5628c94b25d869d0be6d588b24d8e23285e3c8d2218d65d91a314652945196252c8c9b54d0e448a5912a6d1d77294d32349ea96aeaeecd91a2aa8d2956323155b0a2a9ed4cc652c4bacea5a7423a964b91952d0e4db1586b99dc5c9b8ccd1d3758e7acdab70d))
(k 4 9 0x1651d6468caab3d56d6749d21)))))
(br 104
(br 145
(k 7 16 0x3bac25bcd52f4f427a7b5bee24c8645476f9a9ad6552f56d4f50e4b714fc99156c8af2a9cd45a8bb22c7729e6ac584e92246916122a398c8b57c96e33933eb2b90af28f065fa8e4d49951cb7ac8bf2c47d644a3a7e5babc588ce5b94663a8e5f55a9614e2e553264932757ebd2b2c89596455ea595549463aaf354acbeaba8c749298b2b7535852b969594bd852c5552b297a5658abcc552e7309)
(br 103
(k 5 8 0x9398c2bcb931cf4530c3a6e4ea1956a34bc17359a1aa69b50ca1ae48922d5daaa5b21)
(br 159
(k 7 14 0x40d5c5557ea5c7452cc52c67290862d84c754c914d64e2ac9d204a4a9f3d2a7212a63793a1b55755d655e54458d4f49c9b31692a8d2d538ea4c8ea7a09d2fa4eab56eaa1325f26b3b18eaa93b1d4d8ada74ab3148f29d5e4ed2d59caba5ae2c3aa296d95392c4b08b1276d33527a485172f4b5546b68e9672c557555ca8cd3)
(k 8 15 0x14918a3894e2cba92753d606933b2b23b88ba3d2f0fa5eaaca74993a156b52149d51abc2d47d55b5c24b57ac98e5f88b29cb12d49b264486ca9286b23d6aab318a1ab29692faa86b6264a852ac8ba96302319ad6755ad546b91366b95931d56055cee929b29858e924f244564f248a9661e4327156d72c445d1e97a5a49c574b556af499271565babc4852db2b4a2429cd653b2aeaa4ecab92ae546173578de5f9aea5a5a93136b761ca79d97e90a5aa598e0a33b2fd4b29c4ea9655d645a93a55cb572a311e2a74755d5e6b94735d534ed56d33dd6d1d))))
(br 98
(br 129
(k 8 13 0x91aa2a5936a318b2527b4556ea9b5c2332927481129252bf5b94a16e8b8f2379947b24694a5ea697a9d51e452245cbd2d28b97e52d6f290a7a8ca726d229d14e4dae6959ae9193a792256e2ea06a31d2a222d3f5447f26d7e45d234e54b4bd4626ca8a4692a2f2f40a0a12e9b2fc5367228516b088f170a32fc8c45c153a2b6cd9ec26d459f8ad9dc9b5287b1e5054bc8b23e441b97e40a5f390e2c8a4a0ef59519255fc8e52c3)
(br 97
(br 139
(br 64
(k 8 14 0x471945d2573908cd64b15cc32cecbe23ec2b7aa6d396aad85ca2cb52728e9e4ca5897c4fa5cfc4197d27641d6672a9a4315172549422daa658a4245899c65154ed6d5cd212ea524b4a1d2c1dd228aced2b5a98b1362dac2b691638ceca6cad2d2e6488a625aae95d2e72970915b553458a63576d244b94667629b294ec27f5d63551616c69ca5a15529a2dc462f22a2a876da593b2ec8b0e29292222d4b2dcad2ef2a5cd84b6ade616964597656d4bb0ca455ee2bbac62652255c9158c66b323)
(br 69
(k 8 15 0x295054a52134c515194851512e52a2ab99d997b1d2c83485532926d34c4a509a5a9505454639123292ab2149a5ced1d5cd05a99a6a19151b54b2953d465092c68a5d12eaaab2909a63694a0b9b1d3561959732931516c5ca8a975853f09d1d52f19294d39da52514a11dd6150c834852934c5cd9126d215ca5241d3418dab5c85cac3594768669cfe973905fc2aa2d69065749d852e16b2aece51e9e8a5a77915847128627b6d5fd25c5dc44896241c6551a2a12a995d5853d4642ba969ed345b4eea89228c8b2b0d645294b54d2b5850ea2a12119188b23c8db4d245092954614aa892e77584874644671634ea2abab65f58dc5724f4516b6c5ddd2b0b11d68ac3abaa8ac24f5726998754d7f5853f55eb36d52c1946d5088a3a94a84946ac8872e49934ca33883a8da9284ad46b9529dc56cae62d5b2e48a5f58dc65323)
(k 8 16 0x1234e47f20caf27e56d3fa595e9694b2456d2c53d2fd2b2ee472924621d429d4842465fe44af9caa29fa328492b0ae5a8a352a7f63514caaba574b54d2d34ca2a5ab0abab8aae2c76d95a7a5d93d4ac56eb2a2b229edc5094969723949734acbf1b495cb5192324c8ba90863175194da5a259394f54995a5c1752e25a72958e25d8db4b13d9d83cd2c962daa28da1954234922a35dc8d1e12131a5c6d2945153f5453db888ca5e9248d3f29515524d3b1a42a312e6994a91cac979a69182ea5d231e4b7a592c509065a9223194abb2965cd398aa5a12120c55b6ac2ae84b17c43ada7f4b11d4a2929093fa59e52d284852d52e69a6d7277)))
(k 8 14 0x297675dd574f54351c53e869d893912b56153eb6a5acb054e5499485ca5d6d2952f60ed24897e4be9a9fd25151093890228b1941a7a15c1f5438ca12774f4835cc8d212c258afec0862849c4b94253d485611b6d20eeb92a25f8b224a5c838ca720775cd2c835b53d91ca6568b1614aca34f4bf4ee7e534ad906604b1a2cac27bbd488831ed4956d3bac82f906adacf916868b3f9485b702b0da53f46657294953909ca5c4f408acacea59e5196b6c29fd263a90a0aa9))
(br 105
(k 8 14 0x2529748c8f15c29d6154d474f54a934dcb91534ed47ad9ae9b9ee5321002598cbb913bced72948a64f49482845d2ba7624cca5f26e6f8552815e86a30ae94ac45c82ba2d3b4ad625d9de471708b97a7a8bac291c34918ee3295a5c8b90612454b1751c8f296958ee8bc8d461263da33515c4ae92e30aa62e4a54895a22c7b624bb5a5235097e5e67a0a15d5b497596a729287172e4cf0cf1ed772ecbe6bcbc596533b4ae42bd)
(br 130
(k 0 0 0x0)
(br 93
(k 8 15 0x528bb3b12f57a4e0f761245238e84bd1252c753d56d15097c650ea9a7694c8d172b0a79de3a1519da471d5291e1233dc64a4a32949674aca6a934b12b8cc8ea24cd1251a6652d2d435648cab323b0c750e2e91913a948e22567729cb725699a468c89d48d194550287a8c765ebd4848aa5e5194a4185450e69116464584f646af4ac9b29a52a2a29515161bba9739466660a1bba97395464669272a4b0ea8a5a9bcbe8a4f427b234550e0c250ae5478926e9ea9615bc4cde435313a409728a8811766e14c5297277464a5a04a94dcbe7622d374cc43af45c8875450649a669ba04a313b51a5e584a4ab2949632752922ec3852e69696a94a4a5640a5eacc563b17)
(k 8 13 0x47cfc572742c54f2b2324ec8b32247cfd2b5ea4553038a7f1d5ea564ec9dac54d4de2e4955117c4aceeb12f57722e52a5434948a2cac23cb1ada5292a729595e8a8b8b92b1c51754c8b4a43d97e258874a51754d1e915ea1aaf14e418ee9ea5e968aeac54b4f49dcadad4a55313950aa2acb2a2291eae95ca5bb959a989d98c1b4892b9dc4650eb98ae5f58a2e2e3d93f4ad174a54f5c4594b79ed2f508c64288b1b48ea7e3d98d228bc657ab9))))))
(br 107
(k 7 16 0x1563293a8b09d157211c4654587d6155b27ead194716645b515a4ab69a8a23894913a511c55b51232528529fd5b211260ad56a597c4726c851d49325d3aa163cec2b642329028ca9a8ba7ad32242a68ea6a92afe2e5389be2ca8c74a10814297a48a4a4953a949ed6e244614d4711539fa6a5ad3f2fc9b25d4b94a858703)
(br 95
(br 145
(br 140
(k 8 13 0x2c49905525aad030e25e90a8728c32a51aad7a2c651aae562aaab81a440ceaba6eab4bd7a5d845a1cab1454773f4715e5622c51d9f4dec649aec5dd3d34962ab8ba06af0a32de9e28cb721cab5451da2858d8d3f22a9a4685891a8b36aa3458b87b162b8a2a10a712c6ba50aed8e1ec6925c831fc50a74852445092b5c5173f95e2455144aad7ab90a59722aa7f458b8f60ab2e6aec795d52d3f55d71a3cac20d0a3a96128447871244b122e14b92b65c93248876b69075da2c5d1609d40e5255a7a8545d550ad38d1552c3)
(br 148
(k 8 15 0x2ad5b45aa251cd42eea658aeec1c94a885ea0d77929620e33d0bb5692e3591a8b2f4a9bdc955e257530c6438963f97aab234a9db57950d4bb8a6aae8a1545255758fb1aed734540c18ea9972ab2f503496c6cd53c1635c9632b5853f5653d494495614fd714aec6abab74b0e2508a5de5775c55b92aa45de7a58eb618bcfac7456ad5b55eda16db8aa34508536ac47f5c8579064e944a59ae4a8b8b82bc949962e06c3)
(k 8 17 0xaad4454d735de3a3e99a1629d3344898654962b099a9aaaeb3254dc9a88a94a454a543aecbd125294d22baae2e15e5bcad252c6929065899f55c22ca15da74bb88b55906468559328b28577635c892a7a49aed8b28457057bb9625eaad5f17a289166a061c4b11795b58ba89512444d6a248ada5467eab52d7ab92a50310e57aeeae8163693e93a52aa422ce29fa968183548a6abd55c963a1450feb95de2e92ab61d8f6771354955b5b51db0883494b693a92a6b17a2851462a6aaa8a963286aaaee551868a9ee7d61368b1cae6b17475728b2b657892a853a589174d52b2850355aa58739)))
(br 129
(k 6 10 0x92a6a8c9355154943d1994a9ec313a55a3252d1728e925ea244b93b19c888730cb72f491095d268a2d34b2d25eabaab92a26a21f535455631d)
(br 97
(k 8 16 0x4e8ca42ae4711623fc642c57225d478ca6a87ca539232a68ca0979589b194965256942a9484a4a32121aad6d192332b2ac8aa4295a328b0b994a4a8a8a5958cbb072992972b6a7aa5a5a6690a3231c8816ea2a52448b1b51508b69d425ca7445953192e841a4b292e46b514b19564da3aa9454aa87d24a9d20c2d3574eae52e62c558feb98aa2d3304b9578aae4ad20c714582aae4a51d4a92b4535729aae241c5519b1cae7317)
(k 8 15 0x14a285192251d04eabc87418d61512aa94492bcc6b93bc5c8e84194654c765e9aa2a15d94a7aaaaa29686753112274a52bc44a2d726315152aaab0a32d3a2a464a5545152a28a9462d35131d25131d8b88c854e9294a254d464b10b142e7d128a95a43844a2b534bd7ab92c64b57d6453da98c654a962f4549cb48b2af572a289fafa915a433f6b4bd5351ca995a439c6d351a49522a27d12258972a4a153f8cc75572b))))
(br 129
(k 0 0 0x0)
(br 92
(br 134
(k 5 8 0x5c52155c9d58d072f21d3db892f558f2a299b234851926c8197a2e66a7ad3)
(br 145
(br 94
(k 6 11 0x594429472ca84ac72b4fe96257655651597a2eab274515554551628f653172f95a56a195eacd951528a8a8a2a04a12ad454e48a2e5655558571695151432dd16b7adb2b45d3aa3)
(k 8 13 0x5bb0c0ef8242a7ea2a1c5958630c4755d1da1f332f0874e84ea1c77056d163ab2a9e86a30b8d468684aba1dcb721cfa60d8930799aa8557333b575635b62aa6b068ee44ab234b6a5243acbad29c556863e8ad1f487d6a04c8b06b6a535da2ac416a4691642d7441a750e508b120d634fd5904090a87c0962b6d749d13f2756543a7a22852d2b274be5762d63716186321c114c64090e8aac4322c1ac67e545634ed3fb8ab2224b8b06a6a5236ac6ba85162c094212fa8d3c5469f554f56d58d59b8a7546c7087618c3224ee558b1ab2c32248d4095928cd32ac17477b8902c306d3b95e0be36dc50ab1aa8a6ac49d2353d11a9eab217caf235592ec8758eb458a0446a9a22902bbb62b08b0ddc8d448509867d2b4c89141b4ba4591accac2a6a528558d768b17))
(k 8 18 0x1ee9235a7e58b0d5d534bd25ea2a7614758acb452d5565149728cb12c64ed353f306a389750eca8b61cac18651a925aaa33b5758e584c34bd5112f2acc328d165e9912acc328cbda8d942acc3588c358977995155d40a925e92285102b5958a320d435ad4b0c8cad3b5888a48b0d332d4d39fc75774845d8a5cee7ebba666992b0c39da573950d3356d7b4b8bb1775b4fd774492b34c5d8be69ac469cfd331a69ea7230d3a30cd358af6970bd52e9a998b108728cc650e774d5da7ebba268a1954869aacb2699aed774fc274a34b8d63b976c35ac5d15)))
(k 5 9 0x4dcbd3d5844bccdbd90e63aa68ba8eb6102cd28b0955c8d33))))))))
(br 133
(br 149
(br 145
(k 7 14 0xa75193b8724aa0d1d5728eabadac3c852f1554297ab7c956117e97cd5572c6a22ab6590ae52d31d5f5bf068896ea3816eb95ed44af444bcd1d7eab8a3d7c992f45894eb2aac2aa62abcb932e8e96d84c790c74a394e96a6ab796f97c253d09ed4542ff)
(br 132
(k 0 0 0x0)
(br 110
(k 5 9 0x276b1a8258c948b267512e5650d275a0a9c8351e8628a233d)
(br 138
(br 92
(k 7 15 0x9dce53d1792f54eaba766390a8ba4a9ed4455a7a2778918d815b51d2ad1ea1d24c0aae24285b2a4ec4a6a28c9389eebe2e90a8e8f29c55936b2b22a3a929a92f53a7b4359e77694445ea5ea4c5d2731d9b59ca79d97e49e2214397b0661d8390abe8529d110bf90a232714951ceeca1473b2c4bd14e5baae2c48557e775144521be8b128c7f2f4c193b492d5674446595a5ec863b55)
(k 8 18 0x485272fca1275352142d692628c3a748b18e4eaa688afb6d2ac23ca1a498a3aaea699d842d2589444baa8d395952f50d9159caabea2254d7d52511b694948cec24e9d4fd4788aa263c756faaa6c51a2e09d48583a4a6e4ea8a86146a3a234f55d1d2c42876db491751d5f519218ea22abbe84cd7e41d1cb7143b4847c5d4757d4665cec2ab215d5461555d51e4e98abca8e2eabafe5bc76de49c9da73171274451daaa86beaa2afdd4aaa22b14f4a7ae6c3abeaba7693c84476aab6a22a89518b91193afea6af))
(br 159
(k 7 14 0x29cb7242b944463a222dca7584cb23c29d3a2d91e4859b63a6c31d2daaace6591e5396ab951cecc898aa0961969619e9b62bb3d5d5674442af16b2e0cdb4196131c6f2a8d24091e5a98a9b244625655c6aa5aae547274cc63826d4eb7a0263972a3c3a664185a9635f26d1140541314d249cc713a58899a872128d12b5266275572c5275797a88d55571d)
(k 8 14 0x2c7411f716ab28c214d23ead662d84a0d0521348f258a0288a72444fb5318a11662ac69ed252d34893a8f4932cfb3b11e2148ba8cdb5a8a31cc8362aaa06b559b6733e9472dc6b62ac4e69784791d17518be65ceca70c558d0521b096a88aca085b69974148549a9c9cd2af05ad55252f672b384b676b5167162b394f439dc96fa214484a34bd8f3b11ea38aadce4327b2ae45396e5caae054d6e6f4dabe5556360d6754d567332c9ed45258b90a62a8e6396ea39dcf58f395a5014845197e5589b23cbf63d9595444832ca9298a285066d91123547611119c9394b5175192d4457eb39552ea6595d399f42ad46bf909b7539395f29cbf2f2b90b3aa6b7a9e9b32cafa9ce62acc761d4f57cafa9c912a5473b3dd6d1d))))))
(br 134
(k 7 15 0x2429ea0220ca3495335b8fa9b15c6725ebaa7aac9b6112a31cd33116832664211297a6a8b4f646a709b90a6a91897cb5250ef214f6b2b932c4b54e6585e95951a46548cf5b0ed8b36ccb5cd5e44521235250cad6672c54542a739596b68099646d544be6ab1aa69288d5198b3936d3dadacf2d4dc9cff)
(br 146
(br 110
(k 6 10 0x5c53b49cb131cb7149a1a46a727b4750a76ab9625c98e0919ed255127497a854eab12218f4354c834beae93899adca72acb918ea22b231a7a8aaa3712e699cec544ba4eaae929b)
(br 138
(k 7 14 0xa998e5593b6906293a55ca9562ac5d6435328d2341055ece62a7795a0aaaa49412aa9d8bfa0d4d232715758e2e97a8e3b94625e7728ea0a2e8fa1856e42a0d4e4e53831e8d570915b6e29d27c8b2e3435bd39484bf24682b2ad2a4adb53a7abca893653aae9da2ec4a4e0bfa3999a7ad29c9855bd679dd964213bb3abec1d549389dc9eaaa18bf5bd43afd9692b9)
(k 8 16 0x28d5315d58e8e29cb79d956af31d4b2fcb391a42a9e55855a6cb3ac655a9e76b94244194e284a7499a6d7282979562acd2aca7615334d3d872fcab08534a5e55ac49d57847dccaa91f4f15facaa6b9b136704d95e55c8676b2aa22428bcecaf2e68b902359365595eb3d5eb3435c94b2062eca9166d93ab38b3d25566386394e5596f499da6c584bf47881a995654c17e9336d0a5a93b29c9dc5eb28f2ad624eabc9b2056a4690a5e97ea89565ed24af15c7720d5f35a9e2964e956a3478a3c85391568bace57d6551a1ae6b68ea24499432fcb75e9472ba55ea74329c3b93e05fd4707355c559b0aa74f4f52f5798e297530ee13a58d0cbf57d64aca8eadb165668623c5954645847a8d7b712255f50e9f515ca1323)))
(k 5 11 0x21543234ec9b52533a4a46caa87275253355d3ba0c54cb15f90c051d424d7))))
(br 129
(br 107
(k 8 16 0xa115e9244a73154444f8d2a994a5e8a32b6bf584bd2dc52e7288a7d8b17554dd07113f5b94e81a88ff31d4527e6397ea29fe7d122bd14ea68489437d9f9ba9d9c89f30c50abab6a8b15030c7ba8a744da4722b089162907491c4a129cbd5b45b9f5434fcfe520a151d16539fe9d9377717a1849b5bd942743ea2c7326d6e4b8d65e9ba9f4466f190afd86762b71713ac329cb09433b09154ca39489da3ab72f55330d3a7b9f8122c54faf4c329c26ca3b094261ced2e27230cc726e929aa9ea10c3329365252217794b0c9b18f5350d454b25)
(br 128
(k 7 16 0x2ca9cc5062a8cab9bc5c56ced4f334515599bab6a7a32283451f4692352e44c643155a51e8687827e86b1ab44590a3c902a6b166f15276769b2fd111963b94a50a1e978143354953b17445155fb0d0d15a29422b954ee82a5ab42752e3d98f4f4d912b39834ec53552810c5a68a559c7d9d90e9d31c1855a1a94aab539961554e8e68acccc72ac55cbc153aaa75a759d8b43cfd7f1d)
(br 134
(k 3 6 0x4e5fe94a5e38a9ccb)
(br 110
(k 8 17 0x8b2ad1713958c45491e49b4bc2c4da888b125e51aad1732e82a4c549798e419450a5c5d9555538a3a8c474dca72ac3aac622a4cac27d3b4dc8b54922a8996618c755d1732cb293f37558b3cad3f4ed3750d4d31511538a7654a932d0e145456cf412055130ccb1451d6ca61d9c9795af265a4618b52d3bb2aa4559b9ac505995c54957551c08a7489655f53966d7757e8b43097274a995a6e53b15461f4207169b1b4cb2de8ba7640b52a18fa91dd41b47757d4f50e7291abb1515a3eabf4558c650f)
(br 140
(k 8 15 0xc3102539871d45d3728ec3594975dd36a1906538a28a748f224ba45811863a8ba6ea314b2ad224396215258a749713a488f64bb15863ab2ccd0a12ae2e8a84bd6d7b62d3a99997174acab45430265a4a48a76c24acc2d6cb2aea2c56cb29d1c4cb2ac4453a62aa68b2315795a2e15d536ff235b67eb38a5997174552b3229597557d57316b72324665cfe8a66ca58613a5198e39ad699c5c297295e4b18ba1e55861d7ca795a9e88d34a0831489624d986244872c5174443ea52c31b53a17a428daaaa44c321d112b5573f0875369e9596e588bd28cb729d574ac2c4cb614b2445525ea768a4ad8e2aa53b169121cad55c8e3abf)
(k 7 13 0x48a56a326d3b2fd610a29de462a42454622d424e838d84914ad53295fa764db0d3b539865bae68b97aafa4627e91d2d7e2f55f54c9b05eabf8b9fa460c68bd24bd28a74bbd949b4ad95576962f6d32912953a2ea1a9e4497a81a8c764ac5))))))
(br 139
(br 101
(br 149
(k 8 17 0x57a7452d0ec52ac56cada2c73a9986b117a4b852a1cb125d3d1b58b094051526e247735a515cf9fe6d91eb3891a2cc35f4db1bcffc38db2c41b6734ba3cdd48cd312e6db1458cf501ae98a9ca5a698919871536c4673a50ac40ee8923d46589b6c5a890c87b78579bcff21cdb1f45188b28cab61a467f837a8d2315e1c11e77618a164d532f4e6919670a53798662a3d4643dbeb63740594fa247551a7b151464391e37b1411ea34f95e438e62e569465551234f8e63795f373fd16b1a387723c87374630c6aac8c5c91ea334c4788a9bb899b9515748f919a73d5dced3329a52abaa587fced4952c529bac362a6a54ca9b14dd26a54d614d6eab1a39491722f37562a934d466662da4ddd418a50dd587a995658972c8d55674cd358aa0327)
(br 132
(k 0 0 0x0)
(br 134
(k 4 6 0x2e7133dada95465eccd273fcdb)
(k 8 17 0x2c4c52ac912bca984fa8c22546295165eb14dd2d5af372e52748d3329a619fe4985ccb15067f472aa62ae75b374c39389355456d46a5aed3f30c0b5449170a548b9554dab12b69e92e25d3d61a6e245474f4a6926c1cdc30c914788730d3a22477644bd5cd6d46c5414dd9d86d18ad7a9617ac552e8a5f95e972c4bab0662cda6b574c3284a925c2c4da4d9465492e61b14bd51e8b3f35e6608fb8952b5284a8d54bd26e2a33d52cbd5cb144cd5b5a97251eaa51d754cd8a27f755b653270c349972578a34f54b5d88f2a4c3244b95895124cbb5e8bd2246517a61d2c54cf45c8ea5798630cca8f3325497aa117b554e81b4a9bbd6c54aaac2cf5412e5832f4bb952ba9874b172c192247ac58b4591c64a58579465495658b0aa5a2b674fd7f466665556f59caf4555b1863990ea59563eace28ab0adb4157cce7701))))
(br 107
(k 4 6 0x45d454a6eb146d454d3)
(br 95
(br 128
(k 8 13 0x9ad452b0a9ada57570932251a9fa52979673152f99d24b4a6e9ea6a4955d2b4894688f1ad694f7264a535151ab9cd550e6a0cad2f4dec65ed674acb3a245f66eaaa5f49155ccada32a5659e7a0b247913675551b8199abc52a7e0c5a4912a521d062252614a5d224af55c23c855295644b228314926ea2da519506c64dd472755155ee673958b0a5627513572ad454dc2ae2a5288a9dc47ae68d294e613a5591f6744abe671d039ac4694b94a1253154a4ba4d2b47456d2b4751eaa8d6af12e8ea565952d493145d11d4a56cb9aaa46abe2b7d4e825d3aadd5d49264a92b4a10f24993356d2157942a594852a9b33455572925a54958d5750a2a5a55f2b125a0a7a95a52aaa925484d6ae94a4a971b5815089d23c8d133aa8d67357d6e8ac3)
(br 140
(k 8 18 0xb131cb1a5ea0ad69994625aeccd0add8e52a3946938a4984b14294234a2ca31dc58eb62bd45a39b57666d34935dd3f25c4a692ad849962564c1d158b5def72948539476ae274af1dc932b64e54931521215268b09d4d8ee399721dccc2852d2bd492c47709b4e8aea9adcad2ec3044af4a915cb155aae628ada7b8f50d57085389529ba4a8d5d8a3aa299d5ca32f42c55eab88a5e91a08a43955b1d5c674daaf54577455c85ca2c56ca14688aa0afe20cbad0caf28a2c5265098b5babaec2ff45c4a665e8499437fa09434ccb5a8b5b58aae4e2bc514a2a8290d6d5952eae6b0ec4fd4bab9562bc3592ea14eaa431e90a4f5b1acab579722e4a1a57472eb5b145bfb563ba4ec514595b5e499251c48351cb9a1ab729aba2d8723)
(k 7 13 0x1494a54118c2a5765e88b2ed3724cbd57963234748a9ab2bb5b95856ee2acc8d4116d4b2574994a4252ca12bd2d5895aa494234a3c9105d1a54248a75214595b52c9594bab95c0d291a1d4252a7552c3)))
(br 149
(br 110
(k 7 9 0x5790a9f2048b1429ea0d47a093e29652e7a9dd04d69d13ba18a14b66625b4158d194a4a3ac6998eaaf35ac4a4850ca4914fa46c5358ba14257955496826b4cc433593624aafd24eec59e92d1cc7f466825f50a32ad95e8b15e998af676828c865d16b1a8652775899ac3)
(br 128
(k 8 15 0x11d58d4550d3330c8aab623aafa6e66c547d11ea539841946a1c751349115294e61cca323d12a187317da4a32a092e8955e8a61abc0c3ada3d430d84dd5e7350c974d4c30e66199f58d4556d519ba1ea1c54d651cec8e9860a551cdc9730e76ab81e696771865488ed454b4926e61a833b2eb15090deb4e9d10d865593528e408d6a1d147d30d5e151399469b30c274831dc731f5516195f45424cd4b9254654133417dccb1e99d04b3d35435754d58d97a1a824dc9b51a93695790666d15120219cd3626d863fd8cab2bc5458549535399873b0ad97a826185725cc351cc72ac8626ea09869b282832a9370779ba822d9ccab57d154aa1)
(k 8 13 0xa2b0ccd2d4588b091b894bc2bf12b15da24a288530c8d5896a4e85a8ca81524a358b5aa3a5ea1957524a1949b4c35d99b4d04eac745545715b69684909555291519dd15632352e825cb12b89624898f2f55e9d8a2d4ca3252a8a95272e2a8a5297c54aba5a579419dc8d762c4a1296a2d4428c5d2c52da2a5d272929496241a5e9ec5452ca5a068252e532361a3a0472925da2a5ec349c56d0e50546979515cab6a5a1d2f0914fa8d122929da8a7f20c58a5ea5d6d874d34c2775b6ad8630e96c18baaa2a3cecbd4254b51c8e32c5)))
(br 155
(br 110
(k 3 3 0x224b11fccf)
(br 128
(k 8 15 0x1832b262d255b4cd15504a4a8a2836350b34314ee315363692e448fa26c932acbb50d15a48e71d0224a71d565695ee86ad9494cd5b5354150a1aaf2b7912745d5ecb11cc8918abb25d4a50ca30a0d6d7b14ca35be8aa11055e66811a89a294a4babcc54547d3340d245962a5518d618334a8236a3a9323a39c542cf630d85e1b5268925d5ead47892a8b410979954121851485ced8d55534e630ebbd6d6fa28eaaf09c9751a2493045a3f06b989332a8262ac62a2b1a9a7351c9350a942b78347ae6ae8bdad75d5a68662aaab1c55373b)
(k 7 17 0xb113a589ac9eaa25eab6b1a433b04295ab12f51eab34c9b25a5597d625212aca39da9a6992128cad82c48d4f70b4535a433b91a92bb1a6999770d054cee829485eae42b745115215c8773b8c9265197a5493e31a3a249029194a5ccec486765184da8e9a0b19dcd73b91a3b195da1a1dc9b435a6c5)))
(br 161
(br 110
(k 6 12 0xaf115a093e6747f58a3ccf14b6294299a2a274314d6a11e4af9e8570bd5e3395a409368b5cc6d5899ac3)
(br 128
(k 8 17 0x173bda4f2ac3524a31734563a61ab5090a56191255a850d276ab844abe4bd14692954114d4d68a9da32c350a2a56d334744ee8a6393b55cc7528c4296c32beae0ab49a94af30e777b5244553f2954b55e3a25d5e8956a1a8f18e55c47284832754aa492e0a5274af2ba89c0a854909ed6ccfa5d5e8a22a9325c47685775689651a9a3bdecaf2263a28e972944bd848912fb4912a6a3260d5b224af4bd1410d1256a2a2949d284afbd92eab9da129b)
(k 8 16 0x13b516f68f52d2950437a7a4f646cbaed1d0ee4f7160ef155d89ed5d492be91a82429deb60ef2949cb94f57348551a582062b3b102528a121516ad25c5052157d16a5a533d0512954b0fae6199414a6461fd2e77478a8d2c54696974ed635545ed2f5b2964bcfc5cea6a2afa1215250353a0a53154db0c08aa6a14ad2d49f4797a0ba56ac55612e9b1ac284be9d92ea4a2c9127c9293a5082ba2d1d2ad3b42a9a4dac5866985f4de55cec55465514811b67669d3450986519572bcc313ea3a7a61ced1f235d89f05ad07274ed45ad93e892e60d68326ef62f6ace1eb623aacd2561a58b922c2c477459468f142428a14096a1fcee9b4bb0cd328a2c33b52d5b5ca8294976a2ab29f9dd2125c5f15e90ac29fa054b2b628ca3ced4b2fa2d8649d4528a9eae606b3a8bb57acb0d0669c8d8b190b92eccd506470d)))
(k 8 20 0xdf3b434772d485454a512612697cce3245952c5374a0840d06e63862d94645a8b414b89705bb99494b5571023ba42589462048b2d4a3c1ced2ec58c9496eb0c4e98e0ee499524193aa4a669ad8d4a4b8429cca324cb1a859a578c1986a5a664e95f29534655dca91a48d50e04be91294d25350a525e82a58a59548f554aaa9654c958687d5e8a3140af99d052ec5aaab4b46c1b0eb1a3c4cd251cd2e9a94a44a750f146183a0ab2a3c3a6a87d1450897a8535456c6c5aaa25a7a26a8aebd5599aae76db)))))))
(br 93
(k 0 0 0x0)
(br 127
(k 8 15 0x13b13ba1b1c9fc650f1170d07550c2bd6ea1ca42bc57cdcd641b2e54b163250a7b2b057c652f13f379fa1a59c8b4ecb39675949f22ca0a0c7db293e97a74b942851d129f2a55f2928ea8aea2a26b2a54728c7522d5eb195aad051ae4895ea090252c9b62825e40a14693588327aa15262a918f3436396287850c7dc88a34bc81b2a82578af588911222dcb9a8a82a3cbc35a8d8b1995b0c4f4a7555190a521d465393748a5a3eb16962c6618ff2955451ac4a7052ace48d4c7f4396210ea51fcc324546c514e41aa63e9863f95d18650946a51b4059c295546adaa661a7b5558a2e568aa1acb)
(k 7 15 0x13e5fa8258d8c97126a4a665ea870d474c31635dd9e639460733bb3d36294a9a564d94b6533c51563a4851d955742847d8c9721d6d5154f49d6e5225d63126958e6619464da66a792e8f9d834e52149529136334eb69b044a8ca52529b2a48f2aec737252136619cc53512a31294ed123da8cee55863a94894d90c8fb19a72b50c04d7))))))))
(k 0 0 0x0)))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 102 238 (0x20000000000000000000000000, 0x10000000000000000000000000000000000) :=
  (br 117
(br 118
(k 0 0 0x0)
(br 124
(br 143
(br 103
(k 8 14 0x1414cc9561c5b66cbf37c62a6aa89fab502656a54afca32bc9f9a84aec6bcad4dfac89aafcaf24d8766c4ad6b5927ccf5718a147415ea6a5f92a42a4a999be929faafa3699a86c3e84a0a378f55c57a8251aaeaf9be5fcd5828703cce52b5791b4ac8dcec2058a9a9fa469528ea549aa92a0a3a9cafd6a4fa5c9adb52a3a90a1c932ae8712549328d2b3390e8d2a5827e82fed68b504a937d7a4b95961d3d1a4855044ac958a1ac932fc6297e3191d4d44996b4adb48abc8b67e99c6297e549fa2a48d4752b4aa5d6b47)
(br 79
(k 7 10 0x4ccce92a364b99237ae464a15555b6064aadb711fd2f40e4a8da5a46cec7522c995652312f43b262aad0fe63a7e2368e18e9fa8e7d5d4afadabda2c6f9e82b5161753218f2f21c54aae5cc8cfb511be2abd)
(k 8 21 0x1512555502b44e37a54a3588d24b95e46bf5354942aabd234b54a56211d5e96b1363a568d92e93325030c78ea7e8d8de5789356a6e63ada3d8de5191e5784aaca3ae1c24e96c74de32b12e4977e99262a4a4dd672e431a56ba90e8dacebf07ea4d7a5a97e9ab1caf8acec16b2f563458de6e02b62b2b44eaea39823f95cf608ba1aa24aa8ebd30525324b14d5194389bad443aaeb3a5ab140cad5792624c49b1485234a94ccb502c526b8ab2afa6b1d3156a43c652d4945a856a663096a5d8835450e5d264b92a262a4d7a57c558f2f1154fd259baae9a92e2b418d6b1312c7b1e58e4388cc75574d414b24e3ab58cb1cb085ab1c4a91d564c7baa66aeaca874de329abf52d58812a3a8d641a961f8965d8fe670ca8756c74b909ca96c515b5153c4daa31d898c52a254932a196f214832450e5dab4b93f62ac75e99323)))
(br 151
(br 91
(k 8 17 0x27a43b2499021db29b9123fd54a1c55394ca624286554d8ec0cb944e4aad09b37c54a12b576af8b2a3a7264a069489ca6d330a9aecd94d85dd1533455424a9bcad1923788e94a9b2589a36c518a2ecc7244c9a1a66314a12b5339eaaa26661214489768e8b29898a28abb2453d30e63a2b33509bca914228495aa8b248a624286b1264290e3b8f24a943558aa6626bd13f4d632252bb1b4c918c2465231a9a64c96265ea3654421b24a12bd1b07713caf31d5325632a1af29291246a448db2aaca9a4695e4cab62a17aa6abe2655b1350c9b84549699324998c65353325976a12b44ad4440ef25e967a8a535f89d54bc95a948ad266a281cc4b1a7e57a662654d81a46b8c9422495266a22be57ea6b1de5339fa6e133514dd3391c663ab5)
(k 8 16 0x264a912545532193154b5254fab535464b109ac65130379ba862b9bcad4c88ea3ad44388b2649fa8aaea39525a8b915a4f837992b9254ad5187d5496b5150ca18aaf4464b92844d2b5355a91d2b62a11aaa9434d575392448cc766eb551cde4388ec65470de43a7a8cb152d58891a6a50906238df154fa06af08f8e8ee9b98a464c523a5d9424f686bd2e62a2b4932c4bd22a588a3ab49f1bcb923b452a4712468e977155e8ad5ad4424d634c8a6932bfcfd374ce3b1913d2b67222c795693699a1ca915c932ec2ed426f5ea3292b1626c7))
(br 111
(k 7 17 0x14543d1c32e2555b472050e206329eac4a92e52545437855d624694f192f6be568712aab14968e9f0aaa455a4792e9286f2b62a5484392f5f4fe32c3050ec32155d595e96a2c379122585629f9868a92f4327c7d2d43896b314963a27cb523b1d4fca72852b1ae8a9ba7a5c922474c1a7b455650a29caf19c6b28414f1d478d650cfd375a8631445d4afaba669ea1d2ab18cc8d0d)
(br 103
(k 8 14 0x4d55958983552dc24b97c1986aeab225573bba829dce4608b75ccbf58c74102674756a5487d19d6d4749f5198218c4fa6a9cdb431c75624d45b8549dd2e51916b55f92d4753f50539576b3472822544f159258fa8eac4c3af8acaf46f504c1494812beac952a8a86b55f92628ea2538e28ea6aafa7a99a5431986b127e4294eb128c9354a5aa0916a1a66bd15551a829f8a918d7e9984590633de46358ad492997496ae9da7e99b168f2b)
(br 155
(k 8 19 0xc508e8eaa12a57a119a6c74c59fa8e9353caf2b49cb15195453f62499584b5475578985eab54324c6f4762a9aa4a84c8c9a8c921ca12b49ab0e2a22b3b8dad6a3a1289afd0323a474c929e5ecf551187bf85aab51d57d9e2a849150af2fe2b67485478da06266912a54129cb5a724e69a5e85b4de99aa28c99d5f9e95ac50bdb5a36a68a6ad4bd5091a2395348cbf64857dad771ac4ca84c556c544fd7a2b4afa8eb5932bd4892e5791b155b1a36bf112379323b92a1bc919dd5357ca6568ad3189525c59264ad35abc2be28599a992319594ada6a4698a733f5ac7626b7)
(k 8 19 0x2855129c8b1ad5ea7952b5304b121cbf24c9f098d167abd14d5b89712f4f5446737818cceb721cad4948b57b144c4fe0eec32dc2851e44c0cad5a8fa64a429ea5aa393e5e8bd4944c8999293e5091d5ea8a244ad13123d55b2925bc962a8abf1d5aade26132afae31d3144c98a4757a47525a38bd4f9251224791a9ca8e569124954d8ead58309b1fc931bee22ec934e46f2b69a47b149ea668eaf56e13daea833955c4798a568fa3a93f2591c4d8f3f42515))))))
(br 127
(br 94
(br 138
(br 164
(k 8 15 0x14350a2cd5214c722ca318d6b4dd43ba9654a485aa9aa7534ca91424db12429aa2fd6354845d1d632cd2741c87589868301ad6b53abb23b3af259a76988a94f52734d356263e4d4a730d2783a7c48d2745a9e618b20fe8b20c9321cc35090a13e3fac685284bf1755227d31354c3624b121c4a90e9396262491dacb128661cdcfe8b2a422ca32b9623f93e1fca343986a73cab44d4a9314c72fc4f98e9b97e6fa78a948c588d3434d51693850e6e8d9fcbf41c27cb1ad8d227cff273158691)
(k 8 18 0x28653d4755573ac9a5510a7a897ea94b41269521e629197e83a64b8a0e91a87093ec6194e5aa0e26c9f4c4b734aaa70a122c6910635acbf41ca78f9f69f4c41551628ae265d6b4c54e4897ead5484b53bcbb5ab5aaa56523426a31f58458a5e91a8ea1aa337277314c8a8d553751d893ee535d16751e5e1614ccb4b89791e5274c91d596d3552a66ea89712b4d515a9ba36a38d2a1a36a750d7924c711fe3a4898aa960448d2f3172e83a86a8d6461e5e8eafb099e92f24f5550d371612fe4ea7a6e54d1d09152117274bd43276a19e6b284ab4a891b545329eab31d989f7530878face2d986598cbc1d8146d61152c08f33d132a5a9e3ccdd2213254cdd5929cb48b54bcb34dd43314aea46c23acf6c694a621c41c45ba7a6e5f9265a94ea920e50ec229f8198a6529a39376041a47db08e2b530c98a86998e9f735))
(br 143
(br 154
(k 6 11 0x4acbf4f54f3ec7f314a7a79f63f94eabd3cfb989e4b5475595b54f3154951a4e8e9f79730e7da0ea7aba162a39c88e97f674bcb14cd549c98eaca629baae2c68d2aea32fe9e9e9f729)
(k 8 17 0x4bd3d1239e87f569a65fcc4919f684a5e6a8a749ce14fcb4459265396a9397f1d079d949f4bcf2aaad67098a53d3d1fc752fca751d6b5565258aa2ba93e7f3ed2f49cc51c34f2fcd509c9e6569fcc5589666393e709aaa796856a733731cd52a4b315a9f2fe134906aa62a747551c39d2aca729485568e7f29d235655f29646d3952d2f518a1b1ca32c57751e8b2913e58cb69f2b13e272a2a7aad2ccfe62a0e5f89c9aa7f1c4c55241ab635c49931c24e90a89fcc5b59a61c5393549f21245a44e9264c75996862eb52f3a4a7a7a6296b590f3af9a6a898b652fe6219c9f14f519164698e53c8b4f97e5a9c41fca7a792f2a656c117e1fd3e4be569905e52a7f29dad565329e88b27a7f4acc15897e5453d2fd45234e25ace6535d))
(k 8 18 0x149053b5a5a9cd4d595e66ea8a36938a6cc5554c953872cd43566571d3ece941c5369f315c55d9c8923496ab4a6a548518e493ad250ea6a15a44d96ea1cfc43b59a52b4d4e91464fa7e5098129aa1cfc586ce9fa6228a8d206f2ad27cd6a98ea0f3d04d4fe93859ababaa874949e8e6a9372b0b2db6726acf4e18d852ed3354b5591551470ed893e61b46accad395e4e90b2ce4e99f98695a6a548a287534b2a14a2ca93a54e152bcd84354e56b3d8eac50914d4bd3d0a795cc4b78da1279b14a794f4d5554c55d9e9f62ab474c462966872d4bf29eb996a58cbf2db554c53daea9e564c53d316120eeb9cdd2f16aa296b428e33d4ad554263b29)))
(br 129
(k 8 14 0x29aa795a729eb0d832a4f30a8a65452a4abcd53d4fc7cb509c9ac2fa914c58a4fa9d453358612b5196a9c9e61e6c55399ac321e6a2d4cd2732353aae4e8ce3c91e93879244750ea5aadaa2aa28f9bd9419a75abac25390f3558c6429d5749d52438ea147512a48522d3213d458d68d5c5551d49f916995682f2569ea32bca72b895a510b50fe9aa2e3e8c9d44ad5236a6a992721b67a4089ace4ad0eaa296a8b8f93287588bf139af93eb894e214b5a6cf44c4a12d69a58cac42a625ac65871d)
(br 99
(k 8 21 0x4750913156a4633ae294a928ca7a9a9531533d8ec540959fa46938e97e4c854a0d4b24a53cacbf4254f5cd23058e7ea93592a24e63199488924692a85194d48eae29494e5faa4254bf34e6253a662a2fc94a6a4c8ea2a6c68329c10763928fa45a4d411828c95a03ce1e5e4ad3d394c9fca74a5572591229e7a139b6aa3671e5290fa92926539535d15295a7253cd51b231329497e8eb4e3e9f31416e53ae7254658a41a1209396e0d2534c92a5a8495e53d8e3e2a73d2641523e912635ac75314b72d4d3b884cb4d5b2f8ab54e1)
(br 149
(br 88
(k 8 17 0x9ad9d7f314df53d27355414f461e924c95d2cd4961eaa7fb89aaa09fb478d94357cc5565871669c8f24c93e116599fd473549cd55063f2d0afa9efa3aa767e9373a56d1373a6bb59a88514f2aea9d278fc650f152ac9d2152b09d38728659ac274a8b412693e59ca168c9f2cce950e7e564991d4e92d436a6aa88a0aea96ab27f1568e8fa2c3a70e95aac74514b35bcc35754b4fc19d3a598b5314aed7cbf50d0f1b3a68e1d3194fd3943e6e6f9635bcb35053f30cb190e3a8b2629325754f50d2a9e9671b43c43f3a2fe3e91a6f393f54f29)
(k 7 15 0xa949d1d1dcb323a54a3e5088cad50e932fc0bf8dd1d5948ce9465379495a879874656712953a4ecd1751d3a566c318a314a792986d50878e9254c487a9c893a67a7ea3212587accbf2bcc327e66c64a924aaaadb4748c66a7a50a3a4392a03346c3d1d599fa5497ea794860a8f354a4969aa45932c141cb39a95294d751947527127798a92b547354c6aa96694d043ca4e83a9e3e9f))
(br 154
(br 79
(k 8 24 0x92a0e58d1c598a93569a438ea27e87861e7eaba1ec30cdd76c7815b95e87c94d60779294f63408e231cfd3b59c654749cfd41d554c53a29cd53f56274cf4ab9e6cba7696aee928c0c94995654b09d9ea96ae90e53855cd659e045592b124a963634c67e4f54d5542dc93206c6aac94994e61e93ca49d8c0a936337d6955d27b3a5e29f2316297aae4cd8d5b4ecb38c845aa767838979324bd52b0d1e63153ec15ec3d1c4e933571f69349c59d576093ac3906939f692accf3ad9463cd0720f4f49c519e65992725162fb9d8a75dc304b143a9e9ea2a54aba53d9c4653a22519608a35051d589e7579193d2fc49a46ab8fa4ea4a799f66726428c8d4f48b305194e9667d9628724a9e9e65f93d2fcf3c391a7da9ec71f)
(br 84
(k 7 15 0x6f97167293ed3f589bf470a7589323862a7e88fac49922ce10d4493f562a71dec6938b13f68e912dc25e5fa653d50e2a27a9b9664dca746d43b8a325111f32a5e8d936a1a329958a4b1d23e8e8bf4ca7e9396ef3)
(k 8 17 0x1c2a71e6af2d50f475152fc4ea1e83a469c9e68ea2a4a4814551d4e49d5aadcdf11221d9529e327e847c5453c651f0876291a45a0cb737ec68393209941926a1c7d07aa853e924ca531508b5250649c7d3f37d07a39f6045a3491a797e5a9f71f11f1949cdf41e72464466e6a3ad51b50d398eac44e94e38c3cf35b90648a3a5aa8e8a8488f294a2a93474e93043cd1d40866a44814e51d2bcf3468faa70572dd3749d159eaceaa88c9033d51cd4a4f2966a75868f9475c492c7d594e5c2384b728ce947d3205254e4ca44ca264414ed4fbac550f4a4fb20d3914996a524c81fe72a74ee9e8da3b1f13ba4b3270ab28e93a879fa94cf414f7153d574ec5d2652253e725ba1e8ec6562b3)))
(br 159
(br 79
(k 7 16 0x54c75071638c9aaaaae2989be43c569224a99a54c754e79cf45ac952a63a83971043655532cd331d23abc85bdc51d4aa8b3d3563279ac4152af3064a5891612ab327a264890c3448f24c9029d92ade1e19b454bcfd30c4394f25125254b1b9a4e12f92adcb121d27c59ac9d2a4b1264955b8ce43a4e0c366c94fd5ad4b25492a4f2353a3c29d824aad66f95e9e9323353a27562b34c633293ed09)
(k 8 16 0x1864e94e61a7b252556f294ed431620ef0f94a8f1b3f52d0254f32987a724895a4c93d43c26e5ba2ca79e98a9d9fb712652958c6411a5ba84c15395a4c90e79861d55192049e9d28c9949911945a7a9c982a720551264b72b547b5a55415896b1d424d52c4fd7e96e56dc67aa0aca4c9c2a8a6294883c95314a68e24b4d14e358e6318ba9793d52d1b4bd272917961d575ac55e8a5aca632a0829ca2598d645d7e7ab151e3a849e6a9))
(k 8 16 0x11f42423ca3a4f1f2dc4994e939278fa8e8a9a53f2924484b8430e418d2a39227dcf64a848a0cf5274dd4713d4595f3b8ab54c53cc22ca73567aafaba14e93a7d474f51b9493d4dd9524e6a96e41d3f3b4a62a79ac48482c9d2c304e94e792561eb72329f1251fd3a4aadd2787a3e8c91f3a4a143d3e812a652282914e427d392567b1f425c22e2628caa7a4e555c31f504e914f29e9f165558fa1e9eca415b6b9baaea7a8687a4e5c45396e93aaf3d544c543ebe145b5a2e7627d0f4f4c3576531916e8ca869388ca1d272dc4652745ab49f9da531558862bcd392649e8256d73d5447927248a77659bac43491a62a3253a724c89e8c5b2aa32d505553f5631b2be8ca4e1533d5ad470959ea5b37505631d4249d89bdc63a61b06564a34c86f29d474752710ea09be4c852712aa932874ed41488998ecdd6270c56a6b3)))))))
(br 130
(br 134
(br 147
(k 7 13 0xb6b047b024e7a7b4eae42a68b27c635c9b25bc94b10b594d168d48c9527225c6922c4fa9a044ea5651884711eef29c898d64694e6a6796290a0e662916519269c9a49513d51c650e46290a81bc9e5824e49527c4ab6562a71162348f1a5033d4b74a93d27b0346c8b08d5aca6919b23a903533d52e0724094c9ac0c6cc8d4e4e49522cc11d495a46ac9a4d908d9e91e319ea11c9795a0546b5)
(k 8 18 0xa08c59e9410491d692b554525304494ee4fae66a5b815e6f2c6c66312c3316d9b25c7326ab69469e8b09e56d4f6feaa829b0e6f3159b27297cbd4e8e09b5ecc763117739bc6c516ca4d5493656b1599ae5ca49b3255cc6249568d61989828e962a2ad6a2545453ca924a982a74f51b27a8dad56b3a5252e66e153584956296e749b2a72e49e9768191bcbad44b4eeb0c968f2339c29c53a556f495474d49d051cf379a0ad274aae92a35822052351d6d0d2609b2a713957d03414d56215baba8e2369da0963352727996291a8aa6a824d64a8d5c851c395cd4ca3365232c422e735f23616281dbc714f6aec1941a3a47355a939282a9a9a24ca72d4a327b599ccdca99ce26a40ce56a273355364a3cd5d232b2535573c96292925504b546c795cd1d8b2b))
(br 129
(k 7 15 0x3fa3ab12d53517c50aed5d3e9fd6b26a9ed3d625caff2349d2515157d624ea4a45a52b797259bcc8f1354a4a72cdd253d4157491cd4a7162929e72722c9b9591a9f43c4a54129d0f21f272e626909290994e98a53c84f30415387faf972c3c8d0f9b85c87f17c7b55c774e9336f4749f48c2049b29d3aa196a4cc3e4ab7)
(br 99
(br 88
(k 8 16 0x1264793f27524954a5535743cc4c8a69e9e653a4d4f938655252914d3d576be516a2b59d29aa529908d5d98ab51427498a9e95d4f4c5af95aa715d67c8f3f894a923e9bd274f54e569e74f91cdd091294b5273f9274f95e544af5bd6554d1d205297995a18a74995614f4c7c9cad919290a4abe4694d449ea4656b144fc9e8e0e94e6bab596a56d853d49d4909c9f52624e7ad494256b144f52a56b4e5f1322607da0a4cb393c1c698f357d2753ca70fe539a77d408469e6a09a76f60db313990aae83a7a93a135f0ae9f509629424ccbd269a831572a48ff5d29c4791b4f424e91d32915d979263fb0e53cf64649ce92bc16956c8cb324c2bc952b64293ae7613cebe7f24657d4f29cfe4a56f44cde0f7233cd5e8d4bc898e62850e182a74bd4149b168f2b)
(k 6 10 0x8d4fa9d2f4ad4f42422d0949ae4af264b55792e4d8fe599765693e4c889a7693a8292932b331526d5))
(br 144
(k 8 19 0x97a6d0f68c6f959aa9321eb71aa5394f286598952cd6f1b2823ec1d2713a4c9028eaba2cd4f5cec2155579769552481a1899504a793cac24e7d2dcb32653a53bd562459fb4712b2dc2debad55e4af2ec15e9995a0ea793ab129d2a6685d5d4710fad53f6922dcb309f2553a51a6a37902b15b51d29deb2904c65e5ba6e9dd3d2364a825394214f232ccae8b693a9527d27a7cad41589aa6fc546a8e215e6f1ec9da78b153883adc1fd3a5b8dec9928b151c8725497274d539c20d5e6692e6a9ce9b2dcc9354e71e49523c9737d3c932ec4d8f6439766a9ce4992e39cd51e5294ed04648de509275b99b251625ba4a49a9d026f8acab41bf27498c6c48de43a360416fab46f53cafa9895d1c6f1735d20c9328d2521e5ec929ce70af2b47350cb98d926af8b9a4d430cc5b39e4e17249d8d43978deb743d16c5)
(br 149
(br 79
(k 7 14 0x33f2da6a6a2751328d4153e4eb1494d51c48d2be92a5e2a9aa568649e72539e4e8489b136a38c13cd3b3d56f93a6b412a649ab612a85979e7095881ea1527a39a642539af9cec148c8d2848b2754f3d04ecd59245936749424956d3cd826994e07f6091d1327d5793a953a4d53d563291725893a648b926ca12b4a3136b1a783a50a56a36c4adaaaac4b38494f15)
(br 74
(k 8 18 0x9d5ab9caf2b4bb3146295ed50fe97a124d5434248f53d2f26c9d12f4da6a27ada3891eb594893a2c9b28d091d25693a9391eb58a87f4bc4bd7753d2d92a129d13c6f28e4547d495232751b97ad58ac92c69693a8d8de05cce646a398ca11bd5e11d379eac14b4af123949295152da3a4f794c81febf232d29eabd1b49ce75395f08d9822193b7d4dadf2f49d2f50d5746d5b4755f3198a939ce798408f639924993a51a8f11e10c63379e6af5a92312657cbc7f3ce1222a69cbc8abcca725a01f572635793a4dd84ad3a4d38a8e994c8cb339e9eb1)
(k 7 19 0x609fd625696b47494d33549ca4a6aa4c25b614ed895d68253aba9350d39589ab5f2bd4f22aa7a6e9393aaf962f324e58b9d0f18a4e92659abe93a1e27a94a9e8acec2dae64c9663791dafa9e57d1c6993d34c69ab5558a91b574899471524d254258b2f6482256b15274b31fc698de94a4c997994e23c7f24d0f2cdce8b)))
(k 8 20 0x7f58d4f5cc9f2bd3b43d5f50d373cc12945d7d6e798b757c4f96351a39be87c4ca096a4e9aa22d6e27d412d5252742751692adcfd9d94f1b39c4e8afca41bcfeb12d52529cbb325433cc3ccb1a1926a29aa4f837dbcad2bc58a7ea3473f62673a762c4a8c1cd337d4f494a78d8283293fa6ea394e9353ca78e92c532c394e9f494df39e4f5324a9ea9e79a52c924ab72664e5d95e609ce58a1209edbcb99b85ccde86b991a69add53162e702d499666ba639ba132f8d85ab257d304b15252d0a4ac4c99b8ee84c54af9d20eeb7146c92c69f2911213b255ca525396260aa62ee58aa74f49d1b58425ea28da4f2f64cf6466f8b74545896e5ca4a4ed1d531169294f272d4a0962a9d3caf37c58c3d5f39d6612334d4728d2f49e4a9d2cc8910929ce99e84ecc4f394b051511b49e4a3a62ab92c53f35))))))
(br 121
(br 134
(br 143
(k 8 15 0x992bc8725ca7284c128aaca4a4c94e3ac74692049b94e2a4af2648b18e324dac4141aca649fc75525c825b3a3298c994cc458faa0aa491a829b58a7492a3295a7e9db028e842d056b155751f5356094726e228fa4ca5735575154957255c8729d1d0fa4aa2a5ca3b2309929d5f4758a349b89a91a9726c58c9d4dd214e52e8bb5a7e3389a99d372fc9b11aa1a562ce8ed8e6a979988e27c9b25c9d11a5c97e194b9548974dd949597f515b53fbcb4a33a4222a6f4526e4ba7a4dcd6822549e9529a97e7926c12345a35359e9520dea95f93e1ccbf25c8d12a8b1bc9f4ddad4ebd)
(br 155
(k 8 16 0xb1cfe4699a428b4ca7a50982b90b928516b129c2827723c7f31e266e69fb03514cd2191a32534c4c953595aa45ca6a92af24b94e2ca571ec8d495214cc265252aa6695c75525152b29cb2a3aacc656295282aa93348525099258fb412ca466663ec75522a3254cd3d655751514f6cb4112b1c68299254bf5c8596a37351d572551915daca9a8ea829fb2b2b23291a8e959033358a748ea5aa88a95b48150d1d4b41fd3a4b902b75457e4a93565427f6bb2a8e3baa2b2a6ac9b02c6a86bc9dd4765683734cc4febea8a829acf64626755564a093261963451554eaaeba98296a7f5f2b21529722c93a2d44a0cd656bd)
(k 8 16 0x1af2fc96a437f0875f906afd9c609764a9455b585545355e9dc18f5ed945c9ad5e93260a34bb504ee495152c454a9cc15bcbb17a5babeb6ccecf235ec2828d5c97e4089558a8a2669d30c46a5d355e8bf126618c35055e770c34cd415ea6a4692a971f5532b085a08b6b02b74f5475ea8630e5fdfc9b4d55f50e5a2a3359284d9438757cbf2742fd5f4e9524391e4d92ab72c63a63d1d50442aaa4aaba929537d2bea8952abd6454abe2feb2a292b479582dcee4d93e42a64bb11c6724b7350d973ba569e93614c69534674592a8d0a14751aa3b0411629d9d47264ee5054d3bac2478ca8d4d48ea55451fd6ea916e548b92156d474651f51a4da8a145b2952a1ada3ed852b26d1d4aac411a9ad9d973388b3ba86b59331369909520477b3a8a5ad33506fe8b5baf6473f)))
(br 135
(k 8 16 0xa0a4b294c4275665dc848196a9905948a30a345d1a54792a767e1266924a4ecfe52494bb265452544cca6425a84ed049909d24502575414cc9606b70b72ecb9a0ab24746ca3e8d2647f0815c4476b6a6aeca0b664a89ade7e2da93c951d1278f85ba767b4190a9229e9b17659d5c9749c992fc06925732276baa4cfd0392a8a40c92aeaa2cfd213784aa4b3f44d5548532b794a7c10b21aa85fc763e13a970f2475474ca9eb75d96abd)
(k 8 19 0x152c72c414f6049597a82c758b148127cb702ed2b4665253a7ec749d1f5a8c704f994fab125ca76396f45554a0a4653d6158d4e504a7aea6e57d410954d89620a9e3a9fc7d6f485475e9292049323d6751d2512d5ea4b1f2bc96953a5822c91a9a932d5066e13a498a64a9369fcb5475eadc5e94eb29658c8932252723d2f949474fc8d4bca99287d29d26b5ac48954cb7564af17a29d636520424e5bac52f60cbba795f2996b1d8a192571fd4724aa784fc854f4e98a5a9494854e97a572747c475525ad5d24e3e91a16cb32de5b4f5889311aa995ea7ca5595dca94bc614a7a391e97891a9c8f4bc8ba7ac58a23c8d046a9e6fa88a757a4f4714d4990e4595e2bc4758cbd6ac78ac4c4954757c3789289d23523294d531516323a84a67b1957d3f2d52593b156e90a5e8f9624fc0cbf)))
(br 115
(br 134
(k 8 17 0x272a6aa628ea9dad326fa6abd099a3a6ab104bd1cce8e9265c932b50505173d3a93a2429ea9b411749529cc35eaba13abd214952344aa657229c9d24c992a6a1a54b95a89b464634d44ca828cd0c8b07d26d766190a2329929c633149b49d4145a6b4d58cac504e2629fa6928cbb5e45da3a93a65495a93e9a82cd1c8328d491363f9464ea3a1064fe351d26c8a98659ac8b545527a49c57926a9388d20527bc8a70fea2a829f2eeb27927e9baaea288b28d36a08a3aed2ba1a2a27d1d5345993a657a8c861cd45921521504612546fa7c6f26cb51192df215e52daca82a6a657222c9a94e26b3f1f527215169f2d43153daea825caf32b11a5653d1e549506864fa329aaec30d063e8de31a8240a4e6290a5a94e2346357541524a7315164fd1d6323)
(br 138
(br 94
(br 149
(k 7 14 0x1790f3870e2bcd4458a269eb14952668e94c6d3149c4ee9a53a660dead992a9546ae9395d2cf33a3a469f2265456394a4e22697244b129c8996262dec5d22727a6d3c29d49314d2949664e9293ca462c853d672955562df2b22d4c31f4d190d47459365898e4b87137e25235482a6ba4692a4e8e2639628b2d4549624eb0ea215264a2d2311310c532b4631c483549624ed3c4b952348ba4eb0d8b2f)
(br 145
(k 8 13 0x49cfd574d352493a8e379fa649a74f0fe4f8b8a8ed4d4ca3d264e7d13d534ad4cd49939a67e86b16f4924e699fb535769f7909d2a5764d9625052948aba56992274df16e4d9628d8f243a465238a5ebc93a4d9592a55a9e89b64a2ea621d3b46d2152d595743b89e5baa65894e4193a16e91274972b4c95aca745d3e92c514e14e9f4bc5f25c7f264d651d334f52f292a09fc9ea9227a5f4bd4725e9f9762933292aeae2649fda767)
(br 147
(k 7 16 0xb74744fa5e8e969aaa636b2ca4a6aa3133353cdfb0d1c2274d46cb5648fa6f8fd13344d8b2fec26fe1c899be9ddd55146e8f4905ae829f46d69164ad4ca9294976aab889797e8b1fc89a64b55b8a319b9797e99a2c99282999fcb327cb56484c8feb71f444d223f9be98a7d3312f25f4f4c5731f8ae3a9926f8c59fa98a5f4f31838d557352497a9f611fe268b122099b09629d1f53ea596a45ace8f53)
(k 8 16 0x17f895eebb3723ab798a2929127c9962559a3c84c91475acfa1bd4f62a8269ccc51d4fa693a6498aa894f2a3571fd47a9a4329212265090b09f447315164b87f22cc5379555baa6ba6485e5178953455552bc93a948d63ca45590fa358b2628f2a88b0a2eb2ad0c553c714a5515e46b458b24c96ac9a9cbc4ceceb9aa284ab69496734e62898c351cc54cc549625a9464d96f55978b396a618df3b63c5f98a4fb0e226b3b149565c6f2fe6747a485fcdd312ce9b898cdc98d9d3d5c49fb7ced5322661af64acdd534f57f2dcfe4f53e2c4592644dd3b4f5493eaa57f4716e5857125c626aa6f4f5310eeb754a1215b674f6b22a2c4d55094f4c55642b4755f5751a553a8cc5932faec6cfd))))
(br 100
(br 149
(k 8 15 0x1860bac526c9558a628b18ab393298962a949cbb0abdb51a8e845aa49749e9a24cb111b49ad4c355efe8f13b2a5312cc8949d1351d3258894d5c939164791a59d36661764daa367276b3acc8f92a7cb69711873b4a533ab91693844c8b5495ab396ac51d52727c5495abd93e93ac69b4f04995a38ad6a24c8930873789ec51475547fc385dae986b12645c54d25c4f1535ec834eeba555867fa895d1b4aed358aad458590d4b11d53d4a42d526589168f08f2792a46962aca3a4745691ac32d6638912a1792c91f4d4a526a795ab8afa9e91ac32543553c713a9635101b6e238e75595d57d135294f45f48b4987922cdf79a6b15532f)
(k 6 11 0x37b14f25fa274d54449986519364f9e4352fc951451b5face89936754596aad4a4a3a66439529492521cc528ea6ca4a9a9a3a51d2916251a7d3152c4391e9da5222c8f244b5a6d264eaeacd2f))
(br 88
(br 149
(k 8 16 0x3677559ac661d5c466fa465671f58949cbd492ce96a32a486fa2d8b230a92b527aaa9e7ea921be8b2a58a59d1c18b71186ae98b3b4cd47abaaa17b3fa7a54b0d6711f4f0b28c95a62d765f59025a1523548ba4c936514c52cd4f468999875717d61cbcabd3d3a51ca3a2cb331dfb291273e93246d3c99554a71a47537c61932538ea4518a4f9675d8c8f294862a5e93aa3991fa569666291a9dda4aed6407fb4a2cad2cf32a3aba63f0423e9e978fe6198e2ab2f4dc56d3c9f1d48f459bf192c8a7c9cb55fc9b18323d591bd4f45b169223c47aa2b31fc948b248c61e8e91a376925ebfb1ebda9e91ca72213e93a374723d23a49f5534d)
(k 8 14 0x1619ea5289a374759d3b5fd6b0fe5d93f23a69f4492fe99a8e5248d948a0d3c952247d4f90e45c4ca952c5c4c694afe43a76a0a66a6a7cb74eca922e8f4993acd2f1334a53d129535222dd5b2f4595215b2f4a4932a53d27ea25654f048d76323ecbd29969515052d4642e8ad1d4594bcbf5868e8b28ea0a76a896a99d264ec719fbd98a264595249ed868e9493b4dca7a7c4a6fab6a7a7ed544f6d6a797d4c9fa3f6529da9347939761f43190e3e8912a4bb59c9db893294a54c51fa1f57f11e62a8f714ed2941ace4a45a69f712d24cac2a4d1d228b0fd1f51e4cd411f6ce93a7e4721))
(k 7 15 0x2752b2ecfd097a4e260bb2f21d2737e565f9871d19cbb37d59a9a3a47a468d8b8aa4712b243a7b2f37c54b3243ae34d29a549312a65e6fca6568d09d21c166f72f2ee565ba642a4be8e29d17656a4861aa491a69fa1bc2e2ada694d51c8759cac48a3253652c746b149f1d521))))
(br 135
(k 8 15 0x2864e49b1854962add59354628cabc8fa429aab126414e9990ab64ea4a97a928c82ed1aae9833d204d59aa54494504d55b9725853b58d1b41d632116749cb950526b1cd68e958d54ed5920549504b10d558a8321282b0aba83a3692875534c11a54f359ea329f0378fa9cc843e8a1a0c7d4c9aa5a527234b99aac42927135539266429192398a9e8e354b3a929f354712349726cfa5ccd4b55e5394c4282719089b354c19aa9e7abd)
(br 137
(br 148
(br 149
(k 8 16 0xb531c6f53c7f27cd5274a693eb12f52516263916325524e95755d2f51d752247fc4992a928e3f93a5a8bdbeaeb5fbc9f55112f4dd3953d57514539262551a4e937795a8a2cbc5151a4ea7b571528c845c6d4b46545236f34d58a3c22c935a88ca748b51d2f31d5158897abf7d5649753d47133af9fcc95e846d454fa5f795455f13e9babf33192a6d3d535504ad8e9e4e892aaf4fa8957af863d4e4ba8ebad5c9d355522ae8d27632b329a4ceae83a8e5a9331525d5413fa9cb5af8a2ac422d7d206eabd8c729aa0a4ec6afad55797897a5cb129d5728b7d274a2aa2545592d6725493b6d1622a49719cc7b196a65d3929d7b45d369ec5)
(k 8 14 0xb54e47f2fc9f152ab93e498b7a6ac4324b13794ea08c52746729ab12a4d529a92b269ea6ac48d494a35446f1f4a73553eb3091314a73caea5b96a2fc9149c9f3251641d574f5554e84ea724898eb71454e58a4e96664a2e9e14fa90b74ca969d1aa4fa9a649325364e9ca2ef2bd16a9e92a3e90e5f93e2ae97cb4b1a8f4d4f5622454f4b49d27ca3aa22493ab1494d51aaa6b2566193755342c6b1266c948e9a7d3549d54825c9d99d555117593ac699a369113a8daa2ba8a89fc9b2dc951f48daa4b353a7c4db257b490a75056e33841d523ca369f10753d164352d225994e4fa757a44899a92a39478d9634cc5bd3d4725a99a1a44af87f19e0e93a7d6213a3f98e4d99d332f4b12a4a7049d556399afea389d41d2d1ab5f51e825b48b27445e752da7a458b21))
(br 98
(k 6 13 0x4aea2999528b58cbc4894f95b267a53acd334bcb13aa9a5ca669eb1e8291cb4d551cbd139b286aac4972748b1b32ccb748af68e96a7a3f8f24590e4e94e812e496a56b11224e94e45af68321)
(k 8 16 0xb8a9b5d95a928b54d6b0ad31d794ae824692aa4cb4b52f4264a957c8d8aea836755d79556bf2b8e82a56e3e92a4c8f24b93a52d61afaf491908d509d235337d0fab093a2bea1a75335d05564e37a2cb34894e1f56346d3ebd58d1c5c95227d7a2f4a94863a8491d0a6d7e5654b052113a54b544f890a96abaa2a94e63a3aa46b7af54e64827d6e4da4e3fa574128295b3ab08b588bb0d1c2dd27b5d051b4fc854d4bd633d1625e91d2c4a19529caf6ba2c4d5324b351c58d34bda483fd545747d2145f53a3e91a9958d1d39474aa893a2c972cccf895b5a7e8e26454a763a9caf4d59094149c5f6a290a4ebba834746492a9a4e97a3aaa5214963aa2a72a0a338f53cac8c1d1c59f1abcaab510c1478c11f4994f8479668c92c335554e64d5e3aa082b39d554995e4c98e972935f4b1a6d7e5733)))
(k 8 17 0x8127c8f1fea225b225ddc65690a664ce46b109f2ae2c95261a6e514a9918ba53c3a91a2ccbab16fb5140cad5958ca425656098a2d4f2150d3f4ac592fd3349d512569094eaca63295ec74236a94dd2f04aa9cc999b04b99a9666397b090a72c44f8b1548a9324a88b125553594b667294244f4a9326ba84a8e649fc6f21c51d16b129d2b093b3a7e67358d97659a5e2573325297adc2667f53e6a2ce934faecd314b29e6a3796e69a5253d3f2566493e1e469225769527694a767ab3928a4a6ac1cf5594bc5666a9782d2a927c7daacd563505495ea57332642aa62cf5523ea5a274951febe498b32baa94ca6629c5a66b3327c4c5528357cb713e9a96eb35ed1c275222a55f4fd322f52d4f49ba7e9793b635ce8227d475bc18aaaa44bb2cd6f63a785ea5a599525da56c50b7da553aaacb3599ca64307)))))
(br 112
(br 134
(k 8 20 0x4ee4a8c96253a824997f33564c32777f58c6321d3e81a369192348459c7749646b2aee8d5dcfcc55c4834742438925c814d4fd4b576aa8b18e8235762872155d3359e3aa9304ee55d4d3f5554b51b2aea6af31d9ecdc5498a4c94212ec530c9f2ed0e8e81d5531d5649f02b253a991b5791ace4fa3a123a8ab29aa66b732dcd2a22c4a9524f8419b4a927d1dc29951b12322d3a5b94e62d85620a9316c2a6c8d3550460952a4c6cfd9e86725c7329cb121c2f2b4cceaab1c749f18d7f47)
(br 94
(k 8 19 0x1074dc6f37c12e6f5549e92a9f839bf2912e12a90c6d454ec4ac1d3e84a466fa3b1f12a28e64a567a129a3a5f3d89a3a116438ee4fcbd370a4992a3cf64e474853252d2e65f135b9296f8b721c9527c4f542aa93e0c29fabb3d20a92439229f1a52b2983a129d2fd0f08dd1d5549c7d949214b4afac31b0f22b73d4590a5493b074253e8e8ad2e5be03ea2c852562669a7ca14ecc315c508ea429224252a7e95a875fa1eb104be3e50aca9f2b523097a791d15b2d97ade26a2a6a87aec9893eaaa5216ea6ab47d54ca1255474a49ba8e9192751d5d54e533d23f1d8993330c27e4ea3a7eaea672954e0e4d51d87a9ca3976a68a5ac7292b417648a5d7122c9d2b65f2d5b851e5a64a6a90cbc3f58d5f8da8a13f8fd1d5316447d2f438de5ba460ec5)
(br 129
(k 5 12 0x8cac44652161a3e5d95a66a9c8727c2ccc34653d49d8f588b2ae91aac9529f31652d5)
(br 144
(k 7 14 0x11b4f4af49d2f23e999771997a6e9da7a4be4aa2a4657caf49d2f8eab416323555259ea3a94a3efd3341164a8eeb3cf53591a3e15b9a95b8ca528fcbd5e0eebf9fd23554175a6d7e7b134d494abe91a363bcdc25a61af2b7a4445afeaa8caad4e632a2cbd6e0972549db2add1f2354128cb129e1ec5)
(k 8 18 0x12d3fc4c4655a9291b5554552ca751d254fa130717c2ae9ba4e3a94b7caf12d28e8c95f89c9d6e37a3e578c3129a3a1cb729cb10954ea7daa7e92546d2f47cb124a4fab25882c7755768ea9c6d279eca4fd1f55291d2424b4783a3e8991e9d95e6f9232fd1b23caf06494e58cf646fd54823e5f9134789a7697c9497cce328f922539528d986a38a7928ac9676323eaed1e52d53f53e84cfccd0a92c42c231916894267a8c8e26fa74bf8e8a3a74872c41acb14893aa906d589660f243963554ea7daa5c91941caf6299a0326373dba90aaacbd4749d1f04f49daaadca74896621d2f2de8e18c8322493147598c6588f648a753ed52e4bf23ecd162fd0489fc4f1bd5d8395e41e4a10e92cf49d2dc8529d3941d0f8cb152b35)))))
(br 106
(br 151
(br 79
(br 97
(k 7 14 0x61c835448d25d42a91f5272dd191355492b9495a8926a9396e232929bc1767ea13790c47455270d6afa7a0ab3d41a4e4f548556a66b2f47909f5f4fc2e89e3597a6f459194c4891f492a320bd418ca791f6c2258bd37a852e932b29a8ac8d7194ad4738a4a8789724a9ea2aaa94798aa49143d1229235cf5155693549d0f57cfa9d13d5089792a8e878fad9)
(br 153
(k 7 11 0x24281984b0a2c6f2425364a4dd2d3f1591bc9590825cbe911bd4592e1c252b895545192a69764e9f64b511253caa2948ad5152517a7d246aa455251212a732a8d5696aa9923e9328aae325292568ad1f549928a92c6ab21c3c9c9e93296952a4899066bb21e4b3516e5d8a927ab127e63ab4aaaa9214fd6954d3525ac2aa69acb46d22d3d4a6aa655c415a79b897696ac715276b319)
(br 129
(k 6 10 0x5553d22d4115ab59769396ea0893ab4bb2a6ab210c9a8a4e45887937515d85d3255237837964cd44e0c4753529061c1a5237a856f25)
(k 8 17 0x455194949d555354a424a8ce1d4b8aa52a8a6b9749c24ab757d35546ba5685bc55214652955535c1a627f22aaed6c4947d2c67a90887a436b464d698a7aa0aba9295e6f9488cd2c98a4a44a326f8a94b4f52943c6b1f435915ae9beb66553d2347d12c039be3e57c929325b5dd8c5ac631bc64c54b1548878994a63f2b51ea25344ecfe3222a8c93130c94155529289522b31579bccd17a4a59a22aad2f45ea74cd4fe62991628a90fa8a4222aaf2c66a7dc1a0c5693a9eaa28aa6a4d4895d9192ba9722a2c48aa62bd28aaaa329e9223eca6d6afd4d16245312427d4fd6349e8232458e52649bc9d22c308c74a5424a93a2cadc7d15295ac68ca7e8fab4b193a54a32bb92a4c92af29fabaa0a8e46453c8b1f5254c6f68cca4638ae9fcb8b1ef657a8eb1a57153797649d19879414c4bb1f40fa50d755349d7a95ca6bf13))))
(br 91
(br 94
(k 7 15 0x284c51634b53394d544e8474a9261294992e37ad54709693d2e37ccd4226771508ee5322d6949c61ea6a1379164d9267958d134fc8b51d5599d640c6a126cdf2962a444b92a12f2d0794bb149d4fe6654aed090319fc9724d31aca2a266c506b8aaa49b45a9284ab50f)
(br 129
(k 6 10 0x284a925c28a8b5691a50c850f225551655a9e99a19b5526c6fb2a8259c1a52a6856a5c9d0da5693a9162891155452054325)
(br 99
(k 7 13 0x2531396ebc694c54160c5095e96a862ab18b25892a98abea6a5a99a8471254aed553194897505314f57192a9690abeaa9e56926690a2b5912e5753137ca58a911195a84649e93b18fe2d6263146b29a94a763aa5e6646aec4d813c6b31b16a6c196a4b62669919564a92d4d32ec425199bc4e2a0ea39a769752c9b53666ad)
(k 8 17 0x24a8ca8f5334c92a5a4e91669ccd0f08cd8d76534a199a6227545bca9a92b06b4a3298ab456aa646ab298ad29114d4953143a5ac9628c518b2510e94a5a9fccd2a8a8147a9a67554ea5531043b1aa6178fe4993a99b142bf59153318e6a6a32796288c9e54d8aa66ad43d17211d49289d50498cfeaa84a2a27e46ca46d4d5152c44a542aaa6a989628acf5221869296a84a4cb1275922969bc9449902468d6b55d82ac9492a1210992a8aa0a9650aaa7549ccd4d4c52116344d3359e4a90aeca6c555aa9))))
(br 67
(br 94
(k 7 15 0x1071f26441a26bb1fd5323e4c8dea98bb2752654c9fc4cfe6191b5f13349827b5549a8495489624089730d5b2716952526a9895999864ecd4d317661818d225dc5437a85352c5223a9775934a425692e485414ad35274a5ccc0dea14895a2ca6ac32ec8a97656a5611661a44bb050d56a69390de4f2186429d4498b2999624b84b89e22a969556345a7a99a853f37a44bb9489aa4612c5)
(k 8 15 0x4993aad4ac6151d35465323e8c24e8c6afaecb130c56a8a9589d284adacad22b6322c4af64b145892232a82b5879a392ec51199b92e5886324ec71526d335688985f6f2f6cdd1c62a6a5aa4e568b34c4b63e948bb2b6baa39479288cab4c52c49d99862a3e9123e9ea3284ac49ea3296a668f9224eaee6a3071f5652115e45aa3294d45d95e192bb62a6b252c50995a54aaa8e64829a793eab4a122c9d90849ed664ab4c32464b03))
(br 87
(k 7 16 0x63846a3e3e9a72b3aa3315090d3c994252a20d2b5093526c8134cfab11292a522aca82a8a2a63d1f95a3290ca54d4d5594651532448aa5292353d4d5592a5228ca5663a98cdcfc6b5151551cc924a64a8f2b898c969b140d6a94e9594a44f1922452b31837a525911a9125d17214fd1908b2e8d608635a2e6e22d2e4eaa58ac32ed03)
(br 75
(k 8 16 0x7962abe532d5514b48b12c7334d0332469912509254651534d310c54653122d09a9a068f91a733a86994d4f6a6c540c8d64aa50f084932aaa428ca9299ab51694845a4e488bb28475245272aad58e1a68a91a93ab529194813149d1e40f2911d58a4c8ad9390695916a15e83c93a45d5525465154244a479556a262a4a84cac58caa8ca42848da4e97a830acd353d275096291ac921218a84af5252353d94b02aaa449ea3299a3e35a4a5253184ab55293038cad1609093c7562a848b235352750f20d7a44a320933c89e32912831bcd9098a862a8c93a929d4c9055499022885a98d353d174ee1bd22458ea4eb1552c3)
(k 8 17 0xf23586a4ab157aa10aa089af58a96a666b20c9548a32b11411955160cbd47d3354a5a4c551151aea333316a3c8e23191a69827c64d35497b634187f45a6729164794f52727e45ac6b534c991274d67a1944f2f2afa7a4091c6f62ac422699cfcd3206e29892534d3db1aa5221154d91ab52547944cd33145464a5aabe495029a8de84929495354fd13426ba4554b61d414fd1342662a918a34f3e9a902b19581848d3f8ee9885e2346119d2c928ff3713258c7f1c51560c7da892d4cc8d49632835da4cad))))))
(br 154
(br 79
(br 62
(k 8 14 0x648b2b11e48d8aeb1ba990aa266ca4589754aabea5d24c30726685dc84832674b3351f4e8a599a7f56d1294c95493256646a76a39062ed1f0c9266fa4ea54cda8aa65e98610ea5d1cc318d2b8a89132448b355394cc45c54749c2f7369dc7e9287a62afa42093dae9eb4d545996261c3d5315d5ad834ad3f59824d7b5b0f586a9d7e5211f31a74234951ad5d2bc674b87ab34cca99268d96699ac43c94b4fd5f59a664eaed933d)
(k 8 12 0x5da346d5949d98666aa69920642a9a96ada2a999292b33347eaa9d0cdb4a9ea9ac41533d21eda2ec8d325292c2a48932ed92b4cf5224f515176992c4418c97a6523ec5a7a0458b53a61a5b59aa94714e3fa1c9330ca3abe49aa661c8456485aa9925d8932cc49324fe556333d989c42ed322771914f25a588310e93cb4c92cd62618c322a8faa4872ec45abe1ad1961a3e43a74a72c67a0d6c314e4e8fe9d84a677195c48161accbb66a24948bb2bc79334b33267a30663192b492298ced294e866ca55f4cd6663a2459ac4933782ecb119ccc21c4f18c5b57d76b320ccd4c890d1d22acaa75552d1f24ccd10a438fe66acd4e95))
(br 91
(k 8 16 0x46912968949133324cc33c8894ed5f30e7e57b1449515a4a7a484a94a489256621164aa6692ca58b47093388f25893d4c52521d2d275122368b49490a529d97a9394cd316f4fd473797a4e9474fcd33fa77334a92d2f521236539869989d57c494b4bd90d644eb628da5aaea66929872962d5408aafa758a24c9d54962448379e47146a628db1489126a92c4d35990902467643a752992abe59a127f18a58a5a8d8874fe66699bd2ac9464484c7465292d4b19fabe13154cfc9fad593498c631d512752d63c6054f62d294656db9a8aaca7b3f9995ebb0255471feda9d2f4b1236a7599770f)
(br 97
(k 7 13 0x9ead4812247949acc9d1925e85a9f6be8c894a2ab359d1228eb321c7d2d4bd4e857d66671534ac794ccde14d4f482795493ac92458a972420d6b32a5199e90e1268e4093ab3464691644baa48b15b21c3ca2e4254a458aaf0879ea7e24519908b34661ea7)
(br 73
(k 8 13 0x5d9fc5d90624b292e6b3ccd0f3f4ac4bb0e9589546906166b54953315f59b1c638b5afa5e7b1f10e46d21565314954b379295753daf82758a9e9528b4967e57cfa9993292b1eb32d48912a5a83146d4b9bc7f598be876489127a9752cc717a5a92a649668721298a969ed7e575308da5d523669710d664a8914592126253a366faf9212545064292a1e7e237b3505834ed6695abeaea7f3d8f8b7abe49642b34cc9907d4551f588c92ed2559a1cff47)
(k 8 20 0xb118f53ee62c54b99a6eafaec99a9eaf8e6a998a3f8c52448354a5c4196a45abc2bd2b2c4b5a9a3e0bb92abcbd1625ec7d062ecb522e6622ac920cbb5a53317b57d514963f3d5642531f4ccfa4a4c51b64a952c44b93f57c494aaab8da3c92e8d5d9629922d662369125c7f32429e429296b3f2aab6a4aa4a623e93a58ca4994a992af121b996a7357d1f15e5893a44a4a4aa0c3f82647161525c0c851b4a67f330648ce97264b1154a73789e896a292a3258a5da5e3e1548d1e47719ca711c11a7d514f2c52d55e1949d853dad331d85639aec24a24d052ec93face8e87)))))
(br 91
(br 135
(k 5 8 0x7711b3b4f5123facc8cc0d212f453a4a2256695)
(br 79
(k 7 16 0x12d50d252528b55899874f4c57f16253cfcb340c2f48d4962696aa259a074714281a7aa38c353e424aa5c44d034fc93c866692844c4cb1464af40d21458b367c4f1334873e93aa6a38b1255312ce7e3353890cb48d4c5252253f61dcc988895749731d3f37a061134893689485031951945966142651c46b2cc54c9e4693a1ec6b3f896d549d93c4d4e234891498ca7e90891515433d4c5875f)
(br 100
(k 5 7 0xc520690aa4b122437b1489524a94bacc485254fca937a1295)
(k 8 16 0x4aa753d27a92cfc22671989429f98a4baf5030af30d3122d3aa29094f489a7b5d63837c4d2d053af9a48992a4cd45a9abb315e89d81d542f4c75359d2546758e4a94e81cb52529e8198f632f547b1986a3a065eded279b8a72d4c34fd4740ebf3d50889a7a49af55d31c89254a717a9fd1e6244d2d25a4adc50351c378a3d349d2c73f53d479693b794592a31ebacf98622e8f3750583147379130cb6354d1661d7e7b2111651c9b25c61531509364aa8e45a7f3337af58a0aec4d0996844d3daea24932eb1c9d13b0318a2e93a44d6314e4e95ea3d752758d2d5ae6eb992e3192d46d5d29c5d37d3c93ccd2b210973fa9e37897136459bd8abdaaa4453d3351e2658d6f57d8e53c7f4f499a269dabec7262bda495e57c538f2c52be42818b54f4a70a762c854740d259faecb3))))
(br 97
(k 8 15 0x24e934faf49d2bd5100ea932ca7d3a37ae226c642748d57abe96a7e81b148c91a59575455c5554b549465663155f4fd495549f49d7a81a1ca793a57a6e96abe93a069f8acc652751c4eaa4bd24e4ed534aebe934f864d255351d03358c509f64926b32f503464465668191a53abe5e9bd0f3d27e24a29e333f4f92e95a0693b3408b4fdae4e6c9925783921cd92aaca91a51cd957e7aa9099a9f6b4fa1e9ba7e43a9327508a12a4a3922a708b42abc0aa38ade91508912852b51454d3d0322c09e915088b5991b5f4b8915388b2448d1f503579bd8b21)
(br 79
(br 163
(k 7 18 0x2542c50354d33a4a62b999a1839e9f6d68dc853f525315cc95293130de2a2973e99ab3116a0c0ebe7f4945b4cd6b68aa695d54d414b50f4fc1f64295a7e4594e4ae2625ca14ed2b55d3f335675f9e93f3355d4ad5192a068d27a2daafc4d3f274e2588a72c46f44a42035a4d161fd4ebd50a06a9)
(br 175
(k 8 14 0x8ca6489a3219ab6a299aa740c263132ed1f40ca12cca48b344eaa819131630327eb39e9f6d65d0b35899a538a765e26818b3336ba14f58a63132cd03ac881aaab131c9e9f4992f48d224b18facca724313b59bc4f4fa4a9214fd7625446d2e9fa92a8a9a7d59a0654b249f850aa4de2931f23298cfd131314f67e8bb5898c4c955453b4fd59524958971fca955d2b8f9929da7f3dae81f6631348408bdeb53213ea5a98cf68293)
(k 8 13 0x2e6b1334bd49d3d1194192e4aa1e99858d453d49cfa929744c50625b195555d4c931556669ed644aea293a7e54a4ac912d55562aca56a0aba92858984bd2a27d4193d4cd5d4ba4c92b1e35ab21d48940cb31ad3240d165383317519a9c7f1630313ab307d538f24fd7f4582436b45a837f23a4a93b9849d26bd2149553cc924ea8a4a49d192649d42accaf40d2e119255665ea342337f4991281aa444d032cefe63d5929ca29aef64d8af46cfe59c4e9e4c48dcf503575251f4b39fe6d5107d89ab290a320af63967134851a588aaa8489cc53f5eebcdf53)))
(br 73
(k 8 16 0x4cd3d43927af8963bb1f494ac5aa4e27a93b06bfa82b5acd2e9293d5ad5d4958f1f2328faba5752d43a6292cfc9093d95a62a49251e49522cb6906b3544a2a4aaa9169eadaa8cac1669729e428d88d4f656a4d7cde3156d5449557c4c54949462c6d514bace3e1226f5cc8b18a99ae68720d259f8af8de99aa33f25c28642928611f48b1bc97214a11165dd7d0eb33fd1c28ec55450e8c8b3325512c636639194de660bd2cd0e6991c59a129702ad1c9b549a6638c727a62916a934c5093358d8a69af52259890a7a8d9a6a896a9725592282c525ca0a8a45b2ea4a7a8d92a92a8e594f4c9b6e6d5117ad3959bede08717d7989a4ebd31d0917a9e98e55489abb3d90a12910aeb1e6fb1a9229c9525cc58daa284cac4852e4aa12c9af9714c49ea4b473267f53)
(k 8 17 0x8faa4bb2f44f48354abd330b1b9ac68fa662a6b2c71065253f57cb1599795753316699976b2062cf4624c933494854a962b32759225412b5d2ecc95056622cbd1165d92e648c9a094eb3afa667f4945b6268fa7e4ae4aaea06908b311659e6d2d4dd3f40c5e9675f9ea342bb535794557497274a7908fe57458cad2a5d89fabe535ea3e2ec673791a92a3e258e63f97695224c91e44f5213ea4a243414cd25379169759b168e87)))))))
(br 103
(br 142
(br 90
(br 147
(br 158
(k 7 12 0x2c49724c2aa3645a8ebda06a75194e4692e5ba72bc8852f27554af4a3a060ea46aa48724e5650cc34e53b2769fd1c60a4d7a4755c25d5927f73bb92640ccaac3352069fadc93af92b50d032e73fa39eccaa662c4718c9525d48551d592b241a8e49b2a54d8499ce4d295)
(k 8 18 0x6914c654ad790611b48b32a64d91063691661d7914d1918c8b3888217b87509b3592c2272a193291d86a26c95151d612745568ebea6a9ca3247ba8a3a6a4c9526ca32a8e1d1f1324ad5b47e8e6ca6f79aca8c9189fde51f24eb26093946559133792f29989ad9cb7b09c48c9591c4d22be419959748c534653287a882ab334fd47b4ab2389a535114c14ea542dc87ab9162f33f30ca34ce7217d9723d3f364ca153511374fc2587281d36f3596565608b2368e59274851f6eaa2de46720d912f2539065b883392f29aa868fa4628a9ad6c54eab47c3d66c25d53f22c952c323155a1aea56d55b0a9a9fd6632b112b54d43a8a3ec3ac226ea94e487274c10b69b92a4393a993666a173a9a7eb3a864cd444e91e3d917335b92b0caabaf3532e69d9735de56173c3d64a95a6a755139b9cfe8ebf))
(br 143
(k 8 14 0x165334f46b4e4bea664ca73612729e9b24ad874f6b20a15fa7a6f36448ccac1b1e9b8388825f9066943d64c74324c3893a3aa564b8b0a744f1514b964952a24e9c4b14c859264716ca7b35246adaf69da664c9762a32324d3b266ce1645dd1c972084b8da319c6b26c92660af2a3932a30992cac4208d2266c2a1a56562675f50c085390fc9525ce2499a5353667a8d2b2ba9629f975566ae2b3631c475539764992f5748d379ea4a4d53751ca8a6aa3d8c5d6a210c9960d47acd0cbcafaa0a76348b1d468f255f8b1143baa7699ac6b3977514f6c2a90979daba9aa665755b29d374ce7213fc3a6e27f5d25f1e6f4ed334d46053faeae2a8c8e86132b8b07352875928ac1a069f85fd75d1d153f4deb2b0c8eaf19)
(br 163
(k 8 15 0x13750cca3baec66559a8aa6b4acf974f42a29529ab1626e69ecfc9528c87c7a869eaf645a6e24a91af35127254ac53dcb97e22d7b54d3d04bb088b54d7e55e7aa9566aa4f5592c44c952a99165bafe7f1b0a32a4b1b9943565395e49cac67b03087255321b34331a7e5145a4d24c9b2bca8d3f2b210e99133794cea29ea6a953885e52a9aa4b5146d3d2c4d92ec4cd234a8ea4e96249a7a6ccfd1a544b1034a9d2a1c8ea4c91b535374991612c8b0e4934bd54ab92651aec91923589769eae65f98681cfd532b)
(k 8 13 0x4d44791a43adc9d2646526a2c87b1c46f18d6e4313d2146f4650e4d57d5653d5f9dc218ef5126ab1b98de99ab255cb4d5d5353552ace1c9c893273535bdce7a2a41cc43b9b16b75fc6c99aa24f4b112a58aa6fa619b22a51921d265e4abd455baccac1c461304693b865ce2929524c979464ef514a8674656215957f0f435e5950d9b485390d955ccb18cab34d9ec8c2b293b9858cd53f5665659d192c6665649fc8d7b515354e4566ee566e69daaaabc6e7b37))))
(br 94
(br 76
(br 159
(k 7 13 0x46d37651ac4e5162aa369b5cc77216ca6084ae8eac954a3916398ee8d996a20ee5906e298b28d12c8da4629adf0e651fd3a87136b9a5626cb722ef295151918bca56565e5365094e5489d26c27e4e0b68da6fa9484618e658c877953aa4cab113514d0e938dea1ab2418ee5b8851dc215652c96e45af265548259864196412c83c39953abf)
(k 8 13 0x49c50cdd4527c8da8a95aa22a6ad9964ec347c90a725f92a26c2748b91994952fe4f790ca609625e52a8d8aa4e88d92393a42ac92a8fe1c2dd16ab93a2cde72e4d0beb396d9ba6aa182550e9bd1e5625c3e92a32936878faecab854dd4c1266388febaaae9d189b0b1f9f4cd4555ef2a1a8351a39775a57555d3b157c3a76a8a821521dcfe5b8debf2c667478d855ef77950c2aea358ef2c3a6b5118359e6ac7963338f95328d53b2a56b9a869db1e4d6a22853b5468ec318f2a7612c6ce6658f90ccc4ae8e4ae424d94dac93b4dd5317329d53328c9cad535fa3f47bade64f55))
(br 84
(k 8 12 0x13ea722c8d2ec715e5164b9264e91a20c84136aa08535514fa4eafc095790e521a2a6a2c745b08a35447d5e44d24c58b0eea5043f916a34cc9d389945147d5f861d65795148bbaa7a14ea34cce212b68d869ea82a34ce4ebca5699986a0842a2afc564b2268ca14a82b1a69d4b087128e4e988b1afd371bca38d845946651c4594c646555316049d247272463992690cfef248c46c37c3a573712b3b926589212c54f3f5893eb3aca519261d67a90c9d862753d27a5889358e8e90c6ca6cfe8227f6507d4f916b14c45924e2ab619a8be5b8debf1c66685)
(k 7 12 0x2eaa32748524e98a7f790a8a8ce3410535633f1c5374e832ac242a76364b8b0aaaa306a38a748593b0ca396e2de4e47d512c2a8b0aa2cf646515512dd23a08a897f4747d2727a59d5793aa3230e245ade665b8ca8b2347309538a74970e2850e227a7142a465baa3415d6b26913d939272fc7f26c6f25cb7bc9761469a9c4b15444d97f1fa08b3b1ebb2fcb751c8546e6739)))
(br 88
(br 74
(k 8 13 0x16754d57b08878cc8c22d2358d1f4dd3f54d1c166b21372cd64b1d85531b02a4de5bc6d27a98126eaa2ac2a94664616f271bd2b57a7e9ca6e8fac65bd1c0e64d9bcb7a9c6c9093f4ed2b24f61256b097632d1eea10a4dd5d2722e8b234cde44fe8eab8b2a8f439b95912121c83a1d1e561479cd8d2b465572a4a897b51e721be3218345dd49f95e99acd0e3e27e9b464aba86b1d1451e7f754de475d157aea6a8daa2908b1d1d1fb0846d3639a4e46a2d57bc8a3d8ca2de428e5bde637211768d815d544b59cbba3d855213f4393a5bd75378c8b72347f26d195751f2ee7333)
(k 8 16 0x4c9b28da72a0a2c5d51632e53a2ca3369647d0a728c9a2c95d515192dd1614e9b1fc571ac7317cda307231bd3d4fcd951c574a922e564d8db794c93f60e32209b345a68cba2c6d0da31ac7359c826cc31f6563d84e4b24953a2c29e5635a329eaa4a1ba9d418cbb364da57839a66bb14e5b91e59549941b3595c4634cd81505615e539104da14cd926441272a1458751cd6119552851322eac350499364b23e808e43b0e56591f5570d9a884ad1659556b24ad57286334d5045488d55ca92dc4791641afcb2993aac205954b0c1fc7b23d52bc8d23ed849f185410c326c8f505791f5528cd34818fa4f89a8e67d1274dce63ea468f54906993289f1334fdb24ca2c3283d8e63f95e5f916618b7613eaa50a9d))
(k 8 15 0x27d2b28ca290e4294e369165ba84508ca908fa4c946a912725d0a8ca4a9a80ee854c9710ef212ca329aa7a50a1d6e8f91f214a72f2a6a629927a264a754cbbc95332167eb72ae9294e4ccd57e9d152518851469f26c7712692aa4d22a4774640fa855490e418a93f8aa97c8f214831527724e8da62a8a3e7d9aafd3226b515949d1329a93aa88c0a2c9f2a64aa330695a720a11f5525d4e666a09473d4687d1dc7b22c7315c7d1bd524fccc4cd758c89ba7a211452554a357129cb38aba8f255147f464bacdc9a9a8ccaba98d9c1dd2717969b18bf125bada5199b936ca24e9b1dc6111a4d8aaa38ef6306d919265f906399231dcc287a8a652ac1))))
(br 149
(br 163
(k 7 14 0x32a2ed1aae986b51e4b950c909725d8f2515794955d27a90cfd45bc952609b25ca7ab4a428546d34087b0cfd864a8f212ac196bad14dcda7c5d6af5327ec3bca86bd0fa5656d9f8536a36d6a4b96153d4856116a9fa063f92a075a8a074d25521ba8a74b47962d64624c9adf51acada323575cd8366db72e73fa6d16f2b12de54db4c564d594fe8ad2abab3a4a9ea42125c1d443fd655d4c68741)
(k 8 17 0x2834315d9ea83674ed4565c2c408d2e5634ce26f34566cc5ac97acaa6ab3d5c5bcd930eb25eaa20b1aed668657d63a6805340de4c326eb2a2adab1d372e928acabea8d8440c85aca76b6d3525189b0adaa6d06ce17faed65510874c94d25aae972a2d651a16abe98aafac759043ad6a2136bad454f4d4b56379496af3f151576e211a65c9b18f134558b5aca97b794d55dac84a843a6c6057335b3b23515151592a7a5e56959c5758a5e96a61a4aa0a765ca6a312618b25c9450b4596056d1f4b93cde55d58d453da6a4337))
(br 163
(br 88
(k 8 16 0x4fcb3854d25679fa074d5040b6e1d339fd2567a695340c9fac98d5956d516821519f93f1f5cc486b343187b6967acd370a6546c4690a4e8459a5422347918d412d4fa4fd455e4d94cc7f5752a22ca0eb56d2a26288ea093293cfd065650e428fa4191ab560d792a49f27e5487f20c8d5dccd412089f5b4267892e7799fb5a319b34527e27f9960d4918edabc979a2d34b398b410836196e53ac69093e16f2118962e7f4531527bc89d59cc550e835932d84b89523eaca5ca86a289fac7975351b49d43ac92720c46ad427ec2a6a4e3ea9ef2566ba50e833d)
(br 94
(k 8 14 0xb3d054d29aa0d64a68df535415192a29a3ce5c4d2eeb21653f06e214fda9d656729dcd212f2a085d90aa1a835922d0e50d41566e690861d652116ea8adaa1d0c9730ca926461a7cbbace1d672b227ea2d669a90de72e7713e9889f514fd28a8aa2cc5a08a991ab2e1cdf5e4a88cad2531514a9b2ae2a3ba9515342567e99a83954c6ce1453c8ca38de56928a9897699524bea629996565ca9454fd5a4c3caa8a69908bb1e4a11048aaea6294e5a92a592a45a8a310553c3a822850669485155147733ace4c9279f9fa54b0caf87993a2a7ea7eb3610795ba4e3aa3e0d6435fd1f4f83a9e4a912a9f54cc5bca8620cbb47d5350d495a97249d5f085a6a4e49d8b316c33f50d8624296d0e833d)
(k 7 11 0x186999b25aa4a77349526c8f27e9729fdcc364c2d670e4ed274c6f33d2c6a28c53c9521dcd2b5284792a6b2908a728c796cd842e4b52c9212e50a59d212ecb5b08bb254b9176b5aca649face628f29083c97359159a1c85253b8a1d9d573f44296a4f9764cd64b9b98628c52a543b396a69264bb1e4a9aca34fdb085675a5dace60a63433f67b41)))
(br 93
(br 155
(k 8 16 0x152b51e49513a4a93d5a8f28ca0415cc14aa42a082bd6455465755aa6443cd6ae1ca2a3ea9a20a8251a7a4d42553254d9c9aa833d609424f45d4844f5213792a9b1675c5419aa4a909dd728d2924f4b6a66a89be33a9a6a5349b0d69aa64df4684da1d51565214f4fda0af410d59c393f2bc79a28fe28a992d535504549f4a9d66e61755d9e87d2a55909520c7f4ca925493a3ed746f4d85652a5caa64ea649fad632b1)
(k 8 15 0x17a954642c5655ad575ba4aa0ac605bd95034c87755c655056b591f449541b79355b52599b2e9ed8ecea1919565655044a8de7726402b50d32651e53d1dcb546a328702da1c9323c7f1d4d94c93a04a8e36119a1d6ab7bfcfc505822056a1ad614f4792057a09fa6e5b6b465454f4a8ac6a1d856213e81d8d434b89f4fa7edbacad9a86d5b4ed1cd4b8aca9aac64649f68d0318cb1adb7543ac541037d8471c3826d625ea1ca92e5434c858c6458cfc9740d6a6fd66ae2b2b8b12baacb514956129224a5ad8cca5ccd44d4b1494bd439729b2a6cf1f))
(br 79
(k 8 16 0x17a6ca6a92962aba66304304b142db53d2546092aaccd6ceb2cfc26d6216bc3cf53b4fd4559d575ea4a2f458a6cd92e42c4b9c3cf46c89994f8958d866b1f0bd4f456541b0ad2a4ab29aaf51909b43ac4d92e6d78726a4d4812c67a928bd2bd376717a58860a55591f485504bd4da33578f89b52519165a6abeb5a366fcf5751194ea8a2f4b94d4c3254dfac8b1304952e51b37e7b7314999986608bd304b5ae4959e9322f53529c4f4aac1204b14dd9e4f711194f44cca95892e6c8975ed863e3b8fd2cabc9faa4a7a3faf48c91a4790e1616d4d661a7abd364b1cba9cb09629ed9e7e1595e9733f57c1dd4e4b946a904c6b2b09dd7afd27e6fc66af7f)
(k 7 12 0x1325ecd4c53655d25ec36729a17b615358a9e8c14f69ab0a346930cee33969565414cd252566b3f37c46aca47d73aca8299a6a9da6292a9a8d506ce4d56b1f4cd7f314535cc9b58947570a3314fd2d47ecf682264a4a7ab512ab9a7a951ad1a61a823cae66a564fd2da7eaa3654d4b3ad67ea429ed04c35e89fad5335049b04dedd1643dad6337))))))
(br 100
(br 129
(k 7 13 0x54409ba6b14656a59715198b2ead97c8e4aa3adcbf12f30d355f96e5a894a62a6cbc4bd6e0fa9f10ea6a52b7191a8c9d1f26a20465132a94d6a294cbd7e9d928e257d5524aaacbd272c49291f4c55311f54c953ebf043a4ebf4be4aa3add5b1d)
(k 8 17 0xbf92a6e14658d1d5762cac9284f4978fa2ca32f256a4a9ea6b3727c1536ad6d519539e85721d62c54593f4755e5615a32a9ec52e42b58a5c83595a93cf552a885c4fa35cf53f3f24a5c62a5684b9d43f18c8727e7a1527b28c8723d8b2b08b25c7d4dca92ee7a22c1fb2365058a1c3f45a6f3d62c8627232660b0d5485a39470fe9dd543ea153e40ac4b50b1ae90a4e8da9084f8894397b474cd3728f3baac5656161918b6b3b368749c97544bf45cac93091a8c974ed0e55526bd8f810e51aecc32b6569f4dd2747c51a7e94a565fa26a992c749a862cae5e5e88eab5294f41625eab53e3aaaa4784aa4656aaa598ad49a7d2f2b4de3f09))
(br 97
(k 8 19 0xb8ac5292c2bd27e8e9aaaf2b1293b93e2af2995857c4690a43c9d169995295ac643194c4495315bd6ea7a8e97a564fc0d1b097314273315ea06a198aa75de7a03fcc69b5f52498cd4c5948a714d469326ca6a29c5373b2b4c41951eb740c07f20c5b17c6bc5a751295cd6529f92c3c5e89d94849e57195892f16e95a4e4c51955c57c8623ca199adc2668122d42879f9464bafd4703aa7caba9a871fcb5cc49155eb6aaa9a5acfeb729e3213e2f8cea72ce8732a9e8458c68527ea640ade4a16e4fa5295c965ea38aab12a6aa3194d499141b58b29ab1f254be4e9d81a6e29c44ca49ecd4a12cc44942b3a4f0314228a5e9d81656e8d5a53d214a596baea7aa6c9545948a7144aba4b291758f5985bcfca74d5255fe0693a6f19484bd87a2b1d)
(k 8 17 0x349534751aae22d792449f4397e103471d45727c6f4acc4ad0c0a52c765e5e99c244d84d53e951c58924d294e57b98a7a1a539043d1ca751acf2b564bf12691a569d8b0ced69566c32328c6f2fcd224a546509cd753fa3902419590a9a3cfd26162b28eaa8ce451aa4499633f91a56ad7ea5e18f2f52c6b28cbf0c791926cb97e40ab52913d48d614f84bd5f49cf4ad63cae131f2dc09549c55392a66299a3e32933454a947c0c645a54a9595452733f8f93e8ac8d5a15f2aca51f17ea15045d53794af2a68e35d4fd363ba72a397ea1cc4286b59fa52a0cf61f13))))))))))))
(br 132
(br 127
(br 113
(br 142
(k 7 13 0x52d6ec3c8c9e9439cb02b4a5a81c5c584af3094b146b48a1ca56aace053d409222bd592dcb096ea9a9a9ccf443aac9927cb51565293e5ab1706a696e31555294ab9e8b498a4fa7b8528ca52d55594d2d4337)
(br 145
(k 7 14 0x2ac3c942af3f4d12d45f84b55d30aa6874954a6896a6b205312655d2fcd12d498d2cdfaaa44b717e62ace4aaaa6f862aa485244d1255553b854d155d5acfd504348ae92eae2796e5c455a29fb43bfa7c558ee838b71d5253554b37cf227c752ac55cfd2c93e48956a54950e16ab72aaa2cdd4941d2a13e5aaa455e6e9924c8713e13f572bd6f545225aa957f39)
(k 8 15 0x98d86aa9c8ce4c4fd4e53e27b674c4989dca2aaa989552a67a9fabcec558ab4395e10e3395ea32aab0b574b5753d1dc2655d58f0a9e896984a32fcb5aad9e72085c2a84a91029e9427ea9531142989465f9a35515d55ec6aaa86c54fcdc122a5344122a35653d314d1ae8a32d4772a55f6dd5398d5e764c4672d44fafc894f4d15642957e2953954e6268a7a919bc95071435ad79535035f8bf564c5254306aed152d5349dcf66f7f4faa6949694a4c52d42fcab2d676a0a87810915f956278e64f90b3b50d4a6ad756faa855d7f5ee868705167a8398a6e4dd59a1adc16bb755c94a9686c3afe7317)))
(k 7 15 0x4be8afb31d0f14352dfb1735d710fd8ba3a4c98e932cc0934bd5ab72449f2ccaf58d3941c7f2bcd64f96323c754e49327d2aaad25c31f45413f3d5754d4f955598d65495b2725f2943dc27ea3b0b052967176fb14d9))
(br 118
(br 139
(br 85
(br 123
(k 0 0 0x0)
(br 113
(k 7 12 0x5d5294dc9b943591625cd574b592528a54dd8b3d14a3e92258485475392450e486ae4c53d52575b7cec9f06e2783ed56f6989695570e0978755d213b93748442a453e1853945447521629624f10a4c4a5a89559ea2b8743d0c4f8ee2f942c517c7722549584c1286b24e4852457558b153113ca327cc117cb11dc518de2ab575ee72c98c14b9f67a304a1454a350d2d07d256be2ba92448a362ce50f2b)
(br 143
(k 8 17 0x5bc244b513eee4d92a58ce417eee4d8989122bddd3e398b2864ddc9b614c11cf364acf52e6fd5cd72d2399628282f6ef614a55f9e9051824f9aea6cf4a33a8b0e1dab62d2914657539554df5a753572f85f12132912af50d0c5854556962508d73aa2a98afa6f8e66f4dca127c5893d98abef63f49ed36de4c4a1a8aa49637525aa2ad35902fd75811cc959926295a1e52db7b0297d495e8e981be9bf3dabd4c5ab0e62b3ec78c545569c58c112260a7c5c69a9592259a2a3f5754dd554af7f533a852ab4af314c935c9f27ab0da5390d728d5b4d456fa17caf1cd434b0ad2c54daaac244942bea924f561b4a329091d325390a50f8951ed394c5213251d2c49e6fbd8df5857f4ac4f4e4950c156a569c99297b7971554a6ce5755844a8c95569abad4e973b)
(br 73
(k 8 15 0x324b54e4ad1311c4ad95842a1c7d17cad64cf4e9090b1479ad5123a5225089094a4856a892426b94a99284af650a52d6e2314b59890564864a5d2250898b24da8a95a2f8c51c4a32b4b5449dcdf0fa5bd559e9fa569469728466324224b52b6560da7d2b4512d49b17d933d2624498b05284af530ad13e7a5190e62a2a5a9421b4912d4df21ca1529d31d27a8c9aea9942286d73cc6ba369e9e769285129587d0826d17cf3112439d2910c65ad43368bed79888726c6d1e442ada328fa4aa4e56aaa51b5e2ab1)
(br 183
(br 43
(k 8 15 0x8913ea14ec10b316496a15a4fd4d3b6091b4ec7b4ac4f87d6496a5794a9dcc4f33d08903cad4c598a66a70516ae90d73cd322f8a9a63534ad053e8aa6d17d314f6a695abe8c86d57a6e892ccc14f8f34ad3b2d536b106d124b330459982734c94a2f89f2b4c11eca14aca51ccd7448c12849f224852d5364ac2e35338ad2309e4e94bd2c2ab3d28575565738d96a5285ab156935c5e96a529af19272649af3d2869698a769383686a9caca2494a5aa255128aa11ae5aac4e93f65687)
(k 8 13 0x1dc9143ad23ba7a988b3489426ba24454ee2f85f285124b966b5324bd2b4a50be913a4a122d4c9d8ee6b95a9bad6244f33f6962b4a12bc98b14e9a99ec25d922f8c525c87449d218c5f16d4260898af443b05229f0c116d3e54d4b4ecf62388aa6244abc9b17d3b124c13b84f17c4c4ab55184912626b942629e50eb1091324f3578e623895182629ecfd3252e6b85f26f1b49c35cc6091bca24648da7d2f9372b5ec7b15e589426b8c6238a6cf4a15a4be4dd2d3e43))
(br 53
(k 8 15 0x13726ed1b2693844a2ab105f9ec769f1b1ed8b1194f512509194f4a12a2509af772ba9e314a13ccf64889135ca13cd634b2f2b4a4e8aa529b8f3324989927724479a270a163312856d45565474b48ef55a79694d4894c4aaad3454a67b432ae93864abd27a1b26b2ad7312cd154b56949c97a7850a548cc751515c32a329b8ee44a73594c448aee448c998cf49625de62f22f2899c993312cdaf5304e5779e91250abe94d3cc9cde3604e4f3bba66a2509ae5720491043a456644a2a799ae93ac69610a3c946949122fa72489ae6f4dc12b4d369127498a7722a9ca7a2f9124898a52abea797)
(k 7 10 0x304731b4399d21426d3ca643e9422b5055862a3a58252a1474a0a414a13a4c133e6fcf6a64f5393a4b53069624f39137371af2b4ed6289236b588adad5f959be93939474a12c676389ae3ca7d552952b1374f9aeb12567ea869687)))))))
(br 113
(k 8 14 0x4f53e9508752aaaac97e48a1cbb484a350b04894c4989364889126d2a9080d55739ad29328cbb50ad45d942aea6e3e9539cadea6a8a05d9c54a5aa86920de9127c931755ce72875bc9b145649224f8a1c75374ad6f304bce450a1772ad55459c9f67a1f56d534b54e4a107d294b5534be5d942294b5285362950f5f1891919cb06553e96a52d5662b116a4f89d8eea7b24714cd214ad3753d3eb13e9424b8a3254b127d371325092a1bcbb27ce260a5d4a09e369463892e2841ef0e8da635530a9521214af92b4766eaa8991935d3043393e8ea16865153306732a8d3b9cac50ec5)
(br 141
(br 152
(br 170
(k 7 13 0xc11e4a12d44a94668e9e0b52ba1c954dd9d2b0a56089b2948328c45244bb5a8c12449f24ca3294fa2d52a1264cd4c8716a5795c5190e9f62cf42d46d2b90227c87174b55086d0da5730649a05353ea764a86d2445dadf67a786d0daa1244b7af6afa6a43aee7d25656b7d4d57545352548755eee9ab12b2af643cac2eeeeb7a9b4f5fc438a553565389453e9261bd2b674ee7ab1)
(k 8 14 0x1432df4f5342c52f5db073b1514d912a1a9fab0a34cd539c9365d945a7adbab0a14fa72a797765b385a94365224c5064e0d2e498c2255769f90a5617a5a95154d9f95a4cc11938314f48448a6d2b4b8e65aaee5e284b52cea89425156540a6a17652d1535577524aa6cae8bb576cb4f2a25d8b292a2dc8b3f2b58d7d3d14f58932a9850a7ac14849516f4ce7ab153ca294a60dc53e166909212069eb10bda79369094aa12d427a492cd623996a90a557630a85484870bba2adec0a4e55cc160d4357d456a66a7d584b509f124b19ea559369))
(br 158
(k 8 16 0x16ac9485612f410a93ac4bd4fa7295a24c5091579364a87d6446b5e8ca448324f27e9327d26a22a9b55568b9d454521c9928c891463c8d643a44fd62a5ca884ad84978f2911f4894849f56887224911121e5237762a1c9f24c6d1ac7d2554d1755146da8a9b554848915a7ea9a1f4493f4852446f922adbc913695896aa52722ec9f09f4aab44749f4cd554394ac54c91d2ec21114bd0874cd8a9f4885da7c25cfa489ac39a54cba5e9985ab14ae87648951762ba669f37c1ad555dd3b4cd222b9468758acc5184cc9b3e9666f21e5e09b3e9126f314b337c4e6662499287588554c9439769926c24a6640a424c966439fa972b856acc0dc99a1c4b49c5f32836b125693385176aac53253ec1)
(br 170
(k 8 15 0x9a9952b1dc93145aea945d92e51b0410e51a669dacc931e41b53e22a3aa5488a310ea5174b51f49960e1412e5738902488c62653e2949f5192b4cd3753448acc770ae4f946c10e31558ab45a9763b8da4f98a5357109727d668164821d66c928cad295392d52205238a949aa7299a7637acc3b8872493e37c5562950ae4a9460da790da932cc81324954b9beae90252ab4432446d534bb324b314a4dd2b49e2a9a966b14f98252d33166b159c629625a8655993318582515294ce2b591624b96660a8d0ea1)
(k 8 15 0xa128c9528650a569bac571121204955c4b13f53e518a149a2466d535decec5af2959675e5220792bcad4f2569ba429350a5c3793e99a9eb313e182c9245215f48945497d15219ba6694a72bfaa7672c9462ed3315ca35989ccccbb2424f99293a193b097499772f5bc455769995aa9946498b38ed0c076b9da63b3710e5aa8a5198227d3328ca5a1e2b2b50d842290e25e934ec9221c57635459594510e913f66e2baad21c6d3f43f4a32450e3692b6104f4b9124f8b0a3b7d4883ac7412e574193e49ab4891453f5334ba4e43cad4385528a5afe51aa74f162634aea671d2c4c3375988717d28d33266b7a9ea597690e14ca52d2b4dd429f2c582c5))))
(br 64
(br 169
(br 152
(k 7 16 0x734a9424bacc930774aa8a50aec28d4a324b33e90a44b04e90aa3bb075528cfa449d250a0a1dc6f2244f184af4a8e95354a254a32bca51e4a13a4a89422bd3d417569d8a5bbc650ab10c94e4b13e9125090a0c91194a6f4aa0abd3945983797699162a3388be579260deb32bcb124d2a24c5f2bca544942b5)
(k 8 18 0xd75c4f3394254a15d8f28c84aa853d5e912749ca972d4284b1a4961aa95125d2b5f4bae055516a5dd867a7b9d2214ad125555891272ac255c9e9464556de4993a45190a2ec574f9ca748e64b9c455696a8cdcdfc2919119589495155556a52b091272de4e94dd2d37ed2a50a15785292ebb635395e9464482ba64a32546f2ecc924d6a7287b1e55117c5096c93414e5514b528c3ea0a7294289569d215e5b3f435d6aa19fa89266a29bea509ee06aa649263a4c0d553e6f9ae6d58d34448388ca97942570e66b9bd3248835cde99294912849728d7a4f835caf27e32992849125c2d4de4f4bb19d3eb0a5592091a8aaa18a544f922a32855a12a6f1f48937c5f2849115c6b8ae5da9e9f58acc27c37d274e6aa42ac4a3568b0afa65136c916251d54b52241dd362f8ce51966174572ccc94b9f67a14b556957d4b5d2c1))
(br 176
(k 8 18 0x12297194828eaaf0489863221d2150a7a1a4baa969ea446f13d248ab214aacc29505b48963b97e4494629499edd66959aeb594b2f24cbb136499ae7b4a8491946d1d4a32ee98cad42bd14b8c85097c35cbc5095e628e8992425da0b1952c5e976a1176955983995c9d89695c64a352c2feaa42a9695976a15284ae7a5fa0acb95c9528c9c9ae2bc43a947728493535212bd949ca972f44ad412aa2da4a6ad4fd4490a2d2aa9fb1f2ec2bd2a2ba5f3b25e578f62bd3e5d9052d4ae51d2c4f95e3d91642a5e2f92251ccd664bd1d514a1214fd1758ea5e3da549f0a12b9213da66379064fafc31a8d4aad3a4e510a17699a564f90f2d529465a8b3165312f5690874cad51212e99a95d20c29b214bb1cc911d49797eaa946a52d55ac1)
(br 162
(k 8 16 0x2971f6ac894855159d5f55d7753cb59762ec9159d0d2b0bc8e248adeb1529922eea32ec571766fa72b160926544a325ce550d545a5395892e5e85adad827e92b684a34854b27d55474850a5428a55da965191295ac5422c4b50a34f8852ed62b312f52d4290a3a518a34cd6f2df69589bea514697afa6fa425ab055b490bd4859258a923894a2429c992bb2cca34ad550ca64ac58215523b6958a92a524cc90ca5aaaa64895ade428a4c95893ec15689cac45896ac144cf4595abb5857e7b89595059c8851dd6b1f489105b5ce43e96a50a0abba1831377aacf5652c45ac14f74be5731)
(br 155
(k 8 17 0x1515251d53c97cc5773cc6494a2bcb5abe60ac51d998aaa3ab12f52b3a4c136857936b15ddfa2bd2f0ca50912874ad1d5a8df5ed6f12e6fadf7725e9ccc49da674d3a49795225213f52d2952b474c1ca9925c632b1304893252b474ad5270a748e94b4c914b59a668f9d319ba8ad3a45292b31aa9845f8bd2b4c1c496a50c6092eb5a57755bd8316a449fb4bbb9d22aa5acc4792149b24474a66a496ac158a3a7714d99a569d9394ed2b556a29094f266f34ac16b6b59e7295d2c2c53be09d35560cf424562259424b8e605b5dadf555447492f4d99a5e6f8c6db45d90e90b3edba5e6fd24f317e609d355a1837d554991d5e52f5da3f7b25c4f5636f17e9e93d4c5622ec9325cfd8ee4e7616ba49d2a6dc56d3241b6f25a95ac4d569769)
(k 6 12 0x53d3eb364912969469098248aab3d2845e9929794a9e86094b43b494daacc428c95599136924571a1a5627c9b244a30c9baa97219e96714a9ea72a698375aaab4e5)))))
(br 57
(br 169
(k 8 17 0x798a9124baae5992a48ab5051ace90a69bc7755479254f34d9662548957ad422536063508c2449221a1a4a8491554b2ad3c91d3596612e9120c9b264bb2bd2a74a945d95a5092e35859ab4b517657a7a3e95a99284aec915a3ca624d96a4c9066b9661372f64d19414792cd762b4d70915fcd7514a156c7c5696633942bb3d8d62b485414b52cc7929425cfa41905568ee5aa6425e6260a245bcfd3246b4ba84aebd3dc122bb254893244be56a135d7a22b61514a1094993249113d5a192952448912a772b4a15a9ee93)
(br 155
(k 7 15 0x18b5dd265dcf61277725e79aaa5deaf0e60c5297a439ec2556a21cbf508671ed214bd5a93bdd0d7b97ae2a8a7aacaaac4abe60ade748bb16a25f8764d6f5d54274a4eef2b14fb4a7a2ec874ad5d23f3dbbab20bb57afd3d12121ec2aaabb1d04f43cbef64f457b7cecb0a72c18c115ec9454c62ecaf3d9e61ac870a1265764b992959e657bb92b2ee5f4b)
(k 8 14 0x16f25e7ba445694a9797e2b4a13253164d27573f44a90e394c15554a3247b5551d5095f154859349cbd06645e6cae2ef1f12a48aecf7695ccc90595fa84915291214248ddd2fb4a2a933dd5b430a1ae99296aea29e8fcbed23ba2a7286090e64d0c5694357246aa16f47d5a579ca7b9ed2c1e67a15750a4d7e439ee82a5e17ea12249121d1d287062fcaf21cf67ba952b4495a389ca82aaa649155fd55693246737ce550a4e861793ecf450d1fb0ade2cb7f4752f9eae27bda4439ef559d895ae2aa9ca64a442455a5f8da5996a4490ec14842d377aa9caa1a5d14f3)))
(br 148
(br 43
(k 7 13 0x266a59897a32b04bb2bce5324256894f8b325cbb4c8f2498a9a5643a64aab04fd52b1555998922d9ca648be44966324e226f4b1934c91664d0e4255442a6c751ec8b10a99aa6a560ab41ecbd20e86314af286b9e6d92145c2d0e3a645312c24dae6871ac5690ebfaa85f9264598a2148322d3752ddc5fa6c5e9927ea1e56a1)
(br 50
(k 8 15 0x5e98257cf48aa56caa3a2559230495296aaa139450e4248a568a82ecf24594715514855099250c9f4ad5347cc926ac19e89531aaeadeb49434aca1ce8a1da5212ba7e8d23a8f74b8fe1412b694c98315396c222c7726c791c4694d43ca6a51a84498795296691324458f648a6ac1aaab415a9327d224397a1233d56428ec27edc5992f4388a27e84921c909fa7927d4228d270afa9a426314f4ba8ce27e976958d28fa7d2385528a510e2a93e4b8e29909f37c994cd46648d628d0e915988754c7710e3da9490a56a9a7a52aaa12f1f4cd27518ace15614f55d484a343a7d82c5)
(k 8 19 0x1133d324bb16459848a564cd857a3497e952bce51824c419247d3396a545f4facc9330496a977753d3e35a66988a29397a49a8c7948825a954899290a7d5e1446153d48a624c9e49f26ea7a7b2d0bb94d530bd3d664b894698895b0a7b85489835552b1452922122a52f4993c9668a8911e469266d20a3499ee4a9323c9669114ac1aa992ad22a8e90a2151d1554f90e18b55a5955a98be9e2f57e27cc92f493569121854bd2e8aa6a4a97a9309530945214c529555256a69f1c130a6251a1e56a1)))
(br 155
(br 43
(br 87
(k 7 14 0xad144752d53b4857b8ea96a98f23493e4d912a123a448ea1e4a12d45ac855a9906d4c53221d425693628521142568f290d2c6aea298943534bb242ed1d3e8ee6498a1193d9371d50912232429b53d314a50f250a253eb1)
(br 67
(k 8 16 0x50cf34e49723a64867324e92256a20cf357c2350c3f0ccc92d6671dd624ecbd106d5ac4c91395899ef693256798ce4f942b48a5285155a6d6af9772ba609133b5a54d4e515bd966099b5aeebdce4a518a50d56979722a4f84b4f573cf88ead4648f6419e610a8aeded6b12795f52c4498250d7158dec2856a608b4af7af4c53dd99676b3385ea85152145ad4d4e7669f4752f33272a5a56182494e4bd1b7674b16d93182aaa6259cccf34f8f60a1c99d2d5cad69324b33057b2e25a94295d2eee9d971465495cd8d64d3b0a1a5b269d91595dac8ca6295ce455549b5a56b9bcd636f)
(k 8 14 0x752433354ce92a679a844f8f66f9932a2369fb4b304f34b8b0a62a9aa37b5bc256bfbdadea13cc9777aa8da6f8cedb97a50a568e85fa96ad305214bd6f4b966304556d26097aa14c4b31214c5264c8da33ac4fa1e4a99fa60a5d2f10a4f4bb4191213dbbe4c23a9ee4c9f9f498516ee97aecbd1b52ebf52cec4c8da448972ee5e9894a5a9332d642112b525c9db057e20cbb1160da8b304894f6d6498bba9a7d3b1ec9882daec9f324511ecfa369dd629b)))
(br 67
(k 7 12 0x5a9828a97b894ecb107490a9cb27aba192e13d59a2a4bce4a12945894a8aa9ab0d56966b23a74ac2c9adec55297e45539245891b4a54756a6494d14aa6dbd392151558a4c61569b0a728aa9a0f74d29ab88f65ea72b32aab79d2c14571252cf34f55f155a590a59dad39454a4aab4d588b5a5d154e63b33)
(k 8 18 0x1364984598c8e912294894549b58a4c9ebf11c348c156a3a25491589554acc9474bb4d9dc1434b4f44b484d699936295215c49b3c8ba4a827aa5a98d279475212fc3f67699aa648ab52f499e69702c726a5488ee4c8484c299214891426294a44ac4f6af1226285a543439088ae0d39a19e64bad695aa66fb2e1827722c4a96230a927b5d8dd6fbb9535acf34e58354545484d996119ea6a6ad77b6dc798671dd153047b5da42b4d2c1dce9958244a5339064318cbb1de9625dbe9e5bd3d23ec1d2c3397660a3f53142534612ecc14e460963151b8535429c976b1244c9142c133ccd361e4b4c8515295592249506d2ee9a284898a94a3bac55e9f)))
(br 80
(k 7 14 0x2c48710e2a6adb6a5a9dac257d2e574852e58aec6337c8710e999be90a7e937f23ea4a8699a2a2d33b4cec31d52c5b45190ea19fb49586972b17ea5aa66093e25cb357712649895890e2c2bb47cb0d2cb4ac2bfc556facd54e5)
(k 8 15 0x1594fad67eb0432f4b2ce729da5652ac52109cac5212f566528c919242a72aaac5820fac135c959ae2cd059ca76b1484e544cf40f2a52cd2212f28d2e42af48b245550c633827cbd16488f6a504538a422b8ee28cea42a7d82454b32445e90a4f921529666bcf4287336452b22a2a9cd54214be5da9e9d92645569305374958ab4a58e234ac252d0a912ecfd2b4a5b24bd2c411db88c48ec846d488ad27d5d0f49158a970a1ca8910e21d6612e6fa8c871ad4a912969d84fab54a95ac6ee10ea309713cbb5dcde3d96f15d0e6fa9447d4f518ba6f90a5888516299aab392f895a5ca32c54337c8543a7d82c5)))))))))
(br 151
(br 99
(br 88
(k 8 15 0x15a6bd6c7f272c51f45d28d1f22a6b824a0cf313ab68ea4c1215058b8524c7a16b3156e72104e993a06911319595a938894c67281a72bba9a3d184d72b5271ed03e19e4950834c47d4c9274897a6b8912244b4acd70d793a569ccc495c55264753140d274549ca4e95a2a8324e8ea5649d21254891ad395158a81a44d743dac5a8da598ca2568b629463a47119420e62449e6c54991d3cd2a28d5a25465224ad1e4a30f68ea2a9591279a4cfa22a3eace3d882932cdae0fb35454e92568ea7232ad4418f256e56c541427aa1a928335e66a308dcad3935e62748ca8a88344a3a9315b2d91d3ccd7368fe45a550f8102768749cacb3304631ec9648a9a12a31a2c0c33b459ed0349d5aa5)
(br 82
(k 8 19 0xc528c612f4874648f92662a5d030c52f4893d5269ec9c5753d55e76a9a3e454b51d4710876297a910b5288c238a42488389e4aea7aa4df58a9949cac4849549c87628a4b0a2d349908c09857d5a52d2444aa5b5db0b15328aaea6cc7430a2a40a2c4315c71364c12444f07d1c4f26092a9712e3e8f240a8cde5f9368f8570f248a3a628ae4c8664aaa69750cb322c26d191e6a6a195d5d5459dc7cbf1451d47d4b97e4d983333dab4e5)
(k 8 19 0x266a32d40e6485e61782765998ce53689474915aa4ce51ecd92b41d58a4da9295a3e989122733d4c4d94749503d9b8fb214f4915463a26e4ad6d339cb14d759a32499d25f86b95c799fc8ea4d1f1d4c10439ae81ada9aa8922608a25951f535054f5192fe633911248a324c6723a8da8e9ae79c9c256a22a32b4dd69988ea8e983155a9ca224244f232a5d1935c3992e459024a8fa828c694acca68c235cc523282986a26c8aa28655184bf416c248891525614653b24e4bb1505909ee7b56a6407f21d2b311b465305320e634ce40e9264d93949d4347e7683449ea25499488ea4e51f4546d4ad19544e707d9ca568f9d46324c951e47a9391e6628c92a11e3e9bce721d2e91518f6728609123c8e64889158d3b184c54ba326b9bc9b0c135d364883a8c21e8ca19b047911f316d2bb9eaad8fa912fcd74b9ed5abd)))
(br 141
(br 67
(k 8 15 0x1fc6d305272eec3a4ec5474f5464b5063484b5244a3ada62c391518ac117cff2b0f5608da09e331fc254ff3b59b24245627a93d15ba7b163a6c982314b11fc31d6e562c45dca14dd314648f9dab6b364944cd8c632459244b34752b12e272958e6c53d53760eacfe2734f5cd194766613dbeddd272fe93a8493a566289e6339d67add642144caf4a3272b136495b067abd8ba508be4b9b2529669f20c6b16259982479eac9988a320c634ac4f92e478f2529825753c90879215626494a609958a7d27a12e79246564a8da0a5515432b59cc95e915534890c62fce48a8da7f56ca7aee9aa62b3b0a50c9d6a0fb7b24519112c515d9c94a95cc56293)
(br 115
(k 4 10 0x136594a22fa4f313059251ad4a5232ad)
(br 75
(k 8 15 0x262a5026a529517d6648b24891225d992b3966b09122be36a567d2448998844944811cca5192918caf452966c29791e5190e6b34f464982c09322454b1fac848af45ecf5213eab40bec12f4c5488fe24ea794a62a44a3cd83317c4a63e5d92d274cd5b54c59a7a2a65f1fc9510d42366a9a448362d3eb205f56ebe218fe282a8942988dd7b4f53583192568da4092a51966528418a6375eddcfa9f0b0c853d1146d1c54a2e8f2652258a8c8509f5193244494241946324d6911423ea7a44a72735e81cc7d24a849128ca532429521308a50fa448b2495093d5a93)
(k 7 14 0x23c7fd99825e8663a95a9d94a8ea6c2c4ad3798a5aa4c631269ea8aa697ac2abb1f52d5b24eee2f4ad31ac1295369f177c3912ab9310e64d963153fa9e17b2b92c259763198d474bb18f06374fcdcc39465294f54cb3a9ebb10da3063bf926b3d6d3f27))))
(br 148
(br 114
(k 0 0 0x0)
(br 86
(k 8 15 0x11f30a8ea2aa198a9ca973724ebf0aed72668fb255b19533304308f2a2a844aa46b22f4995f9ae970c14d98a529663154f4f4b3091254ca122c54f4f2514c564d652ea19576b97e6f15b40a8248a86e718acf9fd2129569635396dd5730a2ba6d039b8a598a5fcad3d40d3347c3b17eb3af2a98a15298b4f4b93314399ab76952e4e584adc9d1f55c976ba7c399225f9ce6b8398fe3090a5735eae4f463e66518c6a245529643432464e1475d2443994a51922bd2d32149c62942a6992a29ea6bccd2e93)
(k 8 14 0x25d2a50aed1d12e2b9362f895988ca9ea4e065509ea8509f39d221bce7398c2d853d40cf543a54d759b248910e93895b1aa5226629092b55cc926e95c846494aa2a2a41976c6cc542c10f2166c935d022cca555d274e52295ddcb3305391af5b535694492b4ec52d928aa5682aae9598a6621ca310e4ba569510ea525651a671512b8a992519225294ba2aaf3150899224954c54128c9150cd77aaf49889748825d2a32a457612e959247953e4e2b94f98a563f89f4baec4ac974f8e643b05426b849cad1d35d4627c571bc4fa5c90a6213b52cfe99b24a34294b2967323d2260a1d6629e9ea5c25aa15454528c929eaba25d3d49d231d2245766e5d9464b95d4f521abcad4ac5)))
(br 155
(br 67
(k 8 18 0x1194ed2d2d545454a29633956c2c4a58c98b2b16af303facd625aa2b1d25615c9ca9a42b068a99562455393cd6a126359e681a9479cc412763a1a567ac57564b12baea9b1952562749b25e98214a52eb698c858a7a8509fd412c43fb2f7b53583474d98a8bd0f34acfeb123ca530495ad6a18b1546c6aca5b8d059c6549535625e98298dec8ea6321ca84858a5f9b2a51fc972f4c12f67a9b315d5984aea96306b594b4b098a4c7352d0632c5519b195d25d0379857676c52ba24ac4bf2d5158eda4294b325d398eaba81cf4f7)
(br 79
(k 8 14 0x153609269e94a59863515b58a69e9fcae0ec49aa6574bd8c50d4f54e9a25c7f2864ba061b4bf2ecb33eaa6574c8c64b14b50a9a7494b62a5d392f5ab56d3d3cd4b1766097a79a3d030bddacf33084ad327f25c969e95eee1fcbd2645289631c7c608b6bb0bd2ecb68f08a98bb92fd534c9e6314bf5e8633cd5b22cbb0ea79a5cfa2f54a57b18dc1d5152ec995097a8f91e8186091652e7c8517a3a95a5297e49d5c304854c8b5ac551214bb4ad7a3a9fcae9b)
(k 8 20 0x2729b58cf3ab95c44a626085ae76b30dc573cc095bdaee8ea854b3a4e6284b32baecbf0996dd4b2ba6cf62b47d50cc97393b5ec8c88ca6c731f4c547d392b9ce79cc4398b589b5ed8c732b9cf15499fcf71822eca51ac8fa735715a649825ecec56d2cf73ccf60795156965cc939af40f25950a7a988d63a906488654ad8aa53cc097abb18e6ab8add5c7f246569092127aa8a82aea4363324919dab52659a5c07362a857648a76a9d853d4645346ebb1f49764a724d926959ca6c9ce7984c51d2c9063a9929d9e6932ecf70dd035a88cd748caed3926c14251398f6448da2a9763ea4ce539d7a2d42567349a8481224c1244e73cd033954a8f)))
(br 123
(k 0 0 0x0)
(br 162
(k 8 16 0x4ad4b58d3b215394f50354ca9ac69ca564ae971f39c5196a2cd31649d252c9e99562d711540d83bb8499ae519ea98c55212ee29569a49ea9ea625708addd266b84754274912a1a63774f4e72be7c9e14339d34f3324bd4990b5d205974cd390a558942608e65e91e7ac554bc395d40d3d4e54b39d2b1ea58c54810c9509ccfe871b215943ad2c53d4d93a5224497a1d53b21cbd23a5ea3e95d841a6c224d5a42d254214990a56a54f4e72f44845d56a7295a5a14aa34f8f71f608a12954d4c489414a32cce70f6449cebd3cd1e1155ea843c89a8297e24526ad18a48a429595a2fcadc18ad4997a0f6798fa94e63249124c50af4e914a14a3d9f52d3263ec13d50297)
(br 169
(k 8 14 0x26cc1294b30fee72ed270ad9392a278be59b5ca11e4913044d3643b5684aa44d93054a284eaad306923692262af49947cd73d8d61e41227995a72bd35cc90ba48ab47f499e6970732ccfe818b12cca54f8ad1fdce5d8bb26c9f24c4fd5ca36b8bb1cd31a58f65092635cb324e32bd28ce9364a4a5ac14b8192a15e9e63649b5da5cad39cb528e864494a99a92608ea4c9d21e4c128d5a2625f16c7b25d4f465769f93a0409b64d75395e96a5998229440982518bb1ad22bd13660a725d9ecf34b852c64c12d5ce6b8f54cc9f2f542a8a9a2d536449ea16b3960d2407db4aed365296a7acc4c94e57958cd74c5155e9ce7494a5b44754293324815ac664e8f)
(k 8 13 0x751ccad182850224e78149ad45fa945e95a90982e72ec5e8b3568da08b2ccde995a9464fb5c9c9e68ea56a59820ae9ea96b5278954c5192f4a32fc2ba3a73ad4c13fa06870534643aaed053d5925f94a1d28fa9475609262952b0955df0a4397e498f7193d57a971425996a52939325ce8a8a32d4bbedd7badb7e73b2e9993d0349a06cb9e65996a10b1948539456669ee1d0e5d89eaaeb527ca36b8c12949128cc90669d9bc528e65daee6ba067b3cd2e8f))))))))
(br 123
(k 0 0 0x0)
(br 121
(br 147
(k 8 15 0x2834d4552652ad42ba3c6b2ec83244d75a92e6285d9cc39a5d771ac0f78f99a3d4a14a4a9122b90aaf35c6b5886090a4ba624ca04a51d71ad3876195824b91e62a32bb0bd3f53060aed3e4989eaa695b048f4ed1d0196d2918ea62c5528a51414494a873056a09236922930c14c6ae6cad248832aec6d24d4a9f12644895aba42a3a933293130489182b52ba1d633709948471244c15a91d4ed051ecc51f5312a68ea62915341a49145906138f62874d455ab1ed314cd0e95095288895a9ae489375044191269262a6849266a1ae62b41a1c91414da935892ec7)
(k 7 19 0xa08ab4c4a59b98f212c44851526e90a656a6081156a8f4754a408c7294a9cdd8f54d6322d399b98ec0afe2f8daafaaf1d3054d08b59d8ec8942a5a326bc556333055c554160932484c118e6bc556a2aaabcc54b5bd1557d3758a3a6293d21d375fcab5bc9726eb792ea7d4d4b2b))
(br 115
(k 8 21 0x1b5aeab08f3ca7c52e628293e9da65510ba4ca52505515e6ea8ca729113911e992057155cc49b4f5415448b17dae90a76aa976267412ed395555b4c522b512945497535464ca7650ca32ad33a58a0a3240a6a8982ab45a976569371773121d5550d33a589f2d67ac928611f33a086b21c147553a922b1aa69daae96b7898af53526463e6655a86a4d3452cee7a50d331773b90b043e52a278d62f85d93f311b5192042ce9f98a2551102c91354ee628ca457a9082657643aa21364a9f33117d934d205212441cc1fe629b64a4e559124c5559ca42037946629b17c77295773b5a8a525cc91f519554a35689caacbb1065d955204654fa726496b3d1769a96a4fc844ba669c95659d3e0ac9ad2755e4d335bdbf59e6a266a5242aca7aab326767ca1cad2969399132afa2629cd353526a8749eaa5aa8d831b)
(br 157
(br 67
(br 147
(k 8 17 0xea8eaab859ea3246636a54e44b95650a6e36a434d2929c9422d46daab04368a5488c5164955a54d4658e18a9e9068cb1ca10a14dd8214947a24a1a6ad5692bdbc466c6aea924c88caad674ad49554bf4ba72324a1119649129baaa50ad45e66ed7ac6a1ace9ed5489524da9cac69a4ac95aaa48a922ef2b2bd949098e8dad2a6aaa48d04bac749598a8e9166390a24922b152a4cb9ace534b1ae73d4751963a53332aa64ade2ae7202bcf5829c92a579267528491326ee272555434e51948b1ca119cc9b28c52d5190996296b3d50cbf4e63a15c126c5488faa4a32c719c4d51d0958e983552b2b7cf6d68c8b5a6cdd635b)
(k 8 18 0xcb9c77b1196392e31eb694e4cbb863a4ce3b1a72609beadd7cae91d12f77306c6ad8610909233d5154a9315d5163a44d6c7730726474f95dda504858b5b2d63b935eec3370c52b8bdaef3d2fd4528682ac850aeabf5649cac4fd8c9f36f085194c11a4f9648c2ddd671f29c98e7e8a0af6b9c85778ed3c7c838d06d0b07218e8ef37628b4acc8f285372ee9bab2a7afec98c8b13e4596bea5ce4a78a6ac54b9bafe53ce3b3b266204e58b592d4a549a9a608fe9c96699ac58ea58a5ad2a1b8cba8ca5aa4c77bbd3d83131655695deba4bab2a5858d2d9350d7bc1cdcca8b1b4afe4e4b15dd9b38e6367aa81f4c52bb0424d3341ac4bb96a99859982369fc2ce6da6a4d3358b24c99734b993554c9d84b19bb031d2267b1b))
(br 85
(br 147
(k 8 14 0x8ca7aa4d04b11ec2c58e0e63d89c911e4b1d3955464b117c19235ab87b2458f3dbbd6c534c55a6825696248a728e86851d9e95a9c9dc5f2d491bb84f13d44a42772728c94a5689e97dfa4c0c59e95b774b982a5a4258862912731ec123554652a6096290a7ac707b4a8b4cf47b24eee90a5f7e47c7c5a83e8eead26489608a4a3250cad4d14a13d2e3b942ad3ca3a474a13051f12f1f2854a8e8fa498ee9a98aad90a72474ad3056257)
(k 8 15 0x2248f2546d4c51d5bc572b555a59265bc9315d554767ac1ab290a5c98997505554744f23a9ca4e9ec1b1c079bfd051d4b8ae14164a3a9715e7a17f556821f562ad086a7b2e49b244a9631d1a8bb8ae7f119cb9bd6fa9d5c2436956555244628aec7adf3da0859ab4c9588a12cd97314bbcf4b18ecdc18eab92f53504f90454756f638ee7c95538cc54bdd5314a815c9198c647d588b5d0593245533f5452ee7c983570b0abf632c3574bb027cc74b19e87f30458b1c63d5f15eb63fa5ce326e589c64f90cac3f8ad474b1484ae63d9757d6f36ecfade3f923773f4a694d4dd39a0902988f6514fd2b6ee790891bd8a5e95a7e93d5d4c92b47b48a55214b84f6ba9ca54792c4b0a723ca42af9629bd8c4f569a9af69c92a58c6d8f1f))
(br 73
(br 88
(k 7 15 0xee7c8ff375bd431c6a9d5d392de2ba3eadf7552b1c15ca69fc89195939ba7212b45a9b434e58f1f15a3fa629c9065dcc48950d553e4a559c52a325098a449399890d9317cce224bb96aab9229ccc4ad314f93b9be474a524489167989f2aace58f1b0ad922368ca1b69b3746cee2326d22cb5154c5224914ac48a958f27)
(k 8 15 0x1370976297e4652b534954c4caa4ebf3257aa13e53d12a2b8f60731e58eabcad1293afc7b1d44f20c672548f3f54248811ce644b1c6f2846d37cbb011682913e67a12a908eac7262488e290a5d32a28488f6c73e4a12ec54e568f9c68da5eea7e9e58aa51598c898aae40c64f95f9954dcbb909374767a13dc98ff374845854d39a3ac74e63e1f2794c4891772131d39089988daaa9f28ea5636564812fd21294913145a45fc794d4e4ae14da0a54a517c5723ca1246ee8993ad422c851cc91938242733799c5fa328d8ba9e92a62922770b5a085addd575fa4e2e95d121bc992842ba4e8ea664cafc91528914d4a28a12249f212ae124a1bb9574864e99afd2ead))
(k 8 16 0x54cb14e4b09125e8a560a0437eea18b3d5555db0a73291555299257929568a528465264c12b6ee9717a50a3a1e4951fd5a60a4227b4d5ed4b14257d8543485920ca7f2bc37e3a5695d633712a24521569820aa951e57a0ca44b144a9121e8389024b95c913cab4c15293d254892de1b8aa8f54145ab42ab9556d353958b1c0cabb20c9b4651d5095e0951d4c53cb1c9123ea4a32a6c855a232bb09162942af26690aeead648536b2a5afebaa925fa84245332552e5f8952ef3d63ab57a13d629128ca9a4849104ceb2372ba5c0e31f13c812baeec7569e48f09ea5c8f62a32a695a9530456d33569215da3abf5293355c912f355adade50a86aba9a5288e2b6af26cbb32a3e28519b5aaeaf3054d224c520cad22caf3710604752a2d5a15e3d20d3348b1d6327))))
(br 169
(br 79
(br 147
(br 130
(k 5 8 0x50d46a89629a8db5b4648c946448a3568ae47d34588a355c8f1b58b31)
(k 8 18 0x2847124569454c94645553550a82296ae4a666ad0a1184912325da6695957315eaaa47c8fa57571ed3356d2c5d951568da5e891504a54a489628489b24c9d462af28cd46524c8f23e95e6c8da529568aa86b29887b294c5534b4aae41c7cb894295cce9608962aab292049b19440a82aa94aad23ece953043ea3252a9232840c7d5aaa85ea52a78ca4c8b6912ac9493289628a4a5622b41988ad4a6ab330ad24531224be225634accf1f60a8c8a8bd55e6a8c94a9c88fab7672ed194ce9a26a991f5a74cc99aaebd2943c8daaa98252933a5957b3d34ae5a54b17c50d544c97b315e5191554c519364af4d8d949297310db5546428d5a508da8c933a5a623f408238e2328f22d9ec8ca626297ca3042e152b4649b368368fa3367c6326c374498257095316828ea3298c7d56b1))
(br 143
(br 107
(k 6 10 0x25ec2bd2bd4d21438929308fe42ab42f47fb0a9a992528ca7aa2a9a98b245bd57215563086e3fac44b8fe4a87d255624494d28d5a81)
(k 8 16 0x13352c52c8557c6d6f455631828a9629ed34287853a8752f44da3e824c4ad1954928d5d10247b069a14a62a3b8b2cd3d2be5217a8936471204ad10ac115e5694d2bc7536512112ad58cd92054a792cc52d3da2aea5058a818891849b40d4a5fe7a50aeab3a674d4ad1d58d0a40ac4af570674aa06aca961553384e4aa6caf635675de9aa1aae14da5a06794546150357557a6a86115526d2abd35633297ab1112a6a2a1b4894549132a546f371123e9635e9b26295a204913655e24453512b18ca50af4af364a094ab195e129528ea32d6542ad3c8372ac40956af04994a9a409b2569564b4a85f23abfa63574cc8129b6346c20c6515a6f2246e55902245291226089b1b204961d8449563ab04569351d2fddd4697))
(k 8 18 0x1294753155c12aa5d55614c6523ea7b3729e0da495f4750b23e97ede58c9cd3c45556409829ee1c244bb2ac7d324f2628ab4a89351ddd2e4d87d0ae3ca949b2c4c12965894a6098a96a6731ab95b27aa59fa36aae649e515304c507d314ab4b9264d976368ab924fd2b54a952727eaae62982b19b93115728c7f2b65240a5daf2b59c53496198b32f531315462f49e95cfa388ca8cac4913140fb4d2ad625f2b41f4f2569315f5155e519589b24a91e62a24c114b17caf27a7eab4f20fe4b2ac834a81f4ff4f24d4697bb93613d556539f13d9a93d55652af1454f55594d3c3f57d9e93d578516d29e8b3324c52544baaca69e97b397760cb7ca45698b2b4654d0feb79292f494982c5536828ccf442a5255a8a62a964f55124c5f294a152c27b91b7a9657bb8c114ab14d94d31ac957cc6af1b)))
(br 85
(br 147
(k 8 16 0x1328e946529b260922509ad2b5bc4e54d63898a2a56ac4813b9429311e3da3e508ee0ee3189e8a95a48ac4a14985b17cb11ae98a92969ed1f105254c91cc8a4887731d6250a4c4fa72aa9c9ae5a53952c9cd2537cb8c725c2731c473a9229c993592b477141534670529a8aac52650e3f8f11e1754ba3a4b4ac5b8f8f6588ee112c5464c92b4122972f8eea3047ac69cd05124ad9248943590259b4a33bac526a59551c54d1dcbaab3391631d1122c6328fd8cd77704c9432b364c91329aa923b942ad4e498a563b9434b3c836a4ca126cb521464abc0be4b3249b2d4ee8c942325153148957dac375887b0b15aa24315322ded7a3eb544cc60a57)
(br 143
(k 8 16 0x12b192b1a568e8ad3046b2ccde6fcf4579368ea56b137e2c6df2bcdccfac6506b22ba3a8ca9295894a82754657d2b4becae961fb8557d6f2bd6333e7ed351d9e825abeb1efe6e27a6495a95d7cdf5f57f9ea96bc92ab6b228c93d52c794af0a19295a3ab1cf503d494d2b52bbe9beae2441d51d2b448a3b75258661f52b31563474bea3161245193aafaa4957a0d653114db1a5ab78c958d2b4757d256ae7ea8a554fd0c2aeb57a0dfd452af2b474abd8ceb3dbba5caa8af9ea2a2c563534ad15e8e8e6b1cf752be92d4f5310afa0a2b1b58d3713d4b59fcb962baa6f4ddfb1c4a8be4f52b5152e5988525662081be8ea4f54d25f7f6114dbecc532a08b7925313f44a6eaa49faad25499092308dac52dea58beb54497d17d62d7)
(k 8 17 0x16f6ad5713d12a3fa7a56d553194ac7370c1a783eab555314c14f4969893d272a2d3d7f4755f13da7adf8729e4c464adf3d25ddd2e2bc9b474ad175304b31459b50d599ca622bb2917366d025ace57f4767b4f638b0a06b7ca4c50dd871bd92a5afa48af22ef818ea9b3d4646494650a9731abc6cd718e3ba2a4f5313f9ae2ee9746cb155c9e9628aa9650946ab9fc11bbbcf682aba96a89428a9625735f2e1929712a588ef3755dc62eaa88e71b097ba9625051964d3163a5b4f4f4df31e5898ec39bf3735eb614112a9eaae64a96609ceee773e4df0ae46eeea895f11b9e89ea5ddc5295cf93c84f4aa5c077bba2515544914aa62609415567ab1962c72b698b5edf2b)))
(br 147
(k 7 13 0xabd257552a6aa4a825ab15393251917a5a8da735094a628a0902b52ecee98844b1440a62b563a541224cb154a2329126515535315e83492247e52972948156a8c51c14518324da5719c551249129a98c6d051125aa62813bc74a51c5391ec632f54d2a224a0c4e54d256623db5c890ee32a3244a458eb1)
(br 143
(k 7 14 0x489429b9cc9937d631bea3112a09be50a5451ac650822d055795af4c91413167a1cc9b4a946b535c1126f37d153385a54d39946891fdae5083e922428ea37912a3164b4c14571c52ead1314f69ac9224a52452b474dfab8df4566e58d8e4c5aeb1)
(k 8 14 0x1150c74ca8250a946d2d4f91023e9c64798e5a98aa30b545542a09927c8f9295570c552a82c74a8c9b1cad28425eef572d48f3e5475915a5292a409f26496f193573e6525acf451c144c915638c7575393e66eaf9ae414f9abac4948b1284c52bf6fab8988d6972555f3998e12b98a9a56d5c1be52e3d9d360df2915a44902989925094238922ad1b43eaf48151a5cb52c45293238a9a4d96a56d935356758b1e9e09528c5f2456a0e648a255a5d8a6df4a68e25697d51589be770fa5e92252895a7a8e922b129496c7119c28ad204893267a989311c4c55e53d0ad509124892c8151a5eef1b)))))
(br 175
(br 85
(br 143
(k 7 13 0x11b50d634f4574c94f56f4e54b40e8227a98d2d035253955563a6d5d1d0449264dd044cc74b12787515a3aa251d2b84c6828ea44c5030a7b9ba0a24bec711b52cad4fa065949fa692a0ad8da965853d6297d0325495afe51a7aa5ab6aab0b5928d4b2bc9b31c918d9d6824ae3a97)
(k 8 12 0x30b83df96fa1ca51d155121ad9827ca62770934b8ee63a8c98a827c8aee74718ae39d5eef3d9493d65c244a149a94b130ebba6e969bef913d2c4734854fc3aee9bd6e3b2b137515212550eaba3a1f4733c922509fb770573e8b250b044fa3aa0a5d438ea823b9465093f6156864a728ee1d39585695de82a5a8b7731d2194d3ccb89fa7aaeb7921294c1398ea892c4a13048e9655b4a3a0d6d0f2b0a153e82df84ba963b37628a195795a3a4f2b5955366ea54e45053558a5250891284388b2308594d54287acb04206ea1b49530e9ca44fd516b297aaa56b88d66489f3252bbba72abd2c9313e2bb52a6c849b4d5375554f4fa9a21d929c96f4d52195ac6631b))
(br 141
(k 8 12 0x2c4d925c4a94a5e8bd3643ab0485438af1827ca1c79256a79f29aa9ab1aaa84a31773f54d3e87726f415785790a671dca1b0894a6e7928eaa672154a60935254a5121294c125926490898f8f2aaa8cfd4bab42f9294ac94946a5338a1a9e9bb04ee04b1d47724a54932aa95894a449930541a7a8d2e4cc19c97ad8c14a55b999945666e90ace5715e4b946e343b144388729477215824a8a31674ccae872557a584c94acf953d4117c4ae82aa8eea316f2ba6671a1d8a14a4b0fa49a6cc538d2b0bea7a6a5787e4da5667071cd4fa6285fa09dd829c9faaa90ab3a6a5bd332492b2b83c9f4a1294c571a1d6331)
(k 8 18 0x2de8755c21cc115c8f4f6523ea87370bb9bee32b47c8bfb193643ababbaaf378e982989aeb79554f443926c52b2baa85392248f18a4b9dd3dad8c528533609f3374c4554f9cfd5c5be72ae94612cbc99293304e3abddc56d5ad794cac9993357ac690a0612d2113dbb93657a07294754d58c5d652a2d2eaeb3866d5e4d8c74b23c3054d3a8965e89b478c62eb4b4ae5357155a69034f512b1830dbd212557b64d635750352983373382b6ad2f65242a25ae27a82832e0e974540c5054d99b1690ab7374ac1b2908cca395b165781994c8315d8b1aea6e0ca3a5ca52f1f)))
(br 147
(k 8 16 0x948bea524faaf859ea334b08936682a894258a2a82caca7b0b555057135d7fa5a728e9850bad658d2270a9ca2a98ca6864f4b1d2d394772e8c9ac4f4ad4f98e0914f98e4bd06560ada089895ba982a521aeaae149f9ed0d355651926227a509637727b31a0a2a23e0b2b2bdbc2951d62858a548157569143855c491aa969415293251d4867a6148297d512852198881324a1545430a1246ea3890a569552b4508f2a5bbd04b14d5051558ea6b152822c5633260a90cc65693131b29755bd5127ca14c53d61c55d3e58cdd059a890df44aa7a648c52d4a190cdcb18e955575654753d0c58ea0aa6a7a4a59d24565aae16875b)
(k 8 15 0x2428eb1ca59629edbc129bda1e72a29aeb19394555b639c638d45415631fd214ba06474c14c535465052ef3dceaf25098a476aa8ca9e82d6ce3ab915304b18a9223f92e52983753e54115794877506b72112e60a52bbab69c8609dcf92949118a58aae609f261c9d648e89731c7f1f6eead91d25d36695395745dd266ceb79343cf66e654555578cac4f91553159594a827cd64a0aee1155a98a892b86d5f44917d6305043ce44fbbb3e2f94a4da6282a833d5fedf2b))))))))))
(br 123
(k 0 0 0x0)
(br 115
(br 133
(br 94
(k 6 10 0xc949c89027adc87a78952d49121d1ea543c43ad479167139cae24aa1eab24e8f2547da7a0c7d4d58f254fe4392287a8c528f223d22668fa3342ac8f289e5125188aaaccd59c9c99a64994fe9f)
(k 8 15 0x4f4b8a15391829eaaa7d146aab34f313eaa972549d21565c90a539534d8984fc9caac6d253ce7a46cab669d42acb74d4ba8987a2d459aaa5aabe9ccb50244d392a4549673d5c4eb292264c6ba79a4a9c8da4944fa73275f567555319e8999f52517492a373d2ba48c814faaa41cb6b20f46090a74946244bb5d10b3b2a4a321cab44cf3bf955a7cf489a929b98255cb66a4e4b53cd672262acb949d2344e9e8d97c9192648e9e8d9bcaa8bfa9e67244759c8b549de68f0ca3ea6259896b04a32a4e92445d47851225132aa7521d8e9fa6a942052748ca928cb356535aea729488557ca51159bab69494a9aab29544e5a294c1a538f56c2768f28c9f8da5aaba2693dfc8aa52ad8fa988d649a2693d3caed7e7ac9))
(br 113
(k 8 20 0x9ad549127d25564c94c44294ac920d31224a927c2f3675d6be9893f3bae8f26d484952d42b29aa6e8726ea32a52108764a42c1ae29b93248df5825a9f52926a5bd5f159aaa72876084aaed59554934e4a35a93e13750d3b23c6f4a93654dbc2590e2f952478c75f12a9f64d341391f4ea4a976875385d9224ad3c04d0e4592a9da3d4a167499364ba435512db3a424aaed72244bb4a453e5a3691e94a4d3b294995a93e4543c96e5c982b88a527d0f5d09f43a762545289e4fa665ca1ece266ab97287a7cb593234f49191b9aa8299a9a2beb7a9a54cce7a28cab295224f4b795255a6e4cc99a79f67253cab204a905d3f92a915c8478ceb7952558b73ea446d5a93e2827d4e53b26eafa4aa791b9aa829c82c2695494e5aa3c872e46f27e674d02551e2f90a51b04b99286f29cc113e2090e8f99cf59313)
(br 138
(k 8 15 0xfac11c46d2b4b54c49683eb04b51b69aa50514fb23608da5694a32423e9e64a8256acec12944bd6a56d6f4c59327a9acc2b51222693927a08a6ce54123e5e75609d2c70894e51e2a7393265e2d29393e63a2425f678daf289b243c93263d84c25d8ad20c9f2ed271532ee4e3fa26c913358d7db3a52c596327d9d5fc5f23d2f9388f91a26822cf3b2e25bacebe82895b5364cbc18ead97aea5d93e9ea932798899aa6a5a9e359772759d3959e72b88febeafe64a6eae83f96a5195a1fd93678d8326bb3d52cbb93cec564a5153529d4839caba5755346d5a15ba9a4f1b22cb344d932f0a4e96ce938d69783392eae9d4b51467f47c8d82bd)
(br 93
(br 144
(k 6 14 0x2555f8d93e3296654a9ebd3a4b914f9693e23646e478d49cd75ecccdf43c2e4f3236c152a1e2fe878a99ac6d275e9673d06a96b4f96a364f9690a92469e9bc8d075e9fb29)
(k 8 19 0x12327cfa96a94ad3541721bd0e93a64a53249f96d4c7d2b4d591a7a6facd0543c2cf3752d4591a1e93860a9aaf9fcfd4c4915450f21f3b8d85653d17d60ae2aca9a98d9e76c7c6d4141c8d9aa93a1e04ae3582653554b4e50f99c8e929485069e488fecf9362f9be2667eed4a5b055d32c8d314f4571cd0510e9d9ae608994c545224fe1fca5514914f898ccebe6fa4f1ba9af45e89564a4ea793e7ea1e749522e4d511b4dd92949fa669ab313a4a90bd12ac92e4a98da527ea1f512889f2462f4b98d90e4fa546f0c941d334a94a379521bd4550d4f4dd234ccd55ed2c5cba4df4894f15d3749d050fe528be5493e7ec6c255726497a4fa1e2f54d2b45d554cd8da0b3307f4cca98d9727e9e687cf58335))
(br 148
(k 8 15 0xa6d3d3127d926ac8d2f096a7a7527a96902952464b92a838eaad6490b354848d84a92d2453d5495ac918e83a7ab99a8245aa5acb642933f4bd0256cec712296a7b353a92d6a9ae4f4d74856a09144d6ac70d548903355693e7e89126cb52a539091a693f132e21bf6757e8697a7a98cbc792d49123c9f4e505938612a5318394b53cdf27d3112aa5a46475310225449f1a47ab63fa627934a89913be8f523351234c86b35cb3baa5e7ec857a89)
(k 8 17 0x9912f4c94a5a99226ec9484ab2050f9ac4d774c55b54c82a4213e6b8d728c7fbfa92814bc608499b47f15c79b794a97b24df3366b1b3cc21cb5294d525a52e9ac94e64691e3d4f5bd2f4e4b5294d509f205826a96a25aa69279a0a2b48da8246c6d35522569392b53b5453d41d02c93a4cd08f968fa569568793b43c9793eab54c528ee558cd4fc6f0a9e9d2153ab887979e7232acb7916beabe9d93f134f421d3e9792a6bc6d02c19a8b53cd59604a935c9f3564212f2b51b4ca7b593552708f5192a66a5ea19e74d13913e9ea5f4193ace79b1c6aaaa9e9417993f213247498e66927b1ae50f27cc73a6826a8d5908d53249f2b5222cec590f233cd2141d021f4b28f39e916a52b50f2244393e5490f559e656a042a49f5dc87919566389cd9d2f2563617c9f23e4e46e1e7560cd50549cccbd))))))
(br 121
(br 102
(k 6 12 0xa5474c12e537534e12049eaca304a58ea6270b449f9b91e5ba4a5a972b28ee4aa17211376296e2961717)
(br 98
(br 99
(k 8 15 0x2b62a6474113e9112f49a464f9b2c112354ad25c923a08c4c8d22152751248b1fc7d244690d29f21cab60c74348fa4397292cbc9f1bc5aa4a8940eb61531d4b4d991822e3aa8984b50fa969c62a4b53d1845047949c45eba93df4f24f972514f489454fb3598a6445489938d63035d505454f65e22a60a7aa09332722e929154f64e99976d613e2251d97d6d5d45c4b07224f3d56d3345e5aa295b1dd19245274f5338eb049529d5e359162f93e999554ce2e3f8a725b812565f15aca7a5cc5d2b1f52d475254cc7f4ec4889193952b4a7c54a6292aa2b494f59e2a0fab55053d2a51d2babea9244cb7032f498496b2a2aca8e8fe554bd4927c93cc646b1)
(k 7 16 0x875892b2b4d4a540c22b4f9a952588c121c9aa7e6e2f898cd503122348e28ea95194793114e6d4aaae48a95414b51d4f53340c9f579732703ca5487364b55594a05d5894a2faad5e1594d4ca44cf531364b794e91a626caad3f17))
(br 90
(br 158
(k 7 16 0x14aa728258adc4de2e939ae2dd1e5ca826d2ac2953524cb7538df1739a423fa4e20690adca51ed1e329728b16e5897e24e8f52b4424c6d538f6183738aa0a505054c8465254bedec992d9395ecc81d6b22ecbd2759d2b2be2a6d12645491b996e2843ea4d6b264da1ed250558a42c7)
(k 8 21 0x6ca2b25031ee254dce5f1556d3748cbf92a72a8ac50b45c216bf54c8f2bd2729d155298f35207055042858e5494e47a6e5d9a28289394f525234158f15345624cca9972a14dd5b30505142a8a42a098e82a650b117414e622e9792facafaa2a0a91c558ea0ac4db6d11e5584bcc1d0912a8a4d376392745cd15b9b20d936cbc5f1bcd11168f585452ac9ba4a93881a330b594454551eb71943466e538e68aa2ebf2e4af52a82267174bd73464bf2aaa4ae691a5e8cb1d4524e40d2f2fe6e5595e22ac0cbd492a253d33226a6c0a932763c956240e0b4d063c5c9aa2e9baa690b12a0a6505998ab2dd055844d5174bd42998a9374bd5b2acaf26f1735c53e9a4498291a0a2929997e97c5ca4ad6233535269a82c9e2ac7589b32d))
(br 82
(k 8 14 0x42d334f4a994d4f61654a3c6ca7c548b129da23997290afca29a242cbb484979b94e514a723cd9579565ccbc364a7a175339853b642df555a69a9ec2caf24d1e5cc9c5388f4ccb993a061ac27a6d3656260a9c4cd5253ad29eaac1272f4bae4bf27e2f1509f55e1642c9f4ac4cd768594f791a2b125668cf57e11e9f4ccaf978566569aa6e8123c5ba5632abe60c2c5554f614650239a5e5791f3d2e45393f159384f84fda697372bd531539795654cabad2a5826a446d3aa4252cb9c9c854e537afb0502a72aaafad2c5a6e815396e5792f2fcaf58ccca795625d332fd731530a4e44f4853553a56232c14fa665f9399bc2e2f1d)
(k 8 17 0x2e4ab25c24e3a57b02a928561564714b581365323495658b1c49a665c8b1476569782e56e53a5ea15c4c19a93e18297c74af1554b5529aa62991a49f286a7926999714cd1d10e9f266a6a3aafaaa5eb163c9c27d8e558f224d8e5b972a5ad2b9d3c9f8e95e1e52d4c4d927ca12e53234855a9c5956faab1c21d23638c64da7c4aede2e42256ec72aeaa538c6af4bd63173849a9725582ac813655395a4e9f5895e1455bd5d63e569396e97ac448d624c972d94ac1537)))))
(br 124
(br 139
(br 98
(br 79
(k 8 14 0x254a18b6ddd714e56b5055d9ba929da8c52a825892121d41296feb0a622c2a5518a925c54992389629894252d74da242beaa4908389b48543d95555e551486269d82a4e31355495064a825d595532125dfc06717cbaa99090e2146d58afa772422daa9a0890dad592957daaa62a33ed144cebea78b1266ae9b3590a1ac8aea15624ca4355a1921284992ba2bb7753e724cd0a4dac66f1d0bb162214c9194a154d14ba2a4a1368b10251b438a8d0ac92650e089df50ac90962eac228a5d44d314e48564aa4d90c9af82a712ce974648daae90e9ba1539aaac4fa07d649369898495055574ba98a6e9c92ab13640752a8f6720f66131c6d2ea84184ba3e9521927d0f60a6611570e419752e10e4f15c4719d585938d154a1369c54b3d)
(k 8 15 0x5da4355075486babe8a926c934dc839ea2a22651ab2be9329bd144dd4a41afa33ad654849ac4a53ecf6722c4c128c592f8964ca949b2e4b52853713d5296a5096281d3e3ac7192608249b21433d8eaaa369eca2a7a9ca3a4758e8752852b248750d2b4e51d26d561829c8e2299068ea942af3d52a4c325399ea3aab1394748ea073d19241a728e88ed4d134cc839ea1d4a3253919260cf51d55d7cd52f9552628997260d14bb1b47599a56a8a82a29824c98f3d0c94c4bba2a3a958bb439361d4be958e24aace36a944af3ac99ed7d21090afab7a646d5c88ec85391256f10a6a9b55663a062264a8db454551d3648ea6264aaaa08db3d52d3cde97))
(br 106
(k 6 11 0xbaa56aabcac298864d3627330be98a6f5f2ed211374b5722254d4a52daa86f4b4aa97664c86634f)
(br 90
(k 6 13 0x68ac513265150a6a3a8ad54a14a9124fa79a223ab7a5a9534490cc51337a9c1be5a8e92a475153469e50a26b709ba95039688aa8449ad6c9a6e30529204bb5454a90ae5038e96ebf)
(k 8 16 0xc9344d91a260850a8a2c9a2c95389eb25432a442a9aa0a3ab95b8aab249934468adcde6cd3c9191d08b4996e91b0e995c9766cafc1433d648c25196e3e9a25fa7c5ca66689464f9b2ac8bf2ed5928c9f36529ae92a14f4ba6e4fa5539968a1504a197e17f2b20cbbb0ae43e97ba7a86175aacad2d5fb04d13667a12f755844fa724ba847128c13c97605872fd33aa89731d3752495a729da6ea497f8aafd3350b04d9027d3d42538be53c915845f2c49f6497e2aab9d0c4e438a5d032f8c90f555a79695f9f70abeacabaae636a06b486d4e5730734e5263d92f875fa66a160cf457583a189750c305693252e5f2867a9b8aaae6aed0d61a7a3657cbb28d3b18d4ed2e5d9932868b6b4b55d26ea7c6c5087a2868a5dd0d7eb98ea62a5))))
(br 131
(k 8 16 0x31921a9a520fb25254895656da9abe94a2691aa89092aa5adf5357d1317d92ab46caf82055e3fabe95296aa12da78fe8925c96a55762369729ca944c92a55924c499a4a1bd132bd25556626d26eafcb444d5d18662243374ce4a7d48adca29674c44853131abc5f26e5a103354c43f8bea0a425cd7492cb59206b4aa9698a448116e57a4254d5f2ed74244c94aa9e30a5290956afa632d1564c92e3c8af24298aacb72955faeafa4a9f6ab23)
(br 155
(k 8 17 0x2e47b4e4832a49f2aa9ed35132fd294748ec8d72a98e21fd2d07eaf5bd1b68adcd9162c197e45bf47531c1431d91a269e9b29c83aa5a48946d15787e3453e15e4fb44b9155688fa5cc951d5b9be23b1b23a8a8c32309e63a561b64689ae53d4b4fd27d7e64a94918b18587f4982435344d2a688e6c9294344fa2ea9a968d64a55f50a3a24a689f51d4552d4a9327f12d2274d68abd6e0fa4c9220b94cc563b2340cb74b57eb50a29f55d5543d1b5352956226a5293c3f0da4b2650e2baafc751559d599d89f46e263daa604b52a1c8b26c9724c991fd390af438af58c74184faae8439126d2646912530ad24c861589f6aa9c8b11fc692663a9f91a06c5)
(k 7 14 0xb111c592e5874c42ae378ce95284a355a9e5cace14e43d55354957558cac4ac7d5892298943554874aa962fcad774c46312c6b19c12a9112ca112a50d3d0e246aeb112e2ed6f4b4a155c4972e17787a784a69659ab97f2b43a957323))))
(br 112
(br 133
(k 6 8 0x21c87cdc4f91343c877ea244a93f1f56a4e5fa4ebf12adf4bd375ed345eacc5f99a1634fafcaf43e5aa5)
(br 151
(k 8 18 0x5753d2ec43b5492a3a6a9421b47d575272dc8fb5567494144dd4a6a99a254a5334476a2d5588a5335773509b84fcb63e8ca66a592a3a66c850309753d072783249e9f2dd078f82ba366aadd623997646d372dc9f464d51138d9aa29ed546cbb8c8f692ccc9baba89a4e47497226373d5166a4dd1b2eca7304a52251923282a4b3328a25a64d142bd3bb8cde4a8dc7c3263b2990a06ad0b4cf4a94856e8390712d4956e83ab499b0eb7a929ea369f8fa6a43848912871ecad47cb328c7520c4d636b7aa693a5237a7d6264a1e25c633246f43c278f29f47a6e298c6948d64095a4190e5494546d6f4dd2923c4ce9f53336b5917771351744551466cea9acf512244791753d5094f4d45749d5b694b843c6c49d064baa69b9165716154e6694891284971e67a8152add76bd)
(br 157
(k 8 16 0x204fe5792e4a952ad23cbd0bd2b5223f8a590ca551026f6358c95215567a2f4648a292e9f56cf413f634766e4bc9652a4b7d332fc4f91240cf5514cd4d294bf568ad9aa5aa492912944961525714b53549a4abf5ec9d0f16e245612244f96ead929022c5fa1255352e5692ab737c27cb792a329ea4cb15e8a29faa533417f1d479fa5292e448ea8996287af6924f427aa6d8cc95284f96e892c4c95e87b2dc9f3245c66e6489f52c7ba29955b25336431f)
(k 8 15 0x11f5253d23c811fcfd414d91295f9623a8fe0cebd8fa0a6c9ec9a9faa09355ea0a890ad49642a4a0a819fac11fa23ebd94a063565dab68dcdd45205333666aa51299085094b376f90e8d94f47c7f839ae07f94aa2a4a4a3c92adf40d3326e96890ab4b0a5a4966e24a792b52d2552ebd9482c57a40cdc978ec7d3f5305d9264acf57a66a8a2a7334dd51575aa1215eaecb329d0f41c66a971f4cc90ab54f4f4af23cd59b8a2a4a4aaf4b13563e8dd4e3a1aa954f4a14b43252aad1254f49548a8a113372ec27a3753d07a2ad22251d4ac7ea6bd04aa257a55440a544aa4ea556c86528284754d4a952d544d051274957a8ea0aa7aecad2c47f2bd4f4795e3d8daafc75559b97e6bcf50f12609756c652543e0e5d9ae93ccc24e5d6aa7a495075ea5a0b5d573a2ccfeb492a6acdd332fc998a6588d32756ca66ab7))))
(br 133
(k 7 14 0x13589a3e95c8d3b4f56745c1dc87519dd172247921ca348ea64f84aece9092a8729a91a7ca347898a3e35a468ba8d72bd29c8fa6247e9a8eab29aa555b2b48fa629339a463245145c89262774ac471fc428c28747d7656a55575c94eb1123aba1eab94e66b3e90c8d175253d95aeea692b4f48924644a9c1ac91a6c5e3e5c54d4d662ab)
(br 100
(k 8 18 0x2e4a723d2195813ec52966e3ba6b215142b84fdbd8a47840cdd7627cad2c4970fa8153caea3230316764d95b210b1ab9469dc8d4d5dd1d45a0a2b424248942a594a0a931375dcf64dd2e8eced1914b28d16c7aa689a57235ec7c27c935094a0572bd0a3a95b2b14550d3742c64a2a6ea55892e0bd5cc6428b2bc2a952117313a2aba8cab29097aa0890c4cbd24d199bac3236280bb5295a8b2f6f2b9584970bb15e969b82ba1e46c5948da15d4d485694d5292ed2b04df06a2a2d625d89f4a5612e54595aa655926a59e9ae27ab11d4bd1462c4bd4998a1626d155314408af45535623497a5f45c8c9b17a5dd8a97056a4ec2285212458a15c832ed1d0a344d214f4ca4a5372bb1462836a3aad4f54d4ec9b58a42b945a963f17)
(br 94
(br 139
(k 8 16 0x4acbbd0c8c48e3244c8795a42b935c2828edb53595926214954748e922498d74548e32204ad50465254a10529bd5a50cacd723a4ac655fe8a1ec9327d239ba0b195d92b089df541529273717cb12449c889dbc8795ae4d762d441436f2e5125998a5dca48ea5615d4a62ab4651ac951ed2a568ae499563a92e95a04558ab959064997652481528691bd235a4814655b5135c5295a6b8d7a9c8512254b93145c98a2e5533147b7d04491469378f6268d6498ea792865de7662a565954d54647194882ca89a77772cd4d093b2d2e7222656572ec4aa529191348c5cd2e727b50929565234b5395144a95a8e88148c7b2fedab90ae49b149ca8617e469582063b695645192262ab249913659dc65631f)
(k 6 14 0x1be524b902545452045f13d562c493194bb8b14666e66cecd78e8a312e9b8d66697e7f23cab208a65fa5625d2b2ae32912c64650c7c8727d13))
(k 0 0 0x0)))))))))))
(br 126
(br 112
(br 145
(br 129
(k 7 13 0x2245f2e54f15621d5a548fa4697228e5594156cc52b752724d6c222c274a2871fc7729ca1baab53998ac429495224a9112ab53d5598a1a11b831eca794f3da0ca32c5735903caa63dd8c87558283639b8be2c741a3aad4f4196213a4694a1ed42ab4352214e3bd8d4f13fcbac658abea790dc3a82252a2aa636a2d0da3a1d5b3d)
(br 134
(k 7 13 0xb9186a2ad2a56339c531dd525c9ea0ea5794d5b52aa26887714e5055ead3d52a29caba95973d4952e4d12a620c6daba52af9295467ead43d645d9ea648c29dcf55292a253855d5552ab5156c8429c8758c6f46a16a9a822a7633266e50553254235768ba39cf3d0775397f555632e5539fa8259976294952e49d544564b9a8966ad9ba1713)
(br 148
(k 0 0 0x0)
(br 133
(k 7 9 0x2e52d2755b55d274fc325732115e284a3947515597247c854e91d2fd272a2508eea9a0ca8a629e956adc2a543bdc521d1aae55890d5c98a7290c9d47c793db48caaba8ec8ab2ab9fa7f3d4b4575f51d26747486a755)
(br 142
(k 8 14 0x3264a5cad2aa9ea3d4b9bad84ab2545cccc2ad124092a28d735104bc7e261514ccbb274af572a53758a725a4c92e445ae4a9224bb24d63474dc172871dd625fccc58a263389724d7e162b4a8e96d4513226a8a4abccc50f1f5ed4c4e52553c4eae562649253d45193959d86669b957154ad08bb0a62b4966a9a6e9cc4c4b9724889754afc2eeb958d25164a755ea249672958fcd41560ae9aa55723bac6ae6492e538499137365cad598eea7aa75529cf51623790a7acde6721)
(k 8 14 0xa09732529d37089478bd5c93b554e4aa95a5ca72539552e66f3515a539622846f564ad5e93907f9baae6f59aec0fa44a9cbb54942528914e4c92eede0bb5899243ddc97a99390bb94ea9b0a733f155548aea9cd4874e9391631be7eafabaa9aa4a9a7e4d4bb4fec69cace6f3d26e4b85dcc52d5bd7a0b113b71b0ab44895a555533d0b9325535e858972bd0b1b8aa6c32509737b1e43b17399f8b093a5fd8d4f2e537b1aaa9dad6a793ab125d751a364ea215b615567f770adb1992db92ebfa5ab4aaa5dd4e6b1f))))))
(br 133
(k 8 16 0x96a24a9a7293a4251a873f4cccf4745e93d4e9033111dba99a6d93e5795a4e99e14744cb53b4fd3333ece234cf2bcbd2b64227f3959ccd474db2c2549768d2bc932f57e86969436266dcb4235565d99e5e95a9f833a34832255749d5257c86ca6523e87ab64fe4e8e84ce7eb4a1b3d4741e53b31ba93f4e5272050f4cd414744e90331436aa750ad49cabad2c911e5da4f8524e9fd564280889202a951d6d09633d5aa3ae44fd72b0ac6a8a8e808832ed47b495749d474053fa4e1493a7ea392751eb26dd565a1e424e265f8f37749ca143d4724266d549d98a145ca4258a3a2ad6f54cb94cd414867e27240a2649a771f10649c850f15633c74f613b545795063abed353f5a5592768e8cf214489d2bc5c9521e91faa9423cad3775bd0f2a2508f247d7a9eadaa0a1f4719a5cc9e6295)
(br 142
(br 89
(k 7 14 0xabacf531733b39c57d535266ea282aebab1524f5112498aa5895b21516772917251a62a94e5272fab959d4f4a5379082acbb7d584ad63c9f0ca5893a4aa4ea616361484a8a4254956b94e66b3329251551296a894b53d2a4b957499d8671129495233aac5889755d5294a4ea71f2d228a451d45344cad54a92db)
(br 152
(k 7 12 0x85254ab3d4cd51cbf414abaa972b5a8294ad213bb1a271f4a492aaa7ad1e9247d332d3513672d2763e94a4c4cd0e5595215a872c4bf4ce9747a9af489a925ca9eaba1e26e4fda4a952d53a38932ea89d8d538fcd455ca753d622c579544b9bed7d4f55d8f20b5399c84a3aae1255693a55d1d5799a26db)
(k 8 16 0x4a51f1ec6f44c9306a579a8ccd722c2a49ea9d2e553353345f94644a4cab28c953d49d26ab999a1e8993344c21ece5fa263d927538f843d4c4968f3350d4b4dd3b3d449a8e52bd0ab515470ca40a4aab86b19d3b3328d52db252243299ba262b45695ea7cee028797222c3b5ad932ac2ac955495a2e4932fd7b538f8932ad8f1574739c9f41416153d1c30b6324e8e52ccd9dc7e92948bb097558674984e994752550f1fa9af44a5eaaaa93210b115a58d1caf53e76db44da45ca92554cd4851311f22d6354e9290aa29551448556589464eae4f55e9292ae9da2694b25b74d)))
(br 137
(br 157
(k 7 15 0x9faa731056cc70b2114e2e55943e6f3511ea7aae5699254d2d4e9ae9bcf4546eeab94f2ae9fce459962a993ea7aa65b01024a77afddd26b387b0b3afa7d3936d4e324b3aeeb325c26b5fbba4c9aaee26b77b0adedb161b892aa8a635fbb92e2cece9ca7d3a1354fa736755cb15c9af330999d549aa9722c2a719cb19c8a74f5920811cc7931a9d2154c2634b556a6a499287cdd271f)
(k 8 18 0x4f5519093a98cdd2524a9b931255210c9bbdc55558d379ed4cd90b32b6c216253d84ad2ce6698896a069cacea5556a6db242988a9325519985955134ab2ad2ce7e5d8c9295334c66e96b3d0503ca93319b8caa7a964e97514f3f60d975a4d750d5117558d3f93cde7a1659faa22b53b610bbbba7e598f60fa3fd853ab9998c182ccaf519baceb113d9b8ee43aecd725d4f4fc63576bf8f29c9926b8d752d874fc9d4de7a4ba9e12f515a5550ad4acfe3e93a99b20b32829769c9157c6729d5a5296658cfd3b614c4bbabe9facf536d85cd525c9775d56321d672e55156ccd8740c13e4bae6a2a4af264a7b370ad65d3d4ab0e3249f2e45492e4fab6eea9cfd9f35))
(k 8 16 0x147324bb27a4f561588ad1355c828ad37556a2c81949122a4a12cd492048716232e0d454c559a9959bb8bf35225571f2f4e7484a39635dc56a1e7e4a4a529d2d364949b2ad292954f455d3156c8666739291d4505a15d469568caa3a5464c1e51a4fa6a4e95b6354e533d0ad578f27aa7aa89920dea53d456a665c9ea8594c866f0d4042ea99a3f4763c7749898af503152999b22ef034ecb2d8c974ce3f35558b1aad4555db70f)))))
(br 100
(br 127
(br 134
(k 6 11 0x54d8448d2754d3a8740cab2940aea99390ea9a8e81a36c24084e90254c8d67a0a8c09d3ba34b3a6ea9296826cc4cd1)
(br 139
(br 88
(k 8 16 0xaa8a81ad133d365471f48a95850e8e918ee54c951306b15e4648d455aeaab39230d6ab1d6873dac94a28eb49523bc952b2baa9abf8b91a56a5a86a288f21ca1062508751e46f61d67287068b52cf4d9b8ce450e7a3653d4ed43a28075174626b56d23712e2a9171a1d1e4a04fd65023baa4611d4c321c4093e3baba9e8ea9162c642baa9cde2a5295226f15ad90246881d0d1952d2b256a195e818dac3256818b69295353a389292554b5acc8e6ae8db3d3649eb2ad4a4aa298681c56d248d0422e7a52e566289f23c4f8ee5291aa930c9e91a1ac56e4a95a6f9d3babc9294aa2ab6958adc9537ce84953d4395e19a6e6b10ca29459ea6e57c1a2e461854493a43abcaca8ab6936810d61ad450a54ec9486a90afdc64ab0a32cea2a1742b90d194f8acc95815b41167acea334535a2e8729)
(k 8 16 0xab12350e7a468f2acabc81141439523c94a9f4946d1d5931cc8b28445050e4b574ed5b5552352cd7419ea75052861495055e912b6b29b80d6af489432352455aa62844112350cd622cdaa4a455f419ec541229f438f24da5a89a0a94913049389421ad23488873d1414dd19ac8712149d1446b2769110e7a775790226c0ef19359374b4acaf0b9abaa38f3430f3234795327d073d2823cc4d0554b145054535a269cab28aa0ad9))
(br 129
(k 6 10 0x16250a9aaaabb3752c879cc8cafd9545a1a7ea3862a9c7744e562249d534a9b2a7ea2a2aad27c87537166b146c5919ae1524dc4ca72ac315222ba8c55975504eab14166f19)
(k 8 17 0xa3a8c58c8d375653d0a29665248a92acd0c51a7a48d294ed418aa8ea5823d22a32042467aa59ad3a538af204a598c3535a4ea389e619474ec8751a458a1223893a36a76228892747723c8121c8d4b0ee93a8e43a8d6319035adeaf4de2a529026188cc544ecd6b7a7aaf4dd6213760c7d579466b5bd8b13296a1891519060c3a354634a9d4b09ea76914f906a0b1451e4a36aea56d4762ac67e26f3d89acea9aa458a8ea5a4e10a3f90643a8c692245450e595224d95eb10a29236551d2958aa58a04dd42c2a2d62571f47759d6f2a4153658c90ec589cac5445449d1e53f53c8d490556b275a0a2a91c9e7a24451d13cad45691e5490553ca822753d5c55244a263aaa2274a926c9f1a4555882a2754899caba4e9d155575992b4505))))
(br 137
(br 145
(br 140
(br 139
(k 8 13 0x1455545bcee4fabd6faaa9a3aa4a2cac29ba8a5713a4291aaf92217d5e811724685712cee5e8cfd7d452172eaa91f6f50d574f9262bf9724d75504912bd02bb2b25351e1234d505779b9862059b504b1a28890c35dcd634a2cbd048a7f2e4792e815cb1427e454892657848e1551664a9a289fa8ac0a4541485519b84f95e8d0c1a2d0a5693eb12d42441ae7e9caaaa2a966d4590ac55c9511229c925cc94bb7953715053b3d)
(k 8 15 0x5517491214af14d60d4147571654b25c85153730897175739724d02c5091518a122469144852057253af4315226255f142c89234d654daa88556eeb924d27b89714dc93514c354cf423ede57a4eab8509b56f2bd3ba288b332b7d35519b84ba4448a7450eb2aa942b95ec542454e618f64b90e1f8c1d8597314c2d14315033713b53545ab8bb2dec59b94e9f087af89129d8abda882feaecb8762b93f455c5a709dd5d3f29d3f6f0ae1f9455454d4fcde2b2b2daca9650879fa56488d24898c8725c772f515c393e63eaf6f47a4e2aa93a14bb2f4b5127565164baae4fc5418d02938b2e1d2753d57459572ae93d2d3ec55c854a7d5f14f5467a5e8b5d062ab0a44b92be1f95110ac5958ee17a42a858b172c54fd966f21))
(br 144
(k 8 16 0x2159550d84c8a9e4492e644895bd2b4fea2c3b15852c28a89f45c8715e52ade4693e892d48bd873ac89120bea745ee66192e499f67a27f3d2cb2725d574ac8961c9ea566449f05ee1d91b2db45387d8baa23c98643cf47a44dbd8a8f22eca97aafaaa2da9aaaa57568aaab62a189a8aa652a248b95e568aeaf89f45cbb24d4aa155415d5f468a8aaa6357d4e5d9f67a17a852c4c88b2589f422ea9a3a8b2b8a7152459f44f872bd8b3742c4fb0e316ced9452cd460d7329b175526f153564893e1865695c1ca2a489126b45cf56216a4294a695544faa643cf57649d3745d150a64ba6e5655512b2b92e8ba6f512ec1fd95162aea794d1732f714fe1431986294971ecae1f86b53d532ed0e29632c5d6553d274dd3f3d6292785ae462a2a2faa61e44957cc523d2713e3ba345f207270d)
(br 160
(k 8 17 0x2f52713548a744eccbd2d7f60d734d62e68cf414ac58b8a8c5e7a8a815a4491f255e62ec54d45e91f1503b8ca349529d52e2f3d498c517aa89269edcc45d7392a057685d4c2862a95a2e2e2b1ae73f1572c9835a52b9fa2f512a565629512a21b49d4f9533f2af1758a96b0a6a85d14456aa11e5294524d7a912053f3f2b4572bca94acaac5d8a9aac21433549ca99ecdc26a57c566eb090e2e779555590d4cdd5e62d950b9f8bf0d)
(br 134
(k 0 0 0x0)
(br 156
(br 139
(k 8 17 0x55d43b8c95554d42e66a2df714d64a5aaaaaf0a195ca52264ab0aaa9aaecbd1776556d458ac8d29f30aa6d4d7a32b532f52b5bc38db537534ca96f52e9b8555502c51695649d6055358ade2954535abbaaaa10a5c888b5c93ac088b5658f2768ab10a51d732479776136858a74c09a40fb611c4c54deb2488ca50a9787045d67034554aa22874529422d86358912952b5cac4a2a9475114912ec6b256b92b4a145aa250c4ad62329775392a74a8ad6a589f566de11e58a969595c932eea6a2b16e33d15145902b5892d654d5e56b4ef16aa8aaab33d2f53b615512daaa88f2b70a81b784597a4095aa8d645bd6b34d35559b8b7d654d29ac4d2c5f95b57a28ad1b53b52d6b15a3891e61aa42b50ebd2aaa295a5de4a8127ea5aaf7133266cc3a1aa250caf9fcd6c31f)
(br 159
(k 8 16 0x58a76b7a4a50a6ab0aa240a7d533448a965629a25caf4b0b169d8d110218d72bdbb840af50e047af63e58d84d11958316148cdd3b17a85ae44f872744f9028f8cede57aa9952455355e4a947c30ac5494815353e54e85535886294e9ba7caca3a5093e5396f5b5592b58aa9af53da8854cf5352f426ab29b57b1fb09a462a16496c21524fa2a438eb3d18bbb93f2502a70a4b90f77b7a4e4597ab9a56c54796118b314fab697a68ddc9f0b1c9450cf6deb6892cf6c2694e82c5259ea7cbd47cbb96293a3ec542d7371)
(k 7 16 0x2049d29d5e36a2b5749c1f527b89614556f126874dd8a5caaab0a1693ddd4b5ea7aa6d4c24a6310ebd2e71e58421d776dd97b0973634ed1668a4e4fcd427d62585252d502aa97a2fc5edbd538a89f858bb29658dbd99514b2b12a2a9d8a0a92b9d42c6c3a2ca9318c2af254a8ac55553da6ac4bd9ba6b2b)))
(k 4 7 0x9fd7ca747cb898e863a93a53a5757))))))
(br 139
(br 103
(k 7 13 0x4b53354e8a5ce665298b7149d3f16aa28c1aa65acb4c238d853d4dc5c8ee6284f4d9274cee29e88d60d3354cb697a99aa68111a5ea66a99c6c254da339062cb6a69aa7eb38d252a8a9b8a29a36d0bbdcee2a2d84b8a176799d0501)
(br 82
(br 92
(k 8 14 0x3153d0e54485d9b4bd225854cc3e91ea2a7af730d844593e9992e21d8aa11ee8f91fa5a6ab989d2ee3a9b9b35c666097308e2bd21d8b5104de563f154ad4f93558537137c1a9aa59773d1694ff0ea5a6f1f45ac462899ace5144590e9d2ee3e61666c223e8b13d30d165da9ac54d54251447f0e6193e11e9fb88a2a4b1f4f49ea664fdc4c29d1c4a11124387d224551bc8725d3e23b83afaceb995f52ee243ad66145b144ed165197e495454d48d26e9f4b4aa43aeea34907d5f5ee46a668e93e52d5f5d8c1cd51d4cd85135a8b17255342e2afa2f06a6aaf3d58a926152561c438c1cf5851954d45dc58b21)
(br 78
(k 8 17 0x11f11f50f3e8ea0b515cd410d747e9252d6914b5a6e2ac8eab1415512e2a6a0a5c461b0cbb14d3e512fc77a8953493ea833d3dcd905c6c27d2453522444d04d79e9762a4bd25c56571246c349414d98f8555cd0514ba191e8fa445f944bcac2144bb515352fd1da49f42ff3eb99b289a8c944588e224c325c291f4d91643490e1129f1e5032888722c7d30c63171414433ea7cc349a889bcf533224224d29f21e82c504ee8aabe0c934fe3a4cc3b91e3e98658cd6be133a2aae9f9654323cc562d7d09b4f52ec39123ba5649cee8301)
(br 71
(k 7 13 0x26a90ae299cf49f8579a6de99b149ebdc9308b5bc652f6a257c151f404bba844b2b88a46a3a2c8e21169f97e6180a4a121a9cf5335bd45116572f49b36d8a9704867a429f4a158890a3e8b1c58a57d3322d4124e02c3)
(k 8 20 0x5911c0af7192a2d852ec22eeec2a429fade179773d25cd90b8afd4244bdc2b5533646ca5ed226701af9015e5252ecd9a08a5a6abeaaf1f4ccd953462850a2ca9244c58f9b299d2505176449b2afa0b5118ab0a4a6cd042bc8bafc04cb4518a28290a3ac51d4bb379491163eb147935d214f822d5a1fa9aa9c7d734f5050ee5d9426297aa6a820d2c52ed454d4794fa0b51498ad4ccd9126a0a3a31d24505625dcf521398b1535410b1c2b0ea2b3a6ba3e4cc4851657a8b1f504d7b0ab4bb0610a151516892a4af8f976093bbaa71f2eea2a0a4349159545355695e90a8253535484896151f45946388ee3f26a8fab545589525dcf4d928225c5192e9f40cbba8a4214da4962aca82126a12ed452b47d2c53da8a7cd947d2145b14af37))))
(br 75
(br 133
(k 0 0 0x0)
(br 180
(k 7 18 0x14d3493e359265a88a46ac2a6a8b4956434a6f41365212040af1a473372b854d428e8c23aab46930d3a10a6f045a4a748d485721428e91a49a7552818d91723657192d5d031f155585351a53d50ae2072b697e5ad4c694f4c32348190bdc256af2b50a17f59d87546771d5be8b01)
(br 187
(k 8 19 0x8fb3a6c9ee232509b29aacf33272f7494449367b9b31fb0a047ba662b98609ed4d526f30c2a4de6190244ce4bd4658aa0a3c102b52f4e63ea72204a92449b8f9b250435a458b3711f9297a99aea5aaaa7b8b6cce3213e9e8d2ad2d4bd04fd255a36634a257a6196a611dea26c844c645849b3e8ee8caa40e68744af50227293364f71262a939525434cd3d4d5034395240cfa570628eb714d56146552a88aac3135998e54d67a8f9a542306b88d29ad444f95236a6a9bcf4b0a3a598ca7a44942ca8a64298a18b1925a06b8a6b33a0a745e96a36916349835bcbd47c8fa6a5ea66a113e9991f5e8ef514e9221025ea3d674dd1f27d3313f3d2ae2253e2a2535e84de0d1f4cd03390a19b91e4888a2457a4ccda0cc5d19d3340c658a0a5c64895ece53d245eeb90a947862d053b5553b01)
(br 166
(k 6 11 0xb528a28b414eccc5e9525c8eaa2c7c4b572aabdca9ade90973214b52b4e541b8a6ea288e987518cb1423e4ede55150a7a908ea7bcd4aba828e93b55e8b01)
(k 8 17 0x2f58a8cdbc1bbb89bcd9276a6cd84097d612e5871f10e9ea3261bdd4118a234a154c54dc4bd5053a2b4e693141b0aaab79ee9e85053b614dd453dd254f5265ccd4526c2a8a6aa99b22824686abd28444a044fa3a6c9865e9422f2166ab192aaad056dfd3762cea42a86829d23cb999921545935ed5f23a6197248c65ee224ad5b4a154d1d189aca3aa9cdc8eaa7558f92ca28c21a91a509eea98c3a8a893644d9ef1940a7a16a891229e9365b17c6b1f53d1991621b147330caf4788cdc4bd2351d27c439532f5164f89b40d4410e61b16a29a936515715546188250937194d667414e85ea3e9d4846197ef7021a7623a7c8b09c8735ae24daa626d86c55ce0c5bd1a1a935555525098a56a3a2b31d4d499a6b414f68b01)))))
(br 159
(br 68
(br 162
(k 7 13 0x22ccd85d3e6c9ee8593d3650f972d2779e902439424e9265e98f99a028f27a999ee56a028f949504f74cd0140a166c96ca896249916bf8a12e4d10e668ac422d8a39a3e68abf1223eaf184e52f5022bcc512d01569b26f15566d1da49b2a0cdca4a8247d5a808a36ca16bf)
(k 8 16 0x202852049d4e541306a9a82a5ae6c517e5c93ae52d2afa83251013151f2f57324d1e56a162bc872c501409852c4c51bd7208f9ca436d4f50b404b14097242a3a85a7a80ae78520262dd48eb32b08c59e8a4a42a8da5618fc94d24dcd6579365190ea98bd28d26c506b24d173d5840b15c95e50927894595a2d4af40c7d0b4044f8708722d3a40c0c80a66929b27b8b697f33244f717a2f4f7404afb6ab23dd236f47a3a5054b36573474bf4e858cf41d55149a3b332842f4934890257b14d99b8ab8da48ac533146f704da7f069d857b366b26cde27a40a2cf731b157319))
(br 47
(k 8 15 0x8fdfd0b14162a0285e1c809b2bf21610ab12d50b498d6809cd4b1a2c3a4a494d15556224d1f614f76296f0c358c7d4154d0b24c7b9b37312658a826cd2ec224ab14d51f364f742d0124e8a810b79ad8a8089b5863e8112d010c54895e6bc3aa6499ee618a0ac4a32f4f72a69618c6f24d1d2ee21986c5126508def7b9a3c26c415844b54d6f409b223c9b186a99ee4f4c55f56f3dc7327b19499b233b988ec7d532ee5898a8eaa6a098cf70d2a0a068c9eec313d2446547cd28c8c54f491194ad162a0a3a62c64ce93a5893149465273d3dcd95fa169d)
(k 8 15 0x49a84a928d1927caf2724fa32a0b147b9374d4f749a027330c870ad909a2a09b215b1f3666e80bdd391c4471f50b13555666b1364aac046cc7ec2810c6439028f9864f8fa579522860212250a9290cf50150427d2257a831962a3c5866a628ee101b0a7b35524e52729ba8280b14d2aa9a2584b11ca469624fa3ac28ca17d58467732fd1daacccd915ec58ca74143194e9169a815a8b13d549f09190cd4a142d6214950922909215254bb8cf458891285332053f1962ae48f98a4fabe2bec1dc67a9db368e8b0ab5554ecc5a09ee172b12845fa3ab79754eeb2b082c52625e3d61afccd9b142b0bde328593323aad2fe0345)))
(br 68
(br 180
(k 8 19 0x8b24cbb42cf735c9295aa4aaa8fa066b8d9194e507d5464a3a9cabb35c7d2b48d1e8da3a8de47cd2aa9ae6cabc438e6578de7ba026bad6c28113d3ea8223f254063a0deb51f49b2bc4e10242c94b11d4a1404e51cab9abcd25f9ae8f1ae4f551526967b9a2808e55fa7430a3127d476ab878fa82485499e9b33714b929ca37a6eaa82775147ec29ec85393944f642a893b2534a924f549474274ad1dcc64790ebf27a5563e5dcdc1b51a479bf0eb914352e3e80a0a96a82365012ed3dcc81b562b0ce5514070a585ca125a9c7cd94044de76958e2ad751a9abea5c753da49a345)
(k 8 16 0x935bd333dc4097a45858a3eaf2f4ae5b1caa2aaabf272a2949999194cd3b50d535bea3372a6a4a8ab79ee9988f1ccd712d8cd14b61025ea3f39062a7cb18caa69ed466e311535dade8f8b0ced535da3f511e4b5379ee4e9332324ad3362a7b51524f7af8a0943395852d525192329c9412d4572e4a362a3e82a7b519b89b2857e4b0bd206aa728c5a29ae0d2c54f4e535ea21b4812d4bd51682176c51463153e4d91a3dcd28fae54190a921028ea3d5f5e5432bea5a42a1a6ec50c52753e5a91aa0cf632651195155f01))
(k 8 15 0x13b49484a4a431f35d452733558a5a3290aa4955524694ea8a15545afe3e7bae412e6690aa647a6ea2ade8fa822bd1f3dc99b0b2135d4932b151909088234a2c9f2a46f30d228f0af30d22c09ae34a758ab096218a8b17147c8559524d73e89c91e2fabc7326a478651bc9362a0a61a2c246aa62a6a6ba75421628547c9d55457d2709f2b8c623a6e37a3e6199516c5242e55ccf45bd355d55ed58b8dcd5f22c4ad335fd153b01))))))
(br 133
(k 7 12 0xfa4e89b5ca83871cc2e553af87bae4819da923a9a40eeb949ca7277363d9dc6729d4e3a95e29caf1f91c1d4ee6f24f0e5f896a3a812e4e50ee24f0e7b94e892747729c47284e540a425c9eebf3f1774d93a1f8d65c88ea76831513f4cd3d46893d4c9f4fc6d12792da6728089b45535a08b91f6becf)
(br 130
(k 4 10 0x4f4296a72da8a4a938bbd4e3e8c9498aaf503)
(br 142
(br 157
(k 8 19 0x18755d7747d5f394a4a4a58a6ac295a809a414ec1ae69f9fc64aba96af9768ca9a2976753577466665263e7bd848091ea5aa2af95140583202a4a42a8abe97c396d5850152d25ab84550eb9952c5495768f84e902c57bd4c99a3e5da2a22a9f589ee19d9cbdd33466c227f190bd2ef0e7b93f49a882af65cca5a9fb1459ec3335458710e1f4814ac894b92252bde42b91ee151afa3f69a4962a0a3280a2a53515584e5ab9332f493aaa4b4154d7361d575a4f75251f59417b5f5d6aab99ca17b7b5f59b64db15cc9fa4d4453b26bf9262ce21e0ca74ba66b9c067f452922d2dfe1e42bb890d25eeb08a53954d5de3ea085ed24214af09345e1e93214d62b37)
(br 109
(k 7 14 0x9faeea709d5153f96d5c6f14a28a9d2052e4ad2d4cd4525a95a66a525a90a6640a5eae05b53e6d3330e5392639a662245688244a749b2052e364ad5fe0c4b5695570640d4e7e8725a99a32cbcfd935fd6b5ed6350d53045de65b574cd5114e614c52a65aa9d9e8b4d)
(k 8 14 0x5252126aa4a3292a9a2c34d52656a0a8a514b94848c99755e8a95a4253afac59fd445167e9aac24fe429282e791a2a5aaaa82abaa33f8ccccab94914d52577abd458a25c90a57575542b517378a92114db99495debf5118a43973155d937152c3c954d2425e85ea1d022a4bd4bb1490e1d49a8aee9a93721e2aa2a3e22b454dd7a54ab5266cd4c40eae7b8a8d3c933dd1f26a8fc550346567206909ca394b122d1547d724793e3dd2161ea73f438f72834523c90a8ab915795c6549a6890a2c8c865caf2b29321a8b1421d3a51b64465032a67e90a9b33096a5d72548ca4ea6a52bdebec3)))
(k 8 18 0x538d68c926a9a42b7e1d4f0b3dbda722d4e316a7238df7328a21ca95bc236c20f912a79f84727a0fa9ca9484a0941a28ee90a7b334ad7752d7c96ab73a46aceaa942a0a2a958d22df2d3155f54c93a2a329985494e2a58a46d148554d020755798b3322c6b29c6f2a51e29c5053db893fa2ccc1654a2e8aa4694129e8b2d4ea5cb995a21d3bc2814f79525614e91f2da693314da2cb5031a52ea08bf53c9d5553d194ad40d732ee11b2dc3a7611b2d5053a81d8469097498d3530d3d8d6711e8d54e5b459fa1a4cc47cfc8b5355333ca699e11ea533eee459dc2b5539f99e33c933654a872ee4f96217e8d4f48f9f95a678b9a75432847d16c1f22d211e4ad4348f52a9c5685694252d9d53434e69594e1427533d1e548284874f56f4ee66a9ddc146e281a7aa9cfd4d1412c892509619f8a750667454ea5ebf35))))))
(br 133
(br 92
(k 8 15 0x47491ac28ad45494d69f474f5630a3a8828eaabec56771759cf74fc596d296ace8e939475219fa6a27755165678ac9c45d1210a4dafc6f0795aaacc61985662e8ea4eab16c10a4797c892acb58ba4f3f518566a34791c7c4fa6a4ea2b0d28e3b91750d5115627546572861be765eaaeb1a9e939dc0d651cecee55a568f82356a4ea7a42d662e11f655664f69448a8d9c4ed51b3d94b15d57d16f546cb211493c9655a857ced2758d0aa894949d3b698a82be57a3b0eabd44a191e08118531d473aa7dc55fa38274f648aaf713bd65839199f25)
(br 142
(k 6 11 0xb3a42ab07355a9ca395751ec25ac8c518b14e8da2b4bd90d555759d17a9c541465faad51beaa61552d5575191c7c2357eab95954c4eac4bf57c9501)
(k 8 18 0x5888bd4d17588f2a4a7a4729ee651c54894fd1f08f8aa7e8f82a9469fc5c77a49bd3322a1054e1cd1f4fe2e99aac29e46beaa6339ee123b0a9d3d54cf711556e4a20e568f92b54d3d91e54ea4ad1f18c95b06b9a7e9aa669ec54a08775864aa9ab28fa7b233dee220d2118d854053d1dd535dd234ccf7af8558d22ae90c5d5f51ca728eb6890de1bcab8ba9e53a8f1505398e2aad9173dc4711e53c54e69f823d1d173dd472b06f12e2e3d8c653c7e76af434b4848947418aa3e9f96513956493af9362cc951f24b693955513e243555052d519634863eafcfec257cbd0fb690fa7b97e48ce51715590af22cace58c55354b42aaaea6aab90c7d410932ad22caa5a246b210a3aabc7927549b48b2c84569754893b418ac96a61d44e88311b21175151d53daaa5a9b5cc7d3de1a91a0327)))
(br 139
(br 142
(br 138
(k 6 12 0x56aaabed0d752fd3b54567a4ab299a0682c7c2b551b698a17fa2d4411369a8afe932b504a18a69997e958a1a6a9d04ea4e778b4ad5630a55d55335e5350c1a8eceb5cad0350e8b01)
(br 82
(br 128
(k 7 12 0x15159d5717e5591e2e76199a937751d3f05f31547456ad3f3293319c7d5591a27f474ad1e315032ac7d4a5450c320d1e62e2ca8d0c95a8299aef674ed2c6153f506978b59e4aa3a42a49672cf475cca2a4a47aa2939d9835cc519863093ab9d1e5769)
(k 8 15 0x317850ae6291ea1a667b88b1165cac4bb274f751467545c2b16522aea2a5abce1569546932b058a2ec21834a6d2a1a66c9a9b615c92252d294ad3b40c4ed165ee142f53bc2aba589522f4a994d858a8282a76d5af0b4b59cbf169a5ab2a1895ad3871c4bbacf2d2bd4625a618297f6117ea58a5a76a2a24ad82d46931f021e72a4e14bf8f8a49774323d1f40cbd3165230ea9c7d2b5e529414c5b094712bb4a929f8619128f315434fe9729a082a8fa5c952b0a969ace45950425791a294540c9d67696b694540eba54a8329588a9d2d5f50c58dcc87a9a7eabace5d894af549516868fddd614ac9591f5250530ae658da6a325))
(br 75
(br 128
(k 7 11 0x205332bc9328cad16d4ae332940c266818da42a255e2bc9b09bb4aaa7d2fd2b5483e9cd4b4ad4356d146190e49a7f434ed4b5a53f4acd294a0660d7f133b3d0499cae8a9d07d5688740c931f53a10e5791f414ad0aab)
(k 8 21 0x4cc306cea8b29b498a99cad0350c5dd69439ee172bf4d4f74ad225682fd4ba4adaaa98a8b1125692b2fd332b572bd16943a6aa2ab27baaa81a892d3dd5552c51a8a7b8a2a938354d9354676554e5a5da6c31f10227f5f52e52768296872fed251c7ced4aec2a39b22d25fa8a9fa5681ca6825cc60d55bbd0c8f9835a652b0d2d2ba8c9447e86b9a7676a067b93b14ba497a5d57355d03513de7e95817fab514c521e526c95148902228b2c0ac236a6e5497f595563f430818f9de224d931547334ad3b3dc960b943946c51b53b364f70a34de66b99eea5a77410bf99ae67ba5281a9608199a52c32f687510934894b43886399da8194b2a4ed40c915f92947d2d0c5a8a6f332454b365467bddf0719))
(br 68
(br 180
(k 7 14 0x59d4622d26a8ca4c5acf013dc396c258aa2559514fd471f35c24d477689328caf27e4eaae026b976544c2b060af478ab43a0692a38f9ef3b157674bd59e52b9d2e4a545451519da6e5fa0a96d263e909de7bd4c55c0c23e80e0d065d9ee16abab3aa28bb67d6760e4b2923ea3d2555a9929404bca025752555081a8aeca4a024051eaad1cf71614093b26c872d69272c7d472b)
(k 8 19 0xcb967628beaaa927bcaca5ac26156152d8a82aaa315554b503416931f48447d4b2c3295068651a065ccb9d2c58a52938caa597e82aeb4340d161629cc7d415d6761025eced2911f20573315472b2ba5fa96acaea584b12fd7594d0d03a8c64b0a8a2bd2b4cc9d5450b01129c88bf2c529a0aa229655d25534a42db39a5aaa9daa6b140c5f553a5d463e9986b3dc72a8b334ec6296a72c7c28eb5a6783cca96296a1922a2ab31f49533c8ac494a762c4bf99d040f98d5e57da1ddd6d5acaf5cd034ed753deae28c5596a62abe5fccd2952d03162a5aeaac9595d65256575a2d0d0f518ca4224b292bc4cd3b8c999aad16033f))
(k 8 16 0x58a168632a762aa9dd8450d72b18faea82c64d913baaa5699aea50c99cae8b01129a0aa22a294d2d3b5894549555252a2d0caf5ce027b947173a8a8ac5a03835d4404f7c5d2cb98a0a026bc5c0c1acb1949255f4abaeab5ca4d9a8a03438c89da965596b192bc9b0a2a1e325f55346696aa9ef511295ad5d54553a5a5aaa862aaeaa872c1d0d4b8cac63e0a2ddd8bbc93b33a095e5ca866c8306c8a1c8d1c733452445155a244ab645335ca156319484aa93ba295e9ac04db3f)))))
(br 147
(br 128
(k 0 0 0x0)
(br 140
(br 145
(k 8 15 0x1029d2c48692933d4658abc999da9e8c0d6d332ed412c652871da58a1a912c228d752c65215c9da1c912c4b91264a53d2e6b6488b1a397cc347a1ab50914395e2677553496ce8ca2c48158ab2ba8964f8caa59469194a1a10a48dc40ba6db8ab35d434adac2a3a7a65c6517ee34d5cb1458a4227d412c50e564acccd412c6c286a7a504b10ca2be676156d0d488c333cc556ced52c61a67215dcc48b8a352127f3286cf49988d3b5b72429993a62ab69e9db9918ac5735515aaaa82315292eca3a66aaa769610a509865c9237f52c4a4bb3329dc098b5b518bd22d9d0755097fa0ca57e678a91b4b927c871772aabbe270262986914367a122815e4a912962a8ecca7a48a66164a1317a2a08c56345)
(k 8 16 0x3950e57ccc1ccb655d0c287815cefa76ac29d849a3c32a429e9caa1c49a43dd5ea11c52123c5343a964d94649a768d159409162536b50d59244934853b102ab18ac447887a597e6b8a3ab64f9566b9133b4a54b519453153d585052c262afaaca0b470b150652aaa0ab0aba244b14eeb65ed79584b0e1d7da3a26874d058c868e4482538b58462a45279367451cf7559892c6c373a59295cc58a92cdad662d6c46bde873f09ea6e865cb3cc3))
(k 8 14 0x4f414369416da2467a4b533a4a24baa42a58a2ac5774844fca67b230a33b461d2eb63b66a18aa15157113a5358a99d867a5cc3195661afc30d535d543698a971149316669ea8ab3d35619c9ee1425d57d6554351513471339e962b4d36832b121282b0d2cbf2ad3da3a862d2b1276b651c2ed433b5599eda4a994b5a577b0956aad4dad57d9b6253b2ae435b448c3286a5ababb2ad3f141a5a8655a4d47062d84bfbea7aac969b889dd85992ed7d54cab90d6d4a28b2b5ccab224b397eb9a84b950ca9972be9761a1c3b1eadd54ae986ad956b9d4c9f30eab7d65687212e65d8bd2e7212ff1a4eb365ccbf5668e5dd4ca38ad5e95ec58c6aba1d062b250b4d0e927ba7215e27a72ac97a91a8cf740891d6448f5a4b555a9b12a33dec30d)))
(br 157
(br 97
(br 128
(k 6 9 0xaf495354edcca294aa8d2c4687d284864daa4a3408af17c67184a1578be39a66a088b30a951e0faa54d4af1cca121d3a97)
(br 140
(k 7 16 0x584b9b9b14c3b071f0565d5332ad752be8a929615a9225c95a42a66812a56211f5553d56f16baa2c283455855935962a90a154575cea053a0a12449d27d55cca97715640bf5bbad1421d0290952a893a1dc8655d5156cbf6162c8c22ca9204594ea4221c7509314d5b43a04a3628ee97)
(k 8 15 0x21d16a12e47d51e7a9d091a2b6f55d672189e90f41ada8ec522a504af21d15b7a9a3156f2b6b6a3ac4aca9672afa31845ab5235f54bb696717255a2b7d0a33dd2f45aa8519ee62a5cb15653314a9fd2c56716cd946dd8b6e2d8fa5c8ec20873695eb124c0812fcfd4d629574b41642047459020be969eb15052ac6b2728aa7e59c8acf53fb4aa2828b092e52e6d3d416969da4c7ca592ea494b564af12f49414a5097a093e28cf53a2971f2bd575d55b50490a725495e8fa96dab8a86bbaaeb9a56a0aeaad8ef235897356d71585412944b572478ea2435b4fd5952d2b408a11e55913fadd04b9ab721cea5d2362858dc4b9285494f427eb7d6d7555d55516e2a4d044795abe973212ae2b25)))
(br 82
(br 128
(k 6 11 0x27f4b18ba5ac2b7ab6a1ddcada86aba9656d575854b23d265ce56478e655a5d732b54552d3d59e6741)
(k 8 14 0x4558a07da8a76929f2a23076d58562b39ee50cc518aa9cf69216123d8b2d3dca147a86285764e95111e1d8f35d629567bcf4ada0cad3313d534ab4157d59d33a49ee1235d9264ea2ca9469374f57d4143155a1538d5fd7139505b0a7b21a98c506f52d234dd462e45cb0a2c91256c84c6299268b58c7ca58acc8c934380fec2694548d51aa61dd4b2a535644a3a9761187b8d155358a0a2c37d565055c44491a39a2a5da86920ef592bd7121c3166e9f25c26f435d98a47a3e11f7158e6cab024ee7698a8970c5b8afa5d9bc9ba4cabada0a4fd718fd4e424dd67093c5a6eb3ab461cbd526de9b95624251d4c47d6527732c28f2857125cad12e0fc874eb16de5da86314ad194a123d37499573d13aa4820ab4af2de55d262a54867174b1484872b58a5dd6e8325))
(br 92
(k 8 17 0x2c5516ed5aa19694fcbba6a915b48758c8ec31f5ccf754c9f6148f95147d4d58553519da534aac54ed5452d151b7b0e4d55527f0662c8d6254def2b05c516b12f6464bace58452ec32350e3e8ac9492b0e47ed2494794feb2b9a6ea5a564ce7a4dc5daa262a97770bb92a6e9993725d5152e3f5313d5365699a7d4749171629760de55d6d3d4484696a5e90abeb37698a86f2c4454c7372ac6290221cdaa325ca589fa9a8aa2ce52acc7538fa6691c842850e22c812ed3d518e62a2bea9ac547d5b3b4a8942448db3dbba42224ed52ca5a7e7698c5eab29fa96768bd5652191a1d1a22ca5a4299946bb4fcac94240a9627e9148d462673f51c5848aa8c8d1e95b153e2ac408c8d15394b52136d34452aa2aac29b41154d48b15460de559b6673f04297c4690a5698aa891e8b2bcce9dced3188d2b5253b50e4fc8d6319)
(br 87
(br 145
(k 7 11 0x47c8f205592ec9d2acef13a559de22e4ab1162ad95b5bcbb9e95b2a42a65b3d92a6741484a098a7717d372044fa8359519da5149f4cc874dcab9e84fac2c53b64217c3b9429d4f53719d31a7a2fa3c2a4a32faad6319)
(k 8 15 0xa49dea108137a6ec515b51d3da18a0b153d2c54676c6422ca3275335891a47c044cd47b98638faa6ad90118c6f1dca354d1f2fcfc999ca414b539502267673dce614c29a7aa38c55a4b151a7e6e4786d9de13d6d1f27c6deccd6378da9e93f333944f9de6d94c21c6b409ca779cc2664f12c73275014093e2f9caa355a242dea998cdb92a666b85191239ab282d153d5cd01378892749b12bb3a669f35d1f55848942a354cbb504b1116479ae5593f219bc54ad9de458a0c04f73149f1b69d4dca0a3e4faae864783bc642751a167259dcab1526ba0859e823eaef5b21c049f54cef9989bddd9b3b4f71b6439ee8d1ee4cd8b4ae03411ee99d4ce697))
(k 8 18 0x14728c2468e21ca362c650129623c9d518b0d2d7d5fea71f242030a048b9090e6f2742a71f56e428ccdd7624c633148b1cc45a05626d95336c8127d5651a2408649946adc94ee4fa02163455043193e47d4cb7a8e4fa0373238bb2b5169e8e658d15735bcb527d0105d62976399265aa668fa3cde214db1cd1f559535043ba8cab27c9347cb1187318c39628b27c56dd64aa8a93219bc546d8db28c77266a1aa69d5690223c50d02c54dc9d5488126647b6cef55a5c484ba93da89166927d121465ea865095159e429f8ab5d23)))))
(br 162
(br 97
(br 128
(k 7 12 0x4ad355a451845d6d435698a26b5b50d554953325630a6ac5afd3b15126308e65497e5092b5fc9b15b9a952a49264a5352c906bf4ea5c95a6645b3aaba06125d1d0c28d2e41cad4940ed240c8b4cebe23c8b12bb4936c2a6a832c916494fa62a7696a5)
(br 140
(k 8 15 0x56c2af598f951abafcab564812c6527bac2a6d0d4750418aa327c933b9424e99747c7151d5b194588e22e99d1948b850a1c2d7516284713144992c51a7a6554847a8cc53642bcb93173ab14082ba8c930c5235424797231445235620b1c2964654e95a8b17e51a7a2ac9d58aa45595a579526c85fc8d24eaea3edc5d51b9d58a04bf23028d266ca34e247956509525c9511653d1748110a5c902a14e8871dcf728c750ea5095225a058a97)
(br 146
(k 8 14 0x5c5492e4c5504548ee5ca5d4b0ee22aa8c8d415854952c9d364caa5097438d66c98aba8cea59752cc8ca4aaabea822cc54972951609f3148d28f2e4989d28d413145d364bf2325d52a10c510e46aa22e9b23b8ca9597e46284c524ca3364774ba0424d3d2fc4f6b6c5a2c3e972772357155c771d652a08b8ca54140aba4a49d23561505525f918948ceca4ef2340d555062a2847d14b94ae49b03194a72489dca940d4ab1)
(k 8 15 0x15966f0e7bda686998a140c4f716ab97ebb8cde1d57a19468b9192353422e46a698a9d4f4a95a4a3396973930a9e8589ca48942a5534652b481a58bf16d2fab45c6a6a5922bb832e7d533d91a072941686a8ab2b7aceaba7e94aa69ea5a0da35cb515416665a42860a5197e38a9697490a8e9c8aab491292a88ba1b522b950412e8b1cd334550e548da2920552fa34da8b15d335f84a48145c8d335251551a853a246a5a1c1849152a522a4774ba2a4a561545755045d652a0a5b4b91a8d8a5042fcee4e8e6579162eb294e52d2fc9ba5a949ec555505c86d28685204ae77519555055105c957365fe52a8c7c4317f94d1ca598a9eaeb5b45c8d632b))))
(br 87
(br 129
(k 0 0 0x0)
(br 145
(k 8 16 0x8a9dd1f11f4e6e227d1924b7754d6121d7750d6f2f88aaaaa6b090f1f48824a5f54ac22795c874549f50aa33d2c2a8a321dcab488999764491a4795c8722d422ed154ce82bf21a0accf8c95b33e864647727c71205814366e1024fca4479429d50d87252a0ac29c922c595854f26c191a67aee8b2b2bbb2267aa6818fa8c17c0a644d870e5faae9ea2c15d165590e40ca63e2e5535ad793156f0775c90f290ee5593e14c3695b55c862a95d168928654d878fa6e4a68e4f8eead877204a1b7a8e5628571204772255723e76a8e4af078733a8fb1ed1b176f1564f95d3b89f1dd4a4084092b55d165705ce0d570fb6f9598cbe06b18a3fb1544814e5691651329062caee254d064a33a772a4165164e8c65590e4890a4f953b11b45194356d6b458a311e518b5d446d46e74c65597e32b1)
(br 153
(k 7 15 0x312bb94a8ac7d0d9baa677abf394b456a96564092e9fa1a778ade250d3b5595f551aaaee4fd1533d775466f4941462962204ab3949f0e5ad93e654492e67839555ada249ea5d0533c9719143af91957d62a4a9a57eee95a2b01054cabb3e4d8958555ad844aab5b19577394978cb068a9675b4a35560215b7b26e1b41)
(br 161
(k 8 14 0x11547ccf3dc4e99e913b45f93a4490e779467ba8501031c7d7e33c89519ee60d3580e6c8c99e464cf518bb28d15224cf48a0a4f5053b5421294572e67a8d05cda7c5c64a0c6bf414a38f9da67892ada9ec7d5f3be5247d3712eab99e814551f4a73e4092e7799e9127a549467bda55555e3e4fa0aa19c8f74f5052529ea0a7b99e6527aac9ee67d5c47c8151a7a949ee4b99e918c95f5a5194d603770ed56d1533e4a4f55f3bccf9c91f2a57156cbb3bcf71ef5f94a0b5314a4d62a47d3f2955f949de306948d692da53507721d7e0210a6d8c6cdabab5cfc8f8c680d3632b1)
(k 8 20 0x4d43dc87468874f925284c53de82455012845f535474651f156809635b2d28aa0255962a093e449dd01204a1175b595c91b7a9a505895acc52ea9eacec4e5d7bad91523cbab3e9ba7b792fc4054110a5cac49fb4a5a9bd9c8ca82c5a3a3f93252c4ac2a8a82a496b506b66d88096292da4c54b456a0262d054a15d1f51d018ae0d4617f151764e98b2d205392c54d4a4449ee10e8925cf74084f97f2926d490f72149b44a2aa35092958da43328925e4ac096d5e59d25d8aaa9ef41a9caccf)))))
(br 107
(k 4 8 0xa1cdc8faa71f3b55ba1d255140d19)
(br 82
(br 128
(k 7 12 0x57c374954b26aa5916819539b171a1aaead959a594323d7959ccf28e6a59d3d27b4b5f51599ddd292565fabe9989d22e96b12b667e569f99e24ace964ad2850b5b43467c974e8e72bc1a062ff5b5866741)
(br 149
(k 7 15 0x712b4b92848909d052d8b71cfd254748c62a96508c0c8e8e96e6d0e9f3dc7b8874cd573dcba9ef4b94a5a117292751f3dd2d0c596ad28a93a94d245f92547ed26288fcb5152ed29a49ee9ed473f530a1c7d534570e6f10f235c93a998e6151cfa2d754f42b6eb4b0772b8ae9dca3abacc976594d50e47c8e529ba5ab1096ac299ac55a2f467ef2b396956f3a9d2ecb1928ae9168759d5b629ef41)
(k 8 20 0x13d2a4b905ca92bf3dc932ac8726ca34b8bf569b369a1ab6969374e66628d294fcbf544bd36647770a88a11c6e25fab32d5a69210ea12449e95a5c91645315512a27ba7a5095e535313d06f50cc65182ef3d52cc7432af234de72a8ae51699a06b10972b53d566d22e28f97e5ed458b91a06a58d95456111f62c879193ea4dc4948bb4fa245dcd23a89220b1522524215032bace46a1cbf508ad847284c521646bd40c91a6ec59b2a95c68230f393225c93a52ccda3e2b9264f2cca491a529bab6a59b35d5045a55aaeaa262cc58ee4fca646a0a5b710ea459293e9b2a958c947b8baaca7a9ba470d)))
(br 88
(k 7 13 0x52cbb2844946d3b93e9d135a1e1d378aa8eababea5a9a33ebbe2d5355d6b52c3b656571de8a93552e3eaba4a8791a2c44815d165f546461178b15cab2f93e43c8d4b92847ed262d465699ca45588131442d0c8d44a6627c30a56915165f21c544872acbe819182fa048d2749f11f4f6862354d5aca6ab25729a8791a2cdb19)
(br 169
(k 7 13 0x91bb5333153d48f032b62d776744eae325286918bcc8c5a5ef8195b3a9689fae272da52d0b8a1d1621d7a40c8e3e1429d6c4bb224811779198aafd464b2923e92b12aca969e9de4885756c7328d514cc5de5ab4916a5a7b1f4ad2e8ad250d)
(br 187
(k 7 15 0x12927b7156c812ec895464a7b8bf22c9b3dc5fa6e5598ca89caa8da48722c634dcae55a8e3e8694b0bf566a24eca53d1b5390975f93f25c89205469ec7c94a7231bdccf8cd0cada720e5a8922c9a25392febea5e32b8a1b3315162d3d56d4b92afe969512fcbd8f847d3b254cd4b204ef14b4a5152ee4a19b43e1d578fa6e8b9c845c7d4b4f4914cc40a9648b141b522a89425ea763323)
(k 8 14 0x8952ccf08aa2d767689fc648aa7aa1224973bd3a67d0cbf5c4b8cf5594e95a8a91267977232d296cad254653f439361ad6928c518d6257694ff065da1d4ba18b0a2a509de9e8b8e1d2da5a6a879199e9f0ad494a1438bb06d2850e31a757e59d8a5da2a4da6a8ca1c43d2d3e679ef9b4cc7b94715b8ca7aa4a2aa89a5462249f1424fa924ba5aa3a58912844f67ea5a2b4918ac89ee44b031933e6608b95a4b4b14228c8745c7d352c2509025193e2c248b14b0a750f195464789))))))))
(br 149
(k 0 0 0x0)
(br 107
(k 7 15 0x2942855629b374652d448c1b14d902be153ec527706b59273747cab52d2d150bd52a9a8a88aa9a6ccdeda61a7a8ca3e293374953d3651947c22a52a85bf56e6eb0a329ed46ef43242654d92b7591219ba7b6d44a4a062d2eef512856d484d918a6c93dbba9aada43371374b4ae4eaee32a069ec7d4b53)
(br 97
(br 128
(k 6 10 0x2be66a1a96929626122d250c5512bd4a8f2b45f95ab0a7a9a9355045451ea519355475ada871599a7450d330c1d6d5714eea20d851e53b4b52a3329)
(br 140
(k 7 18 0x19d08fe7593c5db4c50ca9465c9ca4f94aa383055c7cf72ea62a7b29abd0d410f7c5a3e09dc5ae4715045191a5f9ee4eca7061749d5f475504ab3dd610e2468f74893a4f6af29a189d13a812ac8f27c772e44088323f06c599a5c24572ba8a5e1d775fe3f3f5052156d8164d575d41d49733496c2a885d67ea8a66addb445aea99ab6a58e2911755de860b1d5d0d47bfd5e5323)
(br 146
(k 8 13 0x814e9b25f922909f4b0a7a0b9c19474b4f6b6c5129315412e4afa82b12d2a0ab65fa74aba1a5a544b91d4d94a433ac458a82b0a42a8ce44a491ad93f47a5a942fb7325c5a642a4aa35b4a4aba1c545caf22ca82314d9274314d4ab2e522067f177152d5b94aae5291a33923ab3166956d728b048ae5619cc555b52c914d4b6e750394a82ab9dd62314b916f47e72a0ab6a3a976102f589b212d6162aaa772ae272a3ca5412fab50323)
(k 8 14 0x52d856f2d430a8b2ae46c1adeabca5495444e5295854b2aa8ac8d169caa2b0aab4354d5b5254b4ea66b940c1178b9cab699a9a5369640d4b9683c962a921ca52bd0328ca63073f4cd2d4a44867e52a7294aae294812e487153b6ade204a94e6e33fc1a9b4b4d9234ce7ac51619f96d4f52929490c56d255a6621c62d6965d6f54cabb6894b0b714e4692a44097321c197c2b972a555e960c5b0956b7aa252db4615029a8b65194a314a54d54b56d172945646ad))))
(br 169
(k 7 13 0x9715b96852ee28b2acef2f49194b45acea8b16521619f95a5fdb5495a440d56424862b1f091ca5393cc34bdc86aabbaa2c9abaabae22e7215449d15aae9398a902b1b4854561c2a95695551fa591f2e2a8aaf472ed6952d6f56cabb16a5a2a5eadf399199f25)
(br 145
(k 8 15 0xbb8316ee2bd9f2955b62d6371459565ec7c27ee2a585c54b56d17ab2aea1ab6c2a2aaf5895b5bc8fae2a1b0b77a8c9412e572ad02a897e9e858b14bf3d2b5612953522a57a6a570c52367a5f95a9a94a875551626a43973b0ae29f3165466e66585aba86a5ddc579f4ad275355ccae5295761491454ee50d615cd372bac2ae65a5a16770e8aa978b45902b192ce521091484814697a6798a24b6152c8713a30922c54f9551224697a36a74b0a7a5794648b16ee5555715d52e8eada7a67543a8c94ab88b21d8348b156319)
(k 8 19 0x1255471252e0c2d51e4fc4b6b69be0d8a4dd4717d5521c21d624baaabbd6e4a224972953f8fa8cef4345a5765e9224e9da8a99e434892953726c81455615452127a62a2aa592267c942a28f51d3d33d8a92c648684ba8e67b163276a2bad4f987665294fc8ca6eaaa7a2ab1f9cd8525232abad22e33f94a96ad9ee814548f976929daad9ee67a44253858c8b4b0b29929ca77b329ea2b51bb85f14d36f354f52962cb4a7aa5155c3c54c68b0adc866e94894a8f374a55b57d87c1a2c77529221995630e55e2e2a40c945552548aae6145563e9eaa29493a39a467f193bd6343149c49625453f56cb129496dde3e3149d2448d2c4728629cb77656a2a391a4f96aaaa24330ee7693e62862ddd555f706978ca2b33))))))))))
(br 143
(br 145
(br 140
(k 8 17 0x1451622a54e3398d592fc934dc31546bd3bc4493a8196277aac296aeaaeb1885315b16b696aba75172b4cd3b3bd59b0a062b456d2d51102b12fc2455195ab22a3919faf458aa303a2a1c28b779ea3a6289d235622fd3b2ad6f958c094681869de81abc0aba96b1a7a8ab195e632b8474be85314a19656056d58d71a59950e28c21d46508f694a6e4b9128b08b2e2b2b229d43cac568f6558bbc54a34748523a40b150f3f5ea1a2973b77ae4418e20beb91c4bf3145192e3371d4a56330eb1d150f4b0830dcaf4fe8e31ebf4baa6562c68ea8b4b13a51956bf81843d2d3d4a5dec3)
(k 7 15 0x21cab195869ba6ac1c942acbca9f5192a9b1d454ad1638743aaeb892e5197e2e5355ea6e2c22a49751cc5a2b0d37224ad819de1255757ea585fae452f16accfcc54d6a2bd14b5a4815455792c0cef18722cab207060ad5eaa258a768b9a9dea5d863b3943492856545196ef254ad47146c561a1ab6a7aa7a7729))
(br 142
(br 157
(k 7 14 0x8977ac4f72e45ed47c18ef51d91b1d84c2a7ea6d2cb0a8aa54fd512a3055ea56779ca0ced9edb2b3bcbd39525256ae9de72a0b61b4ca5550a2da57a619695ea1ca74dd672249751aa20a35c91a5492620a6e4eda5ee0b3d8cb1aa6c2a89cb69146c1ac67298654cfe961934495a55d460b4902c783a2a4f2ba6837956b153d55544b697261aaab1d2e7e829df19)
(br 97
(k 8 14 0x11672a973f4556105fc665672a974d40c5caac95a869fa4eb39ee232e5524ab15c7f40e97294144b81cab912f194950e77e452225281a729a8da8aab2873bd6225ce54d53359c5350e58acf2b3bec38304a6968752447d1887a694aa2d85154fd195a4c558515438dab1c1ace52c4669a2949728e5255cad3f548a8c647d819df4717e2c6abaa229497629728ba5b232b17f03949de7ba0a29aa9545152ad033bcf74169353)
(k 8 15 0xc52b50515142a0a2fcad35d695453fa5951414b4aa34ba4af4ef39458919a5a0a28ca54dd05454294d794929a8a734b5e818552a935309fc64c5a5a2aa345cac8ca569cace828224a5c2a0b29185254e69620a8aaab4359c9fac295ac6a9ad34ba8af49aaaaa49030343d1c4b889464414beb3d8533316ab9554553f5a50e82a97515e9de0da4091252a1e069297a56aaa5cafb3f5844389d5194e44b6658cad353bc20a95d457ac096277d0c5463303a38ad2a4b94ac4493a2e52527492a0ab3d26c224b4b415455b52b20aa5d26a2bd3bea6ab)))
(br 130
(k 8 15 0xb2ced430a5a9b6d566a257d4ca3a6e0f6518d29330caf50e7616d52b14ad49413bb0b154a30d5aa79035b536a68b292a8a5a50a6a4845de9294a4343a38630973d852a9c6717d631bc827b45b1e31a4e7622c142974e8fead9128709daa2a2a434925d1250aacb08f64e8a115a972ac7bad81bc979493b4b13a328f2242c552516388cc516a24b521a595d4a93a9af4535565e95a45ab6161a9aee89486864b8a5a04c31c4a4a324b91657a85219dbbc284c5465611b58703)
(k 7 16 0x29aab9389fd2c1ed27a5d34f76192e57aee49891614af4dc90a7e932969388ec325e7699c64cba7a5953d22d9b2433793a5a14a4bab26297e58c62d1d57a5b0ccf4de06a7a765dd855e95ea296295d1cef394acb3c2c6b6152b149ca325e7e9ea9677ced0311695a7a7795258ab214ba3cad3b5dd0349cef3942068b4396a409de7bcfcf63947297e43ab6a39173f4ecc510251cac51c0d2ec38cca515))))
(br 129
(br 134
(k 0 0 0x0)
(br 142
(k 8 14 0x43962ad149a8986a3962a09673147d2fe532b099ddea6b4821ca32feee61a5cc1a66a5af8258b143d7cc1a66a985fa578354e52c30672febe58aa6ab29e7e5053f55c18f06cb97e61a9e2c440ddd5743d144495a2b4d658aae472535c51e965f92b5dd5721e9a588588873153abaa7c28d3a58b0caad248121d3a549623689751c5f9138342aae7e1ac471945f96251d8628d852b4b143d164682c645594b465554544548eab99829e4a2050ea6d142866b54d4729d0e52aae7f01)
(k 7 14 0xa592a2a61c153f2ad2b0d757d379285b57751cc59f82ae4be0e7ea3a84c5a29aec38cca4504a931551087c8942c495aa0ac4ab9292958cb1091286be195baa769e5598b0409dcbfacac75f52ceac896228ab252d455650f4fbb9454a4a9a84c529f59abc94bab22a5abec598aa7a8e28cc28949dd521dcab5fddc596be9490ead98b5751e8b1961c8ced)))
(br 128
(k 0 0 0x0)
(br 138
(k 0 0 0x0)
(br 123
(k 7 14 0xc34ad332867ea7d1c935dc972bc266c39fa1a95ca5534ec9ba661568f276559f4bc8a3b5e4ba7e8f55ae541146a5a660a9d869e9fa5c5a585a994e9f9ed739db165612ba3abe499862f262987412242255661d46673f8cc7535)
(k 8 16 0xf6c3a6a8294a6e4bd3c51d865c92f3b15621d37588ee4b8c54de431d1215cd4724a50521a3cfd338ea9a51d772ca50aeaaab1699a7b3b1ae296adaac93b1a422e54b61d342b6ab9da96bb8ab30d29a3cfe332728e9e94790a662fd214a5474f5330f737a7855ade5a92f4b2fcb11511aa7e9e94225d3d9dac75523d720b34f2522c54b9d9394fd4b4a53b1fd3d574c9ac69343ddcb696d2453bc5a529eb5aa7850d8643476195d5353d9b9266190e94a3d4b2fcb929627491ba9625ca8424cb54395e1564f922b106b4b2d5729ed564e1c49d4d48949455d047d1251b722a382bb14ad10293a7eaea1c56aac6da08c32ee21e8e9cd8455a77372e632b12a2a7937b08a1d1d2d25d3b4cc22d5e4996a568fb3762c863b23))))))))))
(br 124
(br 127
(k 7 16 0x2d4b109ea44b5559632b55c12233a1d565a963250d19fc34c34dd2910a09ed8cd7375594614d48a56a3a54a35a90e6785e551afa773721d8b2865dca72567a14e759f95729e77711ad224d90e40aba515955658b23caa48d2d5652a988a307935a629dad2af1259fa769ba62a1a44ea9f2524da860afac922a2a7d319d93d565319fd1c16aa751547988ee9bcad631929503)
(br 145
(br 92
(br 142
(br 67
(k 8 15 0x52858e1eba55a5aa8d0d33177a1b4e98a5a2a343cf9565de6657d4c618976388d2549125cab0beacb51b6ac246a332b11a8ca4a98a2f0f4b286a2a56596964ed87515194ad5e52d3360d599692b5e452cc6a35f15e63898a2c67294c767caf5f858ab4a5514ef49458516a5ae2579332bd62a89df772769688b1592f465bca4b5d3bd2da1e1d1a27c5b30c5e55595aa6639de8fa632d13eaf1254f8a2a623952a2d2f4f13eb0a624b8b647d2b4c6961628d25d434c521c384649146ac424ab0b32b4a356345286b2c85312aa8fa634b4584547d3148485578c1d551f50d5f5656d14b31594ed5165a13f552f48d5e519514852bc12bbe8f579baa5ab695a8c857588a230a2caf27ca1a579352d333beaa95286b6906aca5abc97e98a96a347)
(k 7 13 0x1873f0654c52ea3a7c117590ed4bdc5225d48b2bec29689d8b533d1cab9daeaaca864891f5553b288bbc7cef55a5ea29531c4c4c72f69eaab2e2769f4c45568698af4afa3a7e9f1ec5761cb525c6ad5645a66aeabd3b50e6f2115f6189151c831b4c32557a5295e11aaf55afc1ecc34a98e52818cdec1abcbd31c17d7aaf95e2b867125a397d5f2bc9131a2d1a4f93f27c1b53314471be91aaf4ed56b1))
(br 140
(k 8 15 0x177b8cfd471479fa671f4dc0ce45a54b551d22638875d88d5c49710e954fd0ca3a421acb115ea5c7c9f18ebb97bab9fd541062ba2c974cd4ba395648a34ab25d3719d615453f2af2ba181752b5117a8a8952f6a242ab2a5a7a910354a95755843956488d51a63ac6aa13d52c7e9f214bf2c4baaac2351687306a58ca4aaf54345057d1d372a4bd31cce5591f2ea61956979f8fe3baaf4b61c634ad2231c287628aa424398e8d22a954dd3e21cc715731d1a9f2d5773b0156abd4522552a4a161d7a2f4b12aca2caca895e58d54bb42aea25cab224a12bd6b31)
(k 7 17 0x10eab2353f51cbd2c48531cb529e5fa3e57a4a08715e9eac9869e92e52ab4a10630b4a12f6f2b6b0f2108ba1a1e9e9da8a4ec97284879ea7efe30c2f69e485519da54a795e37a3ebf1752fd654d4af4ee9ea2a7a87958a7c8427737559da1dd7a950509b545254835657a515564bafc0db434f5a7a7ab695a76998bd514af4cd3baba1eab15)))
(br 94
(k 8 16 0x1251593ba455551561ab9de8fa9e1229da1d5a50b0d3715522d1f4cc67bba8a0aa9e54522d624f9deae9ba8e13f5f14b4cd2b54545afaaa8720c22d2b546be999060fe45a449320c38aa44cd4b3ca7cef57096161549c4b12d52128495b4d1d8719098cb42b5194951f46906674390a4596a12a36955251d4a7459562d97602ad1d7724a2d3331eaaad1165d98f190ad4598e99c951a872d56227eb52348b4c4a527c47d4fa891656899a86ad1c5454688dc3a1c116a5d4d7e8c93e24d6a162a8ab5452d49f1c51b470b1255199f9161165f99c9fa7a773748c750b)
(k 7 12 0x5552a9991a618cb1d52c57a3a5f926485871912a9f30c875798eb5154891c4bf18e50d37b0ad3218ea96ad4f448a565554b51d3d9884398657a2c18d774583ea455e672bd83244a1a8aafa2d0e8dba94a6191298a42c1ad40b644abe6eab8eac416a92ac54720c4f95627d479ecc55e63b44a9)))
(br 133
(k 6 10 0x4c429e8e988df2b1dd6255abc156af9d9259891b412e42ac878f93f5931d5724c9b1463995f4726aa3a7a5ccae76418acd55252e57558ace56a565c99eb52f6632d)
(br 134
(k 0 0 0x0)
(br 143
(br 97
(k 8 15 0x54d592aeb93b53b0a1ae6a28ba3ace3fa7e5595e4b9514fc4fd5351d2a9758d6a2a6b49ee3f94abd12a929ee5292eb90875caac92a6220cab1ee95a5d723f97a58ad69616ab13dc970a8a556a439624586d2d49ba3947254a997eaca8f514bae65b1d0f21424ad1cab26c93245775a84093154afb3f22d8f255ca0f7418c68e81be7e972ad22b521c8b142439227b88122d2e853b4a393f246b27286358d2b21cb151d332ae3a13f48a5c879da557256414283474755a952142832c51d4592747244458f25c90a5dd5641942873dd7b19)
(br 157
(k 7 14 0x973b48915d56499462ad6263c74f705c91aaaa1cb106721d7258d9d5663d2ca102a36356ae55649aaa14bb1a4cf71ee972bca30412bc755882c3a1a9ad613d8e968aaae3b3726ea5857d1d1d5548f4ad7731d62037a550e63a6eaaac515194b509533a6e21d6b3b522acaaa95aad7206fb1833a4e8e911fcbb23cc71472352b1e6c61e4aba888eac4a14c49356479c3a1d7b19)
(k 8 20 0x12e10e489467baf57e17e7baaaa5a24ad2547d5ac7405aac4ce912563a2d28b2444ad63554c4095a8ac6aa9892e57abab194ab902fe575554d4b104592156238a92988a5262b1e1d4b0bcaaabf588c240a964ba55732d3b419faaac68d1d5652156241a631d1e4a15e95e2c4bb95e9558c655cc650e81d1c0b59fcdd5715d7755632177aaaea555634ac792c4a31d56b19295359889697ea5ae428c4da6a96902955ca5ced2f458d221468515eb184ae454b26c4292a13ac67e6d5c96a77cde3a058d8e6e4ba6a5f90e21eab314ad694b4102275dd726ca964b55152d2e518b3926ac962d397b4b0a8d9d72989b32d43826ccf770cfa8cde2f4b92b9364a89b33d8c1b4953bc9756572528eaaf9bc76a6ab)))
(k 8 17 0x13716a4c49f5c85897e3ba975719ca5d1d869bc64a51312c48b50d0f872b6bea996a9fa76464b5186bf17e96dd68e908909f4a52e5552d4bf9bc742bea9ae32d63d4724662b091a5e82daa59897a2ce98aad732d95815944902b51b6621226f2049b2944d923315caae6e131b18b9284539433199a9615e5cccc9b4aca1b5aac1ac7f255560cebba86a38ea915a97a5546b2149520d59122388f23acc552c38c926f7028687afc753755a8f03))))))
(br 108
(br 97
(br 130
(k 6 14 0x1412854a59c95154741bb35898144cb51286962da94b392a33174a55753c0f6b34e94a28aabac7355ad4b4646f54ca509b4f54a59ca5431f)
(br 139
(k 8 16 0x2728d2950f13f43ef2adcd567314a5a673f25cb92ce6a528a4cd481294dd9c899cfe3ab7c4d29139aca8a8e98a245395d5350197239ad7e43ae495315235991c7ca0a8a13a4bd66461139aa2a919d57e2829acfcb92c4812cca58e83cd04912c48187ab72504ba3a9d4557e52ade4094687c0428b39405472acff27ea6ab691a8e7fa34cda089f9ff3947d5b5347fa4650a3f4743d6213da3a965fd165225c4bca4b1505254cc3149d40b1e66acc4696662a3e2be974094ba3cfe3b19)
(br 142
(k 7 14 0x28e58cfca310ea3c8e328a94a87a028d59c23f3f45572a9824ab936a573f058c7ea731406ce91848a628703aa748b244fea926ca084ec8e3246ac501abafc9592b21c8d5c99a52840a6252ae4b1928cd2c48f21c812624399b472ce32ab0809034518b29549565284319c8b44c628a940923192fd724c49890f1336c1c4ea3e88d5cafca52ad3a97)
(br 145
(k 8 16 0x12371494b92048d4a421562aa9666292b1929e9896323458a6b398f93e53d5f2b29fce56314fa0a7294ac698c6494ae49512ab128ca148aeaaac7eee86a1d2b24b55434795fcbfacb0e2ab0d4967ea0a569892b2453112252d663e29681235332337169d5f534a55fc3a8a25fa9b2ba7a5d0f0872945a5534aa965882872a9d5f9d50f13eab4a64a504574cc4fac7290ea43972468b348aeab18c858dc5854d4a543d5502bce54d22d7e528ba3c9592fd229709d2e57ea78ca17250a474299aea878f822a5d5459895ee2b127c8d25d5f055cc525ba99aafcd4232578f98b4d12e3e98ab099a0a55bcb223e573a93f75314cd98ca657571a15d4439b6c2b1294315233d2050d19431575576c286a7b298fae6a0894a8345172558a8d2c549637594cc6560512a4b16065246aee6168a86d2e3347)
(k 5 13 0xafc4c2c6623bac54d8cace8684d672afac62652a1e98a32b1284ab535352950f95bfd2547d29)))))
(br 103
(k 4 9 0x1354fd5551eb298c8cff42d13)
(br 109
(k 7 11 0x4699a92d0492aca62a7289a948ba62294236668aa62bf89a4b3542c9998e31d5a5391a13346a2b4514f315557d25d0e9d23cc75f94a50c4668733262266b1cc545a0a334710ebfae65494aa9835e0c91276825faaa46a9d17c5cfd571d)
(br 118
(k 7 12 0x8fa84bf1374fd475ad2b98aea28b475ad4d2c69ba9a7a95963310b9a395b378fabe4fd3125698d051f8eaac58a7aa3831a34ab25ca14a49caa28753d721565cd5489615392ee6397e58c951f8e8975dd229eaad3731cbf4745c9222fd2b55a9ab1163504c74ae9651cb19ea966323)
(br 127
(br 88
(k 8 16 0xc1a447d23c9eac235961c1a2ca28b0d953d51672bad642b46b56d3d45923411591f55d164a19c8952b28ae2c5c54aa15967b2342d0f2cea2a1e85cac9e875454afd152b50d95a0822e8acaa7b4348d2b5457923c2bb519b8aeae2915b672caa5675b2c6459d5756919a393f27f1542d1348d0e4ad475143468f152a4955582ad95a3a731548eb22aebfc8c9b4fd5b4acea85a8f7544c51421ca72cdd4a991a94a3916a78cd956b98aca39424fae65586b51ca72ad59488fa6d9f8af15b8cc44dc156b8dd553a3cc5834e50f8a82b4a71dec73721c66a853917555c61d99a7dbd5bb8a6e95cc6464c48743d374ad5f8993756ca1af24fd43accf62f35)
(k 7 17 0x8119a9eaa495454754c44c54960d3745e6a95a3266ab49eaeab3902a4a86a289d54632054a467a4a8d3239ca869ba8e9591e4aa8b1912a81a0a16989754f5590d21476f988ceac8695667a43c8c287479eadf179aaad0531489a72a9a8e55a8251d5b0a19ea9289a733515cc58b8a128cc518aa09068b95256a733d1f42ef4f55edec6aa2ad82aedf355454da58b8aa36f4e57f9ecc4cd91a0aa5))
(k 7 13 0xa0a2a9284ea8e7522469988c70b1d65398fa6256a1e471d23a8a88e99b2350d159283fd9d574723a4aa1c85494c712b2343e62b114e2cd539b87747d251953d0449023c90737495424f49f10337a8b162e43c1519))))))
(br 104
(br 94
(br 92
(k 8 12 0x274a3a7cad2044953a4f9221472141c8c4481fc893c9469f98a3e4891b0f03fc9e628f8874d46547c8725525a3a6aa3969220f28749ccd91aac05711e8e439fc2628fd5523358fe91558772146345d1d2628a896214791152bcad6743e8e7f5189ac95134b44497791a2b1d2d68e883a3a6b491279191548d2b44c973902aa5f95d1cae9382c9fc89214950fe938ee8331925255154d4b3a47550b32d43cc53abf)
(k 8 16 0x49c9329c2754e9ca2ea10b54d6922ed5355d1724e732d1214951522575aaa5a0829acae8291923435414b57512159d3548cf220d129caac5592b5ad674d5392cf5348d3abf9884ea7249939224935a97f4116a4e59ec0a9a4497e2729d2050d98cb49cc8e26273232fc9193928e91a257e9d1cc811874d56a4989d5f8d2af892a433991d4c47e46498be39aaa3fa568a8d2274b11fd1f44aae3a8724a49a265d4b51642c96a9d216621313dd2421c67a3926894e4b08a6a7f535853593a7224c2f913494e662bfaa93f21535175b0c944088922b394ec4d5b0ea4a89a9e53f2169244c932ac9517e55d9c5d5d51331a0931474ab44ca3dc51f4fd7ea0aae93a42959020933b8bf43a5651a749f89ce64686a442064a4d52751c4a93f6998846a4e999e672cd))
(br 88
(br 110
(k 7 13 0x4955f4ed4744d154ac3ccd4cd104209232cea9ad25493f25ac9254d5755652712b33a7e89926b50ce93a7ea934d04a1a2650d5344c935a89f13e91ae29d2b469ac813e87a3abe538e6ba9d6e36948d2724e24cda918a724ebf593c85594f2b4954749d5331)
(br 145
(br 92
(k 6 16 0x2141f4a2631dcbb4790a1b4771ac591312c94d5b43a746f1ec51c8f04ea5ab1d1d4f0a4c68749d76950476e295a751e378adc952b4d4ad4849543a350f28c9f24e439254d51549d464699aab)
(br 67
(k 8 14 0x6395a3c9d055a83559582049da8c96b257c5fa82b6ae34358c2ae7e92ac20a2b8a358f1f9cc7527092ad6a69a8408da2ace4792b53a4697e0b28f9426913e95a3e50a242d525454bfc5b6eab95d2b4bf8ece47963c4c49d6a9aab2254aa508b6af18479214a311d49c89566a6b547850ce42b67b9cadb53505354aca0a56b4a9e9a9e53a2a6a3a862d8debbc743ca5b275bc2d5558ea575f638bb9d4a31594e6a695c742bd2a5a82d89e4fabceb694d55731)
(k 8 14 0x243471dc9cd4cab0be95aae9f93917d515563ea1b1d270a14eaa2378ce638ea4fc4c4f86328c6f316a1a569f6388d49ca34c49f55b3449d3129d424aab23184729c3bd4d3f4aca725ad4691f49503e8ea8a99e8e9393947d4f55ca749d6a63478a9a5649d254aca127f47b8a3c850ee7b28e51d271d6e2958a3a9eaba4e275a8f26327d3a092e75694aaaa8aa560a0eac7b988e2634fd334accf471354fc9d56af)))
(br 135
(k 6 11 0x63a668fa3a5ca24ab4545087727cf24ed5f5c666399e48549d723394e10c810dea363849ece9f03daa4ce5389990c731bc634d4f240a6d5731)
(br 150
(k 8 15 0x11d02ace63e2728ea34bf89cd48f97295a1427359476aa2e4bf21cad07d54a765caaca14a8be8faab31d522ec9cafcab5c9429511501a69b5252d45da4a23443a8e5ccad3d9d9512c6a9aab1f585854d63a8095f2fcb917254a542b2b5409725fcfd25899eca8895ce5215a88a5ca82558aa928cac4d75139adc949f2aeb2256bcac2aa9569f9535863e9511f5458e55ad63a8914d428aa4a94d9c8ccd64794e45050f2524d4d28e438875d9268513a07f1dd76b91ec8f3185cace478e46714c6f24d0e955f81c97359174812249d09f2285cdf44556c952b474224b9439395e4612a44fae68e538af2047d21c7327c892e6d295558be98f9949c54a3a4a90f411955d6e2a6afa5367254cac53a3a0fe319e4c72a4ce5d81dd1e54d4ca731cb27b0aca04afa9aa39cea60fb1d49c408de4991e50a1d8e55a256b31)
(br 160
(k 8 14 0x9b4d445672b4c945b4821029534c4c2754726cafb4cc559a998e4e8f6ad89dd6d1557a3a2bd1d0399a55e99a3a899591515e4387b45d598ea9a3fa7e893994d4753f40d4c498672852b12cbb4394ec789a02175b7caca74951d44d2711d2a5331e53651d5e61d5f43d4c112671e49d43ae654b1e62b516a429263c8a387f9391243ab68bad5364cc49e628a98c895792b0b2a1c4d8e0f26336c49c7ec793f98a4a95a72a1dc53324e8e4562e9b226096499e59d60662874eafc5f4de40aaa27f4793a3a9a89f4554719cad4764a5a4891e4b3ad24551d564a913a3ca2b33a384a952b1b17472b454a6a7527e4e9b13f4ac9d4953545427d538ada68e5649f28d3362d5393abe62ab)
(k 8 15 0x13956513271125355b4f517454ab495279c855ce5274f6b2af055d46f2acc742a6b20a2790eaaca3ab7afa89438a9544492742244921d391e5562d897334d9694f5534853907328d3343a8e53a4f5957cc501054cc74d56d3f9589d89844d651d92831e3ab5284792aca98c72ae3a899261453a87288f25a9428990a3b8f65f4a3a4e6354d1e53912af0f61c8fe1ea547d1bc8f5d8b23c896b9989712548fa4a9d29c9cab2b8a2a9aa032720263aa28fa4a8ac74ac94d0725398f594d51d438a90c6b50f29a926ab2a699863a392654d594d64e5650e9d4d9352ad59092908f608528aa53947d4c21e8f3329d5f3124a8ea7e8aa6613931c9c54e8e8731e565355f4751f08757d3a3c84aabc2ca74792151d31d4c1ecccab98ae6aabf))))))
(br 85
(br 142
(k 8 15 0x2a75751c2c6a3ce5414faa78b31c32747574c74d6b2c19534d4c7ab99b43282525215842e64355a38ea11299d1c7525aaeaeab3aa2a08b9a4a42a38de518bf43a26ab7d9f8a49762a9a93f0bf5cc8f29d6344d45570af44c86472b0892ceb1afd519f8eab0aa6255592d4c1ac69caa73f968b951c751a5590875c58e5788130b599fce64687c7c2052a9293a3a93b50d23564de5d541575534d49aa87599f9238f82a296d663f535d41a6b29acfeee2b3631223fd7d212b290a6b3f53a1e17e66df466c8d35177a9a1eafd6444a04a313fa0a468faa2548fa69638a310e63ab233aa35f3348797335b392113a5f946a93344aa6a66ae443a245d5721fc9d44a04224a95f9531857bacace9a99a7524625515525350b1dd73b3fa09a68f31)
(k 8 16 0x4ed2343451e5686a47273fc56495939272a42758cff48ccd4e6563343948c2d367b1a8e9590ea8bfe4a869393340d369449ba3ca461ad9b254342d28713656922790e59d4e99a1554977359284ea21c49ed24194e9544cc5034119a9f95293a9267893d2433aa5694fc9d545fe4fccf5452d27c27e8735a4f234ad0f5c95921e5ccc50d24a564cd9ca92565ba67d9426323acaeaa09fe66d4421e4a8fa5a49eb2ba9465654148c0bf4193a7e9185fe8291c9eb3313ca75022bc952fc244b5546628fad359334a9c9d5b4acbf50ca1c3d1f48c3364e43aea4f4b557da463ace2eb6356d5331d0d93d66627905855357a1ebac9cc798aa448e4e20d9a86ce4eb35))
(k 7 18 0x1232a47d33487079274ea2049d21e92235132a68266ab4064e67554fd3b1d44d7e40a1edb2d4b91ba2467923c10e39d64f29d5a936564dd093a7eabc8cff556b244e725cad413a9c90e3fc4c8f3fc695a937414095203ca1e469cd64651cd5abcabea68d22473510e5d8b3415ac4ca92469c93e2af5120d234f55549e6ab93fd1acf))))
(br 128
(br 102
(k 8 14 0x2ae62b1235592952b595874cd451572a5312946751d1e40957632b216661d2ca29572b27695e1d7333895a66a530c4ceea9cb335916f95986b9b1652a673b3cc5c61b066544ace6bdd5e762824ed4faead252b156d282a7c949da9f65ad849d1d4526ca3306c9a2e5fca34d83ccc5874b02c567b328ce64d9455bc3faae2bcc5872b149b6ab2a384acad2aecf3156d593ca8b33ba851e3cc799cc30de9891212baf9e5623d9362b4618a25295a792bd5c2250741294571eca7afea48f69359ca3a58a326c832ad3157e56c715a589261635b2258b3d9865598a14f5494556a04ab142b198839a935b5142c2b6e249b1eeb618658a6d4f98dc44794655883224cf6752d1ec729)
(br 98
(k 8 21 0x1534e426e8aa9528a2aa6a91463a5690f134950d4a4f70a512e9f94b455ce2e98812e57a9a94a7275452a425ca7409314cd4952a2f4131e267ba842a4b14085495b452c425cf24184b96775a2ca58615a8127ea928c13f40acd2261d3f4ad335490e56a5cb18e917117a2cfd7717f8bad22b8e663ac54f08130c87c386a4f96656c76267bc641294cd025f25c1451a93b334752156d33aba42a28eed590a95a969f8bf2940acd155349f92699a9a145d3a046f1d5435353f52e52a90b9d053a48406121e0e3a90ab699d25025f52b4cd4d54a94b792930d2bbf9362329122d293bac62ee7)
(k 7 14 0x14317e9da3a2ce33171192fcab4ee8e4662eb14b4948b35c53573a9aaa82873f568f659987298c93a2ac25e6a536528ca7e40bd56d093a1a56ab94699bd4c394ab45cd4157d56a19864849aa56a093641aacad73a962e86b9513)))
(br 92
(br 118
(br 140
(br 145
(k 8 16 0xa7ac2939634e7174b15e4f8d73d47448a2e2b456adf713c8c327e7a2046d151b7a2e9f27546274972357e17a9d0fe9128c9f23c4f922479e431f328b848c9d2b14b338f28bceee28d5893f29eb799330f174b2e2d093ea8cf4cb5513eba8508d66195b4f5dd275f85f67f7560ca3d35372b5514e44ce9e9fa4ebd58c54116ca61a3a5f8d225cab23cb32451a50828d5a2cd2250d2d1d40ad458a2e49c9d51ca2b787930c5590eb11a96f4f51d45e3e12e7b01b47d56cda1c774e5312cc8f1fd3d2ad861ac6f58945174884bd3c4721d17475634f851eaa9ca35514c51d14253d1749e969f10e51d6f18c7b53e6257a6e9384595e31468a8e157521c8d5754d2ea8bd554248ac4ce95)
(k 8 15 0x93b0c93946989869119c51942b9c9cf74df163dd1c94a6e93c5d5f0a59ee4398cbf286c6a3a2e12f5f1dcc74a4f72843074f4c54b4393693d1c93c5d464c460d424a91e8fa634d52d5f4a48ea2aa5d1d872b0bf2cc7ba4f292d5863dcacac31552ce55f4814a4bd284b5455869b93f31a395954427eb258acca13962f33171525173589e5697a409314ac973c849eeec34ccb31339faee8b9669ca3562245512acad316998cf552ec4895a57a5aa8cf4ca123652665982cf0a45489028d474c35a8ab07b15c6b285569897a7308d58cccb3043a8e3b944b348b0d2b3b))
(k 8 15 0x246bf51d6756499a76454afae2b6afe471d52c50cb14f54b5cd6661c7ba05712fcb14b6d295a663de568faad494f5274cc58afcb5a692b11db095358a56a8cde2a0a358902af187a5df452d2b2fd472bc8746a2cc88a1ac67a9aaeebeaa727544b0956a5cee471712b5d55330ca3a5693a72bf91814b4355a672d4ac8d24e95a6ebf8ea7aa59432ac7922c8d22429535accdca1145a4a3b2d49c5298a9c922559ca4f543394ab2464e13f93394812445c65aa1a2aa34b12250a2a628af2f2bf4b53da2ac3238bca49ba562ce4adeeacaac9b8afb0e6695a8691ad426e7f4cd4791afe3a9ea9731))
(br 115
(br 140
(k 8 18 0x60d593dd37058b377d63d4793ca51d2b693a42679655f52126e92a1f595ad1da89277b8892cd1d3149d25cbb27eb4aa2f71ee5897156ccf2c67e33c9f2ece55dc448571ad2e5d99f7ba8d6653172b6a3976878bb0892aab3b593f316b2b14762f3b129a4abab5a3a15647ca52156deea3a1e4b8e51ee4ea4256c9dacd54a191e62966adca4bb43d7d2f5995556d584bb65d912fcf7a8a6f1d1652757656551aaa1eb18bccc47459ca5217ba9a668a3a525453351d29a1a24245332762e5da52b358cac8e827f6199a746f2240a9b29e642b8ac64eb157a435752e24898a4499f3f4ae522e29128d4749417b29554c548a8e204c551c9da4b334fcfcbb1464f98a31533489771728647929256ea62cac28f65489465dc856323)
(br 135
(k 0 0 0x0)
(br 139
(k 8 16 0x294a92053f652d5714b49109dcff06cba5a99a6f1d1e409fa8c756616a32d754a91aec2d24ab1a9eae34323d2d52b0a8ebdc4fd23aa92328d334f8235666b575235dac411e8951b16629ca2b535618bb2b69d2acb14f5535993759cb33955b9989d3dc8954cc3204b10add2cb1a8b1458a7ab39599e072d9e66aba429fd7c5f1662d53f4093a2eeb29ad2ccf12e1cb5133cb156b169ada413abd2ec9fa899e2574b2eccf476a2c0ac25d913592fd67388a8974cf3dd2225cbb0bba89ca89908ad99f5919f4b484ad9223ca4267cfd2b59c9fbdd037da18a5d85354f545316b14ccaba7aa598a99ead2d2052106ba1a7a9b99e99cfe4729)
(k 7 13 0x28f7594c853d5954d2e2176a54a49f90c8d6754462a929fae2b3899a76b4d85eea894715199ac24b8b395a6eb8bde525a4a3cfc7f9da8eb88d252aca5989f61d4729ea3cb45d5c58b235449b8b32f6664b8ab2945eace56f790c74b1))))
(br 103
(k 6 12 0x8cae255d64b54b53d227515e8a8af65a9eae25a9379495617a9e8c238d6633174c44f652908ad2a49d1c4878c93f5944d3109f56c857b23)
(br 97
(br 139
(br 140
(k 8 17 0x204065be89a8151e868ea5d5544d5b050d5281485134b8a2a3a94ec4474511054d5676292d44f718312d133d894d2c556c2a8d656691125a5a26a14e84cf2e3ca442853333e84ad4a40ab40a14958e97ebf95b592965588fa77832855b254ab535693dd1c51846e2d1611e6b21d222ab5f62c10c8f5febf4711e9c966596aa50ccccf2358af450885bea5549104313dd4b28c652d63a9092210679146548f3210f64fa4452c7949e8ebb94b17c835864690a857a5645d474952cd6212154a0ca14ecb139433817d0a675096a8e896aa29f8caa6d2d067b0795f4514889632916254c3aa34b48506b327c5990e5c5594ae528996323122a292ac1afa899ee2a45524485ac8a392359948874b5730c2458cf4b10c5448699c4cf78ea5d02c5)
(k 8 16 0x22628d7e40a94ab1134ed434952e266acc8c95a667b86948c91a2aaad463ebf4e95647d2b24aa3cb411f89a873f5166abf4546ad2d5beb29aa56a8a6689862d771ef3ea8afe3f2358af417d89ac295a8e92a04b1038c4d254ad4db884326ea28fc4f3a32a8e95a3f4b5848b4091322c5362645dc54747d4258a965a0b3510e3710b24fa04564f2830f24aa84c8aa25451f8996144d1facaf4b12d646c518a5f91a9ea6a8a947454c5588724897a972c48d1ac7b52cb32852314a5ea4648d425a962c589861eb2b131414ae5899072d4ec628b241d2e3f21053475452ac55ac4a1a59612b458ac2c54fe4618a514bf18a58a94ab8e8b1314adacd2c58b42c898b238fa6651462d45ab2d4796065729))
(br 145
(k 8 17 0x6b1fd774e48727243821cb31bc8f27d1d469433f5752723b213584ed2baba4f21464ff151398ea2a41ac2a5aa6baa52256ab11a48ab529254465299f8a197d2d9581ad22bf4645f03caea8d2fab4a145ac48311948a5232894cfc654ac4741a750e2ea94cac9fa5620d598c916a98611e5134d66294a752f1f0f247448c65164a6a69e81bd7a246b23daeb194f424632879f91929a5e88b4384748137a5c21d065895e334b4f65609f50c9d1d2d41239795ade5ea3e4fa1c4fe729893b4c65628a3f211fc9d4b55d54d794e5314553f47e3a48832a9e2f27c2a3ab10d4b9c8b354e42989fd1f5ea5e26c5)
(k 8 17 0xa5a7f334fc775ad8f2fc6f2acbd2ce67195a54d54c972943d966232a5aaa3fa5b5710e9aace9d99a2a21c90a324884e9fc908ff2d4fc4895f4fd0319a89214e495a7f1999a5d15629615453f0725ec84b34c452897584a526e62b5159af94a5eafc4c52e318d65e967197bc4c8990e4ad1354d7e14abf2c4c52ccb51669f92e4e94a7298b2913f21c9d394ad5a8439534fe8e4b94abd5f45d5fcc6961ca9f9676b4d5475456117a59872d2547a5ad3294ac4b93f5e8c50de2f50f673dd7da98bd5f563524a9a3cc65a297315a42ae93d2d6749262e51514a9314e88717d620de22d02598bb4b2c58b2b12e328deb58286b5d654b4aa5c4f17c5e916872c58a7bcfe331f)))
(br 139
(br 140
(br 88
(k 8 17 0x1574306f15c8d122ab3988687866ccd473dd6ca344c2ab479db161e50f28546254ab27c451e4c51223393e17f2748569a39566da18628f650d46274d28eaa8c50de2aa475587a4fceca1518558c1ddcdf1d49d5b0e60d8ce2193e2448519c4327d5759a194527d8551cc555437848d15566297c28f595598b3b2866615b591ed3327e273f2aa62a4a2b2a8a56915594246a728e83b8ce912845728c3d8d63982f92a93a447933aad028784599a6744c66a7cdeb30c8cfe8ab0aa29592b156a3d148f93951e8aa8a2644c9d9bd8a9124e9db22898f29fa693a3ca1c7b2cc8f2fca12ad513152544c5fa4e4cd0e0dc6728a3c98a89a1c332a8cecf23382ab15166fc185d1b53319cab1156691092a2d42488553c93a9fb294527cc511f45b0a4fa77554955104e93b164388723c7b10cab33855d95834893b1bcc54fd1eb323)
(br 98
(k 8 14 0x102ac99ca339521167594ed914848722d133d94637a442063a4f92a9089115b22d514890259d9440c749fac840d2c9f28e9fa8699c864e830448f53e03d37a263a729062b24fa7765908519128e9bc6b20d230ce7b2cc2a8226519f8f4d619946438ce9f489394ad4544ce51cb7727689aee7b24454c748740a5c43aee7b93e3d89728c691ed23a5965252ada574b5f4f7939214cd7d9d837a96219167b29a2a297be86d91a7e26a1)
(k 8 15 0x286515132264e52947eef43484ae97048d950a4090e8e90aa8a4481194b352e8a48d432cc799299a152571a487266ab7ba421233b5dc40c74aca3a599222b6420454b9573b3290f651234eeb2a8a43553949592a2b33f17e8bb0a5a7b91d2cc87194f7a8d163e89027cab5547485d884295528ab3b1496a27b94d17f1d24a8d27ca3a3a46a2625b12267554947920eb27b4885f92241d153b1ec94a4b4b44ce5595429d)))
(br 144
(k 7 15 0xac85f9568ad668e59ac4aca4e9cb15513dc1cd2d24496b5246aad122ac4ceaa9288d41a24a54555a1bca551c911ec4b2b54725c4b244e645d4c4cce6b128d7e0569e46722e6e59a24c5396771f48d1d0ad1ee7ea6a5a15a50cb44895abf48d6227c4f9237347c4fa858a53469285ef13)
(br 148
(k 7 13 0xaccfd6954455a8a58942315453950e59d2c52a6a5898a64551a2c8c589599b9ee50afcab2b747514e51513dd569bc74a1a595111a6ad513c951356a89e68f594fe47254cc2a258da54d245155f8b10bf4e98a58d4473a29ef2b33527)
(k 8 16 0xa14ec0bf4ea464687d6551161ac88ad65454758926ea8a443ca052e50b141ab369ad6f91a1f598aa6a8e93b4b42868d2fc8f4b6b323a398ab1296f7062e0d679d99ab7ced4920cc51cc574dcbf21e2a9384de8a9d9996952d4d7bcac2cc6f9697e0972966e5892a9d99a7e9185447a5464643a969105f6565947491a8a66812fa99aca479224092395a858a1774be1c37a9634916bf7bc4c20d332cd12224654cd512854b07b1bcc54bc4e6e9594d0b14fec2a8a9b132852b9694b2b2d0962b5ada8eb1612ebd9ccacd56ef43115aa94aa8a3aa5ccc25844cdd4a3d9624dd4b555496469a12c951a54b10ca322cbd92e7b9fc4d7e2c34b2fc9d0b2d849161e969595b3b1123d98b1303ddb48da8aaa2ca3491a89b0d640de5f95a8b28cab156518ab56a1cda2b66662ac6471f))))
(br 145
(br 143
(k 8 16 0xb1564c89635d514910458ce48a352d58ab445535496a209dbca35229b86399c6d274910da3895a8b4687b795b52d58afc56902a892e9693a2b56258cc3afe62a6f91aea976116231442922628be28ac51630f435b5a751d774cea2545572aea8ac6554c55949d51d51a5a776104ed84b1c3aa345958a2d456d695552748128e1bc8b4bb14cc8458bea8b2285a294662ac67f1954c4a98a1125899a8b5e6d2b08ad2eeba9568911207a9521562bfaa844a54b1315598c8ad2c4ab18eabaeec7ac6bf9aa5a25aa797953d2a8928cb114655962bcab445aa2aaa5a244851b4594b5622a24b1563194a514b5121a496971554a2634eafea631c9712ea34ecb12a29d91658a1cc9b1e2c779a8afe5731)
(k 6 11 0x43922388f63b87f1ac6f1ec164fe4590a8746a1e4b555c18ff214649d01467f194852dcbd458a322b0a6a8d43c55e869fab2d586b2aeb0b0e4d1a5169d9fd1b218ac4d33))
(k 8 14 0x2949d19448a0d55a5a6b5154d494ad315165a5357b0a34b7072b4c53f2c6518f74b8cc7d214cc25c58c4e3290a4e87a5a18a589ef132d625ca38f9031949d0f3b22a2a21fcc2c5245154b96212594a251587a7c5889dd9cb3051d84ca569225fca4a899a1c50b191554b6568ccc44ed6337896a96974dd274aaa62a29295d674fc915f91923225e5a92a767343a24a69668a943296a1a6e4713b28e32a5a1e7ea98448da59aa6859693f25561454b34ac95a96999673103891e95d8cad42c64ceb18f9692d232cad2d25659c65eeab)))))))
(br 88
(br 140
(br 118
(k 8 16 0x15a3398f470911fd3155c9c9f5bd372cd4145c585868ba833357ca6a8e63a6e4fa6616a5f8ae4795693d1cc798b068b8c1a6eab51d178e94757d310e22b8be4395aab2ae13b3157c8f2ae8e8ed85872b24e2449b5593f4c66611236aac671653104edce2e938b59b9569b1319b9569157d2659851ec31f4cd2715aab2cd873b0ad558d2638bf06747aa25f9162353b612629fa8e2b706a3a3eb1a55652151a5ab1c6d225314e5472a96a4a93a4faae3ab788f214812d45096a4e4794089cced1e5f93927d3b6d2ac4289f2ad2a2c96b312829fa66a7aa2c3ac24cd1f9ba8f1d5788d1c4a11a53151c2629d4fd774389da743397b312351da3d849392abbaad861e46d1ac11d19d129398cc35aa3c0aa8d126b52ca749512a9ea96b7a62144ad4768e4f49ea54ad24c8d9ba2e15b358ff3b5e53124cad16a5f93aad2323)
(br 139
(br 94
(br 145
(k 8 16 0xab2969caaaaca823116d5668ec596194da44e541c3a7e998ad2fc8fa293f27556565455056194a441228f3c98e28c62a46a3132d22ff3f5a6b25cd795fd135dd4129abfa8eb4db44cf1a0f25949cab2368ebfd66c21795fd69ac923474ae520ea9d2a36921c5f5553a45a84a92152b2b4912be998beccad22151e114854ac911ec711d53a8d18b5fe8e51a3ea89473237f99aae8ac30824ac9f49d3f628b2d5666f5)
(br 89
(k 7 16 0xf544d37285290e69499a559bcc30de2f8ad7a9561ecab23c4591e6728a8f9163ca4e1ae84774a5860793d9ce23d57332ec938ee89929474ab1b5512fdad2281272468ee3c93a77235294dd1d1445f2b4ab2249f488de66a4c3c90a9b8e655965315223d576266f51e52728ac318a49d6f516668fa46aa545734dd4b13f54522ab5a46f8ea1f59)
(k 8 17 0x19a9bae6931ea49a8a66d0c10f337a99a334e622cc3b353354526968cd21c2be8d2b2afda68e62a66c32ecf75b44c4a90e47c58529516d34b334a2d1d1f4a6965f99a2ecad5b61a2662835a1cc51dca144ccd369ea3344899a18a8fa8f1d33676933d43d4cd47ce6408671e43ca444322ccd49d0c0b5314a1516fe468c6a31344d34a393b5188639a86b988d28d274ec52fa228d27a1ae65ad5928d3b998c547146bfa964cf169de0c60e3eb6b16a5a520be931291dca349d44c51b45f91a5656b51c7e8605fa2afc812d4b5ab2a3aae663da1e3a22c9f28dea266a59571d11d1d491478cf4715a8e98352c52d571dd091d49a521559998aad266b4c76b2055a357fc5ae73347cc556c8e8b6ae6ab58583c5d2e8e5f6191d31d615bc9f23b590b0abb45bfa6e8e93e4753727c77accce273f)))
(br 110
(k 8 17 0xc1a464aacdc42b2a295e9f548ea308f25c4af4acb89e54148d950f10fa296a9298a1d5c1494b531491b2a822e6c1c9539564bf98a47a4459d6c9527eba22c4364cc518bd4adb5d5667f234ed0f139c5817c93919878b5cf06b499b4b04fd1691654a927d7592a76b4a1e594cd9cd0ee33d159bda5a459655a5614e696a082f88b478b2a0a574b6197160d9537aae88b93a6f59336874716a629524f9994954527ea2ab4b53164657892a8f5909f45d16865754b314af95a1f29)
(k 7 15 0x6389b4cd5b21c5321e934491615a8522d2b17ca909340a45662a4792b44cc7947926912769b89ba06b69f92b94a2e46c50b366923489e4952847512aa3d64f50f64887b3c9422cc7b938ad7a848ad42f9663d87ba39e6b28147481254595094654ab28e92287d141e4adac9cebf84fd5ba59ee8e87a56256753d43cab45c52b5fcf29191ca58a4eb0c6d)))
(br 127
(k 8 15 0xbe5cd839da4b4749a468999ca309e8ba9344ca3b8a7214e7395637a4d41a3a44c2a6217d3713756c334592677569155448ac4cb192a6294f591234ed5b3d5150a2753ba864792330f3b53dc522b3089a77634e62aa391558ca951d51ac9753169e4395f234e5310579deaf130a314b91a267748b2a7ad445d48712245aeaa791cf49d94747b8850d2654a8ef51ab65d3b28cd6a3abd4b15e1a477224af54b16529f1474a69689aea39d471b527a1840d9427d3a48b9d6f0aa1cd2a3c92d154badc4ea66a9caf99b291b5275985bca748d45272a5471414ec5d47633a863cd454e50e8e9699b71145b494544ca354aa23c96621c33a9d4748d94919465799a2049b28c8951d5259ca58b2b)
(br 115
(k 7 12 0xc8cfd2b51c9dc842ccab12c9f2eca350d3390af4a088aa677d95c3ca2cdec63c90eaea8ec39295c54f29a94a8337ba843d945d1224f9168f15e4210f4151c50561beab2245272a6eb299f98b12244b14a32c69fa42a3ccd47289129b9661224fd8c2453e3aa2d8a1664fd8e663157d5553390861d8b83486568f058563555224f88ba3e2c438eeaca8f339fa757b23)
(k 8 16 0xa3d8c59aeea8912093d86969b99b4da3c7d130c3b26a5d84ab4dd578f8ee938c7916234b52258f1f43c8c48e8e93a76c88a315637ced4b1ec98961a18f6a2d1c52d5d58d514eec22fd87544b1867c3da68b23438516d621e47514ce264fcac514bfa38a2a34b59189517c894ed560bfc58b594d2c24d6a2d4de23ced3350c10a8f1b51a4585692a428da8d28d8e40c8c0ce712556ac2aaaa284296a7149e7613a4890a5317738a8e46ab438932e663c8d3327cc54de273f2ae94a6687a4ea3855ccb8be98d1d7b1f5f656030e55a8c852049322c9d2fa1e3e33af67e051c87459ec512a4b395c7c0f277a888ea8b5149cc521d1e0d6874ad3a0c51e4ab5469694afb2b296b19165fc757d4a4c595ab20d37d046d64ea488b27b2046f23a4769622eb25f9fa1e3e33af646c3)))))
(br 148
(br 127
(k 8 18 0x276a3a62af5c54f26ea195691ac73505f56a6e5598a9aacc27e5693aaea3a6e028d3e7f224671cd8b2b62ec70f0c5b0d454596a629528793e116a53150f5866e9cabb3f27ec0cdd2d49d355fd5756d415154b43c2b26bc594a171c5a6e8b1dcea5a942a295d5661e9a88b334a156818b71a5b2ebfab2b5e2d374fcf6464dd3d2a41259edc449514891651606b17c9b2267a6754a6b3928e1a98a93ac2297712acc532eaf1e67a9f16d515024dc91a6f8b09edc67ea5aaea2d7d16ada189d224c521c9b2c213d48d43d5c954b2863b94287ad2c4abb815b4b3afa2c9f14556e46a3ace60d45a1abe5717)
(k 8 14 0x16b31a58f6157251d50f4b4b51259a1f1f3141668d5696a62a5a5fa1f1d4d63ec348413ead8b4a2c794fd63958ae56b140d78b3152246a564e8a3e747f5c45657549561a3d4c616eb2b47af64663b9c4ae4a0a191c7d414750f0319196a87cacb31dd8a5852d4dd153142b2b69425f5698a247454553595b0ccd28cbf91a7ea092b2b5425a889668b317e5a95649a25478e98b255ea4e287715fc5dafe235692d686894d42f54152e869ea66b34544fd6a286c54f98650d5a2ba669b8cfdd4b55dc8c505691bc9f5998acf9368a86290247a1c316b6c391cadeb17))
(br 152
(k 8 17 0x12b062ce459a9a42ac95b5717b1f4f52743d4721e90a564e97e5582ab536390eaad44a74dd335f8a9275374549da6661a549992354c91256a2895ac4d472ac28e9198e4b06d6393a61a6f692252261a5aaa9523489f9164ea1ca9b4d4d7e2a4c327553aca6eb398e9da5621c7334a549da5699a2619e462445723c48a4ca9a9a256a21c5519c733345fa54ad01f48c7f43a25571f5ec7451d4f4ccbf2ed71a0aaa8fa56137c3a66a8c8d4159c093af8fec72bd712729d91afc24a5aa3ea3c8d12ab565558ebb4a0844b1d3b48d2b4d431e7aa3aa49a9128aab69592b639e61ee70aacd4f29c828a763a9dd8721c5c55fbba77354ad399e94f4dd7350c59c932b33f9da4e55a6eb3143286a8ced532ad3e1173b50d5b54d41accd62aff)
(k 8 17 0x564894cd2b31c151aea951548d7699957172048f9395083cad52d48d1d478e648c5c55203d20682aca24b2a66a94fc5c794adcec51479daaa9989f4ae464888f0aac552d5455a62c752589a3e0f2ab54c69456b2ad314a12862ed47a9854eb759505352cd220ab4aa44a11024e54745556ad61c953747408b4ad569abca4a6282452b55284acab4c527e7e3156191c4cbc9374f9152cc912a5235dbd62ebd12593ac29cab208f2ad39919692ecad2849b9bcecbf8b848d8ebf45d3b2ac2253791a56c58ebb4ff))))
(br 84
(br 130
(k 0 0 0x0)
(br 148
(br 94
(k 8 20 0x12125c8c97662a6290c8cf716993a562fcf720632b38bbd0d5b48d2b8b97c5f852d6a4fc8b156a32fe331f5049f8e2a0a32f78ea424954d3152b17e7ba963dec2c0c647ba466297651bd47b8bf24ca3664673de33278ba44cf0bf5c52d3163a504814b42fd2b1664ac598a96c74794850d49e2e7ba9451d7159d3bb1b344ccc52853152d3b8ca4a93a5686856a5a4c5274fcf725e3262c7495820d1c652452eb1a1b234863e8784ba3ac52b4a085a5618e994a12b696879592fc5f9434743e4725435331ee62a42f51612867ead87b98a7b18a3b9467b9a34ba044194248af2729ad771e50f3db0220491284cd4ba4e96584166b2a2a3a4fa8250a5e8667867a9a99a8a4ed654b0bfa298ab090233922209469f8f22753facd1e47190a55f8f266cae2ec3)
(br 115
(k 6 11 0x4091a98cfca32fc2c3439f9664ba6261afa40a8f61525651a48d99bdc5f9374fcb34c4936147598afa46ccc40cadca62c748e97651a7a5f8f2959614644d83acfd594ba9a44d0dca0b5b8c858b17)
(k 8 16 0x24a8d1a4d6834ac4e4d695c5c5698a1e5024684dd2695d2ca5822cd63c9a67a66c8c224f227a459a4d7438ba625184ecd33d08b34d2d2b28ccd8ca7c24d4727cb320e7a1266293f6387a6251a9445d264c6969fae2b4c95274b5415242ce3eafa8e989312beb399c64466962b67eb4c64ab4b6b2a9a4ea694b1772a5625abbace52a8c4f49d3d1573ca4eb3c3d21051d651da58810a1a2a8c91918584413ca06b251a83234764a878cd959235f428d43454ad5951a7ac0896284ae168923cab27528e116e24b88251c77475271e49f25e9695a04cd8cc5d8ac324e4fac66ea669893724f194b446662578ca3ea5a46ccdcacf)))
(br 144
(k 7 20 0x9f97645d239998f1d4f42bb130ce45a4e27a76e75bd5b464cf4091325a63a2e3cb9d3733d4ac54d51f26622d3f18a9b92244ade33a7e99afa5dc65539184fd4f1decac31948f55d3729cbb13396916a9c74c74d6268f91312255d2c9125cbf2ac834b4ad555128cc7c6949c4954a50a32bb474f523a11d378f73f48c4b39d5b23a89a0522285233d449e32919ea8ed85866388fe1d2556d4ac58baf4dd)
(br 94
(k 8 18 0x99bdd0f0a2a6f3331ca7899565da4e2ac81314bf12e5f8bf25d3a62b0c693363e738c344def1d33c0f73dccc974eca3b08276b33f33c559133dc7b9ec34862d8482a2a5ccf4ed0422c6b19e825581d54ba0a4d1f17e4b8f293d1d3aa11414eb14f51d49344cf7b0a8a1429d1dc3b9ee89b14f65191347ca3475593d4f702d476c2c54b99e8161912051534851b4dec52ec16a7b1beb28956c8f9867aaac3dd13629768133d2266c5c1e6b25f97645c62a6640976a3174e72fd2267a260971e63e812ac2c295ae2b1a04ab8f99f4b44c44ca5d857d39d1f40a1ac52fc7382852f1f5f93e33a4e35a2652cf53141c49f1d467b0b035944e2e86a758723)
(k 7 18 0xff30d1f33c10dac8104753c94523acd854d6051322699ab7454358ac38b89db142767a8d56ccf7f99b4126299a2e9fae26283d66226693a268ba8e40d853a1319f84a975668bccd275fc9755b943de8298ac25043dd43a5d857d409cec56199b1d)))))
(br 127
(k 0 0 0x0)
(br 140
(br 118
(k 7 15 0x24e87166d726c9196682b0c35d264153e247254552141586690ab9395e484b361a44939227ba2e2b9470b2349025f254b3619aeb5156479064996a51a524a946a0aca9296a9b9cb4b23d2948b0652d7f1a497274e549d156b92b10e518f649afd3b415312444889d24475b09ae5a92b4165293d2d86bd)
(br 94
(br 139
(k 8 15 0x4cd214fc4cc2c2b6d0565c5ad323a3d2cf713351e4690976499ee599333dd2951e969126652d3b2eea352d2f3348c91a2a4e516520594a4918ba75a2922bf47ca35a5519ca4e948a4a6745959292464bad345a3d2d3a12325c57195476114bcab02d0a7ea086794afb2712e09323604672452d25e974562b0ca5abeb5819d55caced772d4792763e93b5c94b3425946469220dfa115cc72469a9193f32a488cace67e3da8b7d5ad052f2a1ae69bade5d9234d2f2b9986bbaaa12c34976b7a8efa63c8c2a92226e6392cbba69454dc9d13aa5a44c7919af656283144b92262d444ba7673772ecd75545068a4891e4093a63c4797ea08de4faff7daacfe660f73f15d6b595ef13)
(k 6 15 0x4ac2636995862cac8d244a3126cab0f3f4392b53c912cd4522c834bd2ca289d5844125e2ab2a571348418643a4255d0d312f6b350cc390ac6a298e45a4e46cece58f8aeddd1549d3189c150f))
(k 5 14 0x52cd2a2ab7174c452ca3518ea9ea9240d162e87ca58a46a0a90966c3)))
(k 8 17 0x4ae4739052adb538ba62811cd6147c8fca44de761539b986a508b498a6d24aeca6a661c7d8b054d48d1396289883de248150c6930c5fd43adca67608b2eec2a4a942536165d2661db54f293755756f9d906252bca4cc3b6956a7d6cbca9240b56618e655b32a7cc6a71f829221eec2a4a25473dc936a4c331589139585474b54a9b9cb251152ed8e9aac2a5c9cb6856ae62b62b3ba49370c59bced2744a72d70ad244c548d4daa976349ee594246ad2454db2b14694ccf79c91f61d3315a91a4a6939513134a62ebd22e13ead5591e958a0ac2ad394c530d4f4c6d24ec9d91aa7d846ba627291a93a77371274ed5a9593e98aad1260d6b57d4153ce51375a48d52c7b8ba4e72986a0ced2ba4893c151712730e4682afab4b129dabea0a2f6d276afa8e4fa2ec54ae52ed))))))))))))
(br 114
(br 100
(br 137
(br 142
(br 140
(br 176
(br 152
(k 7 11 0x1565a95e2ff5761d4c52d51439525598f2a6c7afd8636ebf2be674702ff3ebfd4ea2ac8bf23d735fd394ce8ec784e51e2fe1cab5fcc0a56bfb1ebb84ad1f276d6159d5e4852744493b8b9cafeaf171475ed53aba6a4cd2d276962eac0af6cdb2a55f3b170caa1702bc8ab9225a94e5f2fcb9ced4ea35f)
(k 8 17 0x2a6a39294d497bba8ac09f251d8f51553244a8aae99ddcf935de4aba96a2899aaf395168ebf8c5ccc95d1c99a5696a9e9aaa4a7a668bce451d39bfa9e97bb8a2a7317264b510b5151d5317d4b8bb3ebda8aa4b0a9ab1f8b608a5cad337ca3ca38429224d2562eafa6a9bb1a0c239a729be7495d084bcb5475448ba8f3315767ea69993355e2f39bb9454cdf2a10abcdd4b32b0d5e53a66278be4b926bb9ce0cac315752d4522553458bf851ccb939d77af9562a489272abddc999ce5a8b52a4952149709e91618911ad7721c8f55ca155e4e9eb3))
(br 156
(k 8 18 0xabac73f28c5f414639a1ef3534de7e5796b1573796b1566ca9eeeb2d4d330ab8ca99ddefa2f2badccb9de67eb594ac3b3ea7aeb77a9a9717d0a84be8b314fbe94ec597eab39c4b9325398acf9666cd4eee5781b6fa61aac362ba86f60cc3d2b3b792aed0b62cfaea67f3aa5c5ee6cad4e7f5151453caf17d665fa2e22e4fd4fa9a66b6a6e731452797e1b44d54d5eab5094b4d5772aea7947534fce72d612b7d516af1747b0427eaba396d8b9479b94eb1843957795454b0bfab94655b0c61ef255cd9181ab94f51b9c5ea731)
(br 181
(k 8 13 0x10aafa073315f59855acd17317267cd2c7c8186afafa6557accbf3e523813e62e5eabe5594e4c90e579662a7770e25595224a3c3e62e5e9722495652afcafd0a842ad2b51d294f4e7a78d8d4c1573dbeb6294d3d754cca395653aea99afeee2fe8f57df351103bea8aa58a5a8a7328a9ba1c975081b556a726aa594a99c5d3d5f8992d445f42137c99b41aefa8513556a130d5e4d45a9854f54953d0f47214e70872c9223691242aac53e8a52d77516a2c58a8ddd4529f7d9ec5d1ec1)
(k 8 14 0x14727f172bca915f4dcab516f20a1accdc24ee7535d6f264c5f62e2e9bcf5499fb0f812be55af24793314f35cf52d2ceee2bf4560c51af65dd4c81a66a98baccd53548264c3316fb3318bbeaa65fa9e4cddd0aab9fd4430d6699a2e5f85f90e3d91757aad4219d49d4ce753ca5ccc99a8e26773a8b12a7a8ac5a7e204ab285515654719d2859342886a5dce7b1747b0494af252c85a9a6e2950329c4fd5f42aeaa5a5681ccd564dd7b2e50352c5f4a4af10a9fb1e9bb0ea5881de57f530a9a6e94e050a5d6975f6189eaea81860aa42da06afb02baa167eab17c33b79305815d55f9e99d6357760dad68cbfa8ca416d38aa4bb564274afbca174aaf9823044fcafb997ebbabf51c0d4e2f31))))
(br 98
(br 156
(k 7 15 0xa6a24975796d3b3e53f2acd913d564a7438224df4f55a2e6789ea2ed68729cab29717364cfc094f2653313257a667caaccf28b17c8a84e72762ad3b45e9ec5a3e6caa65269673d44b18aa389022768b917a9a26e68fa36678cf54d179e8a371cc462d4f54cde8d85595e856e5479ba2e67a6b21)
(k 8 16 0x14f3b2627c9525994ec3191a49f210b5f51d3b29cf990d3ce7296485155dd56989ce8f16acf027a9f9958650e045c91e264a755a9e73d46924fc8f2bc8b90ebb30aa3ab2a7c549fabec3ae657a2a9e91e859091b18bb6b1ac2a968d88dafb62850854384296b3f45d5653a3657a57894de635711730df2579668a8b34547323ce727481e449d84ca1556a1a48a7854ce254d1f23d3297b48c31574f545a7aad5339d1f59896d3d5347d3b39e2b4922e38be6a25153d524a29c78926e15735478a7a5d1545cdea2a6454e9e7c8de57857d3c8f51e2a8590dac30e36b9abe9fe04cf4b4e7a4956a5a6652c2b91eaba895f52d1b38cb933c67a6eb9a2e69149af91e9bac69da36a599e9525a5deae53ac6a5a66ab98a8a6342ad7f57a7e684ab2a6b5917494ee9f2d2664fd496453d4cf1a25473194ab42d7e434d))
(br 84
(br 152
(k 8 15 0x2344a91a0e63ea72a587d3053f256ae493dcec254cf48b2a2accf3ead44a51e0499bebe57d86765fa369b8bf1695797e9fd1c509665fa7f5f5585b4bf4aed2afa77475359f331025a8d94f63617e854cd6940cb59491f1dc2aebe9f9bc1ec972ba7e4593abf4a97baba3e5fca5394fd8946c4b922ab63c57a36558ee9f97f3b276053ceec36914f572492e4296a48d7cfac309597ebbadb51a984ef1a4d16abd97c95a9a66aba76bb95751b09b210db6d655317e546a62fe5357017cfa4acf6ae275390d6ddeaf3db6af294a6abd855d1f4797e95204a111eaba7630453409f6a361b4951173a8ca49d62c276a60a2c7afd932f2b4cf6535713d5ed53ab852922711cca72ac52926538e648a547da8d86bf17)
(k 8 13 0x285353d49b9ea616c26aaa75711b7aaa69d9568b85ed85372ad4286a8c86ada7aa6ea89694dd8533ec33317cc353e96bca3624cc34a84c9f4b4b7a1f4b3abd8579afa7212e4f2cca79395854db397e8bd457b7a8a6cce1b293641f56a5aa5cb31ed2e30d669538956839292ac5998659a3ec323ca29fa56a2868f50c34aa8c7d2ad0d60855a36972ccc3bd4691566185d5397e9524d0d489b209ea9d22608d24a91e930fa60aacd933d4349))
(br 154
(br 152
(k 7 16 0x5851f305895d51b1aa55a3681ad4c32a28fc5c61e42a4a369f91b61cdc2db3b21d47c39874b18139976a5a7a242b4adb478b91a52d5122d17214399864850a5a98c8d44852d4ed521517304c094e8da6e61a77815b57b90aeaaca7a5ec558e69090a55a8d84fa302b4de5752d48952d634fcc145c47d3b304856050271842a04e3ced44e35f)
(k 8 16 0x81182182732cc97a8e4d812ed6527507182b4be4a98d69566522e5598fa39f49d5b6d3391690fb614e4d92d48f91e9c9c6a23228535438d85224e5695153746d612fc2c35fa8a369ca8a584bf47c8d5ad39b49f58241d394ac8f47c9dabe4391e8f8ab4ed1b25ea69da0f5f23d1fc395ea72be30676a98a5e45155151f499b22fcd911253d7c852751555dacbdac2a8a726ca8a839514553952d8d514f941d574f50d243062aa8abea596a53d5f9092145d1b059e4d3f57e42bca928da140c1bdad36b41e934b3e8c10a8ceef6b4a8e8dd251728e3e53f265699b85a78393afc85421276b4ccc352c236b5da71e8fa9ea88c7a9f6b41e96586bf4945ce33d0c1586d2bbaa2598a8d85792ce72f5))
(br 70
(k 8 16 0x3d48daae94a7ea699e6196b46c9155ccf30d822ecb30b3c6a2461274a12150d90d241bd4e48aee3999e42a66a59174353338ca7274c2a42892569a30a9d4a5331424ea142fc898baeeaf31093a99869f94509db05893ea24e330cb5388e6519421427d6093296a2a61a56d69c8894550317ec0a97391cc618afb2248a052b8baf34d2e65fabe42a9b2938e624e48f2fcb5254b37ad44a69394dd5f5468e1833738d4d4fd511f5399d98622e42a3ca5d34c130c731334397e61cdce3989ea4e4c13652168e1b6d)
(br 176
(k 8 16 0x8f2fca5534534abcc73ab69cea7aee02ff3b538b987315270e2cb775348b9864ec855fc5c8b4ccc31bd27314aa8b2d3e45f8b6b98f643a7629f4747c3dad73b14f5ca628fb0c21cbe50a7a11f989b49149c5d2e7397f53c9d8bf1bd978bae6bb30c2932b4c68e9ea3e17cb95dc951ce769739f27692622bc98966ccace57d1efe17f61d4d7b14961a9a9d9f36b61d178f93b594f9a7d2cbb8cea7aa5ae5450cb3b51ed217297224a55dcb3304a4a565214e7d59d1f7c819d4292e578be4c438de3daec30e7a1cca7244e33e97cbd8e65d97e306bb29c738b88117c7d2453d2e47312a9ea96bfa9a4e635f)
(k 8 16 0x524b4a2a819659ca7aa5855d398ba7abca069b3113f4ee9345131afa76a59864ec53a9f3d22d6d4cca345ed69cb8cf50afdad2a57cbf7a810a956762f5f6548b88baca85afa668aa075798ca49e8fa454f9a7afe5089752d155fa72578fa9ea3ea696645e658b54cb5169a6b12a5a73172bcd216b3b2d69314698aaea5c5d3939c2bcda45c992d494dad394b94c5aa92525293e69ea39ce061cba5ca3618f925e2e10b153e4b3498f73a28f151765aa3e57a2b313d447cbf57c893e6936b03eddeaea5a7a73ce70e5368ab9)))))))
(br 124
(br 140
(k 7 19 0xa9a9d3f0b0ad745959d22ee63172d4a3abe16b354dd3179a7e131a8b1690d1d7554d3f3155f4cc60aaeafa67458ba34244a13162e5ad532d6abc5d452d4a95952122c5a9bd1e28b175fa97474fe56afa3622c872fe6e57d4715faac5e66bd30c9985f21d8619d549773148417cee2677314aab47a162e4853728aa8d7c90a6ebf1475149754e2e54a964994a9aa3ed73d)
(br 154
(k 7 17 0x4855f4b9465da966c8f29098a5acc451304459e66095f53956a11863997e5d94e389529989898ab0a4225ca355a2410290a252eb5369834d0a96294a2c33b294a94c52122c60a1d433d1313a4c152a6662853aecc143a344b8e653874aad6129ca5284c1be9525ed69514b531461af254cc4539566296a60c86da5455f22c97285212a255a4299d854b41e7a7d)
(k 8 16 0x14f1551d5f45c539460db4dafa973116d9d9e60f39fa6ea8d564299abe57c1234da9b0ea74cca12d47d29a38abe43a2f6d3ce628d2ac244bd0ab50ce6aa30c91284bd2ac99a9a2dab0da4975ce2ea3ce67aaf88504590a4b9475f9e91e499c4ab2af5f5553915d172ac8fb6a969999d4cc910ababd7d4b9ea367d98aa45353d57ca15589baf516398f25d82fabf17518a14853f1c5174c42248520448481379f556549473957c484de30a2a121a7aad0e3d8e2458be399524853108998a7e268ea3dad4712a5874d4b82d5313ea66ab22c04296e72b5a66ab254fa50c5d1ec5)))
(br 148
(br 70
(k 8 15 0x304a554455448923e8a5454c3534b32118229b5330e4214b60aa35329a61c851349244539164c91e305664e9752748f5aa9a532cca555448a2f7150c7d242529225a8fac157ba4274ca5f94a3b96a8ba5674c346797e5ea2aa6952598892148a9c49720499ce6a214f5997cbf1ec9733d22f511e7a92274985a8b26abcb438e75753a49d52861d7ce725ac6aeaa29cfa115f53e5aabaeb53598f5294a998674afa5eaeb512747495e4e8de6c4b33a5512fd752bea6918a83a4b3c69c49519445f368f10e799865fe846168aaaa2a48d4d83190b8acb578c9d2a6a1a14761c64e95350dd085fb0d17434b557d19a985d42062e6190f9d8c96489454e94ea3f310de28d9ed1)
(br 133
(k 6 11 0xa52cd19454529661f6be8a97c538e65190a549768a9bc8aad24491952a1561204992265a167199e8faaf0facf)
(br 97
(br 78
(k 6 11 0x205612947b1f53122c6717c874d4852ad122fc5f21caf4d62a632a4ab94e5c8ca3d912409228a8408ea44abd3d2e4950d419d0205942c5d613aafe6319)
(k 8 16 0xa8abe3aace38ae53129e2955ee93d4a90c18ca4239c9729ca5232a79bc5294e32afcafa18638f95f2d545304af989433a95e2fa4eabb02988af17ca7d5d1b60c64b347c4ec5f49c9531c849b3d0812e5ea74a3e454e942a425348c9d29747d214552a23eb9255675e4355285aba4a524e26632a6ae4465665ca9a7a90a2153d2454a710ee3c8ea40842c64e90918c952b8c54de454a724c632057e8fa4295168d894a57c6455d7e2fddc52d45818ca423d5662462a852aa7ad3457ba452a32224a915f8ca5c7b038a957e2f91c6b3a4b31d2afa98952a51913352d578ca949395238acc9e3a53d4d4a91c4b98fd849b2d15e3a4f59a83a55ec15de4e4d4b0bd4e949e5a16929d353272731c84a99ea627d))
(br 115
(k 7 16 0x2a44b8466af1550d7a42a5abca1b712cd4d05a6734f45c4f09eb54b99e25cb54cd6761152a19025a92e4cc7b206c29c840d3d331c57a1728ba5475214bf57c5fccc89a6d44538b32a4b52647d25d431665fd865b156151b5d5431f4b91ecb54cc4bacd172257a0e22eaf21a8cb452a44d2a22695295a6a1a91)
(br 169
(k 8 16 0x44a5632a6e3eba4bd02f99eaf379314357e33e6e436bf4d24d691125fcb47d4c517435614f55f38d0c0a72d531749369a3e8b0a2ae99697a9eabeb4cd42ab738aa6229255c557aaf848c55619685564248a547145c11721a797e50e2ea296abcae42750247c894bba531a69614e54d4c5174561b272624ad1586aa4bb9223cc7b8aa8a45e6255561236abddd51594b5a2ea2ac68daa385146ab8932acbf48c557a302c8a448145c53e36ab85990a8bd5d815c51b53d237716ba58184993aae6bca3eeea78c0d5ca32d46754a2f68b4bd0b046090a2b3578bcc67a2e2a8dbd6145d5f1493a522b885569e932ad1755ec232b6b45ea3770ab33f8148aae50ea259549a7c565b19)
(k 8 15 0x47a1cbf4cc2e5322f49d8c90eab4c47d1614ae665fb3cf315614b3654b2d4c415331aba4f3d50c263579ea9e9aa66a5a763274c5c1024ea628ac65214ed563e8318aa91484711f53179927678b32c2a6d3d791192f6a29a8fa90dac2aa8a90bcd31266cf2bd942752d7494a868fa98a322a27149d0d525354c5195795f10db4a32aba8a1f50d48a649aadebb8c15864e869522bd3d55d7557e32b5bc92750ca91c50d22a48c645f67a8695218c93c351f2bd32a894e11e32b04992cd150bd4c95e4ea2b478ce6c2ae9286ac29e97e23cbf122b5478e643afe4e9325faae328fdded616719535311f53b29295a9a5997ecf0b32755650d6186a72a6dde667b))))))
(br 133
(k 8 15 0xb32d4a32428c91916ce74d507a7a6e18950cb3909d35f187379f9dc938c3204911ace93d4b326a5de325fa78b8cdd210da35926408f6528e62faa7199fa9c1ceb930ca157cbb49896ae4ee48a94651cc4b54f5c8cab89cf152048d41d4626ebe98652cfd21354399ab153d54e6f09d5d8815196acf06fb49464e935274968dea1cdc428f65a4cae2939439ba6b510de5ca6a4e9460df2d42ce50d8aabe2248aae4d52649d436424dc9d286358e2b6a1410b3d5c8ca2bacd3507313a91b88a99cc9127ab91949ea6eb8a75331520632af)
(br 139
(br 140
(br 159
(k 8 15 0x55cab8d5b164ed5cd99cdf455a8a266909bc892d49caad7a55d81303575196ab8abe4bae56d139ab92157efaa2aad6f9ee2450e429885f2c258642438a79cdf4a16257db0961908ded098a0da62df672bd5b6aa10a60d5d7b2be216af895c4afae6b89892beabadb7d42adf2114eb9df5555fd8b5d5c59085291e43982c09777dabce54b9e84f6aeb0a3c812c2733144f6aeb08ce5b5308725d39aa83793aa5cd6de98aa296981674486fb394c52d545575b6a617e4bd64c0a6299a075f1476264298a0757a2a34a2a629aada14ba9a042feaeb91313146babaae7ab0829c77559315f8bf57514539464b922559721fd865a112a72c2a2a6a872c24094e254ea97135408931aca714e9790820d85399897d3ac3)
(br 152
(k 7 13 0x1454d4245592acafaba6b3d25a157572455f0c9a3c5fabdbe7aa8a6b772e6b0a72a3ae35750d454d56d272a2a757e50d6149d45546bec3177ab935a2aa2aca34a2ade9caa216fab9b3715455f5165a4e55f5fd6d564bf8852fcaf5bf12afd5e7b53)
(k 8 14 0xa1a5655ac2a9adeafc9cb7cd4586861b55170e9e6191a4f48da99b24ece45bcb9a58bddbcab6656d1b3391b2bdd869e57c6067a74dedb1584d9a9cb499ada9ea422a72d4f4578bec339ee239c61933515434f539309d35111a74a442fd2d619d321be8b514e4ea57571ccd91229c8e250aa29a97c4f54f57d435ca669a8594cd35285566f143b889aa677950ec24cd3950ea225c6329c8d0fd42bf99a72beaa6468b673a5a2af394ad332ae99cf56139ee6b797b2d5b15852d4e49cd452e8fbba94a2850913554d4af28a8fbe9d2514e74d4a99ceafa6aa89a1a297ca1a6648a429c9614cd392a638913a1a28e75166a8f5e8811ccbf177bea435324545143a29569cb0e7ac1)))
(br 122
(k 0 0 0x0)
(br 165
(k 0 0 0x0)
(br 144
(br 70
(k 8 16 0x5545b65aa3a6a18a6509734b0e60a247761531aa85b5734497c8b1debeced354f61412ee93167ec294a2247798a6b554edbcbf1515c66252a765fa9e12d448ca93a72e915f55cbf5b5121024ea5c851cd6db9b3b3153e9a15f4d51d6930460994352c6d35594e58a50d3cbf1713067e8f88fa5a9cf24c55ed4349c7494f8da6a26ab53062cc54fa68e6b594d27f850c5a6adac1a8731afa72be8c1182c6e154f4c6ab45)
(k 8 13 0x15f14531cf57350ce92be57e7ec3a6232f4d4e6d21619897ac696f62d5f5cc4e9d36157c5525d137d9f89f94e5be638da6d564e9686f57d574e52d21c9ccc4b98970be53ae7712aeaa08b5cada9ea6355116a895e2fd7caf4d62d4c042a8d7e9d29cb9aaabe224554b498aaa74b16b3a9eab10a9ca75459a96d275af2fd6753d3d5ccb086d1563b97e639f95ed09d22e4a759c4d2bce915e89a6d564e27a44957574e44f6ae55eaa9aa7296cfc5794e449312444ba4e429475f4e88905927a5d72041b3d3caf55d358ac3))
(k 5 9 0x24f531535fac29ed0c8d5349eb736954946b0a4e15246af2b0a7b69bbce4c5)))))
(br 121
(k 8 16 0x23d1f5ca5a2448d2e55e23457a3f2d2e49d4344ea1b794c823c55a98f655a2477538ab49c8d618ab8da5c93a1bd1b6f256a3a5a93a6a619577d2eb275a5429ca86489569a98353a7c55452d433ea62bd8622461d84b5454097215865aea512b2ade54c2d6d2a6cb53f29a3ea629fd453927f65b09566a1895a9ec2389d57945afa6e98a7f5329a9fae6b6b0e4e5345a9325391f6f4d4c313a9a8ca39a5a98a7f554b4c1254651cf522ab6f4b57f1f656102af986974fee7531865a9664c51e60a7f374351b2108d5b537515324ad375b5455a986484c14c53928ea7957155166a4545debe8a97d854c4459424ca9e156abcb48d8a96a6f177958b396a6e9aa9e9ca425b52d4d62a98a3c14f3952d4730d4f8aa8a9a98298931b69154c55f1bcab30c812d54f96abea719)
(k 7 19 0x96a845597b4fd9d9dcc42a6afaad479e82293a2fcc6ab50c8495a4e9c86f2fca2a6e9997e9c94a8d2e453cbf18d5337862a3c894c96f5851ea2a6e8da453925c71204bf45af6328696a45429eb09c4612065aa299f3957d339d96911bc3ae2a2d84a7d3425ca93e94d46d4ec125a8d85c51f2d14e999831bbba8b1929a4490260ad262a8a2055199ce66ae7)))))))
(br 134
(br 122
(k 6 11 0x22e45a8c9dc5d4158c4ba1845ce34349cb0a831952aed0b25e45accc514662a5685976498c598b313454908bddd3ba99a329a189dd84a1a5ea6ca44f5b52b287313464eb5)
(br 87
(br 142
(k 7 13 0x1f6f3614c5570774f58298cdd2145cb093d9bd4ca3abac63bae690a734126e90a8a938aeab2989763066e41d5c2cec260a2e51d163231561486832b0b09853a4e54260a420fa38aa4a149c38943194854a1c77ab9c6437916a964d3949d5f161b9a5eabced2194ccd03)
(br 157
(k 8 18 0x9d0cc7348496adf4328d5d4e5571bc4f4cd154ae82992423ba662e9468aa4eceaea38881275331de72834dc29b0e688b5345463982cd4d2b504d122caea6290a564ad7b2eca5a092b68a0cbe1418aa2d2154cb54acd19ba6652573071a0a66aeb6f8d58d2b0a1d065a95b6e39d84ef2f146b6b1297aee68ae65855727577aa8a559c8d9890b2645094662aac3696a97039d9d2ba99392648142d463b92ba1a666f0b7125425a91652896329466293a4e4a31cd33454718586528a5a9472b1dd1a83a0c5c24e8a9a3734c6ba90a8257e6614a46a0c4322aa34ceae4cd779c92b25652b453111a5a93a52a5e2947f5c5322947d2646560d068616a81274a514a4b9f4a1cb499a4251aaea1a5f5f14aa1a5685897a669920d2b3e8cb41b0ca422cfea288d56c71a088aa85295e49d296564b666f3)
(k 8 17 0x4e9164ccad2d484316ba0b7b99e72ba0a672f266b6ac21472b4ceaa6282a6999bd6e1bc631dc836292f2ba08a9a672b62c1437756561c4d0e33174dca995795abe465439988ad74b54847d2528ca86d1973a0cae5e1bd6168c9d2ac812e6c1a8aa6a825daf68325c272bbc65ab70c5b2a4b72fd4c9c8b722ccc28c8bab92ec4ae2acabaa0a666f12c8325e322aea086f3192f3d2342348125cde625774bd072b08bc492e77b4d0e2f3140d0b0a9d851950d77999531ec8b2e65aa8b5d4ce5e959390836254525d2b65e3294a63432c3338ba064f5394de1727)))
(br 82
(br 147
(k 7 13 0x94a768d4744868699a772f3445f9294c4bf344878d5353913d8ba6697a5a68a525a92b989174ad395152947460942459434797f338cddc94a369793322a90aca94d0d1b8c964a11c4b34cc8ce245f97a9a4cd198ea162e74548445ccca2a425aacc2f4ed672fe66b1ebd5342c9e2329dcccbf45d2d50d0bb69534cca290f1d4ed2142e5761)
(br 157
(k 7 12 0x4ac992d5170999e8e61b4b53ba574117660a82999e639aec97675390715da7283184ced0cf3958a094230a6717485293cd7e8d0611c6c24cd432ae95d865228cb52c22aeb0c76675f4ad2d45e624bc3884c984b2b53b92a931cc469163c8259bc6b2652a3a82d12473474e2a30de5186f24d5f22e7a39851a557e4f6e637a4d8756c10495b08d237aacbf3bcce82a91530b)
(k 8 13 0x117959849d1bd5f2429791ab2d0c12b9caaf415ad438bc642336122d9d95a9aaf822d19b0982a95366611a8b1dc3711a234a995a87412864184b90e479c4ea4694d45ad65e534d0a66a68bbe858b2ef33bdaa4aba722c29c9d4a122e671928246a52a6aba22a5f2d4972ec389cd065657154cbf584b8a5319c5d0e2f311395f8b23094125e568d8abccc2bf6199a2ebcce55915d626569b87d312c686f49a6f6722e67310bf2f8e6b1de49d134de3eb02458e73d8d89311e1bc711b8e7770d25eecf6399d05521434554c585525d90e5093260965254a11349d4c6bb57098e94989835dab94255ef2b6946459bd5d2755b9c95d514a12f24ece6c3338cc750b)))
(br 121
(k 0 0 0x0)
(br 133
(k 0 0 0x0)
(br 142
(k 8 15 0x131305274842892f615aa546128c2ee822894157c9728cbbb09829908b3291a5b92e6098aa1081bb44aa2c93a66ae942995b94659206998591347f31546498a098290a664ba06990a238a366092e955a8c5509bcb997e9e97749d3b605379ca5655d3d11baea7b491735b6669da2f394ad822a53346d393bc574c13bd0313dc48a2a99df399993d5ecef8d8abcfd470c1abe8c51266b1acb8995da4aba3631a7a9f89da735746e675f98931515294e49cccc9c9394a666a91295a8c2ad293aa698ca4a199a9231d7ec20afe366f532dcef24c626ba9eb4a4c9df3399aae9fafea99decbac6ada6f394ac958ae88f5493666a4d8445a664b966479615cd3b5dc99cac6f2673dc48c0a73734ac27b9755d33b99976055395ddd6e58c63561b9ced771941daf93977c6e827d)
(k 6 12 0xae9b9765bae69d91b29284c1b9ab676a7299a6230531604ed5ae32116a12d5214c71a116b312e45a844cd6e22d66992669d919b691e08499304cab5b0cbc5b88b1f499adc5397a6e769652b)))))))
(br 138
(br 97
(br 143
(k 7 14 0x2157258e7f4d4a94a44a7697048cf5194a96d62aa44b89eadcc55c8ca5794e96bcc8d2752f14355642041ea676a5b16824e6620b74ad0d2d2253b719d228c4ed3128d0ec513aa8a429890653cbf38d2eb75cc5c4f539524a3a0a624c4b5d05725ac5ae4f4156d632e52f305319b818b69d3a7f4126f315444f6829892e5fa72b4aa212637a44615bae4c1a5891295c71d)
(br 140
(k 8 16 0x4895154d9f7997e4e8bfc6af696aa64e9fcaf0654695e01ae96eb774ea44c1a1ca52127a4c57549d634b5512a6b1a62245414ed0e529ccdce712d7c957cdac6a3e8d7b25c66eba96d4ce709d1bd2d39eaea3afc969834f2ce529ec6c0fe9d9fa362395e3ba8e378ba08559cdcb94a42bcb6498549727f41a6e9da7a5b0b0ab79a168da860c59835953d5d55bcca34de7a9494352c8b0e994decb910a5494aa5984a31815583a50a832bd6b2665262a44d1968a1a827483faaeb328d5329419506a9d658214b4fcc5d0f1a74aa665488490924895e8304941d74b754e632939d1a9087f2bca592251ab25642ccc492a98ced955d5653262d5514bbab3b3154d5942ca4c54853b2f)
(k 8 15 0x4ed832fcc145d6d272a1cf51d08ea48ca448b217f3ba1a3a9a8a6a5c4baa48b62cdc719572d9ea5260aaa4a4e32e5352ae9e90852a9e5595e11a7315cab5fd4d354a66229d4f1954b08da1ca53d2e412da8afa7f5ce7aab97a924840ca914847f4689196ca53d14a43922214574b932b993ba4b49514c652629319b982262a8898d4652bda832f06515253aa72f2954da8adb379d89c853adc8baa71251cc5371857b8dbd4d1)))
(br 122
(k 8 15 0x42d2f4c4a314d93a568ca96c6a621679f6346267a51aa2b2abb3197898cbd4145c5fe5b0b4654f539a2a7ad2ae90ea6a2e21d4b22c4b22f7758eaf2b28d1f53116ae8c24ca32122732335d5444c5164c8959cc8354d1f4f549a229a634653110c3fa16c6a628c9cd415388f4c5473717b9da828b9172facea625463a3f932a995937858aad2c2976548ae29d946bd92b58d4ba8d3c52d7b4197885d3d7959d2b9c845d4fc8ded5349d515069b2924e23ca9292bcb04713152f4c8aa8c523e929ba3297a455d11d9ca929db044bda339886518c73bc4a3294abb31538146851a4759e8a92458aae94a93cc54b8b896aa57d574a529da31b)
(br 92
(br 139
(k 8 18 0x6b0e68e922b7282c5242a08b797d0c97a424bcaf574b725e4e3e5392dcc552d219eba4d12d2bca96b68a5adeb296a768e98a2b27cba4714752d5b4c517362ad2b6b224b96e323434bcc54b6b3395093968a4e15f69276accf54f2d29d9f22ba9e93af55d2172d24e859f25654752d2da79435cd39614a131455cbfbe9f3559d9b494c76a32b0a1cf55d556d296a72536421439cad37d575954b55ba8a9604cda67aaad0d5ba09435758954428ea2b48c25ba9a389235552c5f6865469a718bdafce3aa94d38cb754d5d187b4d0e7b419d862946bdab741071b490aa0a969caaf518ec7c74a725b9532377328c8a4896ea9cf53f4e551c4a52ae84ed4d2f16da9b161b4af2549d5baa38957529b4812e559464ae26a69394b2b96842b132b0e369675398ea8331)
(br 104
(k 5 12 0x17d95a42979329b919655374ea82c6a0e9ed3c50d39485295265635a7b3b)
(br 76
(k 7 15 0xa8ab2bd6146567575594a1ab25ed44c2d063290ca53d1b453ea225f6954e7ac0a52ae93a90bcc545422cada14b356933b03fa4d5b2546f2de7662d052f8fa36908146953147119485b596e6aa7aa5d242d7a3b4b7242c86571d)
(br 69
(k 8 14 0x25531282214715ba5a49ca0d3d31a9c64a7be529486febca623792d4de9ea5a3e71851ced473290aa592b2b38ca549d1b498b34ed531312154ba989559cad6f1d12e938fe38c719c494a7698d0c98b15755765250a82b6a7a36a63193792b4c4aaa3a52c6f25e33294f56e4ad3b4dd1d47d6e96a7a9bae67198a938718cd3ca8ad20e31d98a9b5d2629dd050f2f24e98a42484f947c5cefaca9f2a6d3cda262c54851f50c972429dadd3af3)
(k 8 13 0x1563faf42f52228751146bd38c653129ab2bcc36a5a5e88f9d29ea86c8add220aba6d55734de421c53714b2fa8be4d523e9c92b38c71cbce2839314e53752ce329a9caac96cbd8a4ad2f41d4748531098da6568390b5325e8db8d6f1d0b725d22528508b31d8398a29eadadd2f50d2723a0ff1d49a5ea1a433b5563e94a322872f4b53747c28c82488e23ad35194a5313545bad6a997e9cace5babb3b60e3e9bc74df41)))))
(br 87
(br 152
(k 7 13 0x79d4e5e798ef2f46a3b295bd1f4dcd523e9da87410874ecaebcea6a0ade23471545694749194a2c9d0aba7353256871be3a94a86252b8a82d1a867b3549da564eee662b0e4ec49cbb5d61ea6879792d53c9d574abca5e6a70e6b9824557418714d5472bb792b94a862b655ed571189959d29ca43554a5430c48e650e529c9c4a1958da9c49146e24a55c4ab2ddd369a9a8317)
(k 8 17 0xa9ca4d5504ab45c4b51ef308ca5eae8fe8bbcd1e2871945e5255a6e839a38d25329448cb434ad3d7496b8c956a0a3e859aa9bc8418d4b4b354ed64ae862cd4b4b54397c66529e98a4e44e92eaed0d5102ac9daaa873e4bcad298b93745cd526ea3ad2a1aa6a4a0f5d4f49493283a6e2d24892cea509550a594a6e50c650731a76162745093a16e62a8753276d25b1995085f65697a84715c51fb48c2ab9b44c88526652349424e9fc5f8b6a59564694b47d274e83fa748d536529179d3c4e429e92d5485421471f2ad8a14625273379aa252733553d0b2aaa750664d571aaa31ce6f2b688909cc912969d74cec4e88f47cb39584d6d6196a66a93b2b4e51f4ed4230521544ab45c1ab3b8fa8eb993b2ad2f51d1795a867a4ed4d4bd5d45c4ea6f41544242b9daca7a49215752f5366e8bafb2b62a531d))
(br 82
(k 8 18 0x2a5411c683a3695a72a1225210f32863283a3e68941344da60aa24a4e92ea4193211eb379a83194889ebcd174a4d52ad3734643271821f3811f294abb5195a8238e3e1c69bd0d27544ab5083794e1bca738b12f9484891c68fa36979aa38a867a55c39a576949d4b749a33b23e8c841ca51d8da869d847637534ecc0b3a54aa227c66ba16994aa72b8ea7a6acbd430da4698249956f3a7ada273534dc466ba48b1a46a3a2bb752452b2909d9791a9da568f91ef34592926aab0354e31da8855b1260a7b535d4939aced434648c9192aa864a51a9d91d46543354e32f2da468bf4ea52ba956f35388d91aa9a52ceaba2f35146c94aa3752756d8ecac5c6a6e90b6a371d4e6572d272748f3b8aa28d97b49e53555062f31)
(br 72
(br 152
(k 8 17 0x59bcd1b0b74ea9241a3b294dc5ed2923c894d4c54dc44a146b1245d0e86a5b92aab8ea32a19e66f1074bc8ea5b1b50d3b3798b41129b1a868c93d12b46d6e55a7e60c75431d5714a6a64a42a70747f023567e94c74c550e766047923d5550cb312b8e9aa9bd3d195065e13b4f4b51f2fc8d4a4ab79a9c558369167a46d1a285352253a9484ea6ac4912544b794cae3a02ee4597c6f1294caeaa0ab316562b6a72add3530b7317131b96a8317)
(k 8 16 0x2846351e96aaa62d75675515565e2a74f13a5ea92a9d063615149e2c97aa64bacc8f2fc9d29c60541a9ade87294acaaa42a0a524ea7b0b11914c9720c650fe8d4ca7a12f4c8f68f599825084ecbd4d485674ed3547d4923c7325e5ac6afaa691a4ea868fd4d3d53bcc4a4c174aab1706fa796614d95a0eab538658391ba797a9d9bc54d3b275aaa73048b38c6aa6e47e822764eb54c1539176b50810ea13f9124e9565988f11f792cd4f2b47d2a4c92b52ce31c683d3c5b95338d6b55a8d4b305895cd1b484f99da5ea716e90c5c9913a26e6aaa73b25d898f91e59d067a4bd176249d8b74ca9eb9a6f6b29d4d4eea653e364dd4d90afa8bcad8b1d))
(k 8 14 0x45cf32f4ab232a09aaa752c974d5372ccab504d598aa26d0a72665245a3e5985ba9f2979a567f09d14e4ca2f534a5e69da9ea0c84b59ab2b47cc1a8a6e71a422a26094b59af32b1c71f4a89922d4723c3291e6093a6aa7e4dd1b2ace33049da7cac9b98271c7d4213b1f4851b2ad370d5a8a6ebca7290a24e323ea79f29c8b727535b493954569a58a5c7caba0a867a0ab9bd3d1709da4aa22928590a2f2b5044de7238ea24ed89576831f6280dcab31573306a69aa532b315466aa36499824492a1123fcad5630495315426f1534bae63f9264e9468fa6e50a2c9da3e9ba96a0ae6354a10b9da54b959aa714e4c1a9a9e631d)))))))
(br 139
(br 122
(br 152
(k 8 15 0x99a9c7d091b0933a68468de2bafc894bd464b48d50d4d4f552266a8aa53f4657f57d4f532869991646aaaae98249aa44291a54912a32deaf93b9791aa7a9a3a25c8b11d4f58296a8c5a92251a6649a8625c913eaa44b55154aea9faba62a6a2a5193155f99a9ec28126625cb549d5da18a68fa9ea834329dbbb0853d1639dfd2f2d242aae5494f51d0d33a9ade8f054ac31d536669e8c329ab51f4bf27aaba4e99aa2a6aa6872924e0912fd7d274ac8f4baae5d8de29aaaabf354b4246f29791e44a342247548a57275293560c5353d5757f4351899986c50c3d1abec98c327cd54e124b54b51d4a42449a628ea2b96a10b792d45a245332d6534d18f535534bd27478c54cd4e2fc6717ca705f4ed4d1d7129aa2c17eee8fabcf5531b)
(k 8 17 0x14b2d29a54e4e8585a94ec354d4d4ad336294dc3ab6aeaaeb494699d853f8e982aaa86267615152b216a32ec85216a59ad04a2a5a9aa82545415845547542952bc916488855858b54d1ea5514ae952a294e8e98b5cd1ec1999575149712e5c976a293229e6f54c9951af452840d4475225464788f25cbb2257b5da1c651b10ba796a8c84bd1941aa4b92f68617648a9caa89530c63a6ad48528d122aa618a94d5451529ab0c9f4b2a297a6b2b464a329abbad29ea828ca8ab89063ed0c8d42d2f29))
(br 140
(br 152
(br 169
(br 142
(k 7 17 0x5b4b6d458561cc15ec17d52c09768184b5fd8517caeb4a2fde42945faeaa2ac84bb6ec5814298215f7967cbb615035b5772e53dced5ca7b063997e62d5f3be67390a75b4abcbf02c0e4d8757b4eb9b06bf8e6d98c1cbd7f5ccaf29cb521ce320702bfae65fcfcaea2a0a722a36d17fc9aeecfb0ebde157965460d7f5d99a9f61)
(br 150
(k 7 14 0x4baaca7618ab224c52feafa3ea7a4ea748989234c557bcc2db9d2155d7c95ebb9d213fc5afe854195eb9b16409739d61d83ac99db892b34a9e847e4edab89da850f4bbc4d5cb8ce457852926b24a8e250922048e4ca93aae2ae9db3353d51498b9245a1314af3b4606569c95ca530d512f85f25ca79893b4c540e66912948b61)
(br 158
(k 7 15 0x10a3131f3bc960a98fe74bb1225cb1290aba5ba15c6c0d5caf53ccfaf6ab95ea2aa2102af5045497757242bde25855e551515572a4ba91378d2a42716a291062f3b7f66c91479862eeaee755f2457e5dd7b57d5d0b4314e5c55e439725290a76ce44285f4cc854bd5748a72245334855e4cd3930245914999563992e6093b5d53d4af3)
(k 8 17 0x55cafade8fe244ae4e9c9da9fa8b55189a2b26a8a5eb09272bddb6d1d222972675332e5854e49c893613a9123a485528429821cd452d4bec33e450d57364853a5824ea7244879aaf2922499d453938a9474a3e15794aa2712849704d23cc6c12276255e5e9c9434e4b7b3a94d5cbeaf468566e66ce958b605712f6b8cbd7747c2d89560ae230f790be8f91f85429b10c1c2ae2a50834294a53982c3c1d5c4a6aea797f55d7199ba454573cfca57956d33133abab653cfcc0b0ac3cbc6cb1699c7c966059ba7933252a0ae2ca8e68fb1699a945557e97b0d4fc1d840bfa19f357554a73a586112a8a8c9d25d721b25489a74904a7554b912e549575196a715294355d715dd95584e947c74aaf2957e74ba2bddb5d))))
(br 161
(k 7 15 0x9b570e7450c323caf2deeb57083612873a2af894a5612eeb08c0e0d574e6bf9da2a75414bce31c6469066ca725853a17325d0545578d228a8138c372cedc581b0a75860ab8c50a37ac297aa295a825d4e5735d312ababa085ab9d2a529cacaeaafaa223c6f57cb729c9691719570bbc4d7d5da2a6a4fca7145676eb5f6054134acd8619237751cb92df02294c3564af54abe5dd5e533d)
(br 153
(k 8 15 0xaace53f15650c750e579da469032a652229c61c73f2bcb94a48d61d5c24d72798f35cd5f08949ae4e60f3c7ae68f57d0e9f839a9c572fc673a4874e587b72942c31f2bd293bc3e50a549873fac89c9723e67e8f6beee7795f8bab8c4e2d9369caf51430f61a0b12b8c7c30ec2c5ab33f3beb6283614f55b5455938d2955c5de525bb3e4382ba54923933e51f77c599f62d773e6c33fb98c9ca55b11db9adaa0a4e9caaa77d854513951555b0c7ebe4b2ae2e6bcc74e917eb98debcaaa5bb1674d74ed94a8a0a5ae8da818e74162d893b4bb8e6a382b314ef1deafa4d0f1d3163998b8faf6b9b0ec383)
(k 8 21 0x11d186439412df7721c975709eaae7e90abaa88be538b73985dd5c736dd2122d0f2f0ab584b7618da7194f4a52f55c9d48862e7aab27aa8ca5215846d2748f52896974a55453d2345753dab923291b55e4f52d574e329c13a40d5eba96d86b6f313a14fbaac248a75411414ed16aea8a720c12aeaea52c2b8a821565f92b5794b0eba0b9cfd1f62e53578ec0cb08627028eded6f2a4a51ccf3bb923611e74796a6a94a5e0f3bdca453c57a9e15e595ae763a79d1d7556d6f1c615d8eb0ec2aab6138d6d5bf0679cbea29c89c9f2ae89d5768361a2831a8c8b29d894e49ca8a71ddc475565caba4197e3127715dbbb129a92215d47ddd898ee4d4679d3c4d5935cedaac8b7d65a15853996a525dcf3ae8177ced87274f4bd356057351d5d8ea1c9c81bcc69792f55a15395195d625354b5e6a2abeaf2b))))
(br 142
(br 96
(k 8 15 0x43b0a39a4c9156d4510e399835194b5f541b9cac95b8c10e81b5aae9caba1b44b2bcacabab0aa24aa1ee7332ae5aa8a3990e19956489c621cab2a47313d249c6308b2a599e2c584c1d3caf252b0aa69c8e773a589ad5d2711294aaf452af5195e74ad8e3aea6a302a8b3a48a04a8d14c32baa2aa2afa7b29ab93352ce35fd2b5dc4b56c914094f949c7514d6d69c94b09a2251ecea6a4a85a9874b94e4d4518da5891294c399a8b5138ec31f08dc1aa24aa7a614954f666244972f4872e6baab29eac39d29ea668551095676a222473a5826d448999d853d3698d124b94aa092aae89a4895d2af9d256a22e74b9ed4d1e09a4397a228b24ca94892a639a666ca7a8528e2a9b2419855d53d48889579b556185c6a1)
(br 124
(k 6 13 0x13342a440ab42a451e5fddcbb25c28aceafe56afa7a998a8abb7356e7e732ba574c59fa7a5e9725b956855b5812ec734ac42aeb5ba8cbc43a3e97847c9639d45475166761)
(br 159
(k 7 16 0xb6aea9ae2d5d4a55108fd4d266294239dad414e428c91a290a5494a4ea525585f6a2a2a44a8df4b226a8a328ee448e235a6a94a1ed66042853a52df421c97545565b9865f98b539cc0c1abc9a3f6b10ea142a0654a6a94a8aae9a540cbeaeabca96822445cd7f0dab9254c5d8912852a57517f81a3e39d4d29516a333)
(br 173
(k 8 14 0xaecacd1a074547d3d27a96abaa297d515775d50349cbfa882bf5ec7abe23e3f512fd4b334d45165661a5a99aa29aa0627a4e976aeb0281df46069681d154b57302307513222e6a25493b3325d81be8a8aeb33a9cbc96ae6a0aa23031f2ec8f3168aab8bccb5b15d5810914492e62d15515184792e5f1cc5d91e8707397dcc57e5a18a8fa45572d4a597a8ea0b0e9623ed6c3aeaaba8aaf2d4a72fa50a1c55a44c311f57db72fd2f49ed62ac5a8e251a1c7347d4415e48a875ec595d52cd7dcd1e5f951575355154b8fa966761)
(k 8 15 0x11ea2ad72b54d734f55f545394bc22d5124ca197a065cd03b5d2c151b0ccd031aef2ceac2a0d5d5f5ad2f4f53954412651a1d73338fa962aea9a8b61245732e6ceb16a9d2ca08574bf5cf264912a8bb08aec7c31f7d66561d7dcea3334794552d5140c2a37d5c9225795610a358ae459268f2bd450da30922abb0ccc9ea66a889ea66ab4b55136491ab99d5e4af53e720e733b0d4d4247c95a97811795d4b99994b54e7295d0455e8ea095731630d4523e3e8ba58bc95e359248b2965fe2c61c7e6761093ab861a2a5ea089320cb95053d0b9184be24527571cd45a58429177918436926994f66681a870aa5)))))
(br 147
(br 159
(k 7 18 0x1731555c71694abaadcbcc698996a52b598b5b51e509724898b2d1cd515d6a6ae92d57586a0d853d2d6284afad687aec0c4a53d2289d1453989d5749931d4d294f54e4184848a3687e34886bd5c85b9268d2fc97585532f456577c6aa262aeab885e55131463b99b45ed265ba0efb55106b890a083aca4c435465ea5cf5220bf25d733167aa5aa6b08ee46a44318ee39a9d8743)
(k 8 15 0x3cee75f4ac505e60ab478bf6f959df53057bcf162a33d2aaa8b338d54ee695a8b4b15eb0986244af17dc08da4897a4b676aa2e6a2b3b550b99797e5798674d654b9ed0c40cf3c5ae652c74b1625ccc2452f43978731c5432745f2a29595655543a09644eba46c956a1578489865cb3b434cd7e296f31cd532ac52c4b99aa75d13da19e6a592f57666a9dcd1ea52a2af891aa9d24cd43266a592b5bd4554d5fbbd54f35e951365395143a4a1578ce54d1f33aeb26565935ad6f51543047df6662b34352cbf57e5230e8ab7dde7ac105c9228f29446d7cef99860503b7d14ef4cea608acbafa9994ac3b08735558b050aacb92967aae97562455b04a55cd8daaac2a8cce5e2e24792d612e55d040dd48525a76fabb95c633046d30e8ab0971aeabcbd14a61dfd532f6a5aba1214edf448cf551574b554f02b0cbe875b))
(br 162
(br 82
(k 8 19 0x2a6718b7e7535a3abb2b5046b30c4a6baa3941a994161d2cbac0d0b0e254d32ba97b2b52d3336454e567ca7b814d48d5087c93250cad034cea2267533e5351334a6fa8d52d8290a176b02df5350a426f47cc311a5e93b41c2a0685a6a2748d304bd4f4891c4b6aba9e95f5b66681a84d1bbce45092b17a1d6671f55d79a0896d2d5d61aa22db6f2ed79605337cd842ee94aa27ce75395eb9a1a92a4688d3e417555184894699d4ee04276ef3940efa3047130d613e6ba4fc9747cc35755b52c1395098248df529c08e2a5ddd0b3e67b43)
(k 8 15 0xa7ce58abe91e388c51c5432b4f529544143834a57abeb1aa8894ab3815467b4304595c71246ee585434baa75b0bbabe5e8e7815746263e909a561a1cfd0b28699b3a9094317533576c2f924221e3e2349d5f8b0aa34356cd14b9f24f48d2ad8213a7c96a608ee28d3d304a7164e74342c5868699982a0d74872bec59124a9230301ca755d23f3da19c696a16979fb0c0e72ba984891b81586862fb5350c9989641a96ab94b5756b6068650ea65558689506b61d52922450cbea8afa99cf4a1a66cba3eac8e26d30a54d4332aaa2063e54d432969a98d3350a358285a06af))
(br 167
(br 92
(k 7 15 0x20c5069601ba148b35cf68685d5c4ad5342d1e45ad4c31cc5449ccf68695a5aaea8c23f3d4e52b4a59d2d49da1a5a091c6aa32f50d3d4a4a8ad6b54e69685a5c2c34b96ae276b12a9a7a85a8290d6c25ac3b0a7285abaa98485079da9b169c89ca0efa9d544c52aea997aacb1aa8d750b4a4b88a89a4c334571246faac9812465290cf6873f)
(k 8 20 0x25a5bd533cd2dd8aba50d2d575533cef652cab165411aca15456b42c4f57d94ac3433ceaea50f39e8a19e72954c94aa79346b04327579aa8297a16b9a965cc52a5aab0b7cb512a590a8f1cde617d79cb6a75b40c1cd2d40c6748839a5b29296449a2aea7281a7474aad5e2a34352d7e296c547d554a55333a8fa734342d2e2972f2c33554c79aa252ce92556d296c32d486b614b56e5e9aa875d40d534853925212329a5ab69caa690aa33d608488ce41a724bd0d6d564a56855b5050b4edf54b07125cc1a18bbab2389a2b8d0e7aa0aa296abb2912114e48cf686a0ada96d4c17d5666aae9222fc9752d0d6d2ab4b4e94b96d867ec3))
(br 97
(k 8 15 0x2243595f94d5cb725d514ce86559c6850ab529f24bba42a694aef2f2fd0ab09f244897102949f29174cb454e862877d62d539995110ab91cca957425de69fd4c2ad5eb98a95765e5fcce7ab0a42152aea975729c5290a4bafead9c75516a7cba65a5d0812f8814494a55497244652265260a34505614852e9eabaab95714f3352d5d13dab92ea5aba90d0d4a17e8915597d2cb0d6d0b5fc1cd4b5390a51906106539463997d7e4bd0e7e9d)
(k 8 20 0x10b28c972e74b14b4e9464b95f4306d3e4c24493f4cd4b4b5223e493892164492e95a964fd7f4ad5ba993d42d3f316ae4ccbb25d534acad94a9fd2e5e2a299a949718dc8ae2a8b033f14137d754ba1a6454cf99984b666858da4be2c873167ea593d142b9aa2bfddd41484f90bbe2e169997e2590f3f2beae4fca5d6ca5a667cd7450a666292f3d2a695b1aa5a67559794b4fc90a66a5af456cbf9fb8a52aaea09f2694af99cf450b164095f5da1a1462e86a5943c6cfd6b5cda15bd8351ced5dd414a52b4ceaaab854eb7334fe5b61)))))))
(br 142
(br 152
(br 175
(k 6 9 0x97947514fcb6951a6ac221ca79cd4dc660946549568d274af1cca952a529fccc226f262b0654d3977a6aaba831b)
(br 180
(k 8 16 0x5d94b93a889daa4b799d84ab93317753a056d9d91f5155ec2a7d4d354a4c185dd84abe0e76a3ab60e6b691e4e8a12255e48d86a616e48942aea3cb52fd2999bbd731952eeae3265da5ec1a3f515dcc1a9af6c4a6a294a72747d03ea3e7b892fca7add3554e3660d5325eb9a524795ea7987a9a5c57a3e47a9ec4a7621ca52e4af5d85f24d6d54ca339e4c5d95d5dcab2ee9d9774ed7e55a4f26049e3cfb51c1cd4b98aa379063895e5a8bb2449d4ccb93692a54c3e9723893a934badc2a2675514ee7abca94e22bacea95894a9332ac2faa662533a89224b9bd3d274a9a76a8dccfaa9b0cad03)
(k 8 15 0x2acb6b0a18ab9ec6ba4ad515cd7ba6a735340c11fced469a9fb8c2a72ba7a769c95d2153977c6c4794a5496e2b2b9ded3313b5654d2692aa9224b692e4ed8122b14577077ba797eb6b02b98b392d9d6053b5fe9a5f9225591f816856d55d7fa9d46564acc0ced335653956c479124292e9cb02959235377d84b682755262ccec29aa52091315adbdada5dabb610a9b0982c498b33605351355eeb64398acfaa65ee9f1b95d052f)))
(br 158
(k 8 15 0x90d3e36b0a8aabaa29cab699da4a9ac2a92e5452dcef3154d14a304a54d57dc998a23ca554d06669fa525a57d097306d232d8412a975b91260ca4c5089b0b0d89b4a9a60aa262a8a2a4b73154d99ce6971f0a3bd9de133c9b42a59f41839393a677563d1f2dd6da5a769ada4c556c31f6754d814784aadd3b2a5778f98b4d14b4cd5956f1ea996956d9f49d7e60c6e8244cac4ed6753d3f2552e5d8d9a5cbb5ba7229d392451f28d6712e5dadc459424ab16bee3)
(k 8 17 0x9c9aec250aa2b93155b0b714593953792768224ec2b5aaecbd9c3ea83794bca10a5b0899de69b27614269734794d2e68f515294ba6625c857cadcef5cb3a53cacae65cd1e831bc51551a7a8cf962cac9a8a59996e15b5b9469aa8a97306827c8a11339caa6adaaf414a4ef12b369f24e52e25671e1d7b5ad9d33b5356d4538d44a0a5ea5a729693955d332444aab7415b9df6d30e9c8aebe54b4e65ea293977ab6a09453e4a5aba9da72a29c6975bd85722daa11c7515149129654cb9a6afe99aaf4115352d3b4e54530e827cd858b1f)))
(br 144
(br 152
(k 7 18 0x13b50c5fa36b0cd4b918677a373d54c0e657a73432adda79a66a98a1a66b9d848d5bd4509d74ac29395e319225291655bcd12a198b5353d1ba696147c25dd262d4cef9ed7ce309ec9da5798f304be053949d6774d4d6fa6aa2aca6a8d8bdcf48d134891534b9465091ac571d54489426192a4baaa244a11e4489727d2d4952167a57976629de3a42a244d4de69da3676a5cc523671a14bb2951b2d)
(k 8 18 0x2e53329ca11415c942b6b148f0a7d8485aa860c915b6aa9728d72a0d0c8d0972defa2f6d58ca5ca5355a68c35067ae934442d3321646d0d4d57bbc9e9414fd2f62ad24685eea76d60d570c5d37035f5ac2e4c39e9122a91a9cda462961535295a586097bdd4e7f713e55f4e5415357355a1ab65843169a2e52eaa982948d5d355b295769ed7d39a2a662e43029761cf52f38cef23405bb0cb797e71a5e9ab9624a5b6969061ea58a5c56d5a49561d675cd34f93067b419d9d31f))
(br 124
(k 8 15 0x27b615568aa8912af9d3432a41f6869e9d299b0c071a8e75399e829ea29c9d33d22586508c4de4b5cf54d4bd1f0e66050ab68251b56d4badd732d06191b5d4f4628912a69e46d36f64f4bf2e46f4cd2fa18364fb614f54d50ce9b69575d446d0d391d24494e514b52acb93e9424691f2e57511a853a54b5d04d4b94e5485da8cb718c8b5c91a0be632a24d48d344594e5095214e712acb792eb70ea50aea99a9aa94881cca3246a23c9c428ce2a952cf6be12650ae5724892650a369c9f4aba456d46d39284faa93a4a5224489428d0a94b9562a2973a44922d724791a50b16aa122a72148f10a9ca94378bbabaa242a9a74a340da972857229c46a5c85236469265090a799cd226cadc1264894e4bb0caba72a53881149240906c495642d5c52ce4d93eaa65b31)
(k 8 15 0xabced1b4ad270af4e51a5c88f256732ad3936a5d8b24d5f4ccab9564babc1571bc4ad2579771cec246a46a731344145a9abe7a0fb4f4ad27515229ca5c37535335c91a4cc71236aeaa299d7c276c26095699957a9da6624f52d4bd0b08724532545122869aa9c9524cab60a160e260abda118646d2d0b52d3ca6852d22c315d5542d4114a9f93f978a525d82b59ea67272864ce4e0af46a15351cc972e699c9eaa48cc5d329))))))
(br 133
(k 8 16 0x4fc4892f2554aa0ca51b41caf13d93844abdde5c8295439d966aaa4e96abc4f6d227b9f9f83ea7a96a0d275994ab9958b92ab2783c8423c6b4caeaaa96d5569e16f57554a31cc4a67aaad3cbe1324eae4a75e455cd7296191b29c7f19405f32dd6528d94e1cc753fa3415ce63a9766d19532ba9260919e9d4a30ba368ea5da649342ae42e9269485f085329fd1a2a33754d39107774d55e09124d5f4dd0a5d96a94cf5734f5993d23448a9c1cc7550d3aaf23697a7e3a48d948af50d3a166aaa86852d4932742aa6142a7a4ca3d735909d57d3d42a6a27ab91be7e7989ea3ca957427353afaa227abe8b6b9d5d5194abeef4f528f7191275993723d1b549460b3b892a3fa3ca31eca516644dbd3b0fe5396a51d7c54e4e9b9473f9685a94e2a4b528c5a9527fcf8a74e4a340cfc4fd2db8ace52f5)
(br 122
(k 0 0 0x0)
(br 131
(br 142
(br 152
(br 169
(k 8 14 0x14b1222acbf1bc3590aafa5a362822249d5ad2d1b43a43810af25cf657d6e25caf2750e0a13f8da52d5148a4252a14a955a0ca8a421ec29ef244aa28713aa894422a44493e9423bd514492a54aaed27314e528e24295216b3b4845a16e538debf3029fbbc672a457d4f2fe367f558712a25a9fc3e94e428e6a5add0e9315f8da96ae912a8969244af2dd3ad0a7b415ed215445e6d2bdcd51f17d3b4eaa227620a75513fd74fa1275f55d5d2bd370e657aa3697693f5fcbf2bd214f5510ab21cb74ed74b495e48d2c4aaa54e63)
(k 8 14 0x49d1d2f093a3a5e9faac631ad2a4a52ed3da7a56c1aaf1b27ea395ea7ac605aa9f7bc1ad351979814f54f5452f57424c7143a9a558b257ad57b5bd2c2ff4e5db1e9f8634e9f4911fc892d556978890972ad124ead5414395213f559524fd5d2d56f792ba5752b4fd4e5ad4547b98b710ea5a9ced57415e715a90e3f95147d4b2a53d5ba0c5756ea89da5295252cb75398ec61795453d5ba6b6916e5597e9fa44aea7e7f15650bb425c5548a9ca913d1fcfa779122a94a54ad5273b))
(br 164
(br 80
(k 8 17 0x14b59d574dd2746cab25e768a24acef55d4ca9091a09daa8cec438fa2dc6f3f91259c2bd0e5b8de3e8a71f52353399de8183e8aa91574992a4ef498992ac4c95ea3a6e97d4ca93b463ec6b4af6b39693f9df3b1be04a72a53b2653595abaabacebda9652d57484a9a98fe7792f81dac819563794e4ed4b399520feb7484a916e8310f03d3a6f3f15257d271fcaf46c53e6a53e4e549df5355a064389d3658f4fd6b07f3e94b53e9d4f3b42be56488fe9fa9e76aad1b2a26c93a4fd213ea7a76d7d6e0aee054149d3a7d264312bd512a44988dd05515ba4e4dd6315e55d2d4e913b67663)
(k 7 13 0x15e3bd3f164af558a0ced4b605511652125527672d4e34b2157d2a649ae4a92bd2da88b9a0895d8d414bc38a4c9d889a5d4d231f08d9fc6d2d45a4b52167a71a09da448429273d25454e76b3944aba896959e422bc892e47f2fca70fe5a94e5f93a930544e64bcecfe9f8630c6a7d4e4eab03989e9320d3f1ee76121a9cf5511b53f558932748daf2b9a9cc6b7489f503))
(k 7 13 0x12b53ca59692d9693f94a18c931ca6a9d0fa61194ed295222d34b4ec7f3b41fc952463e76db45453fa9a5ab193b4ad0a23e12aef3b51c958972aca127e619dadf265dde5724acbca3e5a8ff3b2be34f6757d8d9da9b630a914b488ff1fc691faba43539ed04d9)))
(k 7 14 0x2aaa59733b4896a99cc527525030b75c9529a8a6a82aeaaa268fab74d66216eb91f4a90939dad52e50952999760faa0a5cbb2a4b55bcc63e55be4af04f69e98add415c91a0a193a8f3346e6a0a9d564e96973334ad3197abf21))
(br 157
(k 0 0 0x0)
(br 87
(k 0 0 0x0)
(br 129
(br 142
(k 8 18 0x30d5154d1b2ace309d2ad424bc996153f18644a9a97a74e3305418fa36322a8a36a393a992ad4d5065694d2447d3a30e36a38b72d4a5718a0a9e97a14719de8951cc3315565a4875cc55d5325d6e52d73979f4ab30e53310b3309163796a0b5a832959994c5285312745149d2d52919e7e2bf394c4974a45092e59dae3e875b8919f94a44916baab6a3939af96e6092eb585955d5f47d0f53057f135b2af3f1acc61949d2050f4527e4fcc18f97e2eb3f47d73988a4946489024e94b1f2fed72961860b16bfd7d2b15799af2a0abe93986bf182183394c553194b33166695d3c5393362d22ae93362d0ea797353c5fabf8b6196a112a7b16873155f0d643912c39c941544544fe30f166b2dcc114e548912d4893f96eb3081a8b140de7f2dd0ea1b5cfd5719)
(k 6 12 0x7693a31a6aa994a2963ea39573130d2713351443d764e63452d766247c19ca9575332fc9239cc4605024aac2752345121662329229d2cd8719))
(br 97
(k 7 13 0x1311893aad47129d593f92e5b97e5390aa9514891579ba3e99a94629565297e28b5958dd22861529122c9550cff5f1225294ea1aba9acfe66152b1d4d418fcf44dd2290a7e9988dd553726ee9ac8e28f8abcfd653cc79c7d1b23e29dd28d8b72a50b5f98cb49b8a529e662d4912dd331449f8ce35afe608fe4897eab29ed71d)
(k 8 14 0x2f45dc9795b162beb7a56bc9bd0f4726652cb54ccda4ba5aab17e95a669abcc2ad3f9985d2a48d2de4baaa6d5396a0bb53946999c4a10975391a39a8e979165aa44a952cc499899a1e8e2e96e17b615d6824cc934bc36d04586a62e85d2d65f5d9895d1ce5a31a159d504b55d45b97561055a46664594a50af6b2b926aa39479585bd7c8f47d5d52e661ccb729d5f4dd8326e2ef2b9f97eaf90aa582e685bba5ab1cfd4b57e66abb58a12d54b29652cb558cbb2dca75e861215576b043a8ea29f98aa5ac65594a112b95ad7454d2d315565e8bd2aea254d6ba5abeb08a1304b72c2b9a1ca7aecce5f1d))))))))))))
(br 140
(br 124
(br 142
(br 165
(k 8 13 0x142bd21d27474c4496bef31632fc875aebe9faac61559af8ce9f9265fb0c1837718b4758e4a98aa6bfcac55a62c797e7996b2fc8b2bcc161cdc3ceee4d90e558c33ccab1e7594b55e10e63e3c5af1f592ac74cb6bf332ba2675363d5d5ba6ec3937126af9824cad533618b51264fd6ab74b5375ec8b4cc2fd494b5226297a3289f91693205374b56a99b0ed71f142c752972418ca2bed6c598a2bd6d3147498a14287294af3a58f5d4c87498a990876097a7495e62aae4a25b1f3cd6b2b25b98ab5abcab9996357d251941baacc52ea2e8ca60811cee5b8dc23b1b1e934b49898a96abd6b2f)
(br 174
(k 8 15 0x4956b5fd5f2f529a3d153115b585252868e98c5d4947c2dab198a55ab731a8ae6a4cbc748b549499c08f3b0b22b8a63371134dcb930d82b8931315772e6b8a52c8afe62ab6acd8e5e58d1762d3725e9bb14c322ec6a6e16f63182c35449b5aad31fb5cfc1c57a40a62578749354a3a58223c8d2dca518652a0462b05315a89b1d29928c979d296a950614e51d7a7995e6f4d4810c2a51d298ac2b75092d3a4af25e57d774bea623d2f2967e57a1440a2e989d2508adb155f4dd794c4e916b9fa84bd4293d5733)
(br 93
(k 6 10 0xb94c4b514b318b97b2b2bcb5526d621d1720c4c54ab597d45253cc16f252d56ba398f4ad538b9e74514a4d8af97f5b8ba273f)
(br 75
(k 7 14 0x38a6e50d4d5f1792e4c55ccb5a9c5e62a485ad1d1f58e562f2afc4c96c7ca3af255caed751494f305797f473ce2615955a8e618ce5f8e3612866e3cc28517b58bf2be8f8954d5122eb9959134ad3757f034515f898c5b18265271f284734dc9b0307ae5a8de28d8e3ea2aa2c345ed73f)
(br 66
(k 8 15 0x61dad7945c1571729e62dba8e1346531495aaed645c8bad7a597d4456d73c594639abea8aee8b94e9158d7b1fca324c95abe6f4dcc317bbb986604a3ada92a8a565e53730d49b1aaed62bf3d1274992cfc5b97a60a6a9ba8e2f4afa88b93148f06092cc38ba6e96a953f419174b4b7509532d73f2bcbb961afa1c27e57dacf3aca62b0cdd5615948a94b92e20b948a633fac852972914c6a6ab51c564d640a6aa3aca98a84315565cd474b33)
(k 8 16 0x12b22e2bf47b5aea61ab7514d53d495373cc5ad5b4df1eafa3e30ea25ad25a3ccc45c5097eb71fcc34ded73f22e4cd1d3129cc356d2d5d441cbea2b49424956b2bc5796e1438fa3af32b4de8a0a1539363f91a4cdacc530d3718b259f8a3a3e314a52d6c296aea5ad63093b1ad65f5128430cfe30d224958e1ab8b96d6305e9b936566c696dad255acfca3a7e2c2afc962e52a5a508adad69fddd1751cc7857d6ca143e26565ad473cd5f9bd14c381))))))
(br 137
(br 94
(k 8 16 0x4797e91137488e235b0caea66a5a7a37a4a4dd3d1215154b5771f33b5925798316675f2fc3f98aa597f3748435aaa62a433f61d649f96a5d8b9a92afd5cbfdae527985ad2d55485515fd9f29d4595830d0a639fcbf1bd61284e99bd4c23cc554454afcbb286ae08f2fe56aedad5f2ba5dd5e8a2ad6b4854528b7f2aa629435f99890cf5455b55557c486aa49aa6aeadb612fd259fc5c164e914a8724cc72fa6e508792d4bb144a1176ac8a2528e250cfc284f346d6b9588da1e6e9e89b2d53d245612e64b6f37952152488bb2a4914c916519224d9436f4a53f2962e245215a91d330aba67171471ecfa7e5b136528399772b4cd429fb3e16a48ad72b4f45aaba4ca96b0c96de6f47828d5d39c5d4b22cc34944952238aa445ce654aba5aa857f47)
(br 70
(k 7 12 0x47b046f0bbc392e8f57ca11be8b1725245a6a9f8b50af998beb68de87a398f2ba5756f4a51e5d9794fd315fd5e2ea5634aea5290a2a92a2e55494d768e16b4b9abcc16fa5a6e775dc528b525d5f2bb5a7e24a52982749dd3faf8c5a673f2fe2e45c79a429b8af21e6a9fdb4499022628f2fcaf52d76a6ab)
(k 8 14 0x2acbf3cc55a8e4d5214c526b52969ba623ccbf4fd31a38586d6bca7ea19a8a124449a2aa2bacc4955ad553a62ea50af3048910e4109360d148b926b94ca6227e57b04b955d332fc2f93f4b95e5faa457cbf5492e798772bd324dad58628a998f27110e578af4fd1728d2e5fb0428a972a53328ce33152d744995217c5492e8f5b4b91be2e51d294ccbf142c3ade5c9525d8556635d68d932ec7b5fc5c2fd332e62e9b95f6b5289baa457d8a52a2e98a7e9714a1c4955492e92afd862aa98b0ca14cc8f24c16847e3d2121d6f57d0b17052e3d224cd82a88c190a6f33484bf2bc6f58d3554d4b50dac47a7eb8a6aaf92b25121b58a52eea5dad31316a624a6f5fc2158d24c2baba3cbf8b9b5573d)))
(br 152
(br 82
(k 8 16 0x5d54b58d4546c73309d2892842ee2e7114253af27492212b5ba9d5151c4ad3fa287920cbfabc5d2f3cce26d30c268558c643cbd1744853929aba04871050a2ae814dd517494221cbb1cca303a43b2955f3a7908be744d5d8e6429249792655d438ba82613889790e8925cb50c34bc42c5c8b21d124b96a611124b94628cf20f35724c4d4cc97549c4bb5d2be189c8d94c1abad8e15735b4aea679da9857d0ea5cce8e2ec8fa7e855bd5523eaf8b9abf515757162ea79d8b8c32dd33a189bd7e372d06194357a9a9634ab7d5d51050dcd875d483abd765e54c748e93790e53d7caf8c5aacc73cea79d998a1a84e905be2d7730d065d8c2e2d5b5d57f571bd435bce27492c4bc284e9d288f47d0ebc88f89e47a0cbf38d5ea6ba8f30ab9fa3eb9abf57999754bd5f1349f97ea3abe71a1e762f3d)
(k 8 16 0x12d5c95e3794eae942b092d2bca742a6a6296a2d4912844d9229acf52d24cda0a5cbd2b4dd6a5490aaf21c9b15e4d9269aba51aab074a366622f3d234e94885d4ac468ba36ccc8b88dccc6f516bac6ac274a6d8a15612f3d4b62e852eab0a6626c975862e6d5c84b9428112dc4899c5ec2b6942baa6ca925a915aadc2372d4cc914f4ab55d0a5f89755c79071ab91f74a372d09738cf44fc7f565372bcab0f35f51e5a15f419165395e55d5e7a855489755ce91d48b224af1124b8a257aa42e4a92e95e4bcf4ab62854b1213645b1459097628b2578c681ae974895b56ac3))
(br 162
(k 8 15 0x1835d2ad2d099628751849360a021d29752d0196ad453af49e88d284712256126501ae92d655293cc5d3142dcdb285294cb2aaa98a2dc9736d568d95850a1cc512d3049eb1460a86d6ab9babc22f575b532808a5ccc454dc9a9492545d552aca19696acaa86a9a7eb58978ba66b72825be2e9baacbb2569b9174ce7a99369251c4a1b0cdb2673d030d05294ca035d2e8558e2a1a449b26424cb745ce20e6c54f56f1b54b4ca857ab92aa60686b7a8250ac2ad849d1cdb4b40c3c5a4e8e5bafc1c65b5f8d891505011518ba524b95680b0455d1e30517508a5ade8f5bcbb2bd8238880de46f24d321ce2ea136db42fcf31e6de9f96e2eeb55069621d3f5daf4a8aaec090e8db1280cb6564f474a7e8ba86615175e6c35d4052d9996104db05424cdac52cd6a18deafb0c3890ef32de50a365fafe57d1e6ea5)
(br 70
(k 0 0 0x0)
(br 54
(k 0 0 0x0)
(br 97
(k 8 16 0x13518d9ac7d9f0dd904fe50572529414d4a51ecf35acdc2827920d4a43ccc6297e7484198b5d25491156a1aa66603f9236b5f6533f57c2e4af3cd2e3c97e16f7155cc15455f548bf25c545912aae237a454b538fcf42866f1d2a18e73716b3f8a550ebb33af874cdca724d475f8a929d4318aa1943b5cdd4724e7e153549367f21e3ebd26e3a4748d63c9538f21d3799a2a2a555484b52965a628a997157eae3cd6b3745c5457129d43afccc295579b89b1d2a52bea929e673d48446d214fd17aa89ba66a974cb4ba4dc438b52a537608fe2891216a7f21cb948d7d210913f8895398a224912d53649cfc54d7d4948aa23c8b25a94ab0a424994e74afd7b59)
(k 6 12 0x126c14dea2458ca37aaa8a92ea1a1410ea15552142887485552baa14dc5b2d3144be8643aaa9689b29495a5cbf5b97424ca9489120d62aa4448a155652942bd))))))))
(br 118
(br 92
(k 8 22 0x18949d1b2369bd04988a395a825baae9cd1cb498e96a3e4a5269ca7e9ba8e6192713151922bacac7f4e541024a726da09331b55d4c262a0d555d388bd9c95a2f49947d834c4988d8a6522b751a964e9123f8c2488a62b9323594b59a3e8713195a3e934b86f24c8da82a594a7549d5908fb0b3aa592ebd2b298a3eb994153e361c6968714fa895358d1b52c8714b45aa636996b29950cbc1cd319b8b35a515505312955397a4e10e9d1dc26f572d54a8b6191522a50a62ab0a58aaaea5aa6988a7c553149cbe57054753328e4ba7255d2f4e455ca8a9e4ed863a9ca8c5deae97a3e8e92d4e4bbd5ec35398853ed35554c8947e9623d9d47c5a97e3caa64e92f93946575272fd57173aeb3a8fd863aa54e4a98a9d755fb09534767293cc667170871bc95245865b936478db0b)
(k 8 25 0x5795a8fa424ce1a56c47d4d2124d0d31690a725ecce2f271619b93514a328f6b6e165e938a52b65649b5cb0a66b4a1a9f96651c5a90a6395e59ccc9752c744bc732ae624dd53938b516a1b487598e72f55e0a12fa9c9e2e2a693a956326ca324cad4d49888524ca35596a5dca354d312d65f05474abaa293852936b52fcb757706ab9224e957610b65dd4d271cca398a971795a1a11e5f95ea50399c54b53274adc9c16e5a95f615293a93b133152c5851d5a9365692f45d515d51d54e4f0d53d05998bd2ecad33c15d55762711558ab4aaea66afd848519b4dc9333da75662b2f52cc5358da84c31255091529537619765ba366391ed1))
(br 130
(br 97
(br 96
(k 7 14 0x24d4d5d514db8f89496cad55cb597d2c0e36b26d37584894d48d8fc0c2be59cdcdb53cfebb8be3796b4d4bbaaf53514db8f9374a5312957b2f6bea4e90ae65f43434bbb1e9ca4e9b99e6dd4eaf415a555575655153750cc094a5e95aaea8ab6cd4db8f8acddd7b5052140c295062d52e53d4e9e11a41a957d11a3aa1aa9a7aa5abb854d65f1b)
(k 8 18 0x5a871a58891c4654b9b648445ab485071484a2a74494be86b54056653c1864230a2c9328c852b92ea0aaf854d5455a5214f53a80c7c50ce24588228a8290e153a9e95b2f52a65154c4cf047d4fb5acd3533d3aa88b6d048952b64939b69ba62126b35a5311bca552c5faf8a9a62af9b68ac9d371bc1bc5d1fd3d56501bbc6e9e0d9528fe5a53d45531d89457d4040de8b36c85a59463f92e930b0ca4e280a42a0a4e4f6ee8ad0e3e27a4e53d5070aa509d25c8e97aaead25aa2d4a15a4e94a8b2cc9749d2d7d484518a5ad56928d4a49d774556924ca3b5afa2957b24f7d90d0e5eb9))
(br 103
(k 5 10 0xa3a3aa9a364ba929ead42bca3959469ea535340c835aafaa8926c1)
(br 109
(k 6 11 0x145a5ca5352ef430c14c94e7320d4329ca3479163786d264c11bd21b7a3e14f691325391aa50a137b069f1b)
(br 85
(k 8 13 0x12faba42a9a1497046eaea5484b34292f4128c1e4812b456a272608352d0531204eab516614ad48da75544c72ce5e04f4b93a52d4cb314a5c91a568da59a432f8d85b70aa58ea5e498ca4b8ea274adc0a04b311a3093a52d0451ed2c2a5f2195a64a2859dacc754c8f9baee55c3b2cc93126bb96641b1e5e09929c6f31a9497acca38d8852b456953214de1fd3c9d30a399262b49d1b58f2f23c58d4aaf28e56a1)
(br 82
(br 151
(k 8 16 0x71121a18c25e9c4791b4ad25d268d8c723d5746c834853da09bc4792e638c7498b68da9ca316f389065768651a3a9ead41e4934586e4195d4f56d4756a57d1d20c970e22ec8b2492e52c7163a429337ae411f8346d1a5794355c8725cc7061608f24ba4c31aae49a5616330a4d8e90d04de5992b1ecb324259a6f4312160d6b2b54337a4d1623c5b46cb314b49b1d4e161a8a6a60af4a19833d6851d5aa842cc8328db10deafad65b696a8dbca8d0eee90aa61bcb6a72a5aa29ead76f07125c9da5a7a90a4c568da4eb3a9eabb43b494327251aae448e25a9436b5b5214f42db4b4e51b49d575ed04408ba4e849e04c26093925ca35a55115461304b254512126a1efc75544e20b238912bd50d770a99)
(k 7 13 0x23c468db1b28d4b26f0357cb308f2aeaea86b5a9e909be56af88f063a86ea3686d60969485326fb792e0459370e6fa7cad7f57c0a153d2d8e4e912458de08ba592e909bc835c8c75d8e34b50c8b28c9705960a42a8da455cc71b551a5a87854cc7ea693))
(k 8 13 0x12f615bd5718c5db06a68a9672b14f318609426f1fc5314297a991659c6c479415bd152cd431fc8ea8a59d3e562431f1fc2834b8f91e3f8de23a6f25e56c1256b5a534b4e54349d825ce14a1853b054911259a9e53d1f1fd2e9995da6a69301426360a66c61d92e12f6953ea62429928415e968d9764bad5662ee994551d0b3c2a6aa9977408bb4b13213255cad0cf622aa1265692e44497211e43b0543632b4970c2ade44a64adb4a9f5303051ea8955534df2a5cd0cde14b53a864b966a0b041be9ea094ec0c5422d724e8b312eb913a389671d4cda5272f))))))
(br 142
(br 121
(br 139
(br 82
(k 8 18 0x13d0b5d869e6aca91c54f15639912579825b1b4408e29da9ce52b4d55b0b2d655b6657797b4254e7a9a89eae2a7a455d948accbd6113a44adb396853d4d6d34b29e9e90a4e468672aea6b6115d64e9ea5ca5025f5314a4832449e93998afd3a09b2da14a704542a44b72a4af1ae725389e5b8eeaeac295a523395248de409128762751aca74295e870ea3b84f1dd0233a96579229d55d5c21c9d97848de54b2757e60a52af8a13054bb085390e8f85129d5e214af4f57e8116e3594e1225b943a52d3795fa967323e284b71d4852bd7e8f142bb952bc98257848cbcaf43aac2fa3e4596e0d681b08bf57cb798a76a733)
(k 8 18 0x1029d13952d5618739566a64e53552c9db0aa53d31c2bf594d58f998af3265097b61a5afa55d534cc566c34b448db5b0b0a6cc35eafa94a5c31d1a4a8a2379124890a08530d6535605392dd562045d2349724c4cd3a47aacb754a533112a428aeaf25c912f5864d8be379265397e12ea7254832365250850a4d8e2849b3142869625caf2474a5b4cc4690a509574cd5d3148d4d65ebf89cd5d691cd5da7a1d56c1))
(k 7 13 0x13d504528a961cdc1529cb049d264a122d4b3324a95a8a264614c4264979b9fefe4e452986558a15acdf4b578b6ac298d2d791fc1fca730531aba8b37af8ab4955649aa5455dd223894249acc6d2f45a6e2948bcda4a2a4556085bc91236ce53550a949b8a9e84c59ca56a2b069f1347d27))
(br 103
(k 8 16 0x6196e2e8d250cfcababacaa8226c4596ab492ea0abaa5b0824eae28c5cae9d5272d4512d471aba4ea5b0d1d2f4dd3f505522528d1474c54a1374751451c8394a945163eae97c5d416095d4a42bc9b20c9321f4751645411275755725e8a54cb317cb525ca8aba50a1c6bd5da8a8a4ea968f614c9b32b0c34e9471bcb72c247ad5390c2418e21c5262a2ab1246128a95320935aa64af1348f144bf2ac7113940cc351a4e3995e55a3418551ae82d4e24a9565fd864e372bbab7519ca95822ba4dcfd6149c55d3940ca3378b25b84cb04b74da3c4aac205cf3ba3a898238abb6193a7a12655936614f4af2cc4f4da338de8b1d672a550852ce4a126c9b8529a54726e62389422fe83570ea5fa8250d84948f64596a5f91a4ca7e0eaab234bf3047152e8c46a7e4e499254754bd515849322cb3528e2509455333)
(br 97
(br 137
(br 152
(k 8 19 0x5454b137b2ad3470b952ed2bf8a56cd4c57d65a8a6e4cd696057b2758f546960be9cdfd8f52c2fcb5a889152b1e9ad7ea654d354cd171852f9225c8fe37a6b5f63c5b4952890225572bf43e8f6117e2fc4688d1c4b5115526c88d2d4bf52926521fcbad648b4a4b252aa50f3147102e94529254a554afc5b24c912d53a4a58345d89585372143045d63e7a42a6e4689aa93150209f966a9d64fea90a9334d903baa4d9428f6a51bcb24aec41533faa4810fec12c8428ba9caa4a530512455583be2ca3aa6818a897475558b67f0a926ca322c8a4994a6f1261d4ba4e87558449a54a224c498ef8352afd7357)
(br 89
(k 8 15 0x36454a724c95951e7eab10e3f93245ae4949723f90a9f855d7c3f92e1724cd3d5f63d375ae4ec26c9850f049dad354b8beab857a8aa9daca523539a8a1e1949d2bc2258f4d4ca4e95f930ea5c90e4ca5ec271153549535c93a5ad6154d8f27a6e4e9748d1495c956c785d3fa8e4ee4e9e264515c5292755e87855d7d375c48d51d0f149bea6aa393551c931dcb9afc967e9109e3f8752f4990e2b94ba1e7391a175250b23195217535225573fd3c8d2ae92a8f3f43d56c1)
(k 7 12 0x55cbf2455f4a54506f69544ab4dd5348b424e9b2388d92f553302a8a1502c4cfc3f95e81549328792251d3753d53558e2af528a92d50f1bd3705f9cd4e7e156b4b048b64c439534dd6a1fd1751d573f43f16739ac1b2ab2346f4092224a516253926e4c8a2d3e4aa9a6a96a72814b925244544fe438be57d4755b1e2f17cc09225cdf5459289aa8eab3662e43a8e5cdf421d562e52f534dd8f9ca067ec5)))
(br 129
(k 8 17 0x6bd5b598bf5f63c6f305310c119355a724eacd45b5a62152ab25c17e7255c5d4b4f16b49c9d3592e45e62bf0b525cc50d62d58b5321d0260a6222f412448714e43a966b2cc29cb525d02c51719ccc53a52ca91fc98afcb71028ba7252a62975c83793abf97f3157c654956b12e52ace5225cc12749118c9b21c6b4c428a62a8a4a539fca5a62949bc8b8de92aae439664e9225c8d6309837d2fd45b5a9698d3c98afa2e36b51d57bcac77f122408813b9825f84e93e2e2cc893053143844a04913046b14b3137e2d573f13a54a52409825194a515291c4870fe9d3051a5f852a5d5721c650972ff06af9677d1bca0b0b459c881314912fc5194e5a9525f93f27a8927ea0a5ee252d4c438812952eb916e234a72e6925ab365f8a59eca6d71f)
(br 153
(k 8 15 0x2637b24ab3304990d66286b1c541549828fa633f10e5fb1ebfe2d0f2bcd615e5aa73978f9ce1cf2f2bcbf13421caf979cebc89a8947eb62a4246e21eb5ba8b14504bea9a3e5594147cbf245515ca522246b3145f69d5347d52c5d5e7e31e2356e559cf2f1025a96154afd0f16154a7ea88ccabaa9b1694d5d39428b72bca9b162fd9fb0a72a935de49f8bcb0e4ea0d4516d5e4e4b4d8441a721c6c2b95f94f1f528bf0bfc5a3f532bce709f9027395f8d294e22e6bfe755d2550b294e457d1f62d065584aa957e73d84574ab57e7e9c93f8f98b1dd295855b4e423e715490ac98519cac2a55fae66208d214a556ebe5f2a694abd8b2ad0f0e243a7e53c7d8317)
(k 8 14 0xc0cbc43840aa4ab2457e8905aa06d2abadc919795621438aa47316d452457ea508719d6a5f939b8843cbd233f0be9795e25aa09525f2bc25d072fb09734e5259fb14c110e2748b4a5025784896aa9cbd394b835a975bd84302971eec32f506b625c87016a95b0a7ba19494e816093d2b7450c122cbe5397e304b741d5c18345585a15c672a98972bca797da54a9fc7c31522a0ac24dda150459a6329052aba5ba76622ad67615498b47c5745d830f))))
(br 115
(k 7 12 0x25f83a7ad6b9d452755caf97ed28e6938c50be3797e47a56c125e47aa6a2c595b14a4c5524ee2e7f330ab2655d5c9529c8a8ac29aa734f45d2e1ad39575354b517b89474cd172d34fb088b45ea28f52823d22aed1d395445c95229449956a9a8854ac3935c53548d3d66139629fc584c7a4a6a2f91731d3517d8b4f2fc52a8e4cac251ca331e728ba6a0c24c94f8f30655d3d1799a3d8313)
(br 94
(br 137
(br 139
(k 7 13 0xb5d2d5d5fd5f4ad35585391334e6a213351bcb16ce8cece533546c229eb2aa33957499a72ce92ea9a5696d854217f61c2a941d45f173279cc714f69eceab29aa736b4f4acabb4733b5321c7149932468b64096b57173d7ac24e5455473b4f0715aa729e94b5cd6116d438f47b04ae8c15158bc08c99773da88286f3572e6aea8e544c72e6aea86f3534d56d9c814260b1eba5ce2cafd164b3f)
(k 8 15 0x179afe14b51bcbf53c5fcb396a7aa595f52d7f2fd5daba9e0a75e51ea78dea12fc979cddc42aba06f21d575098e5faa3799ca973f0bbad46f50859b04929169723f0a284bca9699d854f050acebe37a9f25ac8910b3a894f2fd22878a8d4d4f496baa8ae6c0966acd850f50ddc8114208aa1296b51c5854798ec10bb4ca664297eae99a2f2a19c8b9544c0982a8b434592cfd27470b55298a9286a64b8b54cb59f823cc540aa6489bc9fc957259853853d4d332448f3354b77043ce54e9994792ab33f50853e4a57044a9d669996a409364894a8783a95353a9445634572251e5902295e4a1fc8953a8582ab))
(br 139
(br 153
(k 8 14 0x1334b10e288d61c48f2e5336b3145cd5baeaf29cadb412f22d4e262a726746f22c514e4666d69cc7c65315720a265674c522447ea6a2a52b543d33511565b89a6297e1ac389225589151c8154a3d5f0b95f9231f0b540a6b5b448bf17e6b156bfaf2288b6274674e2b92057e8f2da1c4518e640aa4915fb0b1f52d84336d2a298e93a824f49399aa59536b23ecea4ea5a8a66d454138852ea6a299aabd453208b52ae7a154672514aeadd2720426d02489529a848a1c9d4e4a917fa3abeb99029bb4a243887a9c927246f20aa870e55949c714984d8aa2f122458aa3aa1c7139a96c2a12ac351bc9b0ac5b134892a47343c4f56a28a1e71478c70a51ce962d85ae8a732a4de8f334ab07a9e9560bfa4d1e67938b5d4c9ca3f450755970b6139a1d42c1)
(k 8 18 0x43a5b4703897e8fa3a8219360d1f474bd772ee4b5515a4b7c9a4f4fb08bf53d7747e8a93125a291f11ea12a481b0961c9ae69788fa64a9244479328fd8541528b098eb5a531f60a8ca7a4e5fd4fbc98a5acbf2e68a8fa8297d4c2c25bad697479560b92dd2e38a3cb0a5ea1b4a1e1ecb98c157d3f51f168725e60942aeab25fabeb6da5474f71695a8a62d6b8f9cea65844e969b0a4440852afc992a4e2112872944d2150f23471145828f0a8dae7eb2ac25459355d39026539d7b42d6a5ca5438e361b4843ad4911cc9b2347160c7cb4aba928ea9c8173bbcf6d3251c52d09fdded339d089eab25ae4d734bf0253e8a304ceaae609c52712f4c89ea5e1d60a1c9d2e739a98b4a6cb92947159425d4f626d24958287276c266a85274b))
(k 6 11 0x1419f877252656b508ee8f8a2a84a947cc7633048f92292942931470e45c942939296eb328eae860abaa0a3c13aab9fa858f47ed6055c5a53715765f33)))
(br 153
(br 82
(k 8 16 0x35de4559069921d31204184d63a8e64e843a3e2f93b312055111e8fce56b6c86b1d41cd563798487274814c8d913a41a6420d33755849548964418e606f4788e6b2042bd7349c6735902831845cd067327552710418de6b1851e206ab2641ace24c9b2834298e4593ab910a4886b15e8119c42aacb9364914198e2bc9b2c23d8de8f2e4c718b29d0a4895e5cd7f62c9b4fef237aac5f2186f184c72c24099d3a93240ac237a158f2bc9e33a4ca14d63096c29d0a488c27107529c9e638c26c541264b98f43798e30a824d2ca1ce6a1)
(k 7 13 0x2bc8726d8b334c534eac945c4aea21c9b15e8129c911cc9db0a845fc6d47ed6ba87b65d2f3142fefeb997f3e039a3eb9364db6b073b5a3d223dae62fdc55d55c42a065496bb8a87173f15350820d0a819425f5c84a48f578835c97cab5485cd1f8b57d539c8bfa52aea72b92ac7b2d42fada4aaa6c331))
(k 8 18 0x2a2abaeb3149c122b4d1ce641a8236ec9a4f51c78972945f5ad5757a5f735145142d976a119da298e732e483528f68fa8297861e5ed3ae7512e6a3aff5753e63530b0d3e3ec5a729fa4e53cb4abb8b3156b0933881b532b92a4e2488c2732d4ab4784bec29fda54262a5c5a542a0956488a139a1ea5b992b5cc95a3e4bcab98f1f4cae62e72f57c0dd5ed3c7c33b975965eafa3eb6e2ed2a53142d3734e53dc5cfea74b2a69491e2fa4abfa8eb982c8e242aa68724ea98be43a3e97ad95311f43d5d295d45f56e6262c5097e5f51e628ade05415464b2704517d2e55ae44ba6223e971d45f5c8b2244ab2053a13c751bc8f0a2c96b6a59723197cab50a1e7e0979fafe8fa82aba3c8324e39891205060dc914c55b52d6b27298aae4c716854796408fb8cf51f62d5d4d5575050a15f5454717f55d4f3a8fa6a859ca854b03)))))))
(br 148
(br 103
(k 7 16 0x5466e4e94a74a2b430e9ae952d113f51ee6a485fdad2f16ba8dcd4954e669b89eb0d3326eb5195564815692e528551a471295375aa64999069bb04d9a1c9c2d541038d5ca32d62eaf893a2d5157d8743161289863c8aea0d854a4695e4d8a60e25fec25859daeb22a5abccd035484de3d4330d2f51cd48b7c5d5d4cea28116aabacaa0854746ca9c5375068655d855047350d8949e66a560cc430e86f5)
(br 115
(k 8 17 0x504752241fd2e23d6644a64b70b346cea2269730ab3225332d08aaab3126762ceaa2408c3204379021131798925a1264b7ba845e5751605712d343bea364d4b7264266932dd32b4b1a2892f612349faaa814e8850972cd173aa368ad84ac91350cdb46c8125ec246a665aa90e230a669f986286546623dc5cb346d152dc98aa25bafac354a4a117c9adeb4a9ea2a4a4bcfe0250cb345450d578bcc51b2622dc835f94659a451a4cd7528d52a2a02b7b034358c594ac48986a9957999473146d134094f4fd3322b790a949cb76047f9f9764bd0c9facd32ad22eacac6a9a8e9ba6a8d8a8c4d2b22695ad2c7a8eb1a36914bd414052e4ccb4ab2b08e280ae2a8d0d2b9f90122cc353d515056614989a3cb35552f11bb0a9eb8ad32530d795062abd)
(br 109
(k 8 19 0x99abac2aaa9ed7c9eac2a3ae692a82a1a672f2bc2a4912b67e59a7aaa8851bcb35e8ea528aab0571574b361b341232f46d795757a99a5f4b62c875e54745d7f1846f1ad5d5695e2869fabaad2a6bd5c9254cc911d4a55253f4f55d15a52a7a92afe4f582c366d652d19a56a6a9e9362b53d2bccd21e5790e4c97a1352ec3c98c3334911c45d2b4b09022eaa69788f9a55a1538f334c347d7a8927a668cd5e95ac112eaa88a53b2abe97925c879691b5ad0f4be7aa5b48496d231e8faeae49125d415e4a554d1f4d52d9fd3c928892e89aba85c98675608994cd6b4f54a095aa74f4ccc352d1f52da4a9cfcaf568c35052546d9b45)
(br 121
(k 8 16 0x10e21e5a9e93d2dce248a8ab534413246c4d1e10e654949d3469e226b557a5eb311f5bcc5150c317c490ab1bd1f2fe2e755167a4a93340d152a69ba3e68906998c35ad1fa8d7430eca15f1353eba939264d92aa0e057d18689a6a6896a49a4e91206a5917418de9989b156af1beba8fcc51ac10c344d37b2a6a29e68d5cd949d13aa98522e0796062e37514e24c94536502992ac8d22c832fd594c53348e74b53453a1a44c8f297944b55456aa28b639876498f27114e6c96a24b04d114b5cd3793a2aab9a22be26204d116d33a7895a3e89a6f574ccd998a34bb185366e699876ac8556ae496058526533514d94085aa677126731514e268a76ba30c812d43069ebaadec2ae2181aca443035948abad0982b553e4e6c94324575165d2b02248ace74acdceba81d5e631742e7aa5)
(br 133
(k 7 15 0x5549695a9f89eacd2b2fe399364ccfd9b592d419a838a86f1173592247a0d4a335674f10a3f8ea1ad7950e7e578ee334ad50e9e48c548110256b04317573597b45d7755c4e95b4faa8ad4b686a513a2959a1263f99a2bd4aad1d49da7acd068982bb59337166b10f4bd4328cd6c1554163aaa9e9f97d0f081538ee6b42982a507f15d3fa6f2f4fcaac3eb255ccda7acd1ac3)
(br 97
(br 161
(br 78
(k 7 13 0x18154a0469584b90712056a9395297514912f73d4c93db8aaa5ca8255425cbfceaaaa9266c2488ce9c49113d4caae5492381586d227a71504a5a3e9988fcf68ab0a670aa5092a7a44a5ca7244654c97227a9a9534f1325cd66e22459b2fec33f12e2de8a9e85796e9e8f21257e56d5cacccc975492331)
(k 8 15 0x26aa2ab452ad2c6aaa302c1585699aaf42952251a4e5792e49d3f5c84ba953f5149360cf4a0a261c45b49e622967516a4ba965296d276084fce34f0e33156448ae52716c296ae93a9649acaacb049a182a722c7b10249922b547c1c54a458b6bf132348f2549225ca5d7ba5102489124d5654c44d60a8a12289184811c444a64c15289f92e52a8298aa457a8eacafac14685b8eea52245f2bc565611c5695d67e93846a4471114bf27e99a055798aa45785b584a5a5b2648a0d7d215274088a23eaf46b055a1229712eb4a829384925d259faa423ea73c85b244a34bb057b79))
(k 8 18 0x1af2fd2f53c498a9514b940a6b4b33453d0f4bd7551585a5a068998544d4753ec2a52662b32d4955d40ec33f12e2f4ad52a1e52d259f8a52bd0f14fb0a4b3f358715749991217e712f54b610bf29e89d5d7f1dcb752aea92a1e5654f9f9ad5379304a59021a8bd2452eaf95155d41226b4ab2bbd854a175b8d2d3d5056154c4bd515869655c812752589da5522f53343c8d20d532b2d094aa9aba9e97a66cbc25f4bbbb42872455a2694a9292e669572672f43d7a352bd83550b2a5b61169d094ab896f5751575a5aef1f1478195f28ebf4fe662cb510c5aff2ab2a7e4fd4b334d51f56854ebacedfd5510a2d5531302dd599997d9baea8a9acfc13aa954d1a55a7a41abc5545bd749140e662675d4d545557169eaf622477544ad09d9eaa256aa4d989afd1faba9e66a5f31))
(br 94
(k 8 17 0xaa961aec4d2d24c7938a7a4ba95415a53f2262d5459fad211356a8a9e8828122489a8a0e96e1acb73c9c54a99266ac8b4a5a9ea8a99a4e899c4874495617e55a049929e95ae62a43ca8aa337932229c54a1458faaa89a1d8f2752eb9334496b2beac2268e2b2ad212f1333569af9279994147caa95f50d335565e892aaa1a5d7203897cb5c2c9cc285bcf4e28795aa52e4398ee3c8aa408872b53d494b935a5d32910afd0c412648f4ccf6a088a23c9729c4766893055a1ca54794f3314e9996b43938bb95c1ee865f23446a8a2348211a9b28a4cd5711aab25a9640a1cca4894a2967b24c5728a8d38a3e26c1)
(k 8 15 0x4899aa9d3cb540c50c915c93666d14a5dcd535465e46a8625eb8d9551a19a48d54e9e818f650c7b2358112353a2ac228646ac2aaa7a5cc9c7b5170aa5099ae716a18a1b16a8a82bcd4c50cd2b93368a235415848350e9e5852f5d55d54d03514b5a7a41ae6a5aa2b0d0e4f3f1225a95d2a6ad5054a4cd2b1334f4ba5751a13355eca9aa449756de4cd4bc878e6296664ba069d0694893a2fc972d4832eab8ad2b2ae73d529c552282a9d5c974bd3d266a18c25286140c974bcd2ad05f14445afcd29792e9d3357331))))))))
(br 154
(br 121
(k 8 17 0x25a48ac289574c1132528a1294c1aec5503514bd1532a63e182a92fd618aa868597a45d534dca994b2795eaac5d569bb05412cd0b1568fc569e4f4b8982aac5d2554c96a2b615050b4deb2a2b0c9b8b7c85392f55da38489432d2f4a54e69e14b61af452d3945d569ba341876d5f4753451a9c917272c35ee84c557582a28a3aa78f1835d2febea72a98a5aa76d574c5b795362d7f5ad634ad5f4dd4bc79555f6ca8d13750efe2ac995844c95e9b91ab5316de123435b559516bf2db4855a8ea9836db55d5298e629836f30cc68dabd98e54cc73051b4f8ac4c4bd17528125562f9164196ec51698aa8a6caaaa5ae8ab3154b47cd9090d6e2e5b50353d9950d5556565626a6a59e91352d632dd0331c6f22ca75053715637a96979164794ea09419b98f6d0a98ab1a40a6e608a56c98e30c89a2eab4dcd93049b62d751b31)
(br 115
(k 8 14 0x18e46ab44b98639966bd2c24b48b5295a4fd7756c975ea442757a3aa5a8785ec4c61a2f4356d55b897111a8517abc99a62d84ad488cd5855d2b66223cab45d5d15647ae2bd2b602294c522581634ad04ed0c50c49e2e7e47ccec2b7c5d3940aa4518c55bcbfc6b4aae912a2ade54c5d5a1338bab54ab699a28652c5c99a726d2a4266a3aae8524556a1b34ea64cbb4e56f50c99a865dd950f035a5e865bca762d0f479667508f5592e17d0f1d5525984b87a389022f8cd1ccda8f53a257ac1)
(br 109
(k 7 16 0xad11a55a949758c55a96a1a66b095a3798ec140cada3e598ad11750d1f4ceb68d609b22fb9d13429e72ba9825ac4e5429f9b48325d336d10e538d247d3927a3e2f92e5798e45a85438b93f139509563c9227325d32ad52d14bd29e3171556e5e81a3e1acc52cc8198a59982a9c7c9728625d4f57eb68f9121337d609968ac3)
(br 133
(k 6 11 0x106cd2348143c835995257a2e1acb34690245d4a08359cbc6f43e3614a60d0c1d5063f87f4fd0f46ace6ec3)
(br 97
(k 8 18 0x18a358ca488972a50f246874f052a5ca72bd025f923131213049157d3389af6ad860525a5896b1ac0aae92d2eb29089d1ad592952127cfcaf4cd4789a041649d57a068988e4b8ce43a4531112528af334b223a623aa06c1c5aac55d5f5dd97998a7abf934cc279b33f8982f8f63ccc5811943d9121c54a4baa52124416a891e4830c519569a1a5c823d8714854a48a653a24435e5fe2d979fccd5d555312ae908bf25d7913b7b5767e27499a42c1aaf9d56eb2294b53152127663430b4d7cbfa39211ae9e4cd215a686988bd29c974cc6503bde46bc595a9993c6cafe7f1340d842056a4e53146a82beada529222049112244d843894a4b91262cc53a13fb0ccd4f55d5b2b64ba1eb4d2d210ad8fa9e9f99a0cea9502352256919448d853a2fb3f90d0d320a7ce6f37d47d4b3358345)
(br 94
(k 8 16 0x14f0b2a85419cd2c9d4856b038c7d32a311fb085fabe8fdde73332f2908b0de521569820e93b432aeb5b265dd2f95a660a1acb1d45a1b349ca7aafaaaaea864e41c57b5095ec252cab275434e453c872755f50ec2a14b94f1ec8d514b0a72a2aba51712a191a5642ab6f3d8af4bbba3d822aaafdbd6d18f395fd595754318e4796f5555d50d455654389034e06bab692157c9da1afe1429092e559476f574c19ca35612be90e0579aaadac4aba9cafeaca8a2baafd1577a18bfe2d935ec5bd5d5e533c5a86bdddc40932484b551512bd86b23d5d5153b9bb09ee7f13)
(k 7 12 0xaf95d50eb6a0a062db5b4fcad282d9485796850323499cd8999d503a08aed6d7d6756db2a854b4526609b48a8299a1a56cd2ae54a1e09da2ac3574fcab1ce06978ad2742b6aea92442b7064e926c736407b56aed8113abcb064dd750350b1b453368731)))))))
(br 160
(br 121
(k 6 14 0x23d6ab78fe60a6f2756d5d604ba36a7a6385babd2746a069bcc4b35150b43453e2e95364992a4b55b443c5c6f1c563aea36a659846c0d594c66eb0a8a1a5acd6cc15ea1ac3)
(br 115
(k 7 17 0x1725b94e51a624a92b50d824ed74586bad2b26b0ab64dd7565a1a564c52b60902488da80a94cd15d99aa24ae72545225989d314c3494a1a5c204978ba94b35c87349d5d2ecab25d0f60af51543430666b199a4b8b0a57176156f40487af6f254d5d4ad7d515664cd371fc4fe669d2f4cd6297504ea94973062e66df5531338babeb7aae87d7537a189089cc8656a586a2a99)
(br 133
(k 6 14 0x5569f3d4196a37a947b64d3f4555d2344ca7e8a972cd33c1e56d8bae23a8fe0fe8d5990e8a84e8fe9fa0d7215f52d54a7d0ca7ab223ace360a54190f2cab6872219fd1ab39ba1ac3)
(br 139
(br 94
(k 8 16 0x272b95bcce47a5eb9aa74b19aa990e4d9460a92b8dba1314995ccac25f7d54c4b24cbf93a9e6da969cd0c2c32f5151f2fd860da7354ca34855557545053cbe5fc952fa5a42c336ccd4bd6c18693c9696acaf266afaaaaa699a3ea2cfc6be5699a3eab87153d012a73d4868647d5726693a4266a9f43d8a8a4cd4b555431832651f52d57a2e153f406724cd2b1e4a1665395558557430a9d4c97250a9e80c9c09abcaab839595b2f6cfc7e6661d16c2a515654eb23293350d9a294912ab535bcab4ad435e53d0644d1c52639a424898f5fc9199a3e4e6388fb0d2556d5314626aa72b55449d425967266cce8ac1)
(br 97
(k 8 17 0xa7aca740bac53c96a973344f6868fa8a66b053f4345cd4393ab68f961a285bd858f50e624c55549d3f4948fa42aaa6299d142c2bfc7e8a54ab2a1aaa98d74628b2548832fc979faab7d4e97d24281aa69747c566a647d251d4775cb042864b53eae93cc67a86a04ad84bb149f92ea92453a40a028198226293a735d53d6da988fd2cd94fcc14cd31a2a1a8d15638838cc5275ca8a6c91f5145950d211c5014699a8325c79204a32d491364a1ada8fdf4bf0a998aaa53d45556fb572624ca8a26361516da710d9485454baae16f3353cae947435fae4cd4e838a9f534bc98aaa9793217e51a7521a1ae4cd4067a28b334e61aa5)
(k 8 17 0x4bd432756118354e72b09322731f5fe674514352c634ad534cc9ccd0909335454b5299ab9ac90314b3354ccda28a5a0d53a7d6c40e8a66a96b9973a7862aa6aadcd7f93cfc60eba9e84ce8b615cadea9ae66c96536706364b917299a07834e9435d53caedcd796054faba4ebaade81cf54a668d913331cc54296fbad75893356d5151b3119a6c98a4c9723367e143bed3d6f5853913357d4b9cd14cd52b6cc12662a72b9caae55c60d0c0bf434cd02af54c692ae978a94fd33576c24cd4360a9662cf)))
(k 6 14 0x11b50d4aab857636a1d84af55d522868da9583314cc4f54a5ed2d554957d4fd3d1563cc54a94e5722f48d27a52b0a8f9671b61899d6d2b24ab0aab6366b6d27)))))
(br 94
(br 139
(br 172
(br 96
(k 8 16 0x24a95a677924eab9ea90a5699d9475224e906faa90fd09d289ac227e92c4cf352c6199a7aad66d9432f27aac469ea53b1c4fe2695a7a30d3313d274fd2b27e93de4b213f89a6646e25254ac51ddd655084fe428793d27a1d1428727a79867aafe999434cd5d28693a675552e7e9e88752cab25c25e86a59d255b0cc71bcf597d4c4ba869e8ae909452f74bb2aa244af29ea8a934849091a4b8971ed3d529234315397cce4e24ab9a7b7950d9a152c9abb337a893cf5331125084d4d93d4fd3358543bb9eca2a3499b9c2ff4555656a7a96a1a429f9ea9ed4e268f)
(br 159
(k 7 14 0x2d586a9cb6c2a8a02aead74b4843278b284c54855d96848543552a4995b461af32db0aa31318b54aba2a72690e2cc52855daba8a6686694290e2d45576d6aaa02156af97e50cb4f5089969eaa9516c3330a2a44a1bc9727a93a808e7516c2142b93d454cb9245614bb0e5e2dc60551a2a64bf4054b938afae579404be942a9af28096f61089a4ead60561509ce18697295531bce74cd164343)
(br 82
(k 8 14 0xa9ab69ea42a28bf5f501484c354d9f53e87271915e6aeb7aaec0aa2a9986aaddd61a5a432d28a80a9e5ccf32c34b22745b28a297281244b0a96aba9e79a26a1a99ce2845defaa9d3d9f0aebf43e872b2ee26485b5a02749ce54555514284bf615ace9afa1ea9921244a110aa9dac48572a293b433a42a73a969ce90d857f331ea74abb6552d9d57cf54050f55ca9cf70250cf5a8863a5628696a193ab93ccaaa8680a425c93ac3b494b28d6f4f4b0aa3330b2d864ea597280aa343bb9334048f28d55544ad4f4894c972aaa42809eaa8d0ce926618e993999a79a86b72f)
(k 8 17 0x2a72f126a9cad474f52d484f5242aaa0250a5f331215c93a5d952a99025092297a8a66d0cf328613a54e05026692280a42c311354d0f4be7aa2a02226c5decf30c4dbe272b43cc5cbd270c392d169617e9eb1b27173453d4516f27ad4501a18b930d8d2755197a8f4b3cd2d1265544ca849d5c9d32b3d5214f4514cd24702a9aa27a8bec964280d0ed297097c9ccd9989797f27a19e62052114f2f2ace9244bf21d0161897d2ce7732fd4523c9b36ccd3d4a2ac23d91aa99ea87955484f53365f33242a28f521a7a24e9b244cd39d0cf310e29c8722e5e4952d5152158499a869e9d38b5f9cec34485154b95ae4a9ad7273d50f4f4f30c3a5aa6b594679cb487ad251aa6798c0d2d01545867acbd2112757efaa5aa27aa1e27b81594f543e8ab0aa62fac36cd6b57d7f6ad7704ee353280a42bfc9d51334f597d0d2f5b))))
(br 178
(br 96
(k 7 12 0xa755a86a9cbd211469ea864e54b998a5c7d4361a43452862ab5f50ca507bb09b6a19ccbe204ab4865e28b43484b55ccab156489421cd4b332848d99a864c96a9081aae65543850a1c451444d4847152a4d1f2715523e6628e86f5)
(br 82
(br 76
(k 7 13 0x24ca1a5c9d172c33cd53484142a797ec29ca864cd5356c43604c31a5a8d0e5e2849747c9cb0aae63a3d6150e72ae899a97af3a54353ea24eaa21ca869c964e92e49d4f70a90c4c2dd5a208b22b4b731c8f275222dd39545773886f50c971694e6a65e53da19cc998de23a863895f47d4f50ed29344d4290d14f5)
(k 8 15 0x73244e2a1485013a41c5722ca0218f6189ce4b52b95a799e4591d542738a89d271404908ea80ae42734549ea64e5452d52627b3958527998a795d331ee2679a8443a11ce3c90a96847ad2a9093389ea4b916b9a892290812761639764b9234f48569509441cf42a7a86a1a293a54a42c0901286b6899d2227393a5012447494544d8336cf32ae72a1276ee6917250936938516f238a85012e4f5a1854e3f45143a2a429739c0e3453da9ea70a1a868a43a42489527a9bce65a8a8a7aa295a9ca4245ae4b524501518358b28fccc97a669c8b525e4ea2d0d864e5515754f52d3d29eceaba11e4397e4b9579d9ca844788ba8e14914862681))
(k 7 17 0x47d874507a8e6a99868112d33272dd0128a9c897dccc34e583a59b67a9398982665e5fb166dc9d4b4e440d1686798992a4b528aa1c9d4b17cb73d545c08ea910b94ca8430e9697a8ea9a8761405213ceb613d48ae44bd435cd455d54d2d09d50d7345404a1bd5213a6d297)))
(br 96
(k 8 13 0x16c147539ca5c8d494ab21c4cd53406aa25ea280d553d13347aad4ac084095647d5523272a69ea72a192f7754d2724e31e72ab97e9e9e913555742c8894b91a8149412753b9b1c9ea4a618912249baaaae7e1399e9549127aae8eaa547c4ccd053d5666898890e4bba1bd423ea6518089aaaf24d9669fa124b3f2aea99ce2de73aaea7aa7a1236d68f898cd49c47913399982652f2743cf54e55f15f39cc327aa69cc868745)
(br 159
(k 8 15 0x2b75162d21514cd049a848a25d512fd865ed5113d55702a8a445cae6539864cc855d9399a061a264a62e0591302a8a65532e6d6aaaae61981afc84cda2897245612c2992a455702a8ac2817ad0c37843a043166b9eaab21274d249813d0e972fc776182b64248cf56127414e814e702c528aafaa6a198a9caa2aea3449539584a3408afc9561545225454357e42974c837ddcab274bb25d8307337921275395452655a3561286939554b6c21b44caba692e43792643a96735308f398734890e5dd615ec9b122c54b9564e9ed4313)
(k 8 17 0x2a679a874f4cc48d14f5484a102e491a2d4d2f405935ce5609196a4f6b081a797e62ce55f899554955f53cf554545a19e62a697946669eb2b1227aaa297a3eb0a03433ced290a5c93a5a489394f44e6a74550d42809ea12f54e4e899447aa0545143a2896a4f5347d2f5152e99a8896d3c4ad334ca722568fa875350d14f5b48993a4b91d21ea249d3a54324f551d6c27a8f550c5ba8a0412697204c723c9d4c9ea44aaa912570112e2873d4b55d4e64e18ecf97e4bce5274cc4ce72a1d844e5274cc7b2dd46260875e53dd0d4d5155d43a2a86ee90a9428d531b64bb0ccda7a86998a8ccd0f7aa42302bcaf6aeaa25f9ceb0d0d4f36c626d6b097e73abe61aa64853d5ce5f33938a8dad43274a5484a1c944cd2247e4287a645e493ccc4314d5f53da360ca3b5a4a4858157d1fa1a868b5b)))))
(k 8 14 0x9745626879366f404b31821ed2e468b94893b252a62fc38a3c7f89a02928d6879668b454c125d21514b389a02878a5404b3306669fb0c48a4a914dd6f8aa87211fe269fa1e808a51bc7f256972c315404a943efa30521237154fd0143eb2242a51215dd1ec2a72b31fc598b5c852b575594e51b47c5501b2a642249daaaba478c1099314de60d4cc746d8b30e2a22d3349429699a428592aac478fe22cab52d3cac8531be66cd29c92a664cd39ada429f82ced75356cc78abd4adad2bbab2a592215252a5d4b47c29d632952e81a9859a2aaca96669168d14f5a52158eaa978d972c36dcbc038d46deafa94c1c2a9e4ad3931eee16a63a3c6f4e54f1fd374852518650acc3fa7295aa663b068ef3))
(br 172
(br 82
(br 133
(k 6 13 0x44cc746ccd4b49d23422e9d428dea71dd3746a7a57b0cb933c06da895290a1572ae9e66784895e7326ce92a4c12362751bab9d248a15862dd9a83)
(br 139
(br 97
(k 8 15 0x2a4992b4615e451a667ab045f92e46a5a9115a96c8415dbcd0d2dc5a7b45605d2b0a42baa02a2982468e7214af23501091418f3612fd5a81334579524b457aa3334f6f22a4ad4f47598a1e14b308d626a7a44d553197864d5a4955475b082289aaecf5d2ab09ecbf1e909ea0f245ab56d405834f6aa6952154cb2a5aa7d852f9887aaa29e9744294639a4ea596e45a42ada1ae40a3aa6624ce2e6648a9652d214c65ea28ba924ab8c5e7572bacc5456052124448a427aa6686172611444d5b4810b75c9ac9101ad5e97d95454caaa592eaaaa7e4091248a4331b0a750d)
(br 115
(k 7 16 0x29f2f4fc5f9822fabe97aaa9885457280a14c12e6bca62959335d2391a17f532e49d11f6130553334345d5694c4c143460a6254d7492808a9ac39d2053a4b98e4dae2b48ba46a0290df4989535d434be26c89404a9234608aeae4c756a437d436a343)
(k 8 18 0x133546ea56aad4550cc72741ed45b0aae70f16b5e75755cd5b2bd315a5755ad45c5a4eadafe6618b5857231731a791493a67792354516162e623db024c90248a7687650b9335855ae965a55b62ccd99aa2a7a6218ead3355d14e3d9229d54521a1cbc35902378f25f84848a6d265721332d2f2909b5422444ba648129c35ab43086b23d0e9093ab91313da56ad52d2d4f533978514da4cd0d614cef214e4ccb4ad2350e2b56d5452d59642a139856a5a9e8ea994c44848a3aae44d169486daa1aae3a84548576a1245075314297899a1b3cc10ad5b4cd959453366650d732e53f4cccd97b6d1304d264695e6ba15dab9511cd33a9cc5279eac21175d4bc5b25d2715d98ac2bea7ac0a4e4b8d22be5e812d4a5a453af3)))
(k 7 14 0x8aa7e90a6295a5a512accf242a7a02b0a7e5750199a64b889eabe4691557d5a8b2ac3d50a56a7aa7334b8abe40972c317257a669e9432cc972bd3331ca156a65b6184b516aaea84ad0b6acd4251a42b49027aaae95a659f2f13d285322756a98a1a49d860b54ecad315751e408b54ea8b272fd0d16a5fa9f374f6a615e8f057b0ca72867aab2750d97a66f3)))
(br 133
(k 4 7 0x10ab9334f33050a475fe3666a6ec31eccf)
(br 139
(k 8 21 0x1cc4f2eccd5448f284f32a6a19729699a9e93a909255453d4858644de6738e712f6294b514e72be86c328423c9d5abceee9736d725791a2caf26293a9396a5091e798a2d2d3339d27215432bca73a58613ac326cdb1cd2709d619eb2f31c2ac8d50d86af2856f23cf33d99a5b84b46d47a45210e64be865dabca9a864ea42b9334a1b9ca336c242a2b14f25796a5c9ce96b0cf34bd6c16ba2ac34393a665c8cd09d9ed0c5b4848752e5e3169390e4eae54ba9890d0ca72edce12f5ceb475235b689866ccd2107b13c4b6965f43f166b25c89956156a9d6ca75fe5e4b945b0b142963f53aa65ca1e2796e242b0d7ce752ccd2f9613d48d5152116aa294590a7a9d3352f4361cfc12ec5164a311ecd738a9b16a2aae9e91a9099b4358586c12c27a8af50c9d3d656cf)
(k 7 16 0x1134550f4cd3f4ad014b4a1a365cafa99a4a96c8436a4a47a2a66b04a18c14853f53e2a4086354f4cd562cd2153d33b68fe73ae48d9ea9291e57ade50a3450caf284c52ceb69f9ea4b92290aa653b0cab25caf31cf58aab5b6938870b52b48d20d3757686c33d52b67cbc156b35e65a4e843cbd2b628da508576569ba4a9d1b4a12a22a53a379423693753e5b5389a1af3))))
(br 133
(k 5 11 0x15e89a6ec35bcc72e4b723c99856ae6a2ae8f39ea6f4f4b4cf)
(br 139
(br 152
(k 8 18 0x114611e533106ad22c24a5aa8a67610e240857b0aa4a33044f5452ac8d574cf50d025cd5728d5d5453d53d5b50c4a85fccc81274e3531470d54825c83a793b434cd1f2ae2424ea8e66ad89d4f686bf4bd726cb0c57582e72da3a81577199d755136435d1c75a9b42b09711c5a12a64b916695753af31e6b0a5a86850972afd0cbf3ccab43476b790699aa62a4732bc8325d2b17f55d1e679068fccc5795d2752e5697e67a6641d0d03d38a389667e7d1f63d830af1d4cf41a3e79d5f17334bd035bd4f05da0c5b29ea29cea6999e72b33657f26a2a1a179af8e79f34ac9d3d2fc185b31d332a408ab9584c7436aea3a5fa5514a28bfaba6663de717433795351c4f672a88c9b1d9faea1b434855b2a6b0bcc47c0cc1abeba95661830cbf5f2bccfb0ccee6b7)
(k 8 25 0x2a2aa9524cccc0b9e3f3371ceda4c1605615b69660d9d5b57d3cea2ae81736931ca356d456d275615dcf357656a9ab681a42302d0983575ad533cd2f4867a186b9adeb598f4b40e5b4f4e42bd515846f9ca862c2a8aaa5c9555f5935753d484915fcccaacb428699cf91a5a5215f9b3393a5862a33373c4ccf09ce75424e9724cac22e2ccb2290dce5e4cd212c290aa6a7dceb62fd5b53d4b4f4b0b2ead812e677365e5ebfa9f5513d4081c6664f5c8a9ac3734ed0d86545432654f7394313254a5e9eb3b33679b72717947ca150e562978340d439ca425e53352d031814cd2b37a0339101bc93b4319150ca1d850140f4e90d6d6e4e52d4054f484584d620d5e4b88e5fde45793a5ca4ea797f4302467a4ea64b93055ba1a66584c105ca0702ab982489549d406971f618991a42ed8f5dc9795a67a31ad6f2759f45))
(k 7 17 0xab89d5498e9092248533134344ad4589a0690a7299a629ea1a21b2b5b5852a5431ed334f5322acaf2fd3d4358626681d15634551f2bad0a8ea1986b6a073105396a95a628f1cd1a23d5f22d4f17d3b13a9bccdb2a69b8c357636638b952c8d18ef54b4adda5735556167d5358d5bb8a5656d2d90d3db6999335753d0ab20c8149d2161cc5574acf567857d3cc3265215bd0d7996b2f))))))))))))
(br 130
(br 128
(k 8 14 0x1294d8e2ad96646a2b0f4849aa62a097a5c8a3294b9618356628d2e52925a2758657a6e96a58de609722e4d523726932bc5ca8c5c93a51b0e7616653582aea0c46ac283d2cb90a1304e2a787346a0e5c85ea746120e60966a129cff5fa98afced45242a4a9a2766a94ea54b28a8aa9694a6c60ced2d4554552d4ab6921574a0986ae9fd7294d8452ad2b7a964a5834fa1c7d0d17a55a5a838bb8c14b9fc318a725cde599876f2524a5454eec31f040da5124c942a68bd25c8d5284d60d3e871b)
(br 108
(k 6 11 0x27b275b54d5256aa8b3cb947c27ab593a6e5c94a9aa9e4e8faa6ac2a4afa954d4276d6a9a6b3d0af9fed652ae63ec3)
(br 96
(br 97
(k 7 14 0x52a35434d446e7a568ad9a92a2e4aac84ba7f27294aa69084dc8515569726f07f9e8ae976d66547454d1b3fcf5729a91a4d85b6a6ad2644dc8357ea659ae64226a9ed0d1b172cab0a474bd0e23f926adb0d4e531f434ac92750ce64d543254a54f45714b1d565272cea193747e6aacab6522b34347c56c9d1d5ca1b31)
(k 8 17 0x24e3e8eca55128e978390da32a25154bc5bd0e51c5d9273bc9a5e99b09594ec23687aca8697834a3b3d4c9bc47d8e4689a9ea4e8227697cae72a108926d0e4ad2650d2f24d4ead2565195a2a66f17d1b1768328cad1369e895266525395aa72356343c63184992d5534098e7b9d9724ad3126295a7b530a2aa9279ea0ca32b4b91429ba52568b92b45ca629eca4df439780792e497a7a6a7754cdf2f49ca70265373b63853ab6a71f0d287a525c8f24b94126d5331c634d48d1b44dc74de485292e49743d332b49a941e65697abe9caa293a52cf))
(br 103
(k 0 0 0x0)
(br 92
(k 8 18 0x4c51f131b0c853943c1214553d45976a5574af3183fa2c856151525c1422b9c64298c852d5156b5754b97906af897a2aa0c863ea543d264bc3f8224c6a537c844bd4d2754f4554aaccc53d2ee498971cd4bb4afa2ccb4ab6a6a2a49df4454853192ea590c7d87432ac98a0e3faf64eca78ff2b20d5f4bd313564215324d3b504b395c85294bd074c44c6a69d966b5a5e83ad55647ca185725cb0ced5f8fc852f4e447d4352ab23fcc587272624c65e9398b28d475d55949d412bd494e686509394c437a622d92e519432f95859aa77710e5198659da413d4593ac3a58939594657cc63eef)
(k 7 14 0x10711e57a0eab4d48746c9aa86156579dea496b6146d43356574757c266c2a4a62a2830b614ca62a52f68655a2a83a728dcbc09b98ec2a49ed7a5590651a2a4bc930204f71f3bef297953a787b979128329d4f47493031cdd7697b128dd0d39c2d85155288ea729a95a4752f54d43a792f76a96633b))))))
(br 115
(br 128
(k 8 14 0x16961d3f09b478fe92a7f4729f290b3296b294a6a2529acfca5428bd2648d295359cccd6f14ab8aaa96a525252b50d334a5259fa632f2ba9fa4a9d861a94c7274c54942ccc34481f712a8d54ab54af5410a9ac696e2c8f5044e90a39acd6e4f4652ac9d549415348f1cd2d4849685f1ce8290d858a9997c565e99a62a691e55a869a88d136ab31d4a94881124575a489274c74d4a1a664d696b7ca55a974bd3f4ccc548529296d2aa93a558a29a98a46a4423c73b0830d8b414f4a34ea529928623d365588f46a257a1b541315512b4ab294b99e68639aab3f5752b2fade448892951e9b5c861cbc2e23d528b92ac7d204655ecf45355731266b793f294974e8a355cd45a53f5554d25e865342f986a7da6964fd5f99ca55317)
(br 104
(br 148
(k 7 13 0xa928e9a96a4c9927512b919e5352546927408bab5454a71431ac3e8d625b93b397e7e28295b22b498eaa9534d4b62a5aadc9f99ed996a27ebaa4e9c99e8d2d52db88994cd3f10d48c544799e8513249a9aa949cd2b3)
(k 8 15 0x5e4725496644d242c9663591f5105a9676f1fe92a7c950d306d293b22afa6e5c95251cb32a4b79695346cc14dcb99c86d2748d2dc9c96647cb50faca1a9908696a63d356595a4e54972998d0ab34d56ccf968a7a7e47a1b4d5944fe5a67aca51d6d3330672a511a5849fd35175294e11b4d5c53b45d37548a92dd334b54d2346ce9e6391e6090eada953f9c8732dc49aa45b953694dc5b9668da369287cd493a7e8b9365b93f30502a6a2a679173046949ca1a9ab945493a2b395297957447a8695adccd27a2953d2165a9cacab92750d1159289f99e479479f6ce5a29a47a5a9113e4e99acd3341))
(br 134
(k 0 0 0x0)
(br 96
(br 138
(k 6 9 0x24ea6ab21f54d54afaa51125864eac851c6caad46728baf49cafb1d24e878994dcfeab4c9228798ec52967741)
(br 139
(k 7 13 0x2645cef2a1c9d6724eb089125ca74ad8a9298f1d0e2b098a4be6651a873509da4f410a329ef20fb6952cd67aacad3355055957d5149d3329eabc4e3a24e552ec89039a3d61246d2715ec84a9029d0e34d658a3899a126a9315595063a938ab2fd0f4ac21d465554e49946814756961c6d411695499adc976a095b439a89ada5515751d53559159aaa3a2873d5448dc7561b4aa54b31)
(k 8 18 0x95a4ab0cd543312a092550502b4cc4b903fd1d7a09925c8fa3ab24994a63ac3698eaaa0b34994ac75141d48151722d295a514c728d6f23d7a8ee1c2f36163e668dafeb7d5403d368fa52a3c7f3aaf256da66a5b4388d0c9c7131cab097264891cf2663a727fa3aa6bd3144f593bc83cda54aaca7253d274e57f544a893713d2736a66af872ab1c43d2cc9744e4d7b3504cb1535544a3294852fcb5c98586769ead75f09ad87274f4ba731d90a1f13)))
(br 135
(k 0 0 0x0)
(br 92
(k 8 15 0x1472cc25d8a8d98e59ac229e5f91f99a8c74137696152d529025e8b54e4629663155f265614ba73698ec846f2a526439564dabe3f8992d51e1fc34a4a2e97aafa67512669a408a6d9c99186bc9a328ab4aa325afa4e7f4ac5e93293a3c256a6b426f13ce293d3d2e2a49917448a42a8c9c5a8992d64e4b9528f5997f29136afade5e8a1a6c994bac229ec549d2526d550a2a6c995f57b439f8a0d0d3d44c17f139da829f9691bd3fa1a6cb3a7e478d2979694feaa5068671528af9064c84ca6c48a665aa4240a7a93bed0da112759cd6ac9362a49396b4d2051eaf921554813021eaae6193299a429394da8df686890811bc548a948a8a9323e964bd4526e56909462a34b57cb0a4b4f899592be5489b2a4a3beaf4991c4206fa5493a378e293a1a5e5317)
(br 139
(k 8 13 0x135b4aab4323cb5126994ba663aaae6f6fa4a92f431f67e8a89f92eb4cd51524ce3612c252e9e44d2b4cece52d2d4ceaa5357d55471a1d444ce96a6955a8a7e892b459254695453f15a3a91343be85e9d4a79a8a1912ad49a4457e36a796149e86a88c9ae63aaa22453325c892d6fa51d0e7e8115a3e956a8a6a8e8de29ab52151d2662d3435552f24ab48f4984d1f51d1569588da4e3b693a8a1d5d5f4fd270e31d09322e66a1946ad409574cd434d55313354eaea1a151b11bc78be2d37545555ac8b4d0d2b9aab464d278daa2a192b50e66a9d351b31)
(k 8 13 0x2a2512447f23eceb7922959163797b58539a787f2d48f2ac8d5e49aa46d2970bc9fd335ecf655aa6055af48d5ad1d350f6558ea49ccc4b8ea45ace9991eabd3d2250c8f4cea34d1864c9515c4a6a45262f2b4dc4245323a8ca34d3cbe11a4b2a234a4d1eb3016f1b4ad3f24a451a4c8d2237515e46f52e269fa769b9842e75797a6f3128d86089d86af7b4aca34c45c65e55ca38995795afaa5d45272c297856a34dea58752648d1bd264bd4955d3b5353f54c4ba62569332b5ba469f15))))))))
(br 135
(br 124
(k 0 0 0x0)
(br 128
(br 148
(k 8 15 0xc316653d563d913332bca7ae66194130d1f9dac630e665047b24aa6aca9dd8d335ccc3afa6c379315056153d3b2acb33f94a53c92a629ea9eb0a9b4b2833b4b899abab2dcc52e9b3d2b5792ac9d1ad2e1ba9a998ff4f102aa8619fe676307f61acaa094a16161b045d2b5414bceef6304351647d2cc530fe832b4890f69d8478f5825683d47d311d5126f27a53459a794107abcabaa0d8c692b4555252747b4fa5a5a1f4830b21ab0cad9da5f12a913d1d522959314ac7d1bd8b3d84e95a2e97a7d1a483122a6b0d2e11e6125c8315a4db0d4a256999cc50479268a91e4fb6330d66b7)
(k 8 19 0x25d6e46952a6af45697250956d53142f6b654a964695b95ac22045eeb73d1dc8d1732b6255f1bec74111a49541584a54b8bd234c14c4ad2254d1be36c317fa68b1aaaaccf5255e945156a4d84a6adb5ba0cce0e9891228aaaa4a8acaafac491a8fa5a4c4935252d25a989be9e528a6ac2ab25ca797a5c8de54a4ca50c55e4a195a3637d8e820b724e368fa8b4d5843f95e529265ba628dd0666236971b412eb71fc9b2bd45a6a3446d2ebd2b423e8146c915b89b29e4dcc52e44a95873b0bd4b8975b9365bd1b4951a26d7d0378d652a629754c6d4531d265054f4f498a9ea2cec2dca513d50696a94bc6d862b2b6a3650af4234c38d97263b1331056d2b4094b45a6aea8dd066717))
(br 148
(br 133
(k 5 10 0xb31672b2353730c5795e6b29c8d60a2e2bd668a85069eb34bd335cd3d5b9e725)
(k 8 15 0x27689952b93048d2824484091248a3d1f165524bd8325112579569f8d68f9662c29eaf37b2cd71624c127a2cebf1f060cc6be9faf695262a396e4b85f8d6811471eae28d449662054114158451bda3f4d2973f2cccb2554b0c4748d4996ea08a7cc426d354b8c646b058617922552932dd79537028a8b24493aa0aaa1264d9f55529f3560b0e9624a5ba629395a67170be60902529124b8fe57898a9a8b94b330bf4f6cf4725c67ceeb190629a7a5f91e338ff3f040dae3a4693a8baef4f558b2a448d31c615849f98e99a2e92c74b323ea7d04166790c561264a2126752751d2628d26c993094a27e97295020f26926c7d07d9f98e8bae24da35238914a59a2ab28ca9eaaa29225d1532a44a50ca96a063a988598ca4dd253b47ca514555136999175f9665569f3146847e7e9709da7acc99a0ded6ef3))
(br 116
(br 142
(k 8 16 0x5849fa2a49a621a9824bae48d07b19cc229f333793a9292e1dc6f4fc5b19c8f25e2eab2962969e598755ca8209726912812cca52658fb0afa07f5de9ebea82ab125135565f49719c8f49ae44c5335591e5094a1d4812958f3792e4cd86f69baa4132af45d252f502598408e242a5ca14e84ea5c9320caf26572469414c58e5851353ed65293299a8244ec2be9dd3f226928c28d4f424b4f59a7e44c994fcee7f13d608ea4e8f64b8bec4d5b9fa6d575f05066e5d2644dd836b4c45046f4cd8247a0556c7b14045adc5d2555a8b3d47d2d4eed22b2a2c957356d2d12e8ad2411f179ea4a63a8b814889fc955b5f5174cc12e6293a5293281246d33db88999326d27aa525cb3b0840a6c994f44f4c2b35749f9668ba5e8209d31cb3254ea9118a294b92745325e7a811c4999032d0b92a497b0d042ccc7c5a3662b7)
(k 7 19 0x98a942b2b8cc54352c5d2d1847d02de7b2daca649ead2408b9a9f2d5c53d1363fa85912242dc69c093a26e22a5ea922e9b31c6350af6b2988978ded0dc430a054359d1747d5f56d4b51d2f58edeb6a6e18a4ed3cbf4dca9226628da6a1615b50d473da9e5b91758d2e0b749d3d3d23cd159dbc51ece59a629fa9eaca17371714e89d4cb1a629712c6c2d7d0285d168325))
(k 6 11 0xa950c50e36a2b0e4a187258e98a5c85988d26515619432568d048e89ba36ac9571d619422ded250d2d2b5354744d3b4cdab31)))))
(br 150
(br 108
(k 0 0 0x0)
(br 124
(br 139
(br 152
(k 8 16 0xa7aa75924cf34cd3b235528e8de4393f189ac92679d3d394daac12f5951cb524d1f4d97e1269729c928917995a8fafd52c329e57d4f102388c23e912b7d451a2f23896b9d5486f5148d61cbf16f9da8b6d29e99aaeac97e54a835f8d89b31ca19ca943089ac6aa25083ea44b55490e0bb40a3e50a729b2fc972a4b792e47d336dd2553eaa55e7e91568549c4b524431c9ead08f55a3e99abe8510a56ade5655fa7c6d395288514a99a7e92aac5f47c730ad48afc2bf4f8d90a8fa7e92a5d72b7)
(k 8 16 0x13b474294ab53552b790e2fc558de508e243e24a12b54d4b95242d3d6eb923ce91d24ac4ae9aaba5eb7545724d899de52f26ce98e91b1f0aba78b7aa271179a8942b68a9ab90e97ced4a9c9d22fce922c970bfabaa5862dd5157c5f27663a42bf47c0e6b750cbc9726c9f97e8fa9e53d455b642af89316eaf90249a5c9b16eafa851f38dad733d0ad18481bd87d505555e8b52f48928253cbf48aa51f6189da7f552e2a08bfbcaa4ad97e53d2b5056b4fd2eb747d7325))
(k 8 17 0x14f5092eaf26731097a154da78ba45a4ab6a86b930c1fd454bd2228b5f4bc9da8a97d3d4a5cc6c495565091697850cbc5095697a4a2835f4be3eb9a78aaaf2a4c6d6b2bcab4bc488f244abf25a288da7ea3a66b71ec932ae6257c48ae2a08d62e48d2d4ad24d3f98c95514d5679dc1d1d2d6aea929fa828d9867993525e94a9a256a99f5254bd52b70b72a5514a6aa9ea944ad2ea59562829eadca95b4ab4dea68da5eb90a6a4686a8a6a9ba36c3a79b6284c35444dd2bb5a5e1568fdad2fa8ae4e98e824aab4bd227d2245793f21d4326e6f4bd22ad3a492abd4f505565f94e798f65e92640586a912eb59b626e97d45255049b55ae425c1f4bf6857138ab6da2a47d2e543aaa824be7a30e02a52563794e2b5269a836ab4a71c53d5c5414e54a74a867715))
(br 128
(k 8 18 0x5954b6287d94c6d3549586972aca12e42acb94a430e86b2ae655aa69aa5e5e46a562e5298f8549732f285438da953f14a62a4a4ca1aa0a969094147d72a48a694db7aaeb0c7e6a1871b52d3f4cd1f94d15311739796f54d2f55a8225e3cd347d21d7216e990a5516563f94643d061a99a5214e57936a54c58933d3505bde55352a4a9899e33cc597aacc329a4c95e869425ea34a6af2b797a29aa514a6295a9fa1a32a645295b2997a5e421ada0aa4ad2be15331a7939132bd25ea7ebd469eb0eafb474f4bd471f5671bcfea5a52a94bb0ca11151b556b933c2b51a5c9525084684e5497caba782a74f30d335bab4775565e67a96373b)
(br 116
(br 137
(k 8 16 0x4c49b2bc28a623c95e15ec98fe24c753540aac3f953a69422ad4f1f57b30e6a9b9372346555c4924ca1142284fe1b892abd845795e77286ae5992e478fa98cdc995358b2ccfe0fe752569fa9e22b4f2bd35b0e4d22ab8eaa5214a45441947d488e3499484492e2266aa5952ab112488a7291c4c74693b0bbb68ca0cb614bcd577235294cad4cf27e5148f1cc6d1e4a91fcc723549a696620426d3f4e4a940a5d351c48d07f23c9b9fa84b38e81cd2ebfa3e479165d9665a8c4a2425cab44a05374d17945c429769bbea3a15f4dac37945c28a7bbca2e899acfe42bd)
(k 8 16 0x94a244bd475bcbf92a7e949229aa256154ca91b69ec328427f295a952a697aa9a5727282a6abe4498ac0922266a79892de9aabaa4c5b0a722faa9d6d4d5a456efa31527a9a9f411369398a48829d355754d865694c75210605031d55834a45ac9262492e4696f1d54a4331053d27a8cd56d2ad310c74891e55c751aacac211d2369a4c88a98ab29117e46942989268f55c5e65697a9a525869889108fb0a632b264b34be3aab54a5315099cee830d))
(br 104
(k 8 20 0xa3454550e4ad67a655f4dd353b47f2a4c719e6aa2a3545654699b3c633b53244abc21a77a148141d6e4994e639124350725683a6e5388686a6483a1b392255ea505959f594d4934c966488acc354a244a52bdab270a887252a64b32a525ac84555e49a7eafd253b295ab1319e92a923c912549729a92614990c4c835b4a54353b6aad4c31412643986a927784cd6e5189fa56398f2a35cd76cf534c73b4890a1a8329264398691277b0c06e36a66851cca930c392d61aa6a96768393722448b54a8999949aab29370d9382b4a79094a54976d54a44e6b254d51295594e65292b3e268d)
(br 92
(br 139
(k 8 20 0x12f23f212941073b52c754c559bca7a628ea0974c98a219da977392b2652aa695d0533039afc2e98a21cbf0daab3a842afc6125cab52cae6290c752918a485394ba96485315867e1512a47598c75554e4b89314d95293a957d5f8834f4c549d1b062a5c892147390a654b9280db1d505028a824ce31d4854abf136be98aa5ab6978fb0c544c52a26292e5728e56a0858553146a2c4ab29fb0b135b63a21c2ad02c322ab4a3e9f93bbcd064a054d34a51f4871c6c31394862a5c8916e6198b3b47c628aaa6c92b169b1390af452c2669f534757915d2e8f97e5a42568145551a7ab2a39ca6605aced332ad5f4e52793048e4e9e585575c6765da7246d474e5462d6671d0971e54a48a721398ea8d454cc91498c592a932bc28d1e1e4a34b97e57aacb7a6d4e62ed)
(br 146
(k 0 0 0x0)
(br 118
(k 6 11 0x16aa8cec55b065a92f1b49d3323aacac249c9131cb321cab506c2bcc6d439494254d4750d95354a096ebf25c8dc752b51d3f49d37a99866aaae6315)
(k 8 17 0x61a5e9582eebf790afa8af72b4bc52d3b5585296aab22c3194a9fa8ea0adee64fd474ac52a8ec1a7e1fd6b3b49cc60e99a521575f5ed6b2d62a25fce5214fca8abe544a92cca1486c353498a886b6724295a7f79272a6b14a50b32786a62ccca8a429f94ac498a29e5fd44a99c9f556bd29ab48e2379021fc7726c5d1c51f9894a9fa4257c873143b9319fa426f2443f2624c58abe94d2cd31a8898ac289122b31b6be7f558bdaa69da7e48aa44869ebeafe8fa62c514b8f88b149b5a72b359c6f5ee9f512a213c475e43fc7c91b0949314993264f61cfe37b16bc9376190a7e564a5246635f4b93129a9ca42a4a2a98d453f0b0da54d54d49948a598a7f5f5fb0e271d))))
(k 7 18 0x2b2ab14facabe8faa217f6b2352ac38ec4c52a66ab9271564ce6f134eea2227814cd3b1615a9463faae99de502a0c34a08aac4d57352dd5b505475151b4ad496aa625e94912f2b13455a77133163a7680bb4fd8b3ba0c953547464d8356ec2b9a4a2b2b2ceca35454551d5b1e442cce628fbb55344c5cca32ec972fe4a1ec8d55d5954c9aaae268eaf62f21)))))))
(br 95
(br 124
(br 137
(br 97
(k 7 12 0x8ba5aba9cab4a52f49102fb7ba9cdcde2b92e57498a051f1d4891f56a97af9267f12e528a5569573509194a4aa8a729a96a2a2a5ca51b4e66e12540a6a8b26a9ba2a9da729f9fe3e052ca539b09842b47d4594e5298744a05475ad4b5eca545551949475651592a46aa2b47f0c8a73371c4fea59e4a503f922814d469568793ed544dcfa1e45114c6956ad662a9)
(k 8 13 0xad4894e7f152a89294fd3d0f6a9af94290a731752c8e8ad1fd1729cb5a8a4e8a2b8a739a2aaba725492227846a6b5f2d4a94e57626a46a62b09f4912d427631ad73522ac65ed552615798aa55116c1f4aba8b5547c6394a7e1c6635f4e62ea516b5dcde9d8912853114660d7492c0ebe2baa7a2e90ad67d0c105eeea595f25468952853914baaa6325272246967d54892a6290a2aa589cd554b57ca58da3fdac468fe90c95824dd6b52d39549f66aab))
(br 139
(k 8 18 0x2847113d9d87d5d4b6a86549c662a8a9447d3127698a7b614ad6d46ce9535529295b126135514bd3d6ea1ae425d4a24a749b51f25543135723ca5c98a523e96a9ca94a75b8c65e9162db1f50c2f483bca9b25123313a552c30835b8da08920c81245562eaa448942498989154d565210da17d0629d3d2eb75c83e9134f20c5451a54a3f3b16c31ef250e8a48b4b294e4ae8aba367491552568e9b692b56d3b2a6a29ccc54a05a89a81242242613692ab91e52e5395a2e4ad48adc8b01ba7645aba9a15a3ecc5515a931504954a4bba0d1b48aa587554742a56e798b5206913063a2ac9718c4885f23e219cd2eb75c89eaf2b0a3f2904bade7b1d33a5091db09d2569123cd5746c5696d3953eab3152825d4a712d415a7320d221351d24a409d298ad4296628ea3e92886b94badc9c855eaaa0a44790fab598aa5875f)
(k 7 18 0x2463aa1add1b26e79a3e504a9a824badd5152cf312279854d21546aa50adcf3a79172b4dd7254cf38ea362b29aa96a0a3aab01c543433f87a9295aa58a6bd5c95653a6a932a29e9d2a18a1a4c2868daaa6a6f2ad37a793755d1b3a54e4f539a0a96760b74bae4bd0c7a4d5a8eab214d8fab4a53cd295ba4447cc29ba969dab2b48752949ea9a9da5682276a0c7c52cdd229aaa58715)))
(br 142
(br 160
(br 116
(k 6 10 0x26f593aaa55f2dc9d1694852e4298e1f53a90adcab31d725793d1ccaf2e44d4a5821ecc1134972755317)
(k 8 16 0x2bf49434ed2f5334ed151a5174e4b4a568d85ba5e4a9f895ade62998b0cac9ca9ac2ac258712a8cce1aa4a2aa909728c9b12c630de25aa4fa0229bc933eca51b1351a4ad3b46c4d1424f53111529348729b04d379374acfa8daa54ac1045d6b92a56989da7d2a61370731922b5a6255848903258ba856e13a971ac989365b90a7d2345961982d90c35dd838f81f67e98894a5d318fb0cc181a8e26c48aa652976428fe90a4e933644ee7e24c7f90a9625db2b7838a693a49a4f254f4a51c499a569daa654ab6b6c7d2113bbca9a8d93f9894b4cd4a2e8ea49a2a9b54d5b40c52a06ad8ba98a2aa98fb0c2e6a7c6e62a8a4e40d39252a5a8aadadb4d0549d52aad9319992639a8a8ad863e5cd2b56d312630392ade2eb9))
(br 175
(br 116
(k 6 13 0x2843f96e4e953335e52530ea6b09579c9224bab69aa9e4e5359298e9089fa5d3354d6114d4fd8b4dce41c6d22e6c34b9e95756d534fc5b4cc2b6895953d559722e48d54c5b4ea966317)
(br 108
(k 7 14 0x4952283a923896ab88b225d073b5721ccea4097255a372547c24f3f318e69e9230750adcc123410a4b9da99916a13eae2cf02a6a33d3ea6a9488916b4e6d2b98f848da57d274b5644bcafac8a7ea6a064a1961ac3)
(k 8 17 0x107224bd45c215aa679768b9131328e169b0aa2b8a7ec3a5ad6a9a66294a6961534595e581546d20f53b62d594944aad48f93aa9a3662c38996309b5848511a41146673186aa49ca36227294e51b928a546d6a1579f94aa95752714b390533d96a5285f26eaf2999b042ded2a6ae627b6912aa2d8571b48af99ce5778fa7ead9de2ba42a9a8da95ad4e4634fcbb9884ed8354ca6379db3f46ca52ec5dad60e60a4207f13c714f67e31aa73122c41d4d908a2bd2a4a6952b8aa258571494815e4b0ae2488fe97576d25a53f536420974d9521d44baaec9aba811e87f0ea448fe40ac248aa4a3692944b9265292a22495548aba4ab0922511b440a5cfeb521662c330626b9)))
(k 8 18 0x32a67251c53d0b5a89510a98ba4a29a4bd46273941d7ab94d4c115d9a81bd5692aa45e952b88e29ccd62e9dbccd922f694fe4a52ae2a4a2a98949456a2544a8c4d1522f695f6c2c2a7e29b135253fa8a2b2913f293515c627315ca6a152b6c7d4d0b4aa6a2c896b254d4aca6a94cc5b227b1774b0c47d25455338b84551f48aae999714fd25535519cc5d0712583cc57212ec356d4d2850717c1725a93a975358683c95314ac9b5ddb2052a74974088aa74975084992eb948c5d3b74add2733c355394ed474cd6d3b4a91aa76ae52555877a26b96198210a9ca94a92522eb04c36787d30dd337)))
(br 148
(br 139
(br 92
(k 8 13 0x29e2ba4c812448f2bc972ad3334a2a9c8ae40a42a8893206829b13125c4c4a3a1ddd265581bebe55a8c970a3afa6695a2a4ba4cafa9bb4104e6a1a26499613bc97544ae9989747d1313648c96be227214951524a77a66a29139095eaa4952b49e82bd256749212429fd141c6d2a6a434f2a6b29b33134a2a25d312951511548a8a9089e9f5074fa0a4eb716ea6a8a62c54527a6d7e268da7e8a89b2dc912add214679a0628e8657102a093a2045124696831221a4899225a9b2a2a052e9f95d46c9b2dc9198d7e4ac3)
(k 8 21 0x5653161adc296b9912a6935c8a5c9d2254d4568629b672d2a6a2b43544585225aaa34baca06c39292786a560c0d7e9a13b6955d5151c8fd358667c96264cc4952286a0699a4eb744c46d4115aa6d0d0392a1a99b0e6238aa4ed484494a1cc447468519074549c3d9213ecf533584554e331528bdccd4349c93af6b0aa6a1aa31367b04a1aaa9e8c11154e55e39982069a1a6a4891aaf304b7a5a953fa782aeaa9b1d416d352bd33bd95d55ea25b92ea6a954324662e9))
(k 8 21 0x29624e98b0cb71264b96f5331ca35ca42172a1936bd93a5b8fe48d3d73495e654c544ad33989da283313b533102429a41a47f519f6764cc3f9469bced59169a3ab331256256aba62a31ce769393199a055274828e769388d204696454109ba83535196e4d88d2147d55a773199aa4ed484b3a564ad4355cef999411f4b53bd379daaa2bf332d64ec1529b2204a54dd2126cab28c9d4c53b2b4ac93ba0a069985050b476866224b374cccaa67434ee6e93a9a27cc5035549d931998974134ac249c10a395547d5055651ccd3b528ad0fa429ed0326e51a666513b4c66651a7a29d0502a961c342d52b40aa298925294b51364cd032564a5194a5ad7d3754c5aa66928fe1a47b4d9af4552b4dd1a7d6097b4cd1526692b04c32d7512a3372a69da86b5a06929494c5372f69994a46aa74da8d7d531347d1b))
(br 118
(k 6 20 0x52c3429687174ac51e6290a8229642b9a8298a4a3494aa9a665a95a50ced4386925435334855328a55aa686cc62ec130d07364117aaa866acae725049bb0c9ba0e61a5651aac9345e62b9)
(br 139
(k 8 18 0x61a629581365755cad415ea4e60ae44d51a0f646cac1b6f6a8cc54a8fba40309769a9eae4b52750274d048d5b8f636447db213f3e92aa6b644c69acbaaa9f8fab91ee82812b48d618bba74c309330d3b7d5446192651a8a4ea874104d9b5722d96a63ba48d2457a60c940a8a67799da054726654aa6a8a862f69b65d43266a99da968293c347998614d9eaaaa289b06136a7e61926b792ae4c13a682156f349cc346a264ec1cd3ba9841d0d33a093b0a1d3ea6a2d04cca86ab897536ab1346d86b9304b284eb0b655c5699e897a68ad95b5ee9a4b5a5514d6aae95293b126a289ca6e772557d1b4cc0d27b1bc8936a6611a8956535596bf1317d506864e49b50e7617da1ab29b4ec1cd36d2aa28a98693b26a1d064a50d2524f4d28430e4e4d8a1b2a4a17d61a6c24d1652a4b27a6d5626b93a57b21)
(k 5 12 0x14516b3cab229d5327557130c3a096ea293a1f54a54caba96ba7d184754962a5a97a8fbccd9))))))
(br 90
(br 128
(k 0 0 0x0)
(br 160
(br 134
(k 7 16 0x8dc74c521ced35438ac24753d132498fb3b52931474532953d61aa495aa2a28b23c8c320d2b132af12a509324993ca3b7852a6531524544ee95a8eb094b1d0f252a7aa4ac3293b6ba0e2508caa4af2690af3494b3b474e2d4af2b0a6329314ed18a994bb0457952d1)
(br 133
(k 4 5 0x4a48d1f45364ab74dcb9)
(br 139
(br 146
(k 8 20 0x2769b029f7d629769a31556549263eae45357213ab6a7a4d95e995364ef347493942a1a427c9d23e52109360952a13a536bd12746e4210e9fa4eb3c75b2097b9a8695aceaf95f2774a6216d3ca6df2b712a41922988824da427494d1f45b7c90352c4194317cbcf90c5a6a425f0c55c9f245a6a499431834b4d894d354b54a064f3b93b4a5312beaba4e2dee6a79570346c304d98fd2d0e28646b04c53655e304a93a4d9515b29dab2a19224c98a90952749c64e827a5d40932c526cd9275721d2ab38cd92749b811c60684bab940d357d2448d6293b55131a39025488e9947d21ce92756f2903e502c526ca92de7617ab6a585ca6d0338e3e74cfd2ec3)
(k 7 12 0x2bc14397cf526a3a9f272dd3f27a5b860cf46ca5d515b53336572c33146c942b78fc745e8b4a9b3d1264098ab99da665bd534fdd3212de434d4ee864697aae94a959d2aca8a142baa6cc32e47d6945b9025c94a26cfa50d748d025d02c52a4932371e5bd3662f9))
(k 7 18 0x93ca48d0a598be4ab2e4ed09eaad72988b92649b4c54d1458fa7e8d8b5d7ca912e9fa049b5c95f2a4b726cfb2561c7421e06ad90695a7657aa24696e2aced294bb0611d5524395d778fe930bc8ea2ca927d26d9557d0ea9a8e52a7aa15356e5cb64998ea669a94f1331d23a99ae6420fa5ca9a97cc5212ac0b720db4793657d3ea9a5b5725ec95f307))))
(br 165
(br 134
(k 0 0 0x0)
(br 118
(k 0 0 0x0)
(br 124
(k 8 14 0x2854aa3a4a55cc44c4a15b9331d097a76a6c7e6216e914d56164424d2f2bc8bb6a9a5bcc64b073ccc328a62952b6a9a5ea4a09e488ea218be9b1514aa624c98248abc2fa7e8f9294c47d22d3674837a54994c545628c115331314e99aa5d86294bd3cd4d14d94a6351129a383793c5f9da6c4792aa9145988a2408ad3a583354989aabe3f2942f63cbd4ac4d4a5b69d207fa74d8ee52952489d256d7c9e9724a98a563b8d64d86b1de621f8b624aa2892652b3a66aaf2a624ca53cc7e549224d89126eee8f11e4895a3ea626a92b3a579645374cd4951531628a6a05492b56d14d4495a3e8f2479ab314ace99a9bd5713)
(br 142
(k 8 15 0x9b44c41ae255902871224fc40a269f9dd52932bc2251a389368d8a8c7d470ee6248149a92acd7d72c32dc448fa38a9211f5ee4a891c53d6088fa6cb30469367d25662a789b47cb313cb992a7aa4b04262972acb3256be57d1f254dea3aa5862a31f2265b8b78fa4f3d044b825c9868993655abf812e58db0d35521123e874512e583258bca407550d24a55b52b315594c56e172c113db4a9ab696e62c7c207024dc9446e4a8f97294cc586d9)
(k 7 19 0x14d4d4a12f4638226de8d2f69a5cd446193529b5949cbd11363a4f51749731730460a6e49d3a5847d2746fae82254a2e956afa6844922958de29d441ed5ec146844ac2c12dc097d651f549b34d2bd024e9222349b56535136a3a6b4d11a8fa1d82c307d4fd86182c0d3497b89825391e2bac24996e61cf64e958b7d35773044592e2f8c63788952932af898225221a4c338a9449986c1a7ba62f2935531)))))
(br 155
(br 124
(k 8 14 0x2629daae4a529428dc1c634ad293ccc347d1d29a0de3fd854dbdaae294468fe977995e6a8b0a6a818fcacdb64279b2e0da4f2a66a99a5281e3c2628ecfc632793355c6340d5e1036126d59474aecd4f340cff5f252a889b316de5447d31481ae8810b9b0ad69a9e67f26cc54ba066f5589930447cf33f94a4d984315572653326a29d7cfea926a7487498b21b6a620a2379027d1d48931499ae874cd53fa68af9647d4c4af132c547d3f8ea5d8713)
(k 8 17 0x49d2515237a363fa0d2710d72a39da9aa666cc1cbd1651fd3b5154349c4ba8e61acb3517d23f5d60a86b293a49c47d6126d469b29798293214babac14fd4d2a45cb54c516198abe52933215fd455751f4fd2e149afada614f535135204b92a75f3fa3e9fa5d820ff570b0ae4813fa6ab6cc53f54b0e3a6cc4c53a5e92a930b056543218e8a8ced6b4acd144c1a686b5aa668a768eaae52932a994827689a5d2f42d82aca3a5da4e4c8ca9a5575ad2f49471264a5474d154ca4d53b71b0d))
(br 124
(br 137
(k 8 16 0x5eaa45ea9b5f1863e93b51cc311b4d5f559c0a056d099aad3f51c93355125e5495f55917951e7e9dab35fc0a2e9103e92b79b69b28b84b629022349da7e40aaebec10a5b094fbd95e28ea928e99d8503575452948d2f54917517d0ac28194ac1af8f34cd572be79d8ca9a8ca4a111a244d95695d5b48d5654754cd52d8abb18529ec46ac6931fcc51573fb0c1ab5daf93b31559b6a06abc788b92647a3f5723f33a6cc4b5a6630c62c5d334a6f65d9e622ea991a49ab33f4ad6bb68b2ad699c5d472eea3210a1528fa06d52a5d4d2a5263048124ca9102ce9d260a5d86818448f321090a5c4f448f2549450309e4b9d20f4fa8194ac11035755e3295a0f4a9484fa52a055735)
(k 8 14 0x157310a6c853b5794a8da8a2264a485352a44d243511368998c1cbd2e4c31722e68ad2aba0919f96e40aaf4d16c5ba768f8a19f54d1b52ec3928ab2864fd1f28ebea3f434b95ac32f48d2ee422eaa5494910b726ea24491a30cc78b65da3697a9eb7c6ab42a47d5bc922464a61aa55116d21234bb25d1b56db446d53286bea886194aba97525d29574bd3311a4dced5fc7d7448a42aca6661a36135292ecc55bd366317))
(br 148
(k 8 17 0x49c869a4e956a8890aa260abc9b528ab54455926379a4a8a4e9093644a951b131868982b23e93d862572f52d8552aba422c238a055711a95aaea89f44eeba4ba0695821ea626939a41dd2b89a5e30aba99aae93a95830d2f51f46c47d254ba62aea4e12f529876113189a3697abaa199ea8c95715484cec3271bd570bea6b5d89a862871310ea6c952e30a1a998b0c349b4d51b4c64ec30484fac7a9b25448e293d7c8f89aa68da6695af5824d54317722ebaa6d3d3356425d51234af17c9d2dcd20632153c97aa2713054a99c9dd3170af678f6448e913baea4eb7cbd03529730b)
(k 7 17 0x9d5442266a2a2bd74c5c49d1b0b3642bf4993a7644ada6cb546cc34a52e4266694d47944d276a84d982bd5154328ed0aca9f93f50d654aca1a7e95a751b4d1365851232cd5e6ac95930c2764e55dbd5331d7d30dd248a3e8d2e40774da8693c4d724496f09d4f4c32e52f22e9b2774a9414325596b226c1bc8f4daa66098f134bc654f4c374a3ebd8b8d521a4354a349ab272e61721)))))))
(br 85
(br 160
(br 134
(k 8 15 0x3546911d2c8d2929326aabd1522e5151528d3152c04c34a48e94a167bca565ecb7296c31d2c25bcc6661534e561d2a7aab9fc26e81619374ad4aa32c2b58a526253b9aaed2cce76a923614aa118b175468a76899952a55355714aa1494ed9888d9f43e98a99252ab9148d4dabea8952a6a42932c22a4c54dc8d8da7e95d1c95869544350944aea2594d8b3b524d5f45954552a58e97d0ca299063b98a0ca3ba349726502af5ac4a499266a94c45940b0ced252509322c81347d999dd2b54a943e88a2691a4e46125c735298a1a499474a5029aaf67999f6520a6dcebab3aae54673338b92976a6e76c1)
(br 139
(br 128
(k 7 13 0x15e8aa3697cec15cda5193630942bd264796296e54ae50309d315029a8a946a07310e65ba06418aaced454c46392e418ef2f40c5b93663a8a81d3c9e2dd031365bd3d1e234b72a43590e478ef3340d5ea5)
(br 146
(k 8 19 0x71a06b92748d4d43051a6293a548a9304b9264c53b8c12e49952cc54bb0c49ee6719e649d030974c6e6b738d7252c74a6225dcd036184da763a4e361d6c93aa2a68a957d5149f1e62a3a206a5c9d6d3e4e9316fa0b99da966d25ce35bdce7eb395f5c982a8a4e9084852e39ae56f734acc520c21d7298b8cf3276a593a548d631840a96abae654ae4f962a6a74b0d03a793c16e79d3e3abba569d9827c8973cc7c8a3516764ca9679b146327254a56a592e719e6b75c93145425d72609f29897b0e76f65d1b2dc399827c8f925ca9bdcfe77734acf34d9bca7881add22798f3439f218290af4e3314f34d862a8c10320a566d25ee6b726cf3305728f262129548c61792a35d2d31484c5619424c5e651a06af)
(k 7 16 0x1bd2f57d6d30d334a48f29e53d4b57e3a97ba5271421366292ec2a791a2ae99ae48da68c718a4d5827c88e8dd524ed5c62ace5b9f24e88ecfc6f2bd533340dd28da2b31263735e4c54c4e91e698abd3b67d4f8eb1eb7a72978a7a5d3b2c2a6a67317ca6b2b)))
(k 8 21 0xa9ddd5f53d270b5a36855d421cb7598f639a6295937255082e8eb75245494c5395c95f2f21b6cea79529acfd311bd1b61c75374bc54840cc49916e62acca95c81ac7353c875b93c2146125d6e439428f1dd4b01484f92da1fcaf4acef2949daa6a5cfe3a99a4e03fe4e7a2cc748eae6420ee29f6d4d55f9fc95674cca17c83fced354be03072e60df3f2bc2d73f618c62795e4f4bd235614e54da9d3d2f9b82f7632bd3138eb72f6d9da8ea4e1015ca632f4a4c130c77a0e80c9e9630501083d4d37305de92a5e6dae4c38d8d51afb9b2ea9544c52665e4c60e4dacf0149d37484c14a4c318aae9225294263d67535250bc972b3942aa932aedad8f37dee6ea4a02f99dc54f3)))
(br 155
(br 124
(br 137
(k 8 13 0xc128c314fa6197253a5c2bea75ad366293ca9186315314f4fa2ae369426290e8ed7d022628d2854a224215429921c8d131284a9b08214d6a1b59f66aaf048ccd63af94662a4263ca8a074f4ccb09d256a9aaba7b5f0f3b6a8a9ea66af8e6b22a28763cb391a30d339894236a7a8ea075f408a9354569426ca7e6aa9caeafe54872215152a497a791525ca35155d12d5fb59f42bb8fc990ea9b0e6a7f15d41d6b08525ac3332856340ebe2be9798a665ed34a15ad074e4d94d9e6112a53645ad2f0759d3b5acc33f9366cab4e90a7a0753b0a7628ed679a866aa7d4ca35bd3f57d934cc3d1335092b28d3390dacd93cd8a6f)
(k 8 17 0x98cd54531e9fa429a95f98c94a513f2be6aaa8a526a62aab3fa9a4a31a4ddb497a9a50aa6142af958c72f5ecc315e34932609425352f5cd4c9b629bc4894246a94a4a7aa6aae3058735a781826f12c91b5a6c0f4a10a1264fe2490a5195d30d4f2bc7b6b37b144f58244890daca9cbca750a93358e96d1252658a3c9424881dded6715e4749b60a42c5b59bca911a29e5ea50af53e42a68af55d822b48729d43359dc5503))
(br 142
(k 8 15 0x1338685e9126299f6d89b05073b48114a2be4d51a8943586a798a92a2a2f74f159af8ee52b0d6d494ed5ccc477854d864b9fe2693861c4c46846d7d273ea570d60859acf132ae2fb5f99aa69ea26958cb0d54ca44d4a21e9373d2345b5868989a4e1864d2661a62813c6a932619fe275f49c1748189b156d5c9da0a4b04b94e626bd214990b5cd54789af695a4ed53b543210de3e932b584fc7ea5468814fc6515960d3d8a1bca7b4e44cfe6a30c549bcc55ad4f29c59a7ea79febee9)
(k 7 16 0x9cb044b9324ed31a89134cc69469332064e14a408d2c3594792653127689902999f5360b59f62624ea8ced69619fc89a622a31561a4aa3262ab8caa9a573354ca415954c42a365e93b7989cd64299a1ad511a234732666a4d414ea6d44fec125499274b99495262bcd0309492961aa6a2aaec19d861d5d6198ca54d51d6349d2b18695848a9f292c33123c7fa9ac6b946d218aab283a06ed)))
(br 134
(k 0 0 0x0)
(br 128
(k 6 11 0x12f989327c898cbe771540d290de4c972aea4a62c6d339ca6652a7e94a5e2a262dce9e9aa0657d2f40d6518cc5a2846aa262dcd35052cbeaa9eacf335167717)
(br 124
(k 8 16 0xa7ccc5298b2f25d3f17b4fd22c8a9e4bd3f98c1c2beae94b129fad225e56adab2aae9aa3a4bd3e569ec54c304bb055f546d2a7986319b2103690eec324c6136431f5f43922319534f2795f3655341d6f1b50e31a15455a49115a2c74f57d3f1dd366c9514ad31514d962a5cde244aba7e515326c9235353d3326c9496d92951998a9514a12953313cd99adac874794f235152624c55f3a51aa549431a7209a46e3c9ea72c528531c4932a889155c8d10e318ef25284e94c6be8124a143694ad2562a52989b2999bc98a4ac09d2a28368a6c524a8aa56749f58206b4cda495d15334c5426ccd55f13)
(br 142
(k 8 15 0xa4aa2b0c4d3329eb0a9b615dc8f53d3f5462e5b967250af89cc459ca8c94518b85e9bcb323caf89887171584a1a7a7f132be72838ab926a11129ea8e54da427eb394abfda626c34ce62b905091b4f4fd2989abe978de24c9aa7e94c4d2f9283eabc273699f9522a45357d526ce8ba255f131bd2f6198ac110e122a8d3cc14c4a3cfc314a9a7a629aa53695ac62df5319f8146b2c5304328eea997c95864691e50a56d915e2f67d1bd35129bda6b31a78be91a50a6ac8d744d5613a98e62cc65eb5863cbd393429ada52927ebbb1647cf424aa6cbd613152914ab74d55f2b18b4a722b89392fa94ae3a52d8a51cc912353b4f8b9695957153c95a72c5aae638af23e6a8d2624c6ae9f845d2544a9e9f9263aa46d2a94a545112608894ae6232b1626e9)
(k 8 16 0x14515ec19a9324ec4cb926cb72b4bd49c27ab949ea6046922c1579734f53431d5e3791e5caaf135dc9d749b3172a40a9a68faa94c4c72f66af389a768da06949da60844da53f22676b36a28b4cd4bd2b53d545865cb0418a60cd586d90a8cd6265c87b5dc5ccbc5eb0eb2e90d93a4b9a8a8a1b2c353cbd4fd450d92a5514bae4e9408e94fc74a24a2a26234bd619de974888f081514913eb0ced60ca62f252daa6a7a60986a898e769aa16e87093d4cb3a3bb4a930e622454f0a8d65864795e5bc9527262939860e6b4d4cc35c966ed94a262b32504c98ab9aca6a4685c8b994ac35da7cac2e6b29494a2756da7a6a256a7cd4c7275254a6632f18a46a9e9489129d6f30d474fd4f9ac4dd315)))))))
(br 80
(br 160
(br 142
(k 8 15 0x2f4b74e53751c15f92d151b4c56ea7aa7034852b3cc99959265498d8c59c89b74a622ec974dc8718c4d8e48f08d544a654c6d5159d53584e995ac32b55d3946c4cccc633cd366f0611c4453eaa24c9855f634391353d4d9529311a46d31185394da95830d14b122548ff3f295264fd693b53d5754b454a55b97949d3d33c1495b98ca5afa6a67c6e4224ebb84893a2c6735ad3f3ec953daf93f51d6b1ed3f2e4911ccbb8e6b1ae6635aebf255c4ea49c47d4b5aebeb4a372551c51ebea5cf50eb76cc1c24d726391a4eaa65793f295734cd1b54c47d39456c28d91b2768da8c4d91a54a4e4ac1484a998e9f8975c8974dba57a989512d254a7299abca525692a36ad94a9c939b9939296669b679b247d1531d4546d534cc5a54f95a2aaba4b310c2994a2a049992aa652a628db652118e8f9214b952e94356f17)
(br 147
(k 6 14 0x16e79ada9a9db032de7e499229891a9e98226c9121c5b5ea8b1742cbebce4aa1aa6a794a2a72b4953d276160b5d565ea9cce0e9ba3e76c84287218ba62aeb1a9aa3e17b2f54dda85c5501)
(br 152
(k 7 15 0x2a62e41abe62a92cf2e4814d4529523ca1aa4a94a92751f4d48d5248ba36492e71227a5ca3e38a96ea2350d92b6c57602d504ce370d47d3697972a788d883835c4cf8aa7660e0e95bb4819269d903355618d8a2a7ab28d26d1f48d13db0b4a0db45574914f4e246a962ef9)
(br 157
(k 8 20 0x14342cf33b40bebb56d2b1a47f68a36be9269925d493cd6b6095276c351f0c742e4a9ba3f153544b9aab191747c991bc5f5ea6654c044fd155b99e4b90217325e4a37a37175e9db2127a8f83f8de9fa6ebd8a92e40a0e6dbe43cd6e2426f4dc0a39589e6f2dd3368a642732b4953368a4281679b67c9da6aabc0fa9ec944d5749d4ac22a9fce4996253d5863e09ca8cdec506d39adca992af62e49492c1c6d2753d6d98218aa1854c7c9793d4ca934330526acc556136cd57c9e676ae4a18a9cf5395150b4de4227ab930412f1f29d1b57537a195ef942e2a13941abd1b1269ea724d9db2122a9081f4da3c92630a6d3277b061a83897a86428e6389439cc5ce341c5395f1f1079e91a71c6e02a5)
(k 8 21 0x5b967013b48bac222e99a6d2f4e5830d42c8580c74352b6d53344c18b9e681846a7af942c9bbb4d58a851ac72b4dd534854b4d48bc04ed3650b3e68aaf13d2f64a2cd6316e5498aa7c6db68a9e627b43318e6499063ea8a43a94c51b72557521454494e91cc9120cc2b289a629b2958ea28a95a9e80df4299d2498ea14f92cfedaaea5680a64a53e82968680d3c754ace99eadc9d202121afa5e7991f254b9438aa7ea284552fa1ab6a9c7d1b4ac9085b927394be2aada7e549b7253a69ebd8b827aaad3d458b95eb1c855d0a1ac2a5c7c486872fa7ac68da6f157c9dab9)))))
(k 8 20 0x17ba38b5ac35f4d68e26a7d8aa732189a7e874bd1f4948ea4ea3a2699845a57134bca720d3390b54d9020f2f5ccc5275e5498a9b29dbb415b35314b92f54315e41916b7a86a58aa0e4ecbd2a49b1fc9128aae96f1fd1fb5aaf134cc8b41cf6485874e5334c51d26a81a3662d3c2653989a0eaf26217a27a6d314d6c28d93183cec294c529c62852d8581a7adf358aabe83cbd0ef90418eda4abca76aa4a469b29ea730b13513fb2a8e7c82f6f29929d65234c138e6b2153c22c973794a4c83e4fabd296be099a7a4271cfe6b1d89a16f308dcf52549da2908e94f49b49c6893693d654a989216a86349d4354cb37694729462a7b394ac9ca92ac976579ab213a63acf))
(br 133
(k 0 0 0x0)
(br 97
(k 8 15 0x1fd392420d298a05464c90a20d4328d3f54d4b290fe1cc811bc7b15534a6cb5c4cac8dea8cecb3a7e38a7a4fccaa394aa4c50815394a27ebd4d45c94ab791729899524846d564494eea95153d86bcc2e6629c84a54a74b0460ab298a52a93161a294b31214a4a24dcc4e919d595266a4349b47ce92cd1ac1274651d243474cc51a3047f0fe754ec8bb4aa4c50548fa6fa7a7e194514fd7d628b4c849d54d5d5153f3a51fafae6271d15f3f871579d216c8b1d42ca058a0fe515bc7d0fd470de34a9a8f90e9b5c8aa96c3d0754d879389b4915289f9fcaf51d5216b50cfe954958f4d4af3149dae447d514d4c52eaa41726d4d95248a962af9)
(k 8 17 0x264a55ca0690a76ed2bc81b546282436b5755b13056a462aa2a3aa57ca62929da6a9ec2e626b4a4aa088326daa6c9294c57252ae656c55254750720d214edda095d3e2692a36ad13662ae4c12a6236269298a81abca994d0a99f51fb0c4d1b41d3215b1b4c4b92bd4141d4b3b7ca1c2cd5d5153f135458e22428ed84e35395246a7ea5172a28a91fe3a949f29989a8292bcc24a4caa6528e9da40a825798a90892cbc7995eb4a4e1a4939f53298a4b29051ca4fa629394a64a90c7406f4dca4a55451b9da8a1ec8da42a4a533b54d398e9e74107f4a5539dbb582cf)))))))))))))
(br 108
(br 118
(br 142
(br 145
(br 67
(br 141
(k 6 13 0xfa35d47077757cb1cf585435214c44f6a29095157f07670feaaa42c394a9f8b54549130aaad04abcbd3caface9ca624c5412c4a5454fb5b)
(br 156
(k 6 12 0x125574d15cd5b27e31f5e689674fe2b494c49eae2a0aa2ae9a292855e067ec3ae26522c7b546922d6637d097abe7da4aea92a4ea38b1c7c3d9f4ab2d4bf9e9a345)
(k 8 16 0x13f3633149c5f85ad267e27f494c53a2aaac9e91f27a672ae82545674f4bb96a4f63f3fa499d98ae40a5a7a3e67a093a9985299d550f7519e8154a53ea65b16146798b1c5f96293a421acb15567abb9a24f49ed3d9f22c9d4fd77a4d1417e4ed5485244c91545c94a56cf6a229456d14569545c89f3f47d0d21a5f9022c5728b0cf9f92e93a84c72c5515f94a5c8a2a845096b21142a39935156a76922a28b1542fcaac7276632f0b4d8e9e13b5f60d9953cd11835fa7a5895631ca122d0d2ac9d59cd132d8c5597ecc89d25ca12af02d8a1b3fa482c7a7bbcfcc759d0b47caba08998fe6894a5597e2acbf34732c707d04b28eeea1a4812d42bf2cca51425894a7d409a345187c88b259c36a325)))
(br 77
(k 7 13 0xafd151b31cab18e4ba8a50a4e25cc99793cb90775a92e0636392ead2751a509024c9aaa30de3d987a39dc8b15d2759c4fada62cb8aeb3a168fa8e673181c692d51dd31345324958555ac45047f5460e56c7f939561f53d4c40d557254bcd56392ebf)
(br 62
(k 8 16 0x41d272a298a824299e6a9746791a2c98e05d4b8c66793f495684593a9733d474fcc759cbcaf9324e8633455b2118e4b94267a0e33ca546cd118cc72848d9555258e93a1a8d3555a5ca8c20cde3d8ee3f91613eb88df6331c9ec9cc6354a123498a4a2b9a23fb1c774cac4284673f90a9f8ee1dcc749c25a7297a8363b3992509552864e839fcc68585d53363a64b9355464b883d45714c59e31a428865c99e9728aa0c1c4c93a67c9d3ebf)
(k 8 16 0x56a629933c9f4e4d5131cd99e4f9ab2f5040bf1f49d47559026893e5999e6aa8c06f638ce3b9964a46a62b11666aa8a8da626f978c63393e6391b31e42061a0aa2909666aab5312d5461bc22d42a3a626898cc7589214c53d51c12f414c49d59cc751d27518892b64250e1556a52fc4f92e8f893aaca527cd6679aa19e972cca527cd59798e1714593e7f1dc144feab31d6227cbba4e58a168fa8eab31cd55189f2acb1d9d1a9399ea7896bb9025189ea732755a0e7f25c8392e4f9623ba2d7eb9))))
(br 160
(k 8 18 0x20e93a868fac4a312733aee36a0ebf51c8390258907649224694a55c45c1c9097e8399c91509293555358d4f4cd2f5f2369294b0b2d49fa868f96a2fcb9a985ca84ea48a16244a5149ad90731c8f22cb5589229e98c972e47527e99a86bfaf8bad7d4917210c8d4fd42bf2453d94adc2270e1431f4ba0e5cd0c4925d392d545354c70bd1b15f23cc7b5ccc9289f996524798e5ca7b1f5ba16939453545c9aab528aaf9aa27ebbd9d0726c83dd52748652a131e8e871772fe4e98a168a9252fd2717c73484a54f68628f274ad432cea28f90b27268a4a912fc9392eafa1649e8e26a8a9fcbf21ae4b7185a4a9e9aab29897ea2aea4d672aaa1e7e60c7f49c9897293ac498cf465e4aa1d7cb72ae5bc2e36ab)
(br 170
(k 8 15 0x14f41c328ee6a9364e99e1f4d522c25c8b1ccde4ed44695687d13699354ad33d6e4f1226784ea846d33d6e2755603799563c8d25a15d451c7f5a44b9653597d455a87183519aaa18b9aae5cd3a9fa865eb1867a7e8749c97454b70cf9794f4d50ea1ac85596e46d0e7198ad4d112eacaa6b5a0e12f3e9565cd25028a9a267cbc992570742cab1b4cf67956afae25bab685cfd354548596e5599f5912ba2a869999eb4a2a19e4321cab41eeb295084ad3fada66b7144ab0ca4ca5228b2528c652e4b7bb8b7264b99f895d2450a046d83cbc25d5a49c434e9461f48750956cf42ea25ac4e96f2f0639f6d61c49d055a49f65e55a6410e9d55d325b9929492950a7e55c9662bf)
(k 8 16 0x25d072dd3f4c47360c49542cf2acb1151928a8d25aa45a628d96e0a140c955d2453194892aeaa1679632f2a247d2735427ed51cf072fa496b10228b83a4a6b2f92a368691b53cab224b598a1c92aea839226785096b494370216e5d9f425d662cd072b53e2456f25a88a4a8f0754c4b4fcab1b562149a1a567d46d2f2ad0d909212c4d520e514d5948b12b4d551e7f4904853ab72ccca5ac349c8a2a72a4ca4b1c894f41d1b4fcada8c950e524b94f54f5c42dc9f21e86a798f5b4ac5ba422ef2931e5610256d4494a9ea14e972c19ad0e2196f774865e85a5c25cc797ab6a2c1cab2e2c1aa69aa664a533439434be42a8b3c42cde5459e33d6e5884badccf5c9562c56d1b4ab172688a28394267a743890258a166717258a665b99eb8a2c388d66784b5090268a5d0f3f5f94b5f))))
(br 112
(k 8 15 0xbaaab614d4a514c954f459d2f4aa962cc7b25cab27455cfd0ead153bba4e4c5615165f1b05ad2f27127586aa871e54db38b094293d048d0954d6aaad518baa6aad49d1b17cc19ec8c5653d2ef579a84ab26ee4bafe25a7a5dcfc4a8ad43a7b479493d5149ea5298a8a8d54e4651c438aeb359d5725d3d3042faec7712a9ea6aa2ab65f0d2c45049fb18856481ecc12ad6f91a0c9f9e9761932753c64a73232ec6369ebfa72a2cbe622ecb348d334be1a1463faac278f64e4ca9a933a0c8c4a90a4be8b0d0771fd564b8a55048d4d4951954597db55b21)
(br 147
(br 145
(k 8 14 0x98b25714e4ad2e4c10875af325c983554fc5c57f5bd6baae442b4ab29283936a32fcc695164e62a4a3687aad9c2a2a5aa9555153f5ca9ab7ad663ba4adad656a72b8a92ae9d246c696deb4ab6aeb04b95aeaa2ac8de3cf314a5729a9c9e687b3cf4cab02a2a529e9d20b12d69a9d31cb1aace9988656ca5ab02ae95ba2d2495272ca9829aa8a4e4fa5a9d33d04fa149513f325a9922d6ab3d9d331438ab514a11429e8ab58cc798acf4d1952f055d36929bab49e93aa2ba54b2117e28c9e0ad326932f5451b3296b4bd4541c97525730d)
(k 8 19 0x17f3141c2d6abacace5f85b979772551c3289acbc635ad7e8fc342b4ab439764d823e9ba9a8eab2ed0dac90d12ecf1fd511dd474d50e4aab5319785ca7229cbd075656a9e8544a143cbc609594d5290cf6d50aa210339252c15cc35315fd54f34845469a94b3e495569c8bb2e4b12d5e68dcdc9f9d29e9673a58203cafca143922529732f83a3610f2f46d1f1554e563ac95ab39854fed65fa7aab3ce4a156ccaae4f9e55149474a4a558a51f4f356525c2b04256da2571f52a8a5453358e5e79d364341))
(br 152
(br 77
(br 145
(k 8 14 0x43b24a2dc4af3761d391ed2b51c3d86496a7759cc628d39324951ec8d43a74f326e2b93e8592abf97e42ece2d4955168eab11a4c8f62c9062550b55b1c46d934ad5d516ee9eafe748b8b068e255715255d2ba5355d4ae14ccad2aeaa219e3755b3ca4648f207d508ee572750e6394631c9d5f89114d2b93ac927d393cd620d143d9ce9296284d13a6c7852543fa1660ecebf26ea58eeb38a99a3671deaa59d1f62d774dd83b1dbd5725)
(br 155
(k 7 14 0x161554bf4a446d43352947db48ef255343c9636364a3069f4a54b1621557ea5d840f2a1255564cc962b534e52122a1823686d5892a55c5427c8d2dc87509124ac86c23ca9b4711508aaed47258752fcc7b94ca9a2ecaac7d4752652243632e51529ab2a2ba92c6abaa29084b18c871d4a52ec779b0bb1d487508b12ed927d27c4faff072f0b1b095d97a722c4951e42757e97aa355157399291b0b)
(k 8 16 0x1292c51b2d4bf0b74be364bd6a85894cbd3318e55c2c9d5fd5521306adb363d81fcf251564955596b1b1674b8795b96a6393f1fa990e90843aad451575bd5663aff151452948d4d53a5853d5156f255566393f21a39212c48fadc8daa6acad4b92fcc797d2cf3050a94a36096e16fbbd2d3d4bc958d97e2fc3ecbca32550b2ce4393ea3aaea4a66c10a3509560c2d1d0e8d215825897e4ad862a748a5c6c5dac75328c8742cbf11e9498f2f3ce4b41)))
(br 82
(k 8 12 0x9da3a5eb5972a99253cd15a3d0eeecfac68dcad4f55d2d0b0c1614895346893e5db0a44c9542abace8fd54891a2a5d8c3462b474ad3d55d043a52561541535122ce74c96aaa3aacb1235a227cfb2f18397c957146d4d42cf3a7a533713ea390e688fa51c9f4acab2858251d322ad454ddd23cace4ba74a1216ab2d52b156c7a683a6ef2b4dd6728ea2cf65253cb3aeec198e5594b59cc7b79a3551566396f5a69e68d8e4b23)
(k 8 18 0x25ec125d0b2cc21ec2b89a294aa646a56b7115214774ca164f860a7d0b25e6888aa24d15c529a991ab750cdcb109aa5295add2f8db24509554d5594f49fa56c25de36748c925559a9acac69463d98d58e82894e5553cd4f054e7337ac93274946d1928b10b7958418daa1449334b0954188730525255125896768d062aab0a3aaa7a3249f4f5664ac874f4990ed8b55859b24a31e6b13449f043a8464a8236a2495c28c727c648f658a1edeab92c8d0d2561d24aa353d51452d45bba8e9f2aa48a8e79a66a2a7a4aa1e464be1a8d8da8596a18397a6655afd0b4e4f30b7252a790e9f4e57e679e612baba373512ba1aae8d92ab0acf290f34755d2c4f8a797f492455685a363ea5e1334f89f2dceabf2d48dac658a8eabb0d043aa5226621afc974a5474f8aacbd4743a728592942d474e557378aae521)))
(br 100
(k 0 0 0x0)
(br 92
(br 148
(k 7 12 0x47d356157713ebe96e51d612dcea48c54b09395a6aa0ea4ba6eeb3741d0d12b4bd392935533e2a83a6ebf22a5f955bac7cab3a4bf6151541e82a892b256ba9428daa3552fc3a6ef4941c599d252aa66acf64745)
(k 8 16 0x91aa345284bf04fd54c719ec24896254cbf42c6145f94742ba8cee14ad1f4f358c8e923ccab42d474de7212f086bf9ba7cd51822ba361835546e46a49aa30691a5ea1554b51a68e8742d391495ac5759d5750c97b185fad64b946b3c8eaaa3a72aba089cc8d372dd91a49d2b1554b52849a8e92d4a5a34a111ab14be476134424631ad68bb08f28da6a2b456d5591575856354713799b168da6ab1d87065856b47d1b559a29cd068a12b55d1d2f2fc50d2b5865ec196aa392215595a734754d4946d435ad56122ab79d2c978c3a845ba397e04752c975097e5dccd3558f069c91b554aace5574133eb315))
(k 8 16 0x142c8a835528d2f41d494f4e90a1b5a9a74a826ac8c12fa0a8651ab6aa2c4416055574858c8cd54de93151021648747d6eaaabe978bb40d0542a49e612250ca4f34dcb7ab34155828e5295af2b4ac674e145189f21c91588ee74a52638c747d564ba043550225d071ac5710cab19d4258d2b3cd634991c9425dd2a49424a54746d564fa4a57d2f25eafa9a47d572551e8249443cbc775253d4ad712acf351e6e4ad7f58d3d5354725ee991c84d1)))))))
(br 124
(br 127
(br 142
(k 7 14 0x45ace62b0e4d4a53147fa88979de7e18a529dd43b5a6459cb1314ce89a5eab2fca51f4b12644e70e8b4d50f4f2627f2656322cb151cee3e94aa197eb507fa8a6a2a2a690a8d4d6564d8b52ac4dad6b19f9511fcab27a97d553f05890e7e3390a5190eb1dce86a702ad0f45594a727ca5459225ace48d5ce8662823d566b29cb12d4c544e7f17)
(k 8 17 0xaa93f575550995595258d465e58451d6a5456f4fcad51c874ccbe6a0ea31a2c58a6a6291a33a3c7f09baae8b58a828713646a6aab90e62aa2ab13f52d754ae6aa29229caa29998c4c3153721edabd90b19d6b22eba29b55294a94596b6d314ab50499ab85d69aa9132ab2fcb1a895d5acba9c433aa2264b5559fca785aa649fa6aa6725754f505632ae3396252d1cab14b370296828b5685a672cda2d6255a1e6b1f29cba96aa2a7e5d4b528aa1cdd525156155c755342d49ea94b1b6aa428ea99e8f2c51396dd16abae6a389eab664df5475ceea0ad29e7b734e5379fd0e6317))
(br 142
(k 8 18 0x12524a5592524a7f56922c92640bccfc9e63aaa9655840a3c7b1dc89264ab4c490ac60631ed424f9fa629b1fe8625231815a6350a624faacfcc9262aac6cfab540416251d1d252ac1544ba2d5a5d95633a1d9224a874bc434fc898872c46d1fca8aaa9fabe7d56922c904c62658d2d55b194d5ad435567eb55bc7c544c14cd5a928a53158349462adcc12d4912269292297afa631731c3189651837a1d5608a9227f2a88699163255b95f54d15234fe1c906a894e389624f8509b522b74d67e6d8a727ca322c734d4db324ab0e64fd42538e290a36a88b27d234913f93eb714b8a8a79551b574c122e6a5382dcaab1324c14c64a045d3c7d29d253f982c91325a6ee9ea42cb94f35132ae8e653adeaa8797892992509823a91aa8d7d158b8a72be8da2e0a6d555f8dcbc28531aacfd173eadc9936d6abf)
(br 137
(br 106
(k 5 8 0x64a4aad1fca0a6ca592a42809224047946e5290d549ba4280a7f3d32542b7)
(k 8 17 0x2daae8b68c66d5084f4bc4dd4290a62469378f9cd5ab736c13d4bcde2e18d2945cab57c649374c826e4bcda8531234288da46a6d592056b3504d8e69722ea19b9773d5bb140faad5b9350bb58d4b3256a9e9225f96155e8294da53325ca08f25a9936b0a6378c74b31b4120aaa2655353162a0d7d5ab78f98e026e82ad23cbb2656a57cab64adcc716e4c89898ea09829fcd4a91418fa7e54e62b756afe5e2b42fc973eb242ed6a27f315253d079a0abf1f56adcc58bc9423f352a57e6d821d5a5daaac7064cd525439223e96a549b6bf9798a2829aab46482d4ab569934b5a6a69a93f5d53d069296eaa598e54a7ead46e831f4a4928a5aaa7ab0a02203615e53d55563a0cbc26aadb0a72aa8ad29549a083e94ea498a675e45526b3fa985565787505450c1e1d41aaa8aabc6ca9aba559523ba836397cdd6f15))
(k 8 17 0xb50a0cbc4f4c597a7f375ba031516a50a03073250b04f53f50c54d52c5259b8b7a0aa268c5c2850146d4b4dcc997aa6a38568da792c63e3b89e6da6d6e5f89f8a6d4e3e97a02b70a950d371bd7e16352d5647d7eb7a99468580f290c7cc3a7f2f2c6a66dadcc74dab4a5ab2a1a6a2b55685841a2e97adca72ed015a81629f25cfa56c5d92a592a7a0929932f8f91a9ea7c2b5474dc2b65e4f2648d9089a93294d754761d33064d4e3e97856aad455955d565292666f254f4f2b728c47d45325472ac4f92eb3a9eacc5e6e9ea958b31))))
(br 142
(k 0 0 0x0)
(br 116
(br 130
(br 143
(k 8 16 0x8d53ca0bfc4292a4da52a72742754e1ed3726d16a51352349d458632949d23452a2d3eb9264565452253d39a464e87b252c152ad44b9724d91625c71145415a94a1ed29235153fcb9294294f29f26c8c9369713539972a8a526e84b9ed3752a2d4249d5926c6d295154a414a8b27d1a94ab28c9373d08d27d729b88d94846ae5291b54a6ecd582c326e5ca525044491646a83374a56a0ca5c8fa468ce7922d4a2345b2949f22d414eadc4d9324a8f65389e52ad55129a53d855d646a2a2a7f374aa214a526cce4f89f29d821894d9326d304dd20c7b27d3ab1)
(br 145
(k 7 13 0x2656b1375b9364653ab511a5c98e2d4debb962929424e91ab5adc9b31cb30c6b13fd7c9eaa29a96e27a3e96ea893b37539725464a46a7c58b2a52ad6ff0fa4696ab0a8a2046f2354a7f97206e7faeaa29fd6231c7fe14609664094a4ed65452e43fa4e3c91a4d9f53f4f)
(k 8 20 0x1292e54f13e3798ea2a8e1728d1c4b126cc1534c75169f2b12e4d91a3054d9ba96599036d4ad8150a8ea18d2a296e09f408e2a720c9723469374a13053a23c7f51d4f5bc6d275435a8dd0aa409fe60a3460ad49d58837cdc7b2052927c288b29a9026b50c5a982183354a46b06b46cdd53459636f2a658d1c274ffa6a52a88ff179a990246cdeea10247cdcdaa752c64a6a865caa6544972e54f29e8c94f4d55f2825d9eacc27a8ca7d4234aa6535624f6a2a59b89cad29a9678f1373fd7c0814ed670257e833d12a4f93a61c832dc9f2b21fcb7a0a75660ce4ea3c7b27ca752dbc2653a4fa6a29c9752d464f25)))
(br 138
(k 7 14 0x4fa5e9f862aae9ec38b98f4b23e09aa96b33d5cc8c11b351394f545a6a3441154911a4c55166ac30b198331a993eb78909634da2a963eb2a531916e4f4c71dd1726691d3d56189a3d842a92a5a92250886ab31d32484911363bade8f27d4a5c89fb16598f29096d13eb7b1d242e4b31e4ab6296e4fd474dcc6530f)
(br 146
(br 82
(k 8 16 0x137564974bc4d92e5453553952255312a4b5194973466f1f0a94650618d27508de9898abaaad4318cbac648b48c9d49d4e5a89ba465aa4e8caa50b4bc5ca5aa24e956989314d54d2beb1aa2b4ab698d153f8faaa8c89f2c454542545754b82053f1947d59b1b0c9d4fc6196247a7e8fa7a90a1745077558d14bcc66e23c5aabea6cdd3f45c29d3eaf89f23d37b7c664eb72de94a2e4e8ce26e4eb14bb4a53e85824716ab23c5a66290cdc9bd3448a626884f4e6939449d1a2652d5639bd6448a6268ca56f0f)
(k 7 15 0x8122f19040c5d55465868098e4d93aab49c9393a9491f514b1b4adebba9a58cdd294fc2c69a4c92e47e7f2748d6ea794e5cad45b9a21ecb34f4a13444d8fe1378b0fe4ddbd3f4a5374f93d2254d4fc9f93a9b3456f4140a622aca948d3f4dc98936b7adc2ac9b4c4d1b18ab4ed644c481628515b8f685ca532cd))
(br 110
(k 8 17 0x9d204951312ba98aa29162a9c8b2a4a2952304a946b0b415c4b508146a8a609165496a11e811c5311d45525491304b555cd4ae95220c87214a908f6198a5488b9a90e5198891a569b9524587922e6a43dc50204f49ebe46882c321c832a4a71539ba4e8b93a5446b9ba868f99c3d49d172753e27461c6e938de430de4eac654459155459ba4e6753906c54896aa504e855529228b51d7d5467a11e9511f455453da084edf5510e23492a4688a144afa2e3b1a54a8bb28eab1)
(k 8 16 0x565192346d505451638fa2f215bb0cb9186469828b8b747d372cc973051790c9d4f40491827ac35de2e63a6693cdd4b1318ba3e5a98e5393629527a6898c9d1fa28b909f93a63172d49b9ec8e52094a7473468eab708d1ee7a99c9d4f11a3aa8a4e8b793a6c0b79ecc537949661748d2442e91b319ab0c4193112740982246633d5462ea2840a6a60aa34f5bd774a54d2348f274ab98aa22629a9e68b1f29a4793f275391f23c6722e61a52aec9d7704e9e6ba275024fa6aa8d14558f22349d514b5aba55d8d518fcc56ea58cb145a85b93e5596763a080b747ad47db193e4ea344e8a637a969a11a5bd8517294b509fa0a665296a4c4a52d56e9b0c5558b5265272ba315278ba951e49cb326293ac659b14a54f9312cc8127c11b312058a2349f5296b5d16a4ca9a98d056f3d34652cd)))))
(br 112
(br 130
(k 8 15 0x4f98b4730c13ea7d0e8ea6ce5455bc0dab6b0d7d9ba9b2133ca78da5047f2c54550d3d26a9e9825ca353d4d49d1fe83474f9761375dd4f5194289172c16184fcd59f1b0f63c94644ac260860ad34156e8e4b89e08f4a98ab0a32508db5f27d87271614f4b13152150e4e14f5ca746d4f4a79a826aa2d8549ae845ae4a74e8a70debb53e7b5b44a7223c6f0b95d53d4794e5d5274f9774318a4d4892369253c8f27e7b1b08f13aa9a369f1bf0a5dce54a2bb415658d5f44ece449e8627c6f2eca79cb14938a32c4a711e2fa8ec2986538a74fa7673190aead3616346f1b5121bca713a379028da7d8a2b2c6ad31b0811dc8bc194e3dce56b4acf58317176589724e9863292a516b6145baa32630c71b2768e032a94a137aecb92747b28c618f67faf8b91825c93a27a5c2787e8da8ea2a7aa3a78bb57d9f23)
(br 134
(br 151
(k 8 14 0x2eca925c9f027eab612acf4589764b986609564fa027711321d7660a420d761539162eaa4c121d92809951a43986458ee58487aa9424b8810ea98d1d3d515354fa4215690ade3e93e7728490aaa654d48b17545b0942a721d929d135516e61deaa0a6a14f9210e65993ab39564fdccc164a550713151ecaabb4acaa7a21e6a909aa5a54527c8d32450eeaae93aa2cc5013a84cd3fa3ca5215145389e9fa9aa28fe43b24db48ece13b134a54512e4ea1d1b41d42ad)
(br 144
(k 0 0 0x0)
(br 145
(k 7 13 0x27a358f2abd8c5f30c1955754c9eab2a4962a7b1864ab553564bb13a5094e8d0a72555ab1439873f4c415a4e94e8d2ae53d4c5d95a4eac50e6a843994ab6bd292c53129d864a4a719453a153143ab4a11d4a758dd59536d3d27b4529a58986950ea469325c95a61b56c747)
(k 8 21 0x2ccb92c5a165d8d56d2a5dc656130cc59873d58d5909d5659254c43ac6bfaa76156aab13050ec2b1525194f5458d97302a23333aacb9a9833a8586aaa6658a7410f8329ea6998a158ab6266dd1c0de8d25c812744b30c56afe5d992accd421c9f2ac7b0e44b56a14538ee082a9a1c4b58d5a0a11b90e25dd55964a567eaaa262149f1e5353544f95aaaa2664a32952a29f969b3aa6adebd49584792c56f66d3fbaaaa41cc35253d6953527a6195654907588b9d253d5f4a135f694add6c630d535853fac98555569293435840cd5a6497646986b0dd6266504ec4d592c4ca23535429aa0874fd33baab289dcc599624fc1d194adb44aaaa44d3525666c28509931321c9f4f53527a952c40ce264a93e5885b18d0eadbaa9e8f29))))
(br 140
(k 8 21 0x618f78d91cf4db27c29a915157555d392ecad9ea96909b60abb1cf4db48490a7ac39a84bdd4c127461e42569b68dcd54b4fc7c274f661aca51d014e4b0c7d3fa289cd152954ca98f661c7e7a13f5dd3ac344c61aea3db129a95a93a75292ec6f5be7f3d59436d214f5538faba56a4e5d53d2c32756d5330e7f45538c1a8d4b4e51f4845694630641a8c9c9874b62d214ecd527242c6ae2c28ae56aea9c8a7b1656a8ac2dacc349ca9903394ecf53f171619a81bd8fb58c3a3cd5568b893a7f6b30c89161a09624fc67255873545d1e6db3487012eaa52a9a45ab6469f986a58b320c4aab67a23f170b1c7c7f4fcb12b4c39ed1d0e28a99aab410b1a6aab2949cc3a7e60d3f49d6d30cb32b6524cd4b22cb1266b1dd6833d4f99ad5)
(k 7 15 0x61856ac29d2ac5f5393f4bc25ec34ea9ca32e62f35335414f44e69e54c46aa71f48e7a61a6a97893cf4c92356d4dd2f056ca5534deaa45cd56dad872278f65984edb5519a9822536b04911a351b2747b4d67b174f8ab30c9ea7c570ad195574e545559871f1864e48d56c9f9ea471729a60cbd4e22f31225414bc4bcc54c6df4d56d9a43c84d5))))
(k 0 0 0x0))))))
(br 135
(br 124
(k 0 0 0x0)
(br 116
(br 144
(br 93
(k 8 18 0x23ac71dc73132b74a5411252f49944d04774551d5b94b1342c1ce5aa64a55b8ee5fa173b16a68a4aa09ce2f4a52fc52adc3e9b384ff05096f41408638ff4325c4badc5b8ae3b92e9b5e8a0ac25f9ce8ed0d134a42b92a449ce9b16a8ea624b9eab74c9c32d023e9ba2a7abd3ed2e68851537a09bd3e7f9cec11f6688a5929ce6e85092e85af49f2fcdd454a539f1612e5097e811c42de4abd42ce12b81157a7fc943088a0953e90a9740d04e1346be0972ddf64dd6d3d454a527cd12fe3a0c685afcb73ec408e2969c2429ea5ea16974ca740df1d0ee3092e814f9fea38971bce15b94a0ae4ba14a0c945ba94954543793a2e4894ba7d32af)
(br 78
(br 148
(k 6 12 0xdd28a42a6eb2a7a27c8d2dcc341294398b9ab6b70caa354b6d53523aa95e50c9e7a4a9ff1727ad14545ba169691a16e55294b6c8c7742eaa51e2a99)
(br 133
(k 5 8 0x24b473044193646a948ea34834ed27529564ca7ce1)
(br 158
(k 8 18 0x1692149349c8d4563a96de523294236ca5a463ab640a7ea3ac68d29493ac76fa6a8a73a5a7fc942e28db68ca4d89f194695942857db696750d6f93a369a7a9275355b51d312b77daf96ec48c5d6eda608d2508ca529eb655e89fa34468e22a93e5fd54a10aa4d97e55aca18e47a34bf2aefa9ba4cada86b9a6e055cca6e932055baaadca1abe0e2229024c96f4349c50d5f55c4542aca8dbea963a7fc5c7d2aa09f5be5d5f45c2ad5b57547308ef5509f91abe57a8e2475530a14b7a6ec5c951a7a863d6caa9ea5bc8c714c893ac62c66156cc114c9732abb5513230982f50addbd375bb1656e8f255e8306aa852dcf51150341)
(k 7 16 0x24a8d5a495b2d1c7d384225f60d240a7ca1594b7a364b4d2ae9fab6a38616faafa569a5ed2751d3f44e4a6149b2fc2dc9f205124d9835b0e1bea8f3fa2d0425d89b6ae689ac61454195f4d528adabd6f5f4a1a949f8bea9669b5af6abab755a1ad2a6c762e09a055bcac25491b43aac75254c8fa70c54f5))))
(br 133
(k 5 6 0x5049f16f1d38525a396e599827f11735a955d5567b29)
(br 138
(k 7 13 0x13d2fc892bc15c9344b1c60a7e55c5caf4fd2751d125cac658d274f48931edf2515e22e8da493f2924e34ae4bf2dc7323cc749b1694c7445d1e4bac2a2a5219d6a2d51d45d2944a945c89f2fc8609db1d6f1d2d52917e5a9fcb99f82352763a8b1d51ca3ca493a8a94a8e7f57a64e1)
(k 8 14 0xa6a7b65554a394a5aa6c186aa5296a4c983270b1d5682528c75a9ba22f2d4fd272cd413766e11a9f326bc9172ad54a55141a6c6968fa578aa46ad67ab7165a6a8a6e9654f433d5545a09235153252949264a484ca247d5ba4ec726d6a5544aad45aa6c45d49469454082a8851d4cade5a06725d6b93c5d4560a4c2f7655294d4a6c6a0a5a15c374b4432957e4c56e1a5414b48d4b89394592d353b30460d053e13d4a56ac2a4a70a349498255a8e34cf55f65d375ed3b3057a2bd94156c1bd91328f454ed379fd0423481a693226c61595972dd3d4de82b0941266529f3f85164b4d4a4a69c294a3425aa2dbe9a9da7c579455ba4a2c28d548a3cdc9ed14c15e9254fd94b6d355b4ed3d49e52a39029b9374b4b72bd3f9296d57cc124c994ecfb594102af27cb5beabea395751d6f5ba2d05131f)))))
(br 148
(br 104
(k 7 16 0x1252e91a3046753d3740aacb513656d372d89faba35ddccea52c74f4bd7598a6e9da2e9caae9382363a9ea75665d85592a4d966671fcbb177372b250a9e53c9b58d4b3d9f846902950eaa7942ac875234a11ad4b3d60a7c264a5399763f96656c5593f373385296b5db18911cc552049b254990d6aea62a50732fd595296a4ccf67eb7)
(br 139
(br 98
(br 64
(k 8 15 0x5f3caac33acc89374912941fe53265313c9224d8a7a7e989e49b226822acdd1be3ab730426d224e95b0dd358be9d2ac3bb049b15cb612760df51a559ff3d4953730232f3faeaab4f1ba989825c96637dcc55d3f9e9fe3786ecf42751a329735d4b69f5b33a7c08d4991eb31f4b967c9f2b65f9e9123781bd3e8eadcb309f19eb649ad69193aaba7b1c23cbe6091a03296d3e47a348ea9a9ea9e17c43294c1196b6ab2294d4fc5067a46aab5b296aba7e25b8157465ada671d09f296b6999123b82bd5d33b3cc464d3155d2dc1a7ea6a8e5589b0b659a342cd3e4da9b3dadd3cdeaf)
(k 7 14 0x4953d5d49ed74baa7e9694549132264af5591a574af08d5b9725994a15d99a8ea4a355e77041468ea44b1c29b754554f4fc7528a54f3311663e96a931d4891bd8e5292a4d8934756d2d5274c41a4ee63a356e0775369e4dcfd2d0b3294ae93731276b69793f5ad23274b3b8a353e91099aad39224ee4a88d0d285244890fc529ba950674692a278774890a1dc6f2157534d253ec1))
(br 91
(k 8 13 0x49d4f27f31040a34b5596924c91a48d349b27d232cc8ea8327ba859d2429e8d476929126e4b9ba9eaaa8196a4caf0d25aa5a8eaca46c94af5f4dd2d5552824c5558ea4e31b891d2452727e1bc774deeb314b52a9e8adadb37534a6abd2d14a3126f25d278e8b6b13815057146dd502891661cd4a4492a5292a939671d374791f5894084a8ca69234991d49696693a06828a84ceeaaec7453eb679102adabb410d61664a39aaa2a8c2408ea8aa36629d)
(k 8 16 0x17e91d249553c56e7ab9aee5fa821cd4f5065a935c4af15e5fa9a4c55e5998493154a525d714aa5a50821a5aab85ea68aea3a663eabd02892ba2055d4cd1598a9e4542654f4c59d92d7451e4ab2a2b3955d33b8a744f82548146a7aaf4b533294b5448bf1dc6727d260ad97c4f25d7e3b95b579262ba66814e82bca54092e891259897d4f4fc4f30429a5d022fc455291e9d27c4a841474674fa4ef69b14a63972469324d96a28f1527caa84cd54a540cf51222b4727c28e98af6af2e4c1aa8ea2e24096caf3054b3d4cc9b4e85999c175c9d9c4f58db3d2c1719e9e52d53d31598a491423a62a7acc9d60dccce9f02aab68ca53598eac994a5ad26e61725aaf7671755996b739ea5c2e297cf5154c6e6b58b5a7b1d2727)))
(br 99
(br 91
(k 7 12 0x92cc418c95153e8d28edc56109b944973ea5a144b5504792352da7a553d27aa287d6289792a0462a825d8968418d7774fd65b994c9296b3d4b846c946f315675d1332d541968ce16a952ac834980ce8137a5491029a545da091a935982d9227d2546b2d49e82ec94b529a4d2e244b553d312be2b49)
(k 8 15 0x14f4b45ca824095d49541284c20b2bf5bd2d505329d12a409714f55e50966892c62252a5d56b4ccbf53d5540840a5c9d18531284ba96a378c289ac6a7882b3ae9565990c554c481285652555545440cb692932920f24093abb3e8ae92e9d2d44cd5e891e52d91a2a5a8f6ae9124e82a8f36127448cab3d2252ebb4c9661e48912a8aabaa103aa9a91cf6ea8aa8ab92c65255dbaacc30857567494cc9929a2255d9edd4f28a8912865ab549c9c3c89fa4a3e8ba31146e2096a4c5137acebaa48574953c9128d275490144e6ab1893aae91a17c513c912999886f1493a9329f1cc891dcb520c8d2cc1e5725a829ad4831d56644a4d220ce278b64b576429069f1e48927441abc2346b22acc599314dcb3b08a393a4f97c37acd23a78b31f41f51aaa8f2968de4b5325f9eaad02c5))
(k 8 15 0x5794a8917b2652e33a741dc815595e7f9fca0a4652aba9285b5023aaeca53ba6c418d65d80fa91b3aed971ad371827f9fcee0b91dcbe8118f224c7c953740a34ff3048fa9a47d5bb3b1e9b9bccec512e6e8a2a75154dc1e49714461409228ade46ed753211a8acb4bf091b2840a257b96ae28aa626f102c51d565244614486a8a9ba7da78b8a748126c3c8d2102891fd1a6e9f64a2ba5c90495172510c52747f46a8a5ca044e92a9babaa498682b726e09f2bcee4dd5733d3d470ee4798f51c894f4cf252d58a4f56eac82392e9353c7716caf2ea27b754fa9e57aaa142932bd6a3bc9d250c2928b1d3c9508db98531969e11a79a0984974b52652adc19c8d1dd020ee968d69f608c116e3291a2dd3e578ee81a0879375412353d05344d6e57ace3fcaf2dc6f3ba064a5ab1692b3))))
(br 142
(br 139
(br 133
(k 6 8 0x13f5f9669f1225653e3989ca669ea956e13a6085152cf4ad936399d67f31beaac4e56ebb8f64fab737)
(br 138
(k 7 15 0x13d5c4992dd6956cb726e7e9c98aa1a9e165432a51b312544f68627e5ee9e59a7b5b9889693a91314a90a94bb0411ea925cb34f6b64f55599cc716ab28412f5952582b4a7a2744d9525b8c1aaad24e9d48d98942b918a549125ba664993a2dd2753d435267a24d422b33f27ac5d6d4904c91b5b316f74f2fca4a9f4398b1ce1)
(k 8 15 0x2eaa5555412849b11a559423494a1225096e8d08d48a96e2450d5d66b69b49c8dc598e5b9269baf45b8c608dbecfc2367e31943754dd0a16ea7b1d375ce4a6ac27c6b1e84519c6b124c146df5375285c56e93da573aaa044b543399430ab49d2e638975b91e05f4bdee62b58ab304c71ec294992fa5e97a1e2c4b85b8e254a7e50e3d31504e6bbcdd3b333fc5dd1b979b93657a5a928ab23cb72bcc757692708ab11e63a9e5793a8d989fe27207146ce54122dc4579bb49093468caa09ba52d5737702195afdc49fabe4494a4e9837d4de72819e88f294b731c9ea7e4793627aabc0aba194e196df4ff060a5a81577164984ea046b4b4a94fd37576fb410af63a6e13f23d024adf537604a4abac74697b4f4a789d16d377d4dd5731ad98b1125bb1cc12be66c5)))
(br 104
(k 7 14 0x2c29d27eab2ec1dd564493627e774e9776713b2ef1e2b95660ace14aaa977779fcdc59d8249c52a34a957662aca824a8ca41aaf7d4e824495234ea670aadf5613aa724ad5d5624f934c42945b1ec8349d3b5d4fe6e9f08d26491256eab1859dd5634497558ca5ae83a91aa526c296ee5592a4faaa1ccbb4cd55a7cde7eb7)
(br 159
(br 153
(k 7 13 0xafa0543184c15044ba825056ea90bf4b4612ed3d605432e2a0a9e96e5d6e0735b97e478de8950c650bf2acc113f124b845c4b2e32a82731fc975ba755262cdc50d3a2641d46b4b881224653da755248d414c53763d8a5d9594943792a418a731504274c52a6eea7cdd6ec7)
(br 76
(k 7 14 0x16eacdc55f5e56e896395e2bd2e5097e4c4a131e7a5caec9b254a90ee157374f4432e4bb1129e9066eadd3e2dc37a24832873d2a47763b14388234ab5bdf46f59d5716e37b1c31d1a2a571bedae631517e1524fafd3d4b92a2fc4dd02468e655e04712f4494b95fa5a4d956a78a9496f69eabb3128aba937cbaf662d056f1f)
(k 8 15 0x5ba627f23cce398ee44856ceb312858eb88fea2c54ff4dc4f94a9b8c71374f53e915b942bb033ae4774dd6514456d0252b0b694f835a6e9f3fd821839e91a5c9fe639373feb6672f68a8eea950ee218ec1e6456cb72947f1dc8a2dc7f59df56b2b73798b1414fbea6e8126c5993e4da8ab70a7accc162531226fa53e6e6f62af609ba7efaaca46672f42f512a795255adc08b8959e8a65e6e6f8fabf4115f0815babf6956d43b8863d04952756e5297250e15432fd767f9524dc5131d311fe989410ff37906899bd6c19ee2d08a211aad9ba6708d4dcc7c6dc502a1cf58a26cbf18156cbdc4acea1d14a10548da4f97644afd3dc4b2ea1cde3f25)))
(br 164
(k 7 14 0x2dd8f2d595252bc9398e529365b9333d3ec30863c94994893760893928c2338ca15e49a0682b32667a9681029f3fd8252d5cb391e2456e7f95eb326419461918811848d244af59b1eb67db143f94a5da8a4dd821729ba7d2d2dcb1a4a9728a4b875255827f037a053e52a6e4c8cac554c7c4c6f6a2ac2cb9555c4af5145e65ac72e53315)
(k 8 18 0xbcdd66e5526a5a5049bcc4a13ec7097e98b0a4da8aa094232a5d3a30ccd9909d9897e32942529414c66e5db32a2c7c24d2393ab6a794325264915853123c815554f4682eaa12ac9d875d95213db0922c094353e62a2a662a139a79bc990814f93148d6349556570b1d2d3748e824cd6c4f465b1a2a504654ea4cbb6289ea85550a94dd4363d4549d8c62abc1854123c896297e0f77124c61126bd25c81468235413b8ca97184504c24c9027b54a766612b614954f14f988988cb4f616b6c52fc185314b4aa4dc50a4e4ed4f534ab630b79bcb526578b0dad8f2dd8a25b6b63d592fc54a4e9719420552469227b2dd3b33ae9f6c7)))))
(br 138
(br 112
(k 0 0 0x0)
(br 82
(k 7 13 0xc127c559824fa4cc516a5092211e912864ab3077a796a4c46095ea396e2291a4ea636199a4b3f1222a662228f246a9a9e9237d032d64be9167a98dc53a5093d12a5497e9104ce8677acb04a115b97853d524da648d2bc54a925992aa7e2eca62cc55717)
(k 8 16 0xde5acfd1722f6962451f426096ada92e30b124956d4ed3358c9698eb1a6622e9350e049997ec1b7d2414f49c8b3d8b96a49d3327299c5edeaf2ac5b1bc7d4cc971ac6724c9d24ecca844ea4a54a929163dc493a7a97896d3c6f59d7356d1f5ad434f4638f260ccc9fa48e731c31d56479664b9ceb54bc2a56b5ba7aa1a5e73a8f339fd8496ae2a296a4c56b09896a311443d9ce4e986c2a99f942097cc571aaa74912d4a114f51e6291a5e1772f53d334c6873f0c22e2b0ad5312867e4f8a127e5a57d258e2452d0e24da84a9274274935482a52e55af755244e71496e2aca22bc9d17ea798b53d69559ea478bf4eaa52796cc62e99)))
(br 146
(br 112
(k 5 9 0x9fa8b1f2824cd264fcca3b912975daf4ff31517)
(br 160
(br 64
(k 7 15 0x7939c632cf161e4e7b7c5d370b716e59b1cb9a495e4d82deb6a797f454de7ebb2a43095b5b5375ad7b9fa7b1f0f24de7a448e72cd3b0b27a5495e2cd31c08ad8c5c8e7ac71dcb78a64f8ee62e7a57ace929ba8e91a72c0e2caf4c52d2476f5353714d5e65a98d6e2ea282e9723c956a7d148d044adeb7371de7ec5)
(k 8 15 0x5a44ab154525c6d49ca91565a54739d3a5496ed10c51e58f492161e4d12a4614ec5c9ba8e12b458f83105a5ca8a9526d492a58b3f057a9e9693b475e5491673d62891a72c0c5c2de166293a16691914952a50b8baac890c265ca7a935b2c659d1c9d62b1f162cc9734453d3d5249d62a5ac727a96b03235246d2a57b56d0ba7a4f17b7862d9c5ba8ea7a631758c62cfe6e8d25aba9479f85b8e689859726394951468863a7a65517137518f2d1475e523a2cfd764dc5d2d28d49c894c4975158e9cd9ca92dc4d96eaca5abaa17170b751d238fcfd3abd))
(br 94
(k 8 12 0x1634b4571dcb72350250d2429b4f2b9314b5520792b8cb7146b1d49b78fe30a6e9f912185374fc8998c7d1718b5a51a509025c55d26239a4e799bc2c5754244a8a988c7b294527d994c4d11a2b3cdc3196ec7b8a84612dd474e531525452265a4c4206e3454de7ebb14a14553ed33311b3d29ab2a384ce9b6956463a8e8b91e4b8ffa109b4b98e2a49b236664a9760ff232ec7b2cc8b715097114aae9ce3d903692cda226c9fc7ca3ab2aea5ac4a7e4fd5db2ccd170a59bc2e629d)
(k 8 15 0x40b151f66567275170489149fccd3a13d5bd02c7104af62dc44984f55b63ade7fe0427a8fa5a63a7cb526f029162d2431d174b44dd6d832e6ad912b3cdd3362a3f3109ea5e5f9133317e4e912bb63a2e2c6ab275a2995c53ea18a250b4299a8a8fa2eb7a62050f02ff40b2257a62c547cbba496b3fcab2540e74fb498b175244f966a1091144a927caf8ba93310558cb175b93e2fc654eac6d1b28b724c0ca39dd62e892bc0839bafda29d2eeb2a5))))
(k 6 9 0x31d234d2049d2ecc145d4755a7e4492a5a977410a9629828ba161523fccc8d0c1266818b952c5559762048f2257b31))))))
(br 148
(k 0 0 0x0)
(br 122
(br 104
(br 160
(k 8 16 0xd648d6e3aa64691e4b116120c7f0dc5f4c8fa26a8911c27e6a8a8a1a25234ddbd7a50cad8fe9f07d11c831fd3e9958a745b8892052545458d3b44a8cb75893ac709ea065a8b93935a4e3ea05591a4bd1d43c8d24ecd4a76096224b6745e2a05f58974950ee9eaf248a4e3aa042c58b26e860fe3aa04b728d59b0a6662ab2463a8e63fa8e4da7e4e6aa09b44c952317a589329d58cc10899698291d1c968ea3fac6baa720754f88d8281a1848ee28ba7cab183252dc5190639af699b262ea2e9182d45c5d48d674c9712ad1758a7e9acb4d6b9)
(k 7 14 0x12d5945a6e2bd1d5155e448d732aeaa958c14fd23a1cd428cc1aca6a3d9222657d18444aa4a327e869fabaaaafa3caf43c8795891a5ecd426c734c8c25196a548c2419029290b711e55b58d66361634f8c1a2546b14cd392d58e179634b1a1a4a5c672bd2a42787917c7250cfe1e47b1b47f53a560ba7929e9997d2b58d64b1a9e92895abb7d2356f2c260ac769a1cd55731))
(br 140
(br 153
(br 154
(k 7 12 0x13f3a93a91504bd04e94e62d8539224ea5eaa4287596b5558bac69288b98e5e97d8b9fac450d561445b25d2a30d525d9564ee3d6108ca32e48f17247d053e5158b0fe5da369f30ca72a562254971fc3b906388fe3da74a71463786d53a3d7ac1)
(k 8 15 0xa4a8e97ac413a8a94e58dad1b51e8a9792f5ad2b05d4e94f1746eaac122e8da8f3109d60846d833b4e926a78e6a950e7e98aba95853aac49976c18b8ab46c4951ea1a5e29c8f4ae365586fc8616e348b8ee594eb04b95e98e13b5562a5391511551766c15ed25314ed3e2f94e98abaa7a860de99144890a39d986399138b24d5231d7b3f4ac2eb439891e5d4a1b1ca94485f28cc324cbb60c5d63590c15c94e56956bba8a15da2d6456efb435bd394fac24fc95d1561575154a839e2d4528a13a5c9ad554c4939fa2e9f0c298a2ea1931226bac75895d305154e5454c44ad154fed68ba869c9c57b41))
(br 138
(k 7 16 0x1255858b04e96ed692a73210bd9098eb0d052d3fd2f062dbcff31e725d54f5acff525394c54d5044bd62c75167e0539128fc6d6582b4a929c922a0af4aba82a78a75f545505493898a53c48a9cff30c9d60ac4516faa7a72a0a92274ab515634fc9faca66433b2b2a691e98955565213140e5625494d25532ab9d8c32d74d0c1bc962aad668a9298f2b)
(k 8 14 0x9309b49d414c62ec1d0c379324a84c9bca71552e4c796c5d414c546a1ced1b276639438b84caac65234b91bcc718eaea8a369525141e732935893248c9e86b9c5e9a25f5d4e4576fb2b4ed451b682c53fc24d4e29d3b46d3e1cd3150cab2e5524949d184c34c4c546838a6223d31608eea731cb95e8c562caccfd3150cbb5048da86b18ee9f8216869f5153fa0c848dab698a8650d6346cc320d3a898ee5caf53225ac157561534a1a8a89a366ec84224c6538eea7cd423a633f1258da9ab48cec32646f29c7f025a3c8e539dd829f861aad4598af45396329e36b5a82a7cd571505592f531185830472ad82989728d8c321a1892a36c119c6f184dd89a7c286a6a833137a4a89b1d6347)))
(br 144
(br 138
(k 8 14 0x5b6969196e5f6c2c4a741fcce9798e9f8a5a9d8923c6130c994eaf427e824a8133554e87f224bba5c9c6f5e8ca7fb04be93244ac2265894952b31d315b9821138b20cfa5aa638958555226a5ac67fa2e91a76b0d244f8a09f48d2d5174785e93eb0a8ea4d553a49a664e2349913255ac6b4a8b414bd61628a2a7b3b44c61b0e4fa8a9fd1cacb12a4afb233fc4c70ecaa2e5a93a5c559aacbcb194e4e82bad6c66729c834fc8ba74e24fc4796e4f9269d4c8596774944d7d24f553fd836b31631262dc5135653fa3a9e24e9ea64c54fe467fd8552b1)
(br 158
(br 88
(k 8 17 0x17a4328226a6a42ae4a906737a2e92b1c54a6a95a7610649b0d1708f268a299666864489d9bc932cb472aab1cd636099a190ca958459561a3a2e152c345d259aa7450e8e8b8c34951762d3b29c859aaaed2c1030d8bc7d5569a1a3618b1bb28bdc6d57a3ac61871b53d6324a46d82b0d0e6a95cfc20d47388bda1d1c9329d2d45ca1c6cbe95a76134815e4479f52d608be98631242a5b715f58f4322e5566aaea8641c6d124ed57584ab27d2757cb70bda1a96abd1d33312269aa5707141319498b9aa52541274b93544eb12b2a366aa653e1724eace504bea824d9763fda532aed0d495e8b4a8aaeb129ad0ca722549292b29aa9aaba60c4f4eca357467c4c6cc19872654f6154c8cdd)
(k 7 16 0x30cab2464a90237a653914e409562968da274745d2314b4ca7343033a24556194e40cd53abd08f4fd328b82defa5bd0c9b1bcc54ca4a22da481095574814cc8e8230492a468d584ab2f66ab935448d3b52c27e9b52c47a3a46c345cc75e91b48c48d833b51d2327e36b4a7e6f52c918ded55854e7f9266288b9443e91a182b0a7e6a6aa62a048d619ba9d35435444c6c7d23d3f3057a46a9e6aa9))
(br 163
(br 88
(k 8 17 0x1dc6723c7f2d46ecec931829196e98861b0531506924498c5f6861f4318ef496096a5caac98a460a7a9c99478de6313277609ba41c41ce32d2751b20eb5ac6a4a629d9133f398b3a968987cab37507123619329d09d29f0a7f90232b04fe48d3f4c5452ac910bf6109d61b05073fccea91126091b2a4a7504ff354a206f20c9160a3d3f0fa9d2471b318989f54158c8329d5629c8f204b91f52720e764c46b1dc8317d3a9897247c9d3f4b417d4e957436097291a7f413551b4ca7c4ee7e55a8616aa1a4aa4a5a9198b1c0fb3f53c8344d1211247b0c3fc4d82838abd558b919574fd6352cd55152748d259888d89d46ebb234c5250995a54923a3655a62127b7986bdd55694c4abbeb0686bd)
(k 7 13 0x2d1a45f4ed051b23d3e40a653514b4d52346d4ebd1aa304832869f4c84b5329fa963698e55d058a5eae461831b0cd53049348d592aa9893e6aa6452cc3608e69f9aa9191341d234e8c341c6348c738daf54ea9))
(k 7 16 0x14f49aab171f4c34e55282a828109fa097654a648d1a549a6a0732fa4e5eab96e9da6b1b98a9695a265851b099a4a825a90d69146460de3e96ac744d2355c9914952f12ce8fa9f9322ec6d1245cb4933234ad1b0b4a3c9f1fe46558571fd0629d2682aa582b1))))
(br 152
(br 88
(br 84
(br 96
(k 6 11 0x419345530c711147d22430c2fa4e7a2589f2d88924c8327c7751c6c3e8958fa3a9dc7f4caac91a36a1a6629d33959470c6a79a8a34b51550cb7a36930b7338ba3d05)
(k 8 15 0x44ac28f0e651a6aab08951c5f5a946998dec735462a2a22f4351d1263a2a49e24a338923b096f24f3d55d4551d23a6882a6b8f1a3c4a56715855d31c9195b95d36c66a99cae956b0b32638378ae8f1265120c8938891d15471456f24d614c94758d3524c834ac8aab695926455174ac93999335251524c51b1aac24d3551d5d5169ac71a9e4638a262a8e8aa769a90214515b09ab3f1899d8b0cf646287494fe8e55d610ab8ba778951eb26a8a4d1d1748c95a47333569a82cb4919352654d287175141dd335db282057948e2e9dd0cd5535590accb4355154d8be24618deb08fa16c7353abb359e81cd2640b1661a76d9989576b3170a6a5aa2c5f12aec8e671b))
(br 99
(k 7 16 0x8f09251c99ab63190656a6a5d924bf4901ca355618c834cd3e24eab4bd4756c392eca1a36959773549851d174cd1aab23c938c60e5350c73da1a7cbe7928c49c6b2368639a663c96e428ce99a7c7323c5b2349a90299a8c1ac8f1de6a4d48d318ae40a4cfa418b70f21250228a4cbd5a840b14bd46c8da5eb1cd44f8e64196e5d92f0ef5b46c794f4c63891a10aa6cd44d2358349d0cde89)
(k 8 19 0x16b62d435648d99aad2b060ad3655346f23d054d6874515d33ed9d25264cc5ad0eb250ca39ac6c183654156f2868294693a8333a4a7a24582c5164b51846f18cc31cc8d1acad26cbcab64d84dd95358d97cf24cc46a6aaf98a60c6d128113b46cd529c99afa8627aa0d14a74ed5f46cd59584d9e429f235ce4e4da7649c9b4ac9350c26e4ea19e4a3a2a3d590992064e4d98aab0c4c8c9362a871b8b82366f479766a902518fe892ac1828f143af906ab2067a5da8a799aa7c2ad5d265459e9595a5451fe666aa8e1331fc673048328c63b7a3d4705e6d73318d49204f2a3aae4e24a97d252366424639a667b452ec2de432ec7956cc19ea671b0998bab7a3c91234f2a3aae8610ca71cc559822a9022694e79286a59aab4d1d5d5166abd)))
(k 7 14 0xa727a8f15cc351c50e2e5390651986ab0beaad1b4f9270de5db15598ba7e26693236b0a9c7d1651799a8e95a869395618437cb43a9e58b4d4fd52992869a93352d2b27691a668ba56a746d4347845d53895054b4ad5929d56bd4145590616f49d4549c5c6f0a1a6717559134162a725ea0a81))
(br 156
(k 8 15 0x2644cd053e6aa7abb0a6a469dc6cab9a9aa5eaea4eccc2352218e44a06825482363637cce6ac50c550ca2a367fcad3299853a274711b1d91b14c6fc296749d4f506de47a873302ad5f4ec9329ccd2d6293a819a8ff46d2b23d434cc8da56a29ff4d04ea9e8eb929cc3515674ac571471b072ab022b14f21ec7d4aeaa51a066735549151334793319cbb1dc834e903350a0cccbb9aaaa8ad1413b44eab3350e6b1b5ea0ac1)
(k 8 14 0x9d52572812c54596b32c5494a1a7a4a933a2a4b2b1c50548c8152d2562d2b50c974ce4e828931329f205151b5434158b1716f16fa3a567f664bb5164a8a915125a3a46bed252b4164ebd1458b8a5ad2a2c4c5897262d0e8e2c4c52ae92a466728689a96b7a468129630e86a3a566294730d61316a1ac28993e9d4acb9314cf699e8b3d24a49865597262e045ed1457d3e5e94595ab22f4b9a4aab6b0ea4f862aacb9c08bd58c7362f8b57d671b56f27cc5b4d0c524eaa2875314691e46f4fd866735))))))
(br 112
(br 144
(k 8 19 0x96a3657c7450ca34094e47ae69f8c62bd6f2f06f204ad29477a7a4e9360d3f4dc9d18c6f29c8f49d46c595e08dd250a890556d73757a4f254c5190c1b586346a3aacd1687170de46d265b80971e9c4599c8e54f1829913746c9d578b4cdd1b495455b926894a83ba0d7306715d129cb0d170de8998361889dacc34fd8f4bd569726a1354494a9dcdd4fb492f4ed45a6a2eb740815f2f9b9bc8c9268e932ab28a8d89d25e828eadc2acb79d89715f434fc635ce5e8109babd124693293a328d8c615c6f5189ba36a08de2ba768ca5d2717adb14a90c653cc52fd192b556a2a36c9a7e1129746c8f2fd694fc9f956a931459d826156ba6a7e9561919534a796944e828c9636b05895ea7deed6b718f31abe4951b5ad5fb39192754f2fe7ec39a97d51428a5f71f633194558e7f4d4de771f16227eaf2949549d56b7c2cff)
(br 128
(br 75
(k 8 16 0x177526de548de5585796ebb9e56529452aa6c32d4641573fb0906a5987252622acaba8f39555194fc505529c8a9aea32594c5b8d865b3b03ca74999869d93b05ea3f0a55d2626b9cb6de928899e4af5cd3367c814e49d05494681b99975254d1fd3f899195a58199cb6c32f42d1713fc5aa65aaeae2a5a8e98aae9c93f6b58568cc35c5831774c53f216c6a5d1e4a0cbae2a9b0a9a8ccb54930d399d89f95e61c95394ec9d8b8b7a96b3a8ec31460b256a94c32a4e657dccb4a9228489b395a043bbaffab5ce7f3397a1745)
(k 8 15 0x1632d11fa091f13a25f7342d3b58ce6a1515254c4ad14a98a04895195eae998bbcb4514ff2bcbd0b2ac56c7fdce5e85a8c24b61125b8a9345bbcccee306988d6ada17453fe2eaf0a53765a131556276f65e5e92852a8aaea4a98d04294c34c65b3b1123b92d11298ac4a12a626419872fab93b224a55149d226829d92d2249d51e0d3f1394669b1308c952a553e5a2ad4592a27631254bcb11e51296b0e8e18698ab654d14dd8ba3c29b334e53114d44d3a47cbd2545cf6153450ca9d4495615c8f2c4558a94e91f4105c4533babd6f99a272f45d4ab7))
(br 140
(br 139
(k 7 13 0x14f0b5aae5eac65aa0a73472545263a2932d4ed415558a4a97a262b4c749ca563a5ea6252aaa5a5319ae0e8e858b129d2f314971ecb7312bd5dcd1b7a7423473a18ae49c731bd2613aa32dc49d1e5b8e623d3a935e84aa825291aaea75251b58a29c9d17a4c94a2f98a2f460a9e765dc745f1b54149e0c2ae98e0d5f4954ec3a3a1745)
(br 104
(k 3 3 0x15757aad6f)
(br 94
(k 8 14 0x97adc09dc7d3676a2a3696af71f1894965e9dccc25a50ef6b1dbd1e8da3a5343069a96e1496d553b4725e8e92628b1d4be662364ea24619569709d528a2a9c832fd126323ca55da665f8e65b94e558892c53a77a3d7423693c18acd5c972dec614539a9c9325c8f6188dcbc4ea366aadd3b998a71cc34a75631d4731e54ec32ec53a4c89b4a3e869d98a3a588bb2c50a97a36928a720c932ed1b23cb14be9a63286979628d8b14bd4346d0a92945a69aa77a3cd409da6a0f3b04edad4541d4e5dd075ad2ec38f93b25c4b94f2f9982752e4d498d152f494d553962c32ed33085bca5e4699f4bd3344c972453a51962ab0c35ce8a99a4a26b138da4e8f3f)
(k 7 13 0x11b15c9d2364e92eb712e2ad3a528615124ba9ba34fe8a97813a739fb0daaa71aa558d51474baacbfbd9265284eddcee46cd5274af0979aa735395eab25e7f3328e23d6e4b9aa4ed1b25cafccc988a4dd6eeac94a9fd8d562c6971455396e83a364798c1aa895398a448ea8da8f85274d512d6b4bcfd871f))))
(br 139
(k 7 13 0x8d4b672a2b046330cb70b7928ad1258d8a34b66e8998857b16973057d49a5adaaaa92925a2b1689a49432bcaec9d4f5ad3b4968ac589318e3749629535b1838da5a46e92b9aea526d20a72754f2fc8fc2ce56918a50d5744a9eb997f49609652a5555d535049dad39c1a873755e634704de733155d5f0b)
(k 8 14 0x970975b9560d52746344cc54e8dd1d332924e4bf4b99909be1513692fe6283c7c5b81d5869d24d2d5380b74ba751b2055b614966620e2dcb4b0d3b44957610ad07f4eaf655d8557b495f318f88912ab09614d49544a4aa72ac1c861a5d255096e319821569724cc118d2a2d63393b633195e49add672c260a6a4aa4a98b0d131fa4aa45a4d52a40d5b4a9d122ea893563e5da3735988a1adc50cdd2e989828da9f432ec9d2dd1358c25d266196f1b44ae7472fc5ae9e2545ee5a33ac627a266e9297ea2c7e92bd12740a8e13a519324a95625aaecde627757aced1)))))
(k 0 0 0x0))))))
(br 138
(br 112
(k 0 0 0x0)
(br 99
(br 124
(br 137
(br 115
(k 7 17 0xaba7c97155294bcf31f4a522c1aaa65291aad449528db14236236a2614653e478ea569335488b2a4b725e8ea92a5a4a94a76b3a671b0b7a095ab594ab7a3246851234a5459535148af40a58e8ce56d44f344879adc932f4a554826d169da5e8d2f4a52dcab96e5765e99a771b27697a9a9ba72a4a522734f4be3b5148a02b515a3e8ea5a9522a5262a421eaaa0a5e32b14b54654ac1)
(br 155
(br 94
(k 7 15 0x2a29fa7d6130413e3fe4c5b29eae8e951b0ad655d615bd6b6351d465172346c2e228af27d2731f0b9979525695712297ab5399194b55a8a32bf23637a32b527c7f4cd1b476c2b5b3643922a489327d3b2dca946d33117976298212254a4d1b4fc6f27ca984f8f4ad24636b5adc8bbd899e7455e5e9da7e9194e54a669f30632a1)
(k 8 16 0x1d4715e42100c28d3e97e8726c0fd1a3aa7e2a936938ea72a14642843e91a459b53ea4a6642932608a13049b8eae4d12aac38fa0fe8726ca95ac91916b5a7c3ea3e99ad6b74b82acd4912a57e06b3ea465fa1d3329d824fcababd3d524c168ab49c9354e53215a9a9429925cde1d47f0c12666aa8ae52654a3285850ab56eb50468318f4fac14ce3a0731c50e27b046f1b4895690e51ae252a369791a1bc8b2949350891dacc107f4994a1da847a25c743786f4bd814850e54ab532338a0a847d15e0b58da4caf0879996a9499d431d544528c64c8ce2651b19c18c7f5792e25936b550ab56e1848b1c4ad1f49921435a464590e0dc991be76b5a5ca695d23499a7e8dd3539a090a24644abd2f24c853788d9fc854c865ed7231b54d0aaa6a4c6745a853ec5))
(br 159
(br 145
(k 8 14 0x4bd255850112e2594246916143390a12dc74c66db04d1132469555c9b6ad3a427d328e9764da765c88b4749354d592b456d5d39509e6132ad2dcbb24c284c69d8de4ca4a5c8fa9f3cd1ac50c1aaa7292ac25d96e912a46f2b4c52ed392a2c0a42b3a931d2dd322dc8d0fde6859b6b5132568c52a5614f9169c94e3fa84b54772e4997e0df554749eaaea4ac212f5c91256afc5baaa35392d6a214a5fa4a099bcd74a1525237113e929825dd574952148d5632bd)
(k 8 14 0xf318d4d2a4bd294bd98a8e96d3157b9daa254c62867872da62dce5e9314d26542b09e690aa2b72a2bcd465ebdab2c7aa654854af4a12b54d4856d4fafc4eefe92b1e4f95a548b92c29cb0f7f13953551aacec67142a88bd2bc67a9adc90a6a5bab260bcd6b4b36d0b26a9d96e568a9926c1add2f5e8932dca5ae62a6764ba7d8a8584f9b69795ab9097d56a2bd5f9353145ca9233aa29a98a932b50b145a6af2555255e5495ea4285adcdb5ad04405825d93e9d824d2355634b74056a68ae214b534ec14d50dce5ea8a424b9352955925e769f628bf2829293293525594cc50adc5fab24ed1b0995f9525096b2f49a665756f5514a122548d7535bb06bb05c92373295592dd33978a094e6f4cc999da7d7b19))
(br 151
(br 95
(k 6 8 0x14123719b7a37554754aaba031d5fd015554d56d445c9228c891a329323287529b6c111b236914ee32ba971a0cf5612e28dc651d13e8e95a5745694a8748d56a2bd)
(k 8 20 0x2aabd1325391e628a25496ebb04ce36bd316e69f3cc05e75751a7d753d8e8aa3a84cb14a72a57629f3d5044f74a11f317374f54d0f51569e6315550bd2e53e2d8ea13f1f56cf5353cede505452323058b712e422d8a489525e856a94993142f12c8f24d83553ceaf2311b9aa16ab885ab51b5770e5756fceaaea9ab260af4a7534b72e4d10458dec51c485264a92de99af4a7b99a29f06f29ee645aaebb16cf38c9715b5454d4f35ad3942c4e55e295825e9e65daeaa7d5c5e9766297285a72569e78791a8454cde61caf79a02116568fa6f24d0b2c339406823129ca82a8b169d93b264bd59e36931192331b3148b3cd277316c8c98a2949157a362dec3de6a26f36eaa3cd015553902beabab319766d9e6498ad3ccdb45a175715a858f3404ad6084cc74ad2dd0b4055e23a99634753ccbd464db45e1e46b5))
(k 7 13 0x1833b0619db15350c52f696b708d8cea889c979da6a2f51b5bad45b2821825ca945457a9f2d461cb5a8a4a939da6abf151349511c55a50a6a1514d5574e5250c28d43a9582a89825d9c52522c5b1162a816cfaa560a1c5c8fa929255da3a568ad60a34272874589ece4ad4ca858a27abcaaa8edad5721ea28d4e4a15e91d2b5354e4bd2dd6b23)))))
(br 122
(k 8 15 0x14a41aa6a78965a85eb04b518d29488a24991b5547453c8748851a1d82ad1524fbcc1213a52244ad41464eeaa6f1c55923d7a4ecbf2b56b514692f2d4ad28d362b447af4a34f4bb24cc10a52fd594bd215e92620cbf2b583550978e74d4993e90a66e95482d642499d252a240fa4b909d24bd214994aa90979f497ab4711954a909e65ab058b1713f4bd6721d5927ea2518b53145aab29d98a99d551954843d5525133aa87a379521c54a2eea34bc9b145da5baf47798b4ee5e2a57eb54883beaa8ca8c9325cb552c5f2fc77a3a6284bb14a99da32a50c53bcbf4654a18b2f59d394cd254dc3528c4deaaef56a1d831b)
(br 142
(br 145
(br 159
(k 7 16 0xa7a8ac497b6b2d6ac94f4c97a4ddad595cb1653c60b3ea7ae47d26ea29ca66db433bc136994e58a6084d9436b5ecf53b24208d9ea929ba9521609123049ea5f7107d9e8be90a658a9d974db03fd0d2f4e49e87f1ec93a1a44a55e95e26ea7a95828091b4dd4f3bc5169e76982bbb17435cafce9)
(br 155
(k 7 13 0x2cf612850eb5b14ef18f629df21143aea7299862e256d244a14e67a5a8a12ad15692e56d53cef6295abc94a50d425eb0229686bb95eb6a9f6160d765e09ba1af53d137435ea7657a7a60ab4b6843a775da195eb912f438b8d869eb5a762853b2d55ec590e1cbf1433beba9ca660a1b0a9f455b567604b39ab606eea7d55399793b5c5832b7352f49dd0d7f1b)
(br 143
(k 8 14 0xa13045b5e49117a579825a8b6768a7e3c5b5e4ed2ecbcb931ebf0cd9065d85c55a8d576a32fa78565175d15b51564bcd75852b36146ac35daca2c5b2653d50d3ceda1a761a7b6d84c11fd85c397ac7cbc60d82d383fae460a34bd2c248a92a1c3d0d67056d86ba96e0d5916d6af0eaab17512de5e0b945a84c1664beab2b2b17511552b52e5e8b9305854685e98460ebac150d86874fa5a72183350ace5d4214b7156582c53be6687)
(k 8 16 0x9150c61484bf08d439725fa0260942628c12f4a7887c7a34a1169568c1564652b71248a02d297b332fe7a74a962eab6a1d7702f51b75314286ea62d856b4871e96adb4f18a6094a4b5364cb0247976489135d154ed0ed2a8ed488a560ab50e7485c9838302e937616295a99090a6ca5b09729eaf4306c2b692d6048f2d8bd122178a562d743194a4fab516873a542133516052d18a5cde5591723e94a60b1f61404bd5ae1e872f))))
(br 121
(k 0 0 0x0)
(br 155
(k 8 16 0x9e8aea1c1328750adced2d6a65f8459722d6936095f4b9798709749850a4c7b5eebaa1b05359dc7c628576d2b8a86965a856b04bd3146297a608c14d4c5a594e51a84b51825eafe7616eb0982b92f535182c5046b054a5a9799a93e5b818c614394a996297aa197c6d211424fca306088750a94939eded362b49fa364994aa11494bc2357e21c9322cad97d8542c10c118d7e27e9927c9390946b9a189fa852d4bd1b12f46d424b93f90ae56e1733d0b0ad62e9f4839eb048929f210fa278d6b514697a36499829092f13d4a16e8590a7d1f13d1b304694bca528d3612fa1a76a9ab78753c5b65f1b0ad3787e2d89e8f8cec143a858b17)
(k 8 18 0x12e9b1ccad67cb953c0ad314b9c3c5e860ba56e1cef2dcaf1ae3f2f46c296862422b78f47c246a260ced1b438b8fe7781cd1b3b17d5669e30559154734994a329325a95a8d8b9df4397830455132bea9e52847a95828da1c5d3b9fb2617953766beab3178dafc295430a18c62e4bda8a1e5f4f14fa191aa49366296eb58fd2d010910b748ad297a72a122e4bd3350d355ad5ac110a50cb74892f5ad4d45ea25a88760ae4ed8fa032d))))
(br 157
(br 82
(k 8 15 0xbf0e2bcc645aa82abae2244c1aacbd6753d430a19790e3797e50ca94bd194888d1826f469369aa8609c975fa1d5a6294129c851f5252a41b4de928fab912e50b153f3727a0ad9b9375597a7e46d6a9c9470b092d5571b6827af56d3057e578c6a7c6e6e99a725dc8c6092248e86a882e66ebaa7e47a5cd15196a50d513154f286b6aa24698a2a37f1adbba83555c63651cde5e31461244aba4aa898a518bead6091e48a5d4334442e5a62891d0cc542d82a19e83064a9cadaa92f29eaae47975aa9769cd44a105ce1d57a89429c96a605418d828cea2c9728dd544def639a36ad60d0d7f17155a887a2aa322468dd0d195085187a8ca5c3095a4c8e65da72a16288cc6c466feaa9555f91b510614f9325da857246c35a443daecaf4e56a0e2914e44dd2e5f8960bf3daaaa58571ad0e972bca33eab5831f)
(br 94
(k 8 14 0x838ccbca30184bb5924c60cdd1950897a4d6b1f027c956a628ba46d394b4bca9a5d21ca3a0a5a5ed1b12d9728d075566c555273750c5c9e8be47a42b7a665bc2a98250a1d338fa329ba7e5ac8ca0a7e8fa968c8992868ba9eb39bc7d8d8a19bd175ad1f56a465ad2317e992a427ca95f984872d691952ac8498e6bf314a330d048c822a350e27936519595440ea3591a278da2e932a24de36548f7235fa448f896c5d3f4be9a8ca4648c8746c934ca86aab9)
(k 8 13 0x23e3fa850648d415d952123908aabb5c9e60bb48d8a4897446a3ea6abc6d079c85556351aa687f4d5233cc9a9e646d37484f391a357e49ae56a1fc87344af23497244bf246123234d4af4391b555434d51f1553fab7235fae55a9915e428bf48c96a425faaa919f4388fe9a91a90a466f345722b4a910e4c8fe3491a30a848ca8238a42224aa9f52e1b54246ae42355d536b29b8fa378a19e974874e55746d3f919e6af629229f)))
(br 162
(br 133
(k 0 0 0x0)
(br 82
(k 8 14 0x304bb1c5372446d8bc91aca96a28583aaae248cdd0197c6c4fd87a18305532524a9c9225757d16583435fa826289f14f8d8544c1aaddd3946e86bf161aaaa20bbb153ec1db55124636b7cbc1376bbdab73d9bc5c45ec2a7dc4bb509325e8ea488a1a7eb0d55822f4608fa5ea84286aa284c12658a928586aaa15e9765e2ec5c9828d3b4912f519236915e91a1e8fa2a8ea5c90a4e47d60a850e13e5492548933551c4a8aaa92a82b93b4af4e42a4af3bc87246aa3887d5bd2f4d6728cb057f23)
(k 7 17 0x23208b5090e37a7d2991a9ac52fc993cc1d250d74ba3691a3a56e77ad4db17a46a864da4243a7a99c5e6ea5a3217eb528d3d21d192468ca7d767788705a9db378d96ea1cbd2163d6b54c1224194f506a28da657a60a527692924485236ae9414cc834965e77af50f230fa368c146846d751b25c935a84fa844f1ad2f09120c4b46d3254926bf5ec5eaa264b727c9779a02b9)))
(br 167
(br 92
(br 121
(k 3 4 0x5348d49ad49f)
(br 170
(k 8 15 0x13f2dea6a5c7d373bd9bc7926bcaa293a58965bacea9ad6aba6661c53737378d8b5244ad264a5aaea997649afddf2f0a12d52d46c5de372f35896a853746d0e46c3a8a524c59245828d95297d0d7f1717a529de55d613bd3d17a24d324fd0d1b14a5e9de45bc9934bc97d449fbbd1b9b864d1ab2a64a1942bd908ad284a518296d0c24742ef14a488c1568db6d0fe289de23ead27d2e2446130507510c21f46d2f5065d90ac50a2769421342b499268458d4b2288ca7f114753b52226ca52648360a350f23)
(k 7 15 0x17f510bfa1a5a25ea55ecc59bc5d3352c17eef9785b65e4fa3497afcb58f8bc96e8da5f372f6b6cb4c12d62e778d64f94a5ba6a9ea8699a5b2f06b9ea42a185e637512a58b50d7e5ac5efead48c47cef2968d9df4105ac7cef52cb65e1bc92a5e9fa3656a9446d4b2d8b8992868da4a9eafc46e860d46da8a6a12e8d9b54a4184fa345b1448362a1e46bb)))
(k 7 14 0xa13154d2649f97cdc315429697e4cc7cf33bc14241d758a5a93277877942548b29eaa2c10badb4a92e90a92a7a60b16aa2dc6f2353e5b96a631d4ed4a49901f4b51bedac59b9da15d2f1bc9f469332111a4cafc90a820aaa1628da26aa89de46a948360a1d5b23))
(k 8 14 0xdb8d880e0c5abccbd91a5a77cfca697a519265356a48a324d8629335ea9a7696a80c6636061a9d5443b1657e54bd9181f526b579cbc17b413588c97e9698355a996a5d84dd2c21d16a697e92ab4ed2d421d4abbb7a86a9a96cfad65b9192857a7696b5597887062dbd8343d54b591c7c27cad4fd1bbf96a60a4650551304bfa92b6a471f96a4a25b534bc26cc52dd238f96b3346c8fa9a8da424d9d33f246a68a515d495fd0eab17)))))))
(br 116
(br 130
(k 8 17 0x978d28d041a78ae9192a8e9bc2551a0de23b1e4765e8d2551345a843792aa720c2869e4d5135d54e8e92a23a25689a4e38a4d16a12551a4ea7cdb085a5a7a41a9e42a5698ad647c9c4ebbd26094cd5823e84ad829f060d852b5a471aecbd16933b51a6dae4ab11a38a5613a38a56a6a4caf9380fe8da4c8d7b49d2ba7850a3249a14498fe33a9291a354e28e98c9c418a7a4d7b56d5752d3b2f15616c4315d7324c3eaad4b4ecaddab105788c8a669a8a5a7155a4e5c9825092b22695a325ce4f4725646a92a5956ed30e13da8d252b46527a7869515df23589b6b5)
(br 118
(k 0 0 0x0)
(br 122
(br 88
(br 62
(k 7 13 0x4ce8f495f5710975927c968eabea622763912d2f99a2f892268ba522ea5b4721c5d27c8b4a445a4e9a4fd3352da517d3d22c22c9312e9b2dac894ab69ea629f8a7deebb2f5ac11696a7f5d53eb298caefac525253d4996822cfeb53675d4fd4f95a62b728e3053f4f5492a6b7a7e306d6a5a2e49cb533b093f4ad494f54f24c9ddcc9d0a99893b7db88b9d3c9d5d53345d715f65327)
(k 8 16 0x554ad351642a2e14d4a90b25314a9127175f42a55daca524aa922550e2fad45b2d14d2d4912ca7a0915aab32d0c5a3ae74d59692564b549d1729e2464a5a8b0d3d4952d2b4cd250aa928c25a8e76993895c96334d4a8104ff5149c5ba9b495853303a8512b289069f8554fd7d1a47320cb593ada1574ae9a8b53d338ca56ba5d15219454d65290f462eba4a6671949cc2232a7d656b49cb7059255272ea0c9345838a2c87059aea567f4cc955aa7433a9a9f90e9e8be4ed1d3f5356927eba954854f53111995a6697a4e9eafa614b5512764a24e3fa673f1272f53d162fd4f4ad2f4fc8b21d3324d73266979339f92649e926b047a7e5f88a9997cfe5492a49889112671c49512a94cb4e7475a83f2ac5f9064e85510d1e458ce9321e2e8d))
(k 7 19 0x2ccab069186a2254e25244531522b51545a893cfd51464c24fd511fd7102e9348aa43e8b32ac7d1151a2a34d0e248a742db5122c952889d30a5a3990e33a5aab23c6f2dc97255494cce21564bd1c932fcb71bd228d5a8eb2930434845adc7d2ed3314522156a78de9e8c29fd552d1449127d276084bca7cb62f612dd312624c4914ad4f9989d11ea7a62938ba3559575531d))
(br 137
(br 90
(br 88
(br 163
(k 7 11 0x13aa691a0fe5b21c8d57dcc4693a2355e9faac2ad57b6d358724c5f1cc8d958af21c609fcba2d97d2fb7aad27aec647d11e27549234bb3f9262a20c6439f93a8f254b6a685b4693a5d9fd273e818f262d9778759c5f16fc9a92b3d3d0f232ba2754d1f48d1cd1e3688f2352713aa6ab229a4ebf9fc6d9f86d5b48f0fe46a329596e47a54958a622ab247a521fd3b8524e948acc9d298c8b795d755f4b)
(k 8 14 0xa5a3c53a96af29f231fc174b7a99263f85fe8a47b134b5ad61aea4653c2dca72d2355548e932915e5d8be07faeabe9691d34a6a4aaaa760e6bba5a3c5f21caf10c7f5b94b61c53d5da9a56bda4e25cb6b26d80989648a34fe2197693dcd5953c5f91cfc2e753156b9d765a9588d4b47d2ac6d27526664a96152b4fc1749321c9d2aebb191f443b56b79565bd3baea7f2dac92d534b394d47a4e53dcd4f919b72f))
(br 70
(k 7 17 0x60ae4911a5263fcac2434757a9e97a7e628daaa89515eb9a7f2134a5a89242cac84c55b53955d2f1c4592557953cd22bd6f5e54f4bca948c6457a5a60a92245216ac90a92918e6a5d443fb04304d25c855d7495306322cd85a5abe8e2564cac22f2252d244609231997ca4410bed457353e5e2db615354f9f857869106a260a255d244aed3e96126208fac12a499256438d69fa465a07129d5e60d1e3335)
(k 8 14 0x1651871b5272f0d255a92b2a9f4b14d5454f50cab61d5397a932d04ed73aed45812bab6a46c114791abaa5d241123f93aab4be8e93abcd32936c2768e9aa0290a525c93f4b51955d4f4044782c2a7cb70ea2d65219faec57a7eae8aca3c87405214ed1ea60309426d2464e9d8a9d1e5290a6b6d0de1fc61314931163fa76960712c92a50ca5214d6335d349475cd614d4a888b4945beb3518ca7f5d1264b90e4496d4fc971fcae8db19556b29d0a8cd4a9268ea2c9042d4feb214facac35d4fcb0cd5232d4065e99)))
(br 70
(k 8 14 0x92a3aa7adc990bc1f58b35058a64c516e62c955e60d1c9329c616d6314a1aea9218a91254c10c14a922a79f69a122c554d610fac19a8b14e43153135ac34d4753160cfeb7304584a1a7933359f839922b11f4489bc95608aa369424e95248a4c6095250aa33597cb4b925245972609354b6d65885454db7a9325a393518aa7304b151d2b4965e1fd35544594536df5162562a4c95619f92927ea6a5f73149c9acf47a7c8c048a2ca72bcc1aeca696a1848b2b5d31e57c954fa6a4626260b154354c3789d305274d48c2ad2657891b146b1dca94890eb113115eb7a458b3597898abc9d26214e9d2bd22c52ba2535d4c88ac394e29b2b29c3fa5ea794f5d2a522caa62b13068f19)
(k 8 16 0xa9304b5a3a92a5653851ca67d2ea6093f4d4769e4d4b72bc874a49f26443a7c9329c7f21c75173ac96eb5afb2b1964ea1ac65a023cbb6d1692ed657d2dd5e43ac4c124632a107f2be9e458ba928af22c9321d1905f4392645ae69791e5cad7235894e2a4b925a4757243a645d4652e9d314928fa5787d15ea924a398ce53c65621fd19132a94943e896a7f513f891a5a259f4b35482bc5f2447fa3c9632b14e87d0fa53c75250ba1ea3a13e49d2d2f2244fea72d654fab10be3f88ecfd192632d39a658aab)))
(k 5 10 0xbf2fd43579729196eb125d2d0969f4bf0fa5fac45d54c745f53236a3a4fd1755a8ac5)))))
(br 122
(br 88
(br 148
(k 8 22 0x99c5d255054f44c46e6692a9e9fc642675593a56a7a7e2573344cdeb3df44cd1746852928635558dccd258cd64a0aea41a362a31320e4a15393a2ca95d53f46c6799d1c226b72740bb3b51a677d4f8a693a59dd5554ce56d124e2b25f494b7cfa7693ade39a82a7a6eaaa568bd4d0b15746e8e95c4cb3a8e59ec285a569292b23e9a93a49554852f46d61089d1d3b5f52b8daa5310b0afd4f5348faa9525dc9d0b99ad429b132968da468e0ba7f2372f4fe565f54d4b44850a2f47d4b52313a08bd92b11696ab6aecca8e12d4fa57992a54951e9b134fe9e24cad1bc674b56755d7d2cf1b4ad3f226a6aae339678da5696a7f479985b6a64696a96a6643d65272aab8a564891a3ea4e2ec5)
(br 140
(k 8 16 0x5dbe95a5b966b99472dca592cec274276cb474ad8208b97d1c4b2ed8d4ad7a56cccdb18b36d7f4dd2b5e83498cdb4ae9ac18aaab456922c59788f97b265eadea9a8ea6b32c5292598bd244c10df4d62a2e9e08b5ea77472bb2f4ae664acad27d5d4b451ca556d3448816545944319bd2246d1d1ebd928a4d54339575d4046d92faea92cc9492557f2a75d60ab43783f8d697e2cdb4ccc5458acd5414522388e74760af421eaaa38bd4bd16b8a7683132a2a6a6e8998a2569bddd2717aac9264fa569798a33c4e8e28e9bae649a3e4a1595ce7f3b18355e26c58c5a4a7e97d1d534ae671b2aa2a755978a6a0d314bc8729a55a4e56a094f49c8799966ed)
(br 84
(k 7 12 0xa39269d25abaaaa12a8f0ea5594a51893a26654f92a7da6d2453c5557aa4cce8e5a8b49f4b59d9514cc9f274c10ce4693a304c51f57b47898c55653327ca7a922ed4aaccee2f210bd8b93a96c049d84a96a42d662e3aa1624f556950b2162ae36b52764ec758b946b0a1622f895f4bb2dd47accb4fa46d3b4ad332360e6938ba8f89468c4cec831cc9128cdf172343536d471332d68e8bc9d7b31)
(br 164
(k 8 17 0x16aa89c4915b561304ad27462d645d3b42fe9ec5d3b4fd8a5d5615bd1ea7afe4f933b0b053f36d3b939de85d045fe4eb59de03a33985a22ad3448856a4b279893a9d813b259398aacad5610aaad62f6d634ed908aad756d3b4a3926666aad2a5aa5ab29dcc54d12d89afe7796f3b5555fd3b49489d1e4f416096468ab22e9dab291aa691b24aa6cac1646592b12a6aed6a568bd314ad535223b416acaacaa276cc54d12d53626bf9de22747494ed52d7f4ee4f4160a0289049c9d6b8ba8e12b2d1d4554ce21cea9d68a025e8a8af55d4c51b2b56d2dd01b2856b15014f52d5ed6d1214058b17ac895a674776851c93555335fd82989da2e33123cb3a5c9d3b5ac1d68f0b4068249)
(k 8 16 0x15599825e5989b142b906998a39f51724eab273bd8292d04939de49ced4ed512b52a62876ccda22fa911de8bb057b3109f2362e2669dd1d3d2ec9f938c54cc27a5ed058b478997f3bd2f95c850128295a024595a4e97a8d9da0aa9c57b27405135b4b7584ed9085c541baa2e5aaba56a372713db8ac2ae8ab0b5448dbb66211a2ee258a8ba4e15485a89da1db2745eeb2146c17a8b5452d2ea99d1e4e77a165c4bd42ced8dcc54d405136912f4b53d62a4a7788b90ac580a3649533096c6c21e372ba8c5c4ae5ea0bbe621555fd8a80c5c13ec562d339daaa8095162d254cd61a3c4e4359)))))
(br 96
(br 82
(k 8 20 0x505174ad3125651a36ef47422f551214ce26b0a5f414b4b298a36c508995a8ea66a9d05335544f52d7f4ee825a9c64eb68954ac28c752d32a8ea2651a2e9d90f418594b42d2b485deac88bc84912b53d4b5716288e91352d1d5fe8252c54e26a5aff414ed2138c9ca5bbcaa9555fd1d5ad3b5345353ea3ad63ea5a8ec4e828db14b207d45d3ba08ca5a84fd04b523c9c519138ec2c95bbc2969dc9c8f266a3957132b682c534d245062625a9e92d51d2fa6a3a54d21a0c4d8a4ac47a6289a3a394f617390e613b259f46f145174783e9a3131ed3a4a94612f39275714757d4b4954c4ea0a33accc378e31708251344952264a93a3b8d1389313acb526a917a31676a6a56568a34ec9caa69695a9597b338d81169d9d89da397a56d6462947928e34d06162845d54851dc715253951d3a5ed062719)
(br 94
(k 7 13 0x9d525171bd1b4c4ff0bb558b9168d9565a9fe891253fe3639a829592528e2b6b3412acff0ff8ea92b5899fc1ff12b5d06aa56a56175551564b91e7da3812c7b2ac63c5d06927fc9c25d0ea991e4e93318c73545534c65e5253951bbc2ab1749c9e6ea661fc8f89946a913799906226913fd250a641a555a559520d747087aa9753a2749f06f99e254119ca90833b91b4ad3320ea698d651319)
(k 8 14 0x6ec8417d274f9ff412cca0889ac3214f51b62d6455c6d13359baaa8931fd133e95a628a5a772744c5a843a2cb54eb151b2c88591349d8a9dd051b44d2449c2ce830b5aca3a4a7212d4bcd1c4cc539549d49896aaa98a1268f8ba269992685a7e827f89eb1571486b2226c53fd219c88bb150b15923d8a85c4ca349cff0c5a0a568d8a2559ba1fd135aa4e9209f55374d128d52691395993a12799d049d56a164bd1b272a4ccd0b5192b46d0b29695a42a4ce495a9a9ca368590b519668955bb519)))
(br 104
(k 8 14 0x2a29fcac6b5551b1f4dd12a29a912a57e59a266e933133499feab4ad392a4b34e9d45aac2ba91e4f987549460ceba96e932ad1328c9f4a91312949a26bf0ab4fc92a6a5425293559669ca7489afaaaaa4ea16789167489575ad8f3ff129fd0458526b596e898b3544d214659e252d44d2451889adcab26e89afd225351b554b32ad6a2fd1b4fcb324d3b292ec745251d46d569f8e651a5699bb4476ea9690aa388eaa6c29289d174958d651a265f93f4d13e898bf44d2d4fd4d54c74eda884f877e25138ea24bfa0d85255a58d4ad3f55495bb46925a2ae8f4101c975223091b27c613497e46c9f2fd3f54d342ac8751a265052d4f4612a6c259a7e4fd132fe9b1da49874fc4cd7e89a758d1569db0f1d28e5f8519fd348ed0672a5)
(k 8 17 0x1394bd2122d1d52b144bd214ad3389899a63494ad2f8baf44bd194ad534cc25eaa91f51a0a664f53328e51e82b7a3299cbd17135ea25174eaa29f833a156abaa36a695a9c9ba22e9399af24e957131f4dd2dd21113484dd4fc0a22d5863a9549ad4a39483390a9fa4e9c88d8a361534ad0a8c4d673fafe52b54681f51da79571336d1b1211bd2f4662693ccc30e9faa3615d53b90a5a59c5c2deb9a7e6710d338ba4e80ad54a3a80e29ca3d29448e21451947a3ac5a88eb1312744e9e7d2751b094a731321a7e33a3680ad4378a34696a95828eaac58be9fd6c734ae020519a5768ecec9d3155390c5c4ec89d1d4f94ad65291b53d3f3145d93a4798b19b085fb1f1b49e625dd134660230e5fc5d2f4fd0151d2b44c8098aaaa26958629564f754e643335eaa4ed))))
(k 8 17 0x23aab2dd2f4ccbf4656295893d1c14719a8a723ecbd490932547d4e8cf2b09d5694d29a97a4ea5085294ca56aeb6d4e633230b9a4ca30aa3092e4e94658d2d31979394a52d193a4a6aa5a72a2a5b872bca4887a5ad29aa4e97824cca9d19e72b3ac646b98298250c2468690d04515c451aea90a64b1146909624b51228c6d1d5214cd245966ea4a4227ea8aa7875944b6ea91dde86abce491a9290a662e4a1d4507526869faa251a82a3b2691a66c8a93393684e6db432a7375249fa672d09fe0d7558687554eafc47686b0a0e9b943b3a729088ecdd19156448c642926a3028d19cface9924d724fc755ed475298760d3657d4c579774b63aa0a56a39262738724c7543977431361438ea568728cbb63d07c1a43335fcc616ed))))
(br 93
(br 127
(k 0 0 0x0)
(br 131
(k 0 0 0x0)
(br 122
(br 141
(br 119
(k 5 8 0xbd24428ca4b52f4a8c5d22f929a54e962f445099aa896f951b04133695653349e62b1)
(br 159
(k 8 18 0x1b53d27ca964cc4f9152be9f252b04519672c46b316522fca9254b7314c17cdb45c6aaa698a98aa6246b5324c50b9aa7794c97a8bcc653271927c856676a9b047194671aeebfced4d4f553bcb254753a5258929929292c54b4dc5951d56662c10e3aa8609637f56e8a554a9cc4c538d2256c2f5535746327c6dbf9c6ad9bd46c98b9952c555315794e44ee96a6a52316a658a7a8b8872545f2c5261c546c913ba5aaa5f955294b72a51748be56b5113146aba1c4549f236a444ecbd26d5d549267ce0d465e4bc87136a6212298dd4592f292dc51ac9274ad5f98a1c55d3146495a5e8a92b4bd9dabb310a34ea567c95a247614c57ac1ac860e47554c462d3bbeaeab9a6e2fccd4d4956319)
(k 8 16 0x7128d6b293049891ac92bab123229767314c91528cde6532b15226293a733b4ad235a931aea52bd1296292a518969daaa159a8ad4c12a4c92b29db16cef912594917575254ccb77c933565318c98a1572929ed9d5528efe714de2eaea4b512ceaaafe8c92a28c5b9364e529496a36732a442c8d6b1129b3a6e515274ce2f3164854476bd314651318ea326290f2b2f2b39773152798a665493b1760a7c0fa8d948a55c47f29d1d27c0df6755d473ea329393e45a65821324f9b48b099988ca2c9628d649335c52710e3b8fa4a9361335749ca354ca40fa8ee249f12ca554a4ec1122589824ec8ea6c2e35751569bfa3a1bc9b4748db3a6e73988bea775552d8b54d319385fd37572b6934ed2715756c9b59f06a32f2b3ab693d4ea2c98b8870c9165223c95a4c952a5ac24ed83571c496a8aa5a462a6769cd9df2bf)))
(br 147
(br 116
(k 5 8 0x13a3394a49d3d2113a9f274512d54d589928e82445b4fd3d214c6533f)
(br 100
(k 7 13 0x263174ff16bf2cd4f4ac4fd4fb9a66a9a2e5357e53c91d54b34f71236acb49464cb4514d62a7ea7a828ca63370506fe5fdd6928b8a0a648b51cb50bf27e92a9ccc9752e9b2927a5a9174ac495d56b4656254e630d)
(br 96
(k 8 14 0x2965f125a5a9a4ca338b08cc85412fd3cef05d589491c51929aa952afc4c97ea4a7a8c89f8feb0c854b4cd7a7686257e2825d909529ea6549464ed32d14a0a76506c6b59daa69414ad192fe66504ed4c6a617158a8321474bd46647372ca0a2a2c7d489473f0bfc5c6e195322ca7c54c3ea662e99afe82778aaafd6b53ca086925d06398eea5153b5ac25f4767e1ac894f97e8b0a91257ea09127d3b4a0a8ea985f18e7e3e95222ca524c7d5f86951c7b07b3296b53cd644c8d3e77a66429d)
(k 8 15 0x4999b5e9db2128cbf014ce68ea8ab52741539fa67474753b1fce61e53abd9085b9952dd6b619f8bea7a2f4b4cc9f2929193238afc5568ebcada5ba6ea78a3a463ead49f2dc9d0fa62af6c32194aa42fea62773704ea29ccfa2a3715057d5ad3f07f4fce6bdaa9662fc7d2cca908b9c57a5fa82a4d553a16a99868869c61a918ae99505253b575534bf644b38c94745d3f17a8ba575328f0d4dced9894f4cc99a9f4745c2ea9daaa9a3e8ff2333c2a531434c68b94721b232dd1648d212629f97d0db08b1d25174fd0da6ad652b1))))
(br 139
(br 96
(k 7 12 0x38c9d5149f53d374ac9ba575513f39cc44e86538c648fa732757e13fa5c854538d315f95a8e94a9593e4ed5ea217f5529eaca7e27e7353d454deaa71c86f6a912352d2b54c9e25c6f38c718de3baa69da949313a879f833e5d43a7a52d0443a429d4c53ec526e95a62262909ce66ef)
(br 100
(k 8 15 0x626d25c85434494a4496e21bc3592f3f7ca961c66f14b9f94b20dc69286a44c4ae261e9a48ccf94ac67eabaa6baa9a398ae8689fa1a58c8e527c8e354d374a4bf4352bbda6d31292948a49947353c71aa7554cc8ebf52c952cd294882fd3f4ee9a2490ac4a356208da9d5e62a91f29492948957a0a5a98891505594f4a0a66e34b5314f8ac994e3505319fb1495a6e9fa9629b4b4c65252d3f15ea6091bc95262cec7159d530439169ed5d3e37cadc751)
(k 8 17 0x2951d13139cfc4ea8ac52969fb129193ebd15a4c8fa1bc5728c2c8fa98afd1a06fa7a658a4f86f48d214c5895eca44f67f9f57716c4aa25eafea78bd4fd51a29de31f4b5ac9f3bd3348d3f9b835cfc9194abf4cca895291af4ef4e8434bf53d5b58545abd44ef98828e97515b495a6652d3337d6498a4cb6c8e52b1091136991575857e99a5637a7e928a51a45926d59224ef28eaa8d5a8e21e4aacfc6b1bd4f08d55c791ad3e37a7f511464abbd7a25c6f09938a42a09529f1239ea669da8290cfd8af9)))
(br 145
(br 140
(k 8 16 0x292a9ab2beaba9d4a46756ec2bad3d371669bafe2a6a4a8c2755359ac4c52fc5eac321a7d8ce938d0d13253921629d24852b2f4e3554b13a516282c9484e914e74b8cb1305371212c46b45a4acf89e588f3634dca32c258a1d3274a769d4f874a2c5e99213b715045558521aca659e27464982e34dd0d5f858a6e654a490a56acafa62a6e949612c5375ea74e9a7d5d225eab22895a38ac290aaa589822642fe1f54d16484752cd324ad04589522b2c1538bfc848728cb096695ad7594ca4abd4e93b2fc9b54d615755571a6e13ac12a54d124224914e57b214a58a2fe4da653b3261b3f)
(br 182
(k 8 18 0x27cf92a58aaaa52869294e4c51ad0d5ab244eaaa94a1a5aba452c874f58b614cc11abf255f2b09666289b8bfaba9e4cdc4ba8fe5fcdcb3a48bf1673167e959668d0f652652aa35a5ae36493a0de4ca4a5ab8dd286a44475291524cbe58a1174f59d334dc949d36327452a3a53d2b26d613a5f33f4356b210a9b3a1a4fd0d2baaaa9294a1b574cca9586424dd0d2cc4697e4fa5a86ca592054a64b54ecfd0d74ac44766e59afaa9a8a749f254d3312d3711d90a9a74d8c9b97e38c9d4853328e7f3b12126a3a159aac853a56d3d52c1)
(k 8 15 0x38c719d296a53574dcb3af22b65274d8c909214ea52719d23ea7c515293a57971a52b093a99d56ae9ea6e38c9dcde4274a7271a53570bcca56aae99274d8c949299099274ccecebf2524a5624c9f255dd2569925e8e9274bd1c63a6fe94d5d3e1f26b1f4459528e97a7cc84e9a7add3f1827497a574b57c8f94a4bd236421839f5dc9ba536361cb1a8a99236425ea529d3a4e31829693a1c7497488ea829d234bd4a4e390d5d3e15360d0529252e926e94c84325372a69274983334ac9f1b541514b52a5f251c43be447692bca8a54ab27cb064397a78f94ad555849493ab09529150537043a44e9564492a53aa29f2c108eaa4ca555594ad611053b7190f219fb150d)))
(k 5 10 0x62be49887f588967caa73f38c6f2fd4a8e926a90f94ca423e53160aaa4c54d58cad0d)))))
(br 118
(br 130
(k 7 13 0x12f22e4a65ead03549ca39792728e571923413a3ea8a8397a2e51969b0cc56d515271e47d28549a1897a9aa5a4e51a8f1995ac41668b23c4c5415d6867b25ca3252a1a6293a4e5e50d3160d492cca32862eb9)
(k 8 16 0x46c9b12f99946b9c9d5111912f2fd218cc9d4aa11f54524e242a2cdd4928c49e6ea0a8a50666bf52b04e9093c65318da2e5053128424f598dc652a16a50ab298a874112e9ba6719979d20ee499378b9e69faae4c64f434648c84e62f37989e6a0ccd7eb917e428e2a0812a9145e5e5f946a1236aab58e93e92a320f6509823fafe9e5a827e87773ba32b3cbca6846932c15357e4f94929b4f96c5d72f92c4af08351cb924d3354ca398a424dd194842dca319c578d93a5784cc8f12706b115ca1cbe6e39a43311624e92290a831d50824d373312d692bd7b2a69b9363b95e9d0634a93a53c9b58d3e1d49b27563499310c6bd95c9992651c5d190964f8de9fa8631927374cae57f0b))
(br 130
(k 0 0 0x0)
(br 133
(k 0 0 0x0)
(br 121
(k 8 14 0x26455c97a9c64b132452a4291a949d2e4b12dca9508af2e52e29e950a559abca7a3c492bca559a424ea9d920914793ab32a5210668fa9aeea78fe5887348c7d1d4a54d5522fadd6b2704a93b6113e4b91f533265aa29722e4516f2a7cd587274a2ac24fb0ea7cfe471f14a15319464af55ca94754b4fd4abf9798a5b8494995f95e9692a872d46496a972268eade3ef90af509825c92e304b11dc58ae513495924a44657e89ac4929325c91608a4b90f252464ba2ca11e536c94e85892e9b18c9f2e6952c5572748b25c4ca432f4d88b495214ced2c916215dabd4d87535478f93e25e992a697aaea3963335ce771916e4b9455a64a4c96751cb72c49755d2f99c8d4b0d)
(br 139
(br 92
(k 8 13 0x55642b52428f90f2307b4a9365188d26cde0a8d5e5a9da871f43a941c46919e3e8da7e28426e42b528aa0b14dec927e1ba7656a362a8e216a60a7e8da7b432ae9ea429f9828d91992548504c1bdaa49746c8718210e4c91a29d5d6138a37510e28d90ea0a3aaa91d1bc87265834352afc25d1a4d8a1c6d3d13f46a364d90e90a64974b64650ca1136b094246952714954a2bac92954546d61496826d2a41c46b21d254ec6f36933234758a9f)
(br 142
(k 7 15 0x276b3a9f51286f73d14a2424894ab725cbf5a93f2fc4d823d2eb74893e5f91a073148ee31e454924582950a1a6e423494ac5042a556eae85d5226f16cba608c15f92f435298a18a5d244a330536a164d54304bfa7b0e2f7555263f2d)
(k 8 19 0x27a4a90f230b5484de438a1484b591af4ad20cc125c494de9f8544a11ba43231e48d4fc15522629bd3e4180b3412858a6f2552ec91715467a8da4a08d92912c9065136862c97ac12dcc512f5b93f4bc9ca7d921829c9322696b435fa86aa5652f2fe821615ed0d25575511494dcfca89436096abf1515b4a114361495439fcf6460a12791a6f55d3f11c5e52d5099f2ae9faee2ca3e42936872846e9ec8c6b14c448f2929434fd2d46d51489bd929f20c5091aa184b52a379c5920c1468ee4f9429ec8c518a359cdaa2d058a5aa5c929528d86f46c8da8541a186fa89512828da922c82c95a632a477aad0d825aafe76a5)))
(br 143
(k 8 17 0x37aae9f2d4013a65255c92a9f9933b55cf662828525529725793228c6d2158b3b1d53e974bc13e4ca342eec3aae990da2d8c6a55cafc5fb24bd9789f3055318a9cd9cbd4942e5326298d4fe1cb39413058a5ea33335dc458c526491504c131543575326493eb9a79414be265ed5e4617e17260afd194ccc513c9737a94bd27c9195e56982528a50a536a36b927d7e999da1c0da6f91a9a1c42ce3f8cebba1d3f2564624542bd266c917a35ad63a1b452e7e8da5eabaf4a914baecfcad23c671ad35a98e63d92e97ad45ec9f4b896aba7e27f4d12b252a6a699a5ec924a16b414e6ae2b25a8febd9fc8e26b7)
(k 8 18 0x2646f5c94eb9ace12529f4e271bc53a7e2631cec27d922769927d721826f2d49727c9909d98c914f8489bd825aa9d4b230a78c80de4ca350f1929e262a49a91a54a9519021ca250a3532b910e508a2c591846a1d1b0b2c6887a2831a9c994f48dab946a5046a949f918fe28238a94ee12344d5556891964de25a45353051a8ca6436a4a31a322da954343ae429e268d83fa9d0e29c7748c3f1192ca868752b257e5e852ad44ccde21ca12d49918a5a942bd46e8a648264b5a8d0d2d3242f6869595f3f46d338ec8d1927e0bdaee1d3346e322b2288d6bd1dd6a23650af4b51ad9233ad58d6bd2ba5696a1e4c9154a15e95e21d5d9b91c4d6f2f))))))))))
(br 96
(br 119
(br 122
(br 81
(k 7 16 0x24f49225592652f484ab46cf9237310d12f43c9137998a467c899194f9b8a444cd2d4e843a4f49479568d8999331b98a7c1f5f2ad25e90aceb791e55a4a8d9f2a48994ccd1133b3d255b91ce40e63aa8b3123c9d2df335d47d26646ac8998d76720d518dce4ab1257ab8aba28b232ae9222f335055352c0fabd22cde3997e3b91e2189652d0f2f585f355)
(k 8 20 0x29aa3a624c5835347762cb2358ea989669997a9238c16a874967244a76465349ca8ac592256cbc7717f514465e84ea9339504e3438ef234b9568bd2d531c64e92e90a6212fbcaaae351d319589d4dd835056f38d6313a295c65ea5c4c89c8d47754d255553a7f91cfd0b12fb1a8e4f8a4c8e728ba622cd1727c4f9c7952b4b12588ba173150452be4ad2745aa82a49a27c9615256f654f94c87d2b47f1e53738c9f5ece4c250430e8f8b27c90a2e9790e8f4c48bab2a0abaa4a9a4e9234be7225df3553b858a3cbf1629927c6897ea09cea733266b8a8a12e52896a9d8c879794b59d634cc43c8c1f57b2f9c8358f29921c438489dc614cd163991ea512df268c6c47a4aaaa660ab58a248727cbf2965fa66622477158d472ad2b25e91a6e95a66425dc2dea9a3d452766691ac492d2e9327))
(br 124
(k 7 14 0x29225cac9108745aa65f94b21d2e55d54418ea48d4158cbf4dc9797eac917a4d54cb250a5d5410ea1aa94b5253f4698c4f56d3d3991abd0d34485855a3e3d9ac4c95e22a1c4f0af3584cc8c8b45d7e5190e10f2345d5675aa846afc57a668722e99d655a11a4c9174bafc3bac697a164ca8c266361332f25caba5a668795ae495a7e3ba4a5c8ad9082455a5cad4872ac4ad334399eaba8696c3)
(k 8 17 0x4bca30a390c8ce90bf9792f9b9d2b928e7252aa29085255aa3cfca3ba51b9193923613f2f25ebf99ae521a0d144bc99afcc34866eb0cc42673794a4217f5551c2935551d36a314ab892908e4392e51a95655694d5154951d372191c9c28eab1572d4ac6751a5e28e462fc51d3f61d0eb38ce9ba3723051aad0e33a6e2ad5355c674dd5e8dd069e2724fafc9146d2f25e0cf6751a37411474ac6745d1b51a669c857a667f2948ba8d7f2d486630b5654b)))
(br 115
(br 147
(br 100
(br 164
(k 8 17 0x27cb316a4b8ca51a3cff12a52a6e5495a7f847a54a93744cd2ab3398ff23d332a45495b172d54627e5fa66733fc4a94a489526ea3d16b117e56a2cbf4f55d49499a2a8e599fe4785f9ba652f52223d5b4fd3b10cbf3fc7f97ea9a276f51858a3cad2cca9999d445d1d2a4e64f4bf27e36749661538ba8c448f2b55151e93276a0a9a2c4dd2367fa9a3293e59aaa4a2974151d2b5151b9891d2a44a8951e6969e8eabd2fc65479d27f)
(k 8 18 0x9981327f978ea595dc4cceb4d4cd5d2a52d5453b4956249acea62f4a8aab3b1452cd531fcbdc5a9e9bd367e74874d1cba9d33b28e748e93fd36571945c266a9d55734f44bae6ae9339ea3a8f8b8fe7fa6e296732a6978898ba268f5e8aec5c58a965697b453fd13073a7a964f94b44d1e7fd4d674108324ca8a2d63aead6a7a4a5aa8259a8e99a56798b321c9f4cc51d334de96bd4ace9a982df3d47ccd5b17d97ae2a98d1a8d53ad92f28c91515271b3ce2f31))
(br 94
(br 140
(k 7 13 0x12e3f84bc4d210ce318e6b147d1ca0a562825153ca4dbca9a383129da3d844fa469588322479244389122b9ce8eb19084ed55312cc27522aed1ca94fd7f58ceb612b41d51b4190e9189d0f28f4895ab197a2cff0b12752203bbe8a29d1e54d46d3e17d4cc8f17d89aaac75d133aaa635308f46cff58847141aea7e514ea465e13ab1514a923d611614ea7c584b1b7a464299)
(k 8 16 0x9ea2431347296e29984ccb528e7b17153c4d1c51ee659ab6b19462a5635c6372fbecc497a465849f1051d1224fd868e9da3a52a5f890723f8fa3ca57794c8247a9be8d49f56252af2791461f52f45d6355549551e425d1d4dcce4cd2c11f4745d2f4df12b1449bb2116a2ad6f54c9f45d6b2e8ab27d7f5bd312ab53a384bc8d6b2951d242083bfadf5d45d5327cba52e2532056dbe46398ae8598ca509d4c91c90a9654d3f919fef3411415551328ca93a82ca3c6b5c49f0e3552a53a23c5066685a7a89dbc5951ed2ae22df41abaab5353431713a0d851ba39412ca316712c2a351cb554cfe449f517a0a169da3d1b919ff49))
(br 142
(k 7 16 0x1754f666859271748d4b4c9fea7a7f414ac27cba5aa5e0fb555494a4f4ab93f374bd611615f566a08fe5194a4fe64a94c9ff2127e3fa66a7ba433f2d2d7166e9662175713d858b324ca31fe9761a080a3a2d32b5b0c8cff4ad3b909d349)
(br 88
(k 8 15 0x147bea2e7d292ad2c24dd494c6baccaaab68be96a95a8e9924b494ea2f213741ce5e1668daf74758d55a4a624ee561662e86b2a4b318c770e66515591a565ce8e594ca76431913ea48b327ca30b344e8f252a49fa922e95a8b8cd3425a9eaba54a4e2e257895268e091d552baeaa6fad2922c496a7d2fa5557d4ca76425148ba7a3fa565aa75d37122e4f56b4bc9f909fe0e63f926830ba2f9ba98a7c247554c62e3fa43894c84799c2cd3a7f8e6a3cfd3309f2453209f51c83196fa994ea4a6ec863232a8b4942a6935bee22a74daac5cff2a625a8f2ad8a7fa629f13e47a66aaafe24a67498e627d3f22c92a3e8e7face9341)
(k 8 15 0x48c95a2659a9228a49accbf2ec64b507d518e64b8fe1fc25c92b34fe8e17ed11a2aaa8c8b0e6438871cc9342c9e4cd0b24cbe125212749347acd065a9330ea62989bca928ca76428b51cab04993aa351d7e4390a47b44dd0dd174ea1f58a909263fca323c5d4eacd221753d4b5470ba5fad61c946ab2eaff23c17d8a2446b458fe0ba35964b31132c8fe90d55469d4fd0490952149bca62524fa472a6ba1e51956ada17e8f1f5795552f52c4c93e22e0ca9120d328c91c7d4581652e834c93e33916651c47d54c853a1646b3a4995c41164acad224794719a682647d1a41328f5e48e629653a8b08b5cd254c4952b6e20c5418eaa4a2eab17117484b292ac22748f8c8f29f0a9d268e4fb4682a5)))))
(br 141
(br 140
(k 8 16 0x64499aae9d654c92b68f5932a56d34dd0c1dce9a27698dfeb202fd0699aa98a56d647513b97861b24adc59629bd35533f0c5c192aa4a654d326b2adadab2aaa574a91134f916c52541e93a8f58815a4e9fcab29506c3314554c523e9a4ea2c55d524a8ee574ba2a53a9997cac1dd7f9fa6e5753f9193b7f88b0ffaea5661a3d3127ea4a9a92aba2b5fe958aadf48f4ce8f83588a3ccca9a6695df492abb4d898c593faab0c54d65aacccab8b1df6aab2b2a2a68755e635d978c921c832765fe8e61a5e125bb8e747959474bf168f27e9794691a564fd534ae675515130d3b29e5f31acaf45654a5385d28cc5a68a54ec6330d2f4ad37968a31462c986acd54a714a254a920c79ac9329193397a3d7af9)
(br 98
(k 6 10 0x25a52c5c7d0b5064f95aa91155d159a488a54a671d27ea927c2da693a4ad4a8e96b390b521d260bab54c92f12c7727e9dccd4af9)
(br 133
(k 6 9 0x12d1524c93d9ca953991a8e3f9fe98afa2d67abd2924f9324cd7e246bee0c4b5374ee92a8d9d46545391444e8d3671fd6a4fd24a92667b1d)
(br 84
(k 8 17 0xbf39c5cdd2b4a3aa66ea469992e51a469da7e5e9d4ff27c99af6a2a4c4c80b546994a8ca7f2cd9c518752c86a588cb5500fe59168ca95398d24cd1d528a55ea3c0c9979fea751f0e9baaa192bc9fea75448e992c3226326f25e55561decfe4ad493fcbf5e68a55427e99a693f64a5a6ede51d5195514d4f712b6ac3494752b99ce44993206a4d2b465aa84ce5689aba419164c9343262697a9641ac2aaaf51e14a835352d5ecb0b22752b4faf9051934dd6489d97ac95f4a537517b2895cb4ad22ec903f95c832c546abaf6b22cacad5c574a5255926ea8c758e899d9c61cbcff1ba61ab296861d5ca38ea67492ae2f2992f45e93dabb0e5e99cac4aeb2aaaca3a97d29c752b3555e8aaccd57564692f63a05a6f24cc32c499a1411655d335fcb5734bce62a9862f9d422d4e41af54564c5f1331)
(k 7 13 0x5248f3fd1d05a8e99f6cd455dd3b7cab2bea7a2921bd7b892c495a3ac2d648e949475774a88315c730e6a75eb26631719253a4a0ad41b24c95693a4f90e3aae31d2ae56a695d495475548e8de619feacae6aace432a835251d3fd862fa8eb248e907593fd53aea4b315e8bd98625946ad192a708b6491e5192a498955ead5f27f)))))
(br 81
(br 133
(k 7 12 0x25a7d0379ccfa5593e20c5d10e9f1fd3b412ba3586ba6a6213f634e682a55f450479488fe1329d2ad3e53d371f47f4fd319caf448cb0ccecea8a769ca2e2669ea9ebed86ae9f834b235daba7e4f91e44d05391557d27f314ee6f1d)
(br 140
(k 8 16 0x1494c45d4a755d4964ac69ccfc486825994eb7a5aac9f2a68a7564f9535415765e505593e413abdaecbe660cb91e53b26a6b32826ec84ad9793e92a66909229da72a4992324ff4dd7f282b1afe61a3ea6bd29a29c79254992447f5ebe6af1325e9b8548fe834deae2a6662b4ff55c283b91beba5492aa695a574a958dbc0c3cbde47fdcd7d5fd37ab85beab2f55d394de66bda9813358d8d395fc7f29c755ea3c564a9536aeb3556921591595059d4e772594c859122991c4c358a74ac87158838ac47f30ca747af4dd90858a6e5d141566c6565929ba72ff5542c4ce17a59a776321d7f19f53f06bbac2d3a76a48675ed56822fe9f2cd5530cadaca767f23)
(k 8 15 0x2f429f1d27cb1294ff90a5e7cc4c28357153abcc537524f99d967535614be97172722435752d374bd395245e92655be4ff899927f23a17b2fa9a662f49f2c4a524e420fa752b49323df24bcf96485ece55d2c4133892ad1d4fc932c697317f8528eb37514653fc9b91e9f9ff391bb210a5474ff294754ce6ea28ca7fb2692b089c9f4dd47643892f64625a56cc4f91948ea7ea285232a9e9193f2f662568abced777cd5447aaabba6e9f82f712732ccc4a3d1d1969254c11f57b793e5fccd4f5155b4bd3f98b262ea9)))
(br 153
(br 133
(k 5 7 0xbea825f21c1852a8e91d215415867a8f5051d5f49f2d5261414cd4d3944e8e7f)
(br 140
(k 7 13 0xb7d1d3b0bda3a5ec918455a948f4ac27d3a99324b7ac2aeaaebda3a5f591214fa5e4853955d7a5fd044bd574ad7af9090cdd59329c65689090e77356b11fd5314959a725484f9229cac68b091458fe7790a653a0d63ba2cb10ee7f38d371164856b29f2f4e4ee4f9592a471096619fd39a9a3d7b230a9529924bdf2f3)
(br 98
(k 8 16 0xb5534914ad174c52d5f4245161cd4744d2f4fd660ba5f21c7f22d3f4122e5349f45d7d54a569baa65844e8f3574ca3cd652d5f42762e568f2a3a723991e89a7f4145a941523f93eab22d4523c79914a55553d535525988f51459459f4adacafa0912654747a2c7f27d3f2b682b104fc8f43c5e829595298a720ab3bd653926e97a72ac8b5b0a64a990c74474a94c9567983ba2e89a7a54a5c23a872c906568b7e5e2e4f5e69fa2d4af9)
(k 8 15 0x13aa6d24556468eaa69e8f279c8496afa3e4e95b4654b57dac85f4ef214e479a267cd877ea9c85134dd4f58d1d51d494bc97a9e7cbcf164ec2559290aaa5fc5c7f5252f9eded311174752332553479e63b97e2aaf94865e45d4758c909f3132fcf3b78a9cb4bd0e3ab8c9b792b3244a97b6f475218baa68f3cc131648b44d1f4f32762ebf083264f37ca432f3984ac5cab13a9f0c98ba723e6276f3a490cbd2e1f35924d552c51d4b43a93a8e926f31bd7d325532428e9f274c8cff89))))
(br 159
(br 63
(k 7 15 0x38c9d18a4eabb2b4749f13a74a427c9795744ea6e71b0d32349527caba32a9a58b14e9b697a09f58974e32b445a7692858a7ca94c8ea2aab1494991874116129d5dbf8ee95d657a9d8cc8c2a4bd398cb0b2a64c5522b31959e46a0a16ff)
(k 8 18 0x153231ccc91c5194acf314a45d529ca8223b4b6297ab6a322daa09865397b21475572d6469d0794f4ad629e64ac4b6db2324cad325528cb8c525313a4e38b9fe95879b8cff56ca71d345028a751d919bb211219d9fe9ba8e71a5679d4412656d54591f62e649fea3ded521a57d3ccf9534651c64184896a9d534a938c4e952909c7a59193e991cca083ba4c7d1845b43a2f234ea76798e6718e33cef6a52c58a3253951d63306a39c65fa6e7f84fa7417a874e9927fd64e32fe8a2c6aa94730eb22f4c3a0a74dd908ff2c4ad2f43164717b532aa62a765edfe829d38d23238ca2d0b))
(br 133
(k 0 0 0x0)
(br 165
(br 69
(k 8 17 0x44cf30c953a8e4995a915ea6e378d643962a9a62979e6c5ad45e92658a56979e7213e4ff09cd1d592436f2fcf9899927f9fc3fe2679a5e8b891a2f4f1bd372fc5f192918f95751ea3c4cff0f37c9625e9329ea3aa4a6249ab8b124d4d5249d2b4653749ca6233af40d3233767298a646e9f298b268a48cbe4edfcad2fd6f1f5474dc9cbfd2f4c4f31233a6fe97a3a9ba8e98992c33f85553a79b1622679a2ea79863ed563a593e4bd2767997a8b9f22fe5ed563a673fe42a90a5266262748f25cad51cf91392668e23a49c8456be4ff13bf9e68b9213cd4d1f2479632350517b78aca829e93738cf38ec4c959f279c8c24d3a1e69d529325891e9595b17a794162d5b037a64b2569234f2427ca828745c7309152a8a5a8fe58bce5ec5)
(k 7 11 0x479f3131e64ac5c16f5ed1e267f2cc2ac37c7539a7a5e3989348a656615656965f2c5061a965e4752d3256f25a49a3aa2d3e263787ca3d32649865e9fc6f4bce909d5289d4c9f25e9e7219195113d8ec862ea9))
(k 8 13 0x559927cc4c3cd3e4a9c7171bc1f25d51c9f16190a82bd899927f0bfaf5493e6266ac8b3e6465645fd8fac9e745294e32ae57190b355ac208b90a932344d2b2ad4a29415d3a4891eb31ccab0be5d59a56458fe3d8de43a7d322b447a94ab4f5f2c50a59584b3cc9f60c6f516564e98a908b35f4c99d9c7b309da95c77b8ba8e4851d51d2d4bd2b3e48ea5e959c74d144ab2f4994ace34793ea528a71b2626119a797a484e94f8bd3fa743fb8c378863f86a464c20fa8ba94bd25a3e46a9))))))))
(br 127
(k 0 0 0x0)
(br 121
(br 147
(k 6 14 0x1921fce69689acb4c9484448fe58ad6525cabc9793e4bc9f3165a242952b94a64c852d21d774bca92c4e64ea9c949134c54f29e8a5a8714ea7d6b2bc7f52c27d72c351cb553e570545d01)
(br 87
(k 7 17 0x4653b59ca125d2d99ae6b1a260bfcce772d44d215167ecf53c27ca51ccb1959b65cb5cc521a27cab314a79aa8e649b60a952d140de9721d86f951c9f8c832cacdb2e60b1f23264935326aea2ace4b84d6267ccb4bf3ea0a1f54b67d471bc9a9f357a7843632a52c4c552d05539215154b324ab6189ac35012acc521b192fd059983265729105326567329ca515cf9484b92acdb5acbd17)
(k 8 19 0x1575bc7f0bad5ede49894a34fea2d3cb5959b6d745c0a961b3d4f969929197e29f2313b9694a2949b91b3d4b4596a8bcfc625231171959ca92461169b4654b3b4b4468832a4a18c94ec32e59e55a0226c186da54a3445eaa43a940eea58ca5b0d21a7f2d57e6bccc97ace6da2e5397e7ca26678116b88d23baaab3a968b0d3e491a5a9a987174c4d79984654acf15d30d4520a3a8b2547f2d6569194e6db5cf91f2868f98c8b91163aad65acae0b1f2628ec5eae28a116a544e46cf2ad4b2d45a9b64fafc918e28e99246a0298c5e7e97)))
(br 124
(br 139
(br 75
(k 8 18 0x3ab0cc92b48d242556b2baa3a294c9514ab9e99e24251c956b5351d4367616f9dd653759e3630c871bd0d03ca95373263ea29868696414b3f9b99e64ab25663e959981f4eac3264b92ac932341559bde471584fa2fc2dcb44a9722ae999ec4d15cfb3d28d0664a95537b0952b4b991a1a2ab1f9d896a56773d2b4595854947c47d2ac32aa9192d5548d95932b9436ae8e86f306b3cdcc35650d8dd445691baa8254eb1f1232d5219fa6d8616aaba4b59484909233d13f15c872feaa20a564cae69e9b84a95d4f54b232e4aeab29997248d574ce7a46d550da29231650d05ad669e6797f1b4de764fd614cc8fa36a78c92e53728cab9f8c928c6490e99a551b558ed0c418de0b99f90e8dcde3a23ea7a7ab92b45667e43c755615a51ced45083a2aba46a6656c8d1d0aacf49ecfe3a8da9e9dcdd4a67b150b)
(k 7 16 0x2a31d0aed557264afcc533cc323a4bd36919569d952618c36791a62ccc0ad38a94b0a925c8b29ed552b52a83455f99e27e3259e4ca6ca52ac286a5abafd379d90e09baaa7696cfc873163aa323aa1827a8261d0d51aca6e4de5e4bd9e2c2a514b4321a23b875654f4eca3a1a3452aa57f1b))
(br 143
(k 8 16 0x2448725c992d45195221c915696b131cc8c87f234574a88755ae49d91a5489e24687264914948d2a45b4b95625c5749455caeab4bd3b5196aa503251b1f5354da5c732fcb519e761334db24b5899a7f3524cfb4189a5aabb3c4de7695b2e4588e13352d3b8ecdd32a688ca2c831bd3f2c72144d4ba9919295834d51d44d17370590a99eddc6f528550570bceaa94752a97618963387f1ac96c64791f525232a51463f8fa3cb1420cfa629425caa48d5592d6782663ea94c34ad2d56cd47f4644cea69d94695852ccc2da567d1e5568c99ec50b69d9224c99e48cc552d1965d2d0fec333d339588c9259bd8c90d2c679329ad5c5066aa5a6e8c99f33a9a54a98ab922a553e468c98667a2d0eaf)
(br 103
(k 6 9 0x46cbf1924db26763e96aa8aa61931b2b6c2c0a36a2cd525a0c4c2bcc92fe365b4af4ccb52c2aeaaa3ba8a64d06272f)
(br 97
(k 0 0 0x0)
(br 95
(br 151
(k 7 16 0x10e56a6e538fa8b04ca2c8d31957374968a22ca79fa9e6d90eb389ca565698c8b36c87ab925464ad1b6a790f57a5abc2ae6e43813a1c233770febbcdd2646a8cdbb18648a455574ad2acdb294af9f83ea7a46de480ad4579b65adcc2da51a96ab5d11a43ab6af13022d2a6f9b94648a265295a23a991465aa3a8d2aaae88352a3ab92b6a20c91ccafa2cdc9bc4e6a5489924437ad4234833ba56a58c9b71b)
(k 8 15 0x2327736d4f12c6f29c9283da5ca318e76559b64ec49956a72346736f1f194747d154ad234631fc8ca4a970772b5464d5192852e31cec1f4ee3f94eab36eef132768d9725791d2e4472946d95e9719f1e29e9cabd3b46ca722cde29cab36cc907749a5c3b92eab92228a7725c9152a728e95a6d956af0974ca2eef230578ed2a418ee4647f11dc78b9464b2974984cb1e55d4a5a8fe59235554b848a85551f516284a503fe7579298ee279f55551a4caf0b5576961195299297ab850a4d19556373b8992524b452b53944c871724c9262b89c95c872b48b57d5d43474b094a256dda65832ad5e243615fd574d69e0fa99294ab2be268ea873f4ec59d559d9162bc2955e4ad9cad6448b3787722d4f43c6e4737))
(k 8 17 0x3b88795a266063b2346843c8c99c8d1b52e3a95cd5414641d6db0b5085c9422ba4a510aaa771b9ba4a8c9bd6a6da648331428aa155ca32d66e80a321194dd42878989ba763ea82a12d52d4fe1642c8b1dcdb2a51911937a169911a8ca169b87d555254648d4b51d4056a0ee5098a92ddd0b0aedbf56b9cde8a062a6b8ddba561b9073729c2451a8ca02419deae63050b155110648a368a85a3242c30a35194b6ae1173d466668791a949b90e4dd1d244466ae4391a8e9229ba9626259b6035d5cfa27a5bb712cc5234834ad1d24a26d8a5ca32469dc4cc5b464ee48a563f9a28740646ab))))))
(k 0 0 0x0))))))
(br 128
(k 0 0 0x0)
(br 124
(br 87
(br 155
(k 7 14 0x15c277554ada2a512b2851d4ed1f5563625e9511d1b91a3bafd191ac17f1d3b52b2b4575c98e4699314908971e45ad255851d37ae4ef8fa56689ab9194b554e52b344959a29ddbd1d18aa9a563bd8d4b97aac90a96083a9a469d9bd7762932c3056db56b6552f52cefa7ace29a91b14d1a284888d98d429493295485234be3a4e4412251d15a25463a6a52a107350b447726626b7)
(k 8 16 0x639194a6185691a41a17414b5556794f3f14f2fd21286468ca6661bbc5594a9c97d42cad33d1b959e644c44d2b464de9933cc5123296aa9ca3a86a56504d189aacee13b8ca168da46a55391311b95a2656a2446e56898a236896a1136358ee41b452d4656f2f074d7556678ab2ba8d95a7692a478ea791de3aa24ad0ba9aa46778eaa1265865744ccfab94a06b19ca234aacf303b52a615046b0ce79c85563a94a5700a2909646144b15865c93626d1d1d47d11292a72c55594a6f33d2e3cc83264289e691906559334f1e7134742ae9e619da4b5e64c95a4b4ed48a3a950c53ccc8aeea7a54a53c93247a3a1bd1d0ed3cd6baca3a83083254854e45d12b1d6299f4b48d423a51d4ad2344d6f46d4b4898d6f1f))
(br 141
(br 72
(k 8 18 0xef0a2c8dde0d647d44992a4b73bdce8f9874b02cea74d9bd9273a168f9de6195945c6714f8ba6e39d179f91777c756e950283255563f77524a15b96f544b773a33130b92666e3b92a5e94a47a325383b86b4691e9cdb41aedb71316aa9360bb551ac8f59e3b51265ce858959de3ba7e3fa547d2263a8fa2755464b3ae25c4b1de63a11f514e4824cbd4d15bcbc0ea379fd26126378ea7f11d868b9524648d2a46701bd2a4c9fe6e23b0d175e82b49948d168ba7639a34bd294528e625aa5ce1cc5b4746708e2f8ce4991e0977124c9948ceef530d1f5bafccf)
(br 104
(k 0 0 0x0)
(br 80
(k 7 18 0xb0adca34fc5399e3f8de3ead256a5e8f97e549cd6e3392f133b444cef45d6e919163f9469d92e9b0f25fa762d94e04b5e9cc855b92ea504192e39a2633adccf629195f8dec30584de9929a4c92e9377a3e6189192e7f11c672a4a545d7e4190ab9)
(br 160
(k 7 15 0x326b24954a9795b17464c547cb733c2b4c6189523baba968a3595b99e5450d4657ec317e0c71f2f4bf4bc26f774bc97649333f1dd6e272555933f58d9f133bc326b24bdde899868f94d2644d4b48d1444d532a891a8b8a254ab57eb9)
(k 8 15 0x30c3e9722e8f241d54f52b230ca744c9b2dd2f5e9ea76ce489afcb91f4b720c8f29cc597a3e2e56d315598b99e2dd5953d574a45fc5d872b1ea2dce7628b725d2350c8f28d125c84a946b93d5df1d15561972778acaf4b718a5fb0ca532aacbd4ed9c867b0ca6b9d1f3b54f2e452ab22d9eb1714e7a8c51daf5259072f959430935cbbca744ca4b3aaab9e3a12f89a3ab706d44a5e2274dbc8b2e72e44b96eac9eb176491717e2da3e8f4bf5bc4d2333c4dd5945d6e6797ec31de89a3e6187f2b57e46ae444c62d642ccbced9592b24c5d25c6f2dced569595744ab174d2f2aecbd92f512f778c646992618c929c892fe2e6295912a935544490a2e92ac93bcbf73c74a351)))))
(br 159
(br 75
(k 8 17 0x2b2738f5294b977a772b242485612b44851a3b98b6d73972132f52e45ca42ab24ca57794e0995ca4c7b30d3b2dd7f2328ccf0a55853748c4994a5491b773cd7223aab60d23779361f8649d26d5fc07d92309e6950912852a5fc756e67c7c127419d8c250aee4d8a0c7d614354328499aaa41a3a628b6ac31f4d96e47d2262a6656a72b0d5551a1a56b211a4c95a7b24d7e14996b0d232a2f57485b592125b6d16aa54ae4f32dc0b9d0e9f554e69a47cbd9165ca6d61b69e6c30fa4d98af501379d2b54db996eacd0eaa9c9eb1d90c5cbb95246a6a52a3a32491061286eec52b47d2452558d61466a65fd34995b94e064cece6a98d23ed059e79c4cd1)
(br 69
(k 7 14 0x1fc774752f898469dd2b2b64615d48c4d7a1262ea6b134ad23378912a523174cf370934c8ba3a85d548de7761afc50519bba6e31890a973755d86ef33c8ea462fa9185f46ae423f5917552c35f99e62c5cf324697ac6648ef1d297b1751264a2548ef2a517186f390890b165695297937171367494f35c8d334ac9c8c667bbd22e7)
(k 8 17 0x33c9b4dd1f3ccc311f61a3a9796b30cf3c3a6eb73bce70992aca72b52207d476babf2ad1f152a597e3450d49561504688c667ab4fa798a1524d12b4cf3a522b789848c63919de774c95a33afc7b42cc92ad721770bdbbc8ccf5f9de773cd1f0bc95aaac4d4334e8ec7cc9c8d7f37132265132b46319c5152e6e648a9144913a479864d65133cefe20ca5b26a6958fadd864d84aa3aef26cc54ed5b4952b4dc4695a779221ace92aa74c84c5586db234cdce7f09b8b932529723fa568f9de226bf3bd1749a16558a76782a2c930a4317265cea3)))
(br 153
(k 8 17 0x11f0b94ecf5314b74bc5c5bbbc23e2ea7a3ee9246739569da3e23e7aa5cef2dd374ee2e79c84cf14f7396e67c4c9da268f956678679df554dce73cc9d88f8ba3e7999e4f16e9ba268f99e77dbc8ba3e679de67398c92f4ef284f34bd3b29c5699279bd4cf3fb9cc52dd1926d371eb1730d1f186ef4acf31ce30dde9593679a3e679ff0e790c573a6e559fcad324cf5bca319c9753c5492ea7af6e7898a123a44eaa54e6eb728d198f8b739d4d2e4c3264cf77d8c29474a3a4295a52add4253a76679ea23f1712f8ba3ea950d1908fd651d53d376197ab725e91a2e7abbccf48cb40c93148dac8d64c9d252a5d2f8b91d4855958ca5a4291b0ddea7a2619c90a44ad1864851d4c952798d23d91ac5186ef7399e8b)
(br 165
(k 8 17 0x5c8fa8b1e42fb513f8c654a6ac31732f017db1d4d868b44d3b9b8932953b4b8cf1f2d6a0ac7674b58f4acc31135069a325561fd4d832663e5fadcf329e58e5e62a7648541544b1ace2734f1dc7f5bea29702369f51288992f4f39092b4e52929f515049b48a2e264b56726c7f5854131453c9b62c9cc85613a6daa084764259324ad3cd8a8b91b9c1bc1ad2eab5c96e1ac4c94a8b1e4a359dea5dce72949148d1f61bbccf)
(k 8 19 0x4851d324412656f73a4aa6b1eb5956678464b94995a2599ebf15d30b9e5f1350d3b09da4d7e679534eccf4bc7d0b1de15ab1bbc993253b5ca6e53a16679177a8544c290b9cc547d0b2ae263bc5cc84e92fc5fb0c53dce5fa3f1333c7394d4a6d6c1d3cbf89a86619e63ccaac4d3730e3e9d99e85d8c90d3cf58ba46859de5b9d25f94f5bc64c7cf32fe261f5373a4bf618f52e48fba4ad3bc1da91a64a53cd72bf0d13cd6e14d42cacf37397f131886494ae72fd8f1dcef3cc0ed6f1f42c32572748e9619da4adeb172199f5113990992aaa8a958f65fc5d373bd723e9170c94e62e95c85354dcbf46586528e747e267999e8b055c5cc95c874adcb922c7497247c5d376199e3bcf312274cadea68cb52f57))))))
(br 116
(br 130
(k 6 13 0x2bca115d612947523e50972284b11623491b6136ae32711a349429392751d4b11ea5a52b758abcb995a555124e5c93a50acc4b91e558a1579621a49d2344aac64eef)
(br 119
(k 0 0 0x0)
(br 137
(k 8 16 0x232a545a3c7f9096229ab1235522744791a4ea42a521c7f59c9cab14d4d67e6196208f2ad524ecfe4664ad29087f29d4f47c14f212c516498fe53e468f91f23c7f4ba5448e8a8f94562c995dc974d44bd4d1ea993adcb7a921fc1fefe2a66f23edea7a2e962fa8f0e63f8953249122c2a692a8ac4a547d349d4845259551e43294be4ee70b15364e5b80e753528d38f21d4e8f9863f91b272e6422ac909429924e8f9728d147238a5a9b47939565bac52a09d4b90c4b93aa72e47f1195393a51ca74b8fe142a7121545614a4c9a991a23d863d8ff47a5c9d66af)
(k 8 14 0x9d264b1094cacfe4ea66486daa9cfd4f0b147a564ea4253d3f25d211fe53271924e96349c6d4fc9d4b94ab32664ca42126a8a3cab25d4a9fa8a2c28f0a4cb47d4ad1e12b47a4a56aea3e66a29ccab4fc4ae4e9f9fd62a907f245922672b1bd2114a2246b6491a45d2f2dd4b4fd63533982dd224cab2a549c691fc49d515c6564aac53a45d232dd21125979865296e95d4c7f2433307f648d6b08b8a9a2ec5caecad6290c9d1e3144ea345fd8a4a8aaa9f2f2673f468bfaa68f17c934fc5bcd649d3e4f1717d5354f14f62d4549a586192f839fa672b133aa9221fc914fd7d4ad1a3ec86528b))))
(br 118
(k 8 16 0x36a756f51a6e938aec324eb6932a2a62acc351d14798a4e242aca5e98c9e1a9582c90e8f92fa3c9d31097b0caf49cad998a396e67cc527a5c1d2b246a0a5e49d232be6eb796f0550923193d4419334ac999268b1c457964914890e8b95649a3a95a3652b02899880bf632da3494aaf448b3493120b7d25564e9c41e556895195f3108923d4633a6e5796e97893cdca352c9d2ae471982aaa0264b36922523375252b04cad7335852f47956265331712f4952ac678ba46373128deab114b59826b4ba3a5661a3a8da1c8bb02a98de49a3abf988f2282a6a6b594cc14abf99cc420f312766650519546373986a465192f4d418655d26c32b2bca5a5e93c8c3891a45a833925e2d68b2acaf4e54729549a589cad6c351d174bd6195cc60ab9)
(br 122
(br 100
(br 141
(br 104
(k 7 12 0x910da5b92d1b546474a34a67e6f0949365ea8cb7c193f24c639e89b4ec914fc2c90a928c65453f4766221525949cece7f031a2ea3c18a32551d6741cc93bf8429ccc67fb38b8a8ea997a73117a8af2aead2b3ae20baa3a89c4851e4a3931a9ae273297129cdfe7a8f)
(br 94
(k 7 12 0xc64aa3c494cca91ac388399467f9da461aca3479c525a4a537106f4bce20fd130d66f449674e59d554fe1e4950ba89a44a319d8ba267147d444bea61467f5484bede7328e4e1bc9b23c978db5358c4fd462fa519bd4b4fd2fa9ac6a72524a6a6979fea331)
(k 8 14 0x265315c5852e2948ad4a447662991c5393fdfc6194e3f85f164791bd2699cfc98ae32f5c4b197a5ab7a66a6a7e49c93a3d69a48b14f55d0ae6292727988de2bb31bfa92b9931526b6b8cfd670b22fb5d23471626632f18629c7160c6b07a97dbd4da9a3ea3172ce49d2d24d59129474a24bd451e2a32f5c52949e621634911249cc425ec3474a324e620da6f2938996abaceafa8f5353fa9d457b8ba54047d254626a5e9c9c6e24998a11b4d2147131562475174fc1e65e5553d9fa5a8ece48ea7a1e4e2ae91a4a8389fc5f315135696349a88ac8b1c4c5d290a38ea52959fd2723a96a5693849a54c48e2b10e2a38ba3c5467649a522452a2494658cfc9494e58ae21bc6d1c45f23a9491a739f83523448a4cad314b18bcbe62a9)))
(br 147
(k 7 15 0x11ea298b5d255314a48b9526292a8d2630d16b4ece6504d19ba4a52485a7691d154d13358e825c4b3a4aa36f478a3cc5233461b3d2524b541495515c56ba7aa61fd374a67e28f7358d8b4a66695ae2a48ae3fa2d3729a94a2eb5d4492a82b1aa2b8ad74f256a4dfd1e67d2ca0962a8a566894d94862926a6d251e67c4c8b8bda2a9e89a5a2bb5398a1a22d514b53f2a2a9a6717436532f)
(br 159
(k 6 14 0x316537b4c50d058ccd3b436936d0a6a4b294dd55a5a8a98d4494a2d675151d55d0d2b5395bd5356459a1b29b6c8c4dc9bd5d3939a1b0b)
(k 8 17 0x4bd4f23d4e49d44b14342a6e286a832342d310855998614e8f9d8d6868b3ca50d9185be9e8f0a4ca6a296cae268588f56cb15150d07f2c55297a725e96686a83232a258894d4541a4c4c4a4d60ff6f4dd299699eb1c2d4757129a48545172912594a8b49a78b14754728c952f55350433abd4a4b31e91d24d2b5147854d24116c5554b3a2b16b7a5371504bd9192d1895488b4b58a4ddad2512fb8acec891a278e22ea3aa995a8b62a4b2909699d4d4758a92a5f4129eb5862a3b29979374954f5ad8725cb5dbd1d4bd1f518ba6286d2c09ed269ab16455718b318ba4a9ca825e851c2cfe094a2f032b2f4b322658a628593e9e22f295065e28aa9aba98a5e09961a5e8b21e2ec5254bd1fcc8839aaf89988fe91aa4494794e4e652c2d1f33))))
(br 104
(k 8 15 0x27f2b43555494a346c526265f94613aa39c8bf0ce39d24a325a9f93f8da1b39a685fa4539a0a949f852937495f9669993349d1333e562531346c894fd331134dd25225189f8f31b14a2c8fea39caf42094199a7e23d531bd4f2fd334fc8da6e55ac69fd342fd7f5bf27554c6925553131298cce5651ac46266e7f8549ff891746266f4916e7fa7f29ab852cf531c495234d453f2fc5d051ced1749d574cf1329316aa8932f4b72945297abfc4d263646c59d832963633a26a797eb1957492a244d6f29a689daa2a3ac649c6d3355d4f2ad2944e731d)
(br 88
(br 81
(k 0 0 0x0)
(br 72
(br 134
(k 0 0 0x0)
(k 8 20 0x255494ec46d49634ab46ac297aa54108d177120c8dc5271b23c5d4ad2f93aa3173fc62d49a882ae8f4b45d2f46c4b3fe4ebd292067b2aa4c599ae24fc4a8ba6726479292aa8f24ca74dd06a44a464c8449e4a92651e7f83ca7e4ed1d6b3fca9264e6bd9385b9f48d2643d117a4a664c9746264e5baa35d2e8a21eac28bae254ada2a4995ea3c24b496756145d712c86b1dc0d52f93965611a4b74c8fa9d3fd17215342c93a44d55a492545d232df169894d62811735a8e8bb6c8e7e2aa95a8e4858a8b254bd04923c7da3845d1d234ad2fb1a7e9687e98aa66615535a74133550d48945df4c516145a664fe47175343b8e618cfa62aa42647d224355353fa394d91af64e5553123cc51747d5f54d26695018b2c88a3ea2c73b8a352b49a664d98a4a89fdc4c591c5c1dca7248e606a65164faa91472935148e4a99af63729))
(k 8 16 0x17a9fa1b2700b29892a1aa3493891c4aa8aa8d4fab6a5b4da49ba0a6a6755a4c6d273fd7a86ca447899a528b8993a8697a9296ebda7e13a9ea626317c2b9122f83318d1e8b33c4ecab2f51e67dad3f25286a66a4aca05f999cd7b61292a0a26b8c964e7fc8431551a382ca2cbd4dd6b4364628aa9494895a553a3a3d4f4fd494364e46c21b47e2c9c11b5af1f175f51e9d82c98b1b9799f8998a9a23d7b275511fc47a9e9299c62cfc4b28eabace4ea4a8bccd31054ccd4947a7e9798aaa837a7e989269952451d59ab9268f4ccc52daaa98a999fcb25b4bd28e51cc5bfada8f554cf1b436532b)))
(br 144
(k 8 15 0x4fc266468ba4ea55459d14ab2b3a9c9f4911619c9234aeb28b9222c69fce4919495524441565312652bbea353d3749f8ff339324e49ca52a4a3c9b2ac09e8b4783e33a7e559fcff48af4be9694bd272fc9ca66b5a9e979495ad2f29691a66a7a5eb8ce51763073b6af693cfe6e2654b214c345c51cfe629128b4fc2cd2d47226aabca6e9da569fcbcb1a8ea5ce65252d474bca797e3fb1e25ca3919576314745d37a5a669182569651c9d333f99c1372c944914bd265f91e2651311f233fa2cc5b09ff1d)
(k 8 16 0x254a31232c94662a64bd17a5249ca3b33554fe8b98a195a4c6cad4c97a34a72a996e9f87f23d2f4e53f8d9ff7b149c5af2aa8a31e51349c9cc36115a2697a479554ad390beaa966ad4688ba3abd164ad3898a0f2ad25513525554744aa7eaa97e8d28d4429789254c52644f959ba4cd3f13230912629261a52b1b3fe3a149a5c9d2b266595958dc74ff56cc445a5a9f8ada2f4b4ce4e2934f4cd1b19d2d12e56a5a4593e264685e8e6329fd175f92a91)))))
(k 0 0 0x0))))))))))
(br 141
(br 96
(br 118
(br 128
(k 8 14 0x2776f53cb28b7ddd8347e761fc5794a1ca295e90a9a5185752a5c0ae5c92273b7966a194621a8a67c5c478de9882e6bea98df3b53c9f29e98a56731fc8f20e765e92297ddd293bd14b9485514c4a3172ab2f47c9065eca48d1f260c914e4f9469060c1e14e63fa36ef3b43871a523291a21c991393e49a8d1967685abcbd13b28956328ae959324bc97cec5ed3c57949a22cf3b28d0b7ca952f2d0b3e7d515753d43a2e2d3511352d24a4ba5b6745d5e9088d294911394cc57be4bdcf96f38d251fd3dbb99e8720c92aca9e9325ca722728d285255799f1726627ada48a423289ea450d4854a3fa5e761675dd295a4b92ce5e9d6aa20c8d25d2952cf4c515155756b7ad252c5720ece2bca38b9332247f575210ea3495158eaa914bd3e6323)
(br 134
(k 7 15 0x13117b2398a6e3ed765caaa5687918ab9a096a385312d592325539ccf4f9058d421f6f27915ab93e4c90c94b96a999c73ba08bb2b49f13f4170a4e1cca32d52307d45d369e96ac99884cd36c9172b528ce39ccbc246a52eef248cab2d6624bd23164ad70a8a4ed45384b564a7321)
(br 133
(k 7 15 0x494c74e4f94d53148d1704e6629d90ac6c94f297cdcb914a2e2911359ba7abb4e44857663ae27ca73259d956b190241a724f891565414e51a4297b252e53d296632d09ece4735581e6c642cf53e4893a5292d494566de574731bd224fcc4acce546e7)
(br 125
(k 8 15 0xa32c426659a634157cdc4b61d672e25d82d8fe8361d33204b34bd4c51ae29cac73753ca361d394c642b3a522b47727d394a5670e62c96656a5ea6ab49c5ca6290a6e195459c922449925dd6712c734f4c9204c2aaea2c855a15b17f06a30cc6305da737351c9cb34dd3f2f2529893d485372e52fa282c72156a5a59e72ab628b0d8d7706f4ba8cad26ec0ac64b2326218b4f4e65ec1a9608162b06c2de497cc68a4e4bd3267a11a5717c9f25ea1a6f8529ed4a733116531539a7a8a64cf6422ed39252a8b52c6972a5a6e13ea3b0b15710b35daa69ccc44ca52296e29ccf65a3242cd3e919476f54d9715e5295a90857d4c56a72b148523b795c23e865793e2bc7327c63a99660c64f8efa360d4351aee4b17)
(k 6 11 0x25eaccb5252d4286426551539aa91ea1887485239298a58cec28c3aa1e5ab92b24bd552b1e4bb28d4a6493b50d37928b12eca321e42f5)))))
(br 122
(br 133
(k 8 18 0x12d4c5390bd931a9a2f2d41898a146b25a9d4fd644f4b5988954f68e9c9534fc2fec6a3a628ba7e379268329c2882a48516d342fc5d3b96a7eb2a50a3d84a350e924f6727f951534b531aa8d9c89171b496b3d98af44e8939ac5b1fc7d3a9522155d0a5b493a44af2998518f2bd4b51e49956538fe7f9ce929104b6a24bc5a669d9635a53b2a6929fb38448feb6952a68a950c6b4ea7c7d4e6b210763292146938f571204bd31e29cbdbfb1a1e9e6a29f9ecd45285291349ae9524c85a9cca9266b293823c9fa49338116ab9ce4952a67a0be9d2d46b29cff11e938394f4b911f273fd26c709e3aa4e54afa4096a2d567499fd7e0449cca9c08d20a92271767aed2414a55d649f8d244d26ba2053f4ee72b529298a8657549c19514e6b23162447f1cec7494ecb9b3cb5471d)
(br 124
(br 140
(k 8 15 0x29d351655294e51c94b297e31d5f2fd62439469fa5e3b89ec531ca3324915294e2951314a37a7e5cd1c54521aa98b2f36d74b797e9ba5e176b7ac4c9928a2ac4a75bcba11ea726e95a652f3698a4fd2f44d434d497a8ea19d53758c58a26438da5db16bb4d26a30e8eada8637a6e51d5b5557f50d634dd3b29d7e4d5334dd470c9bdaa2b19773bb78b1d554d23c63a76b79173329e5e23d3b10ac698e958bb4ad63254bccfac65fa5e3ba76a708f2c6b2c3afcb451e7e978a9186a526628a44589523fa64a7aa8a3294a913cc3a1852a46a394e13d62ac9335d4ed2b256c794a97a762946f22ca71d4632655da39cc4c96225aa51ebd)
(k 8 17 0x2071b1d5545d5144797e9785ece5335155f5357d5753397a5661afebba969ca771d3fd44b104bceba1267519c962bcaa45bd470a5ae8995acbe722949757c992e4529324bccc4991e4ba7663abeb58eb145fcc32c48b47a4a539475f81f69ac93147f28e4ed691fc8b13c5d6e6ba6055d4ce9a750933f92e31a4a99ab6de5bc3aa8eb9af35d3673397851c9495ccd6d0a94b8fe56b0c18d0e4a91d2a51e4b95a28a62ed2753ea9ebf3512bb3a764ad2f8ea4224caea9a8ea3cbb23a58acaa69c6862ec3e91e3247518ea32fd210bca3d2f59d5b4cd6f57cfab130eab2d50d52030a94b925d0f1d2ec792c58b17))
(br 127
(k 6 9 0x525194141532d2f535a48c31fd2749461a2e3298a5a9aa4b2b2568295d28d278caf46b9f6a9a8ac4c7)
(br 130
(k 8 14 0x151bc932acad33d514bb0bc96aaeab2c54d656619465d8286b0d9d473fa4e97cf42b4fe4c94a93aed7b3914e163794955d9598651976a895349d3b0b1928266deb1205595fca7aed1d2f5ec645389729d025d93e5893741a951d4b5434d4fb2d4890de97a6a4ea322249d1e49f4955d4652f5eac44b8b13f9464eaeea22335d49537077aed8cb529c95853c6495a5ac5c9d4c1255edbd762feb1478b14fd0e8f21)
(br 125
(k 8 19 0x15d25e1fc4793a07fbfa0cfa4487f3aac68f2d2d25d9924ac7412b332c49d49d394f53f3f23227cb4c7551a4a96a2ae2b3aa69f89e4f52527c3c8b0d357d50d895a53326d75598c95255d1d621cc4b2b4a928d3f54d5f4744953332a3a9f5daf4c509ed9c5dafc9d25c835fc8fb19862cac597aa24f84c57697d45394dc5fcf42fb674f898acf5155ebe91a5f338ec8427d2fc18ca5e8ad5c49d0ba3aa932d0226ee37c1cf56215bbfa7d1d1e53d62992246279dc6305ea0c6d55eeea5a3a90a86d9b16259bc48d16545834853d49932bf24e475271bd4632a42a9a7d7717)
(br 153
(k 8 15 0x2a497a765e8bdb7a7b3511d3f897a863152f2a6cf1d63992a4a563725ee3c31c5bf1a755348e64a7ed3475542c385c899209791324abb98b9a2c771176f54567aacbe6b3957c28e97947aea577d5e95230b4917a2f57717a4baee9f5a6ba648bbadab4a8a8f5e55557657474eeb22c68f13b24f0e55afc5ea765581d4b645ecd3b24d3f6f08b5f559c2abb2f0c314d6329c53d54973ba562a4d796d774ec299529d94e7f0a6974fd7e6b1918954457e56b797e5e8932c42a4974ca74bd4fd668e5549ce3cb12f4955453b2de1024761cc75596f5ed1c3b97ab19551fc29a5d3f5f9a8512d4a9272214a9c792e9f2ae2ac99a3afc4b5554b946be959306cbacec6da535aeaa21fc12e534fb14bdc9d7e3b21)
(k 8 15 0xa961abb192e3214945752530e4263afe97a4f352762957f474a92c65e565355f4a492f2bf219ad754e0d0a064297a571d5ab149a8c3cbcbf18c9f53957bca720a79aaae9f169ab986a593f1d54e42bbcf42d2a94acc6854a3cbfb4aa65ecd49f4954e18a16a3ab158e6497aa8c744bd4527d4e5fa4b359c83fb0cc7153c797eafadea4a6b252860feafcad2fac827d7b8b57d699aa9b5d14d5894a29a27c8faeb0f2b4cb145eaf2628c5254c92f4b4abe8f9589f0e6478fe45ad2a9dbcbf9aa9e320afd2d32afd74a958964fe314a495f25a7ab14794f2b4d4b4853a74c516f2fd4e3e93b57cab58d766a5a93217fc9a3d7a9115531c8b11e3f9164cdfcb911659d6365502b56297a5f895ad29ad7c8b53c749aab2565324b82958a8b2deab96f458fea7ae88ca723fa9cb192a7e4347)))))))
(br 124
(br 142
(k 8 14 0x995f98a64d1c649552857e99cbd2513b525259fb1e23a5e2925ccbd3f53e6e30e9bcbd4b4a4929166392f6d469420a35296b5d9ad1d7e9318e31d4a3fc04c32a2a3a5eae94e8093f15146d1ca75f845d7c1653ed7c9325cbf53cfc4955d2d49744d33af935b4d1d92cf192909433f25ca32e4a1584c79bace9684ad556731ca125c5559260d2e4798f25163559b92eb392a649422444b8e625cad7e8daf81f52e478e231a1b2ba886051abf4b9629f88f9092a67a9a4949533c4aac59212e379a5872c450e04c3a435d5f89f5508714e4bcfcde90858a357f37a1821e5e2792e2b8ef3717d2b23cb133d8b17)
(br 134
(k 7 13 0xafcb46f464af86f518fec908d1be5a1bcdb5a901a2a32af30c972fc9aa8a568930ca9667e970c5a0ada46d1ca75a8974bca74ac54a8a46d1d7e80851d73a2aa5252d4aaa8ea2a8335054d151a4950e5a8aaa6abccff027d28cb51615244f9fd154e4fcdb4bd7d9313)
(br 146
(k 8 16 0x1f54a53a86932bd4f2b4db1473268737024c7daa95a9ccecdb9f8a908724cdb2be9491aa5a297a26cbd0ee519265ca4677190b5244bd4652656c4e8ec730d0b0236daa0abea522c7f5f83e98ac721c2fc97469365498b475dcc94998685c7c4ed3f4b84ed4f64a6ca95898e1873f09f9f48f4d97262a873b16262acb4f908bca5c324bccb54a14ea53797b5f42cc51864690f6f20f16a394731ebeb297b5944fa198a85d3c0c94dd7ca9234c55e441a873b52a1661a3eb2126af90653d3b54a957f17)
(k 7 14 0x5a51961a4685abc0eab91652b4bc9794e95b1e4ac97a3c4d2656afc528b141a723ea1656b1c1f50e1322666e8c96b13638978933aa32c725e2fafa9191e48d4a58c5e8ac52f46d97e295552c58e53a3e618c718d0b2173b62d4930c5c9392a5595bd2baad3e2e09baaa571742d1f30d7a2ab3b639723a93b97a3e934acc33249dc2d4f14a5153647987174056b2d))))
(br 112
(br 134
(br 163
(k 8 14 0x2fd76c2acb2f4153d07f9791e82a7b5d12fb693a82cb482a92ae8b16284793e4745cd713e3c8e6975292495133c1d94a525513a098a8ca0a44d2367d050958ecf6d2525194165b7d5144755f5257e89a0a44d05b0c9414abb3b85892e7317d7e05d8b36d514e6199dd239788d3151d324950775da2e64a967a294b9465ae8b0c5254ee56823495cf9cc5d8f24fd8c5f5f8ce95a4c92ec6a92a6c953789a0b51)
(k 8 14 0x226c797e91a5d874f4c9092458bb22d531ccc32b49f4b992116b0dbed34d484c34b523505456bcbc9192362d4d59576bba7a64899aed2347422d4aa292ac997ac627a97a5b5348daf5725eb1889aec9558d23085254c56a64289c752f3b841495a0a3b8f1764a9ae4fac427c4ab24d7a0dde7a2465953d8ea4a97c843790a4f893275234fd135c93f4bd1349505548bba4caf27d9341246afa9a89a0b512c55b3724a5c92f48cc9a0a5a174bf254c912b1da493d23b514fd166491e498f2979865fd049ea7ea089761b0660d41a996ef64bcc99792691a5a9ba86bb89f5067aa517e4faa29528305b493d2bc5f8a59eb16bb0959ec752f097cf54a57a4ac9ab8596a691afd434dd1d3252f5a6d35b4b57159579524bbd4d2f4df062a6c9abcf68b17))
(br 144
(k 8 18 0x26e52a332d25d76ad25a83474bb5cca32cd3e91a6e8cb2eabb1430cc597896ad35325a5e9872f5052525e59a666197ab1a269ecdd3f1f2ae252b3d4d1d48c3ba665593e4bcbd5abf12f2b57692a324e93e0b6a2eb697a7d8ad70951953e9f8865283242550249a5d3a5f95f1d17a57aca9c84e926958ecf57994a4a08ea527349ab423b652569e92a7cc32bd62828296df4f1cca78e62caa9d3cbf4bcaf56cb410b4f1cd123e9725697e57a7b1d4142e2ac96265595312e54aa8a0a33ebf35c9c813d078337966af56c957624c5d82fd0494c7559595274f057a7b5c569ae25c6d214770ca3ba35768eabc20c9e104a32728294badaba28d774f5289713c83498c6a4a8d4146368a9cade49aba92ab4a4cb6b29f62c5cff)
(k 8 17 0xbf23ea3b149d093922a0cf54d514818fafaaea7d8a91a4ab327eb29595268a54c54f0b470cd2796af4a497e28d2524c448c312e8e2549749a7c3782f15d3d57a8e28a9519246a8d2d4f95d5f8325469f24485146a292292afd260a349a7d624bcaf215252c44692242aa64b9161c52692afd76ad12a97a8e4991e1125855a26972a32c451546649633d0b62b66d6492e214b152cb9a3926954fa744f526259324092a97b020bab328d5e588c625449c72259774705f16527275464aa4d3ec58bc74ff05727d129184f27d5a52852a7c4e4ca569472508923499274da47a82ae8af27c8f2652b3d589726e89f057458692253e6d48c2f8a530759545232ba8e1653ea33fd8a1065728c8f2deb491e6f3fd7705)))
(k 0 0 0x0)))))
(br 93
(br 110
(k 0 0 0x0)
(br 118
(br 133
(k 7 15 0x1595d4951598cabd554e4b929e2dc4ed8e9bae4938c836a6a9db263b3f2a257d554951757e4292aeec3aaa9be0c1d4be912f5920552e4b109b4a90a8dafa6ac72bc99b07378ca821325c9e49f2f49d28c264bd324794d8bea0a145a457504af20ca0d653936a6f2505b9844d99c631197a19246a6c992bc792ba824dc3266e238f257504da48a565b31)
(br 125
(br 103
(k 5 8 0x193614ea82aca332f4f49292e5ba8a3c90a4dca0a5f572dd4b21)
(k 8 15 0x1dd3d59d392149d17c5dceeb1166519253b892ac5219ba324cc57b0ea5a5c632cea69f49c4648323c9d90929232a79e519a093294c849d5294514d8ca9f219888f00c4f65a1b43ca4437c19628312e368be5893a93bb8c61233d27492a7296a628c88ca0e964e5454d67a7926232a4a4894ab1a9adc3ca429982fa8c833b859d3c435dd8328d2e2a606d463ca5cb34fa6e17c96a8a2d2a6a62cfa8b4fa9a0d21097a7a3252b3f335bcbc56a7a4f89d245069c84621a42a7c84b95852555d534f57749d2660d4615a97ad25cac29ed1427569a9a4a4f5253c93d2e54f495472d2c49ba8ab2932b4a5e9697992a7b215284bcb14ea8a96ab3610da51aaea2d3c14b2d38cf452992a2a6ac5b0657a4b21988399429d315252b53d244af0af568578da576292252a62928e653cc72124d6717))
(k 8 14 0x792c42956a57942b71575758f60d9b61c909925a942b798cbc489325297ae7172528b12f499555cf3b151aaa54a14c52125e99a625aa6cc5131c496a4bae592529294ecaa993314ace29b588e64ba76629734556426c519dc9798ad45893662c85ce53ca5495211c45e8c950a4a52cc498a56aaa42f529e98ae65b17097ad290a4eb55291a04f25e768ea8a5bc849511d9097a9b508fa266272989319bcbd3a3fa7a23a9dcde429b1b4b56491926e4f2344ba323aa674113b60e6e509358ca753d262a8aaa5d55d4e4972af532844de632f545278c89b92e434bc3c92e26e9318c815452a77a0ad5730d)))
(br 133
(k 0 0 0x0)
(br 122
(br 124
(k 8 15 0x36a6a52a7f25147b7a7eb0ae7332fc4849148e675525a26559486bb4326624448df68a11b45a68429b5592c6ba5357158d7f12529d3f3b4d49294e99d1d2b0a74fd7e5ac9099a348790a9ac53062b24ca8c98896a1ac4c5548de28f8f29d2524a99892aaa7729d5da3dbca3a46accfd7f90af42c45ea8e622eaac984c68a751cc4992c56a2da62d55250564ee39a469bc1d0e424ec9e18b90d54bfab75150c4ee42a6a5aa49314859f56567a8a676f378c90bd6483892b75294b38e231ddd3b2c49b98b26a29108d136bd31662a92ce54abe58ab22cf5125426c6b43a6229d7d932d1515fd7a5558a35e9b159576463caaa1a6fb7fa1c853e0c952d4495264b148448aa296ab23994a2c52d6487322d6a8d131b098e4c9624f91694aa57f17)
(br 131
(k 8 14 0x4d51d09b4fac72d12a58aa47d12a6284fc5e5a9e821ecebf4f93345d234aa45724597a4e88ba6c99cd499afd7f9aabe4c9af2d2dc9991760cd69f9af515888b8feb125413a3558cccc5414a754ca44cd4d4d5634a85fabf17968a893299a45624a53314e949fca882fa7d3f99a6ab154cc45cd05929518b93d4d4bd9989f1359293e8b8a3e2e66b1a476709b21d3ec55c81aa2ca759cb957c99838a64a72dcfe7327c1e53e18a993f8ee53a6c31f232953f24c834ca6a24763ae9b348d351fe665f35d5321)
(br 125
(br 79
(k 8 16 0x28e4b26ad9a6e87135afa7e5f2ee9fa6a2c5b357c962cebfa7abba636333e5fa7aa28da9097ea63594d2750c26a4a6ee938c5244b927499a9cfcbe3fac62448d2f49d26254d359fc851226a4d4ca37cf4b910a3c9124ca5a5c97a4ea1c4fd0ec5ade9bac698c84da6327f5b4dd453293a3fa4228a90ca6e6a38b14dd214744f99aeecf93d5146d4744f67e8ec844ea7a3ea5b772f89ecfc9ecd54d475475751793a4c4e94a2e6ee1f4b9274912f4972950e2453d2f64ea3)
(k 8 15 0x2af234c4a53149d1622e69318d534e66a46932525192928ca1d5791cfcc1a465fe7ea284ca1c735f93a35c56a423994652afcc52742455a6293a528b12956f62e433f3bc5cb1a8ebba9a5694a9184b9475148d2929451a8a7346462d469292e52a33210ba9d9faf44a4a590828c6939c5d290f55b37a464a53513531aa75b474ad484851455d235532b6beb7cc41f52d5894659edf233fa0a28d530be8b2944b07e2f866378ee518962929aaba9eadeb1aae8b93c8d7e0ee44a424295a931b4fec3a8ab8a2e99a8e4f4a34a4994cd3951f3e7348d770ad574fe27b231cca54c5435fc9c1f8de3193d575333f81e8da77214b94997e7ea9))
(k 4 7 0x7f5aac4972948b45cc5))))
(br 124
(br 139
(br 142
(k 7 15 0x2854d544c5acec1a5f212c424a5a896911b49f2951abf5f462942929724a9626f20c65234b9254972fd254894f59e4213653adc9716e4692a62a3cb95a8b71c4b9286d210e4b9a49518a92d14b14bd2b0892553e508c0d0d514c54a910634c49b1ad6e4b972b5afb2418e9e29f512dd87048d64c95e8c92e54a2c4b72fd6b5f98a5f2d)
(k 8 18 0xd54b4831bc53d6f14562d052d6489718aa2d64d52d64658c942fcb12d64a29f0796827e72c50956acb4b54bc6f2fc5e96a5897e05fac6ba5ed0c4fa9e5397eaeae296922a18bf58d7d9325a2a9454a460c741cbc87485234d890a829194ab511a28d6a6295290b264a2ab216a951187b6aa261d5b4ad3337af4d5165a296f5e565356a2b3d3c2de589464bad5123895928c9b07126d923095a1c4892c51a875e9ab5f9697f3105d2353f234bd4d5064252a524292148daa5696a3797e1525ad64b116a6aad256adb2116a4394a54afe4a1228711a4b9bc5696abf4bca91aa54a42ac98e97a7e5ab9))
(br 131
(k 8 14 0x46583a5abd4f25d673251f0c2af1fd1fd1b1e99ace4c94f3b0b69844729e768f88b529735726ca71febe235834d49a8a64ad7c7f0389ad4a5cced2e60c9722ca725a548be2a6275f4cc4b4a94692d294f33b8c889d7d331252e4b3b0e6126d3129e5b3b64a7cb525a9092d20cc94c48992dafd05335dcc253857e7e3fa971347d215aadc2ce4aa428312a2cea28fe428d57abe252af57d6e4652522cc9192951e4314b9a7a3298b06ac94e5ec853f23)
(k 8 14 0xc914757d8a28e54abf2564a3a23ec95fa7cb517325c7f52d6a2d4cd896afc963eb70b76282f63aa094e9aadd92568c726a8e98e3073f1fcbd4aebe2f535378eeb75a85aa64a527ca93257f2f02150f476399212f494c947c975c9bcb75a8b7295255144953e419925a9132bd6e242a0a4a9f16a92adcdb4d16e6395e851e5412d4b749642a8913042a6cb94fd1ca5a2a358a13fa3abe13e47a5f3b2d4b796a4644c47a26bf88d2853e21c8f284de41d1d31a2b1d7b19)))
(br 144
(br 139
(br 98
(k 8 19 0x24cc6c8d4ba793c5148d26f2f59d0e5752d07e626822dea6c7a7e9e88651d6c56d45a0ab3234bc9f8d08eacb5bc9d2c85a7a5cadb5c13eb65fc774dd2f59c9ea8d9329654eb69ba4a9eacd0e2cb454752d04f2996eaf8ee2fed78334fc87c9e3443a16a651d6c4b4b2498adaa224ece96b3a7a7c27b8d3254f65eb616f830a7e3485a9d6c8d41857e9e9eadead8efb34fc14f65f1b5b2ca9753598a7a929ea86aee35352be9ba7aa7ab74535e46af)
(k 8 16 0x6156519227c4ccd4c9c2ae42dd4f67cb34492f3d11242a9f312a6b295e9fb06abade3173f306a9b661ba7c731b343afcb7141196a6afada942156dada4b05064cd662a4843afa359acc525adb3eb7a525d51d15b2eb1d5bd4542cc69eb6b2e27c4d53e588de872dd6f16e2cabaa268a5d54b4f9e8e6bd09e2dc2f50e29745a793d2e468e66b82832d91a3b4f4d52512c2cc63e82b8aca93a78a6928969735c733784d72642a4ca350c42cc45294691a529e84bdb5312969f2d12614a93439464bc957e25d5b4c424adc8d2b642a623294a6f11d2596f431312a53d96a7e65d312b35b92d4c4693a4b8da194a5494de54c9143acd0515966e9eb3a6a82c8d5ead))
(br 151
(br 91
(k 8 13 0x294c51f531224bd15ba7d25128c95a36b3eb499e650af5688925c8b2f58a98852af4214652969ead17ca52f85e3fa9a4b8ad1dc91578ae12e812f69ec5a9a0c8cab62b4c5cbadec1b3e14944a322713ca7ace9f33c4b51d3172ecf9ae67a2c67332668cade67cd753d6f29e4329e83ad9832f29aa8a44a3286e5d6f45ae64759b5bd7356d8a8cb02b786ea894aa2a1b97a99050c257ab456eda96a3acba92b9951a7b16cf23)
(k 8 21 0x40b14ada88de52abd0d15a52b063793a62a2cbd0772b64c63a52abd1947d5a2a32d368ee4893a44ab2bca32ad3368ea6a47d7348d8345b1422ca556afd0e5e8c610b23294ad3259f570c78e659a1d2d434a557cdc9f0875c97a5281cd2343b176d042a6a6f25c54b2f2d516da52abc635685169f530592248532992398569124f1dd064b8648f2398eea52149745896aff5314a94e6d8b5cc5684f32a5a408ee915984291a974cc15c77a9acd854fabd8b672a26791933ea6518294adad90a4ea3267a0646d7))
(k 8 17 0x44ea2ad95f3558d33024eb6c520cad1bd4944b371d09d4d52689e4d3362a4a49421d7a62cd66e8c92515eb194d295312f627355bc7d3f2fc9a94a4f859d2943ab44f52d5fd8a5c862cf66a9297e9f09ea95455e96d2db4d5a58a5bd5b9289e98aa294b4d56e5298898ada8cab6bd2b6b6b1494ad2bcab698ab66ab78fa3b5335c474d79b97298a329eafeb797aa7a7e5fc8c5895a5ca3291a9254d51535653369eab6b2d5e7e8e96e2fa855254511342a7a56ca52b685c7966a2ac7414145c54535d4a2bd4158cd742c8e6ecf)))
(br 134
(br 78
(k 8 15 0x978eea5414a3a7ab1aa68bac2a4cb458a2682a7f510adb294a8283ccf56f4fd05464b9a7e596eea6cbc8623aa10711965e96a9505b08874ff1eb9ac6a1aa69fc4d1928e1dd532f4166aa1a6f1758d4748caea8e54d053f30647454a8335a3ade9fc4d0513ea98c6509166b9835b4854fd7322691d0553aecbc93690b148ca0a473d9b9512a4b314cc19dc17f4fa7e53b0b0f13a381de8e0ef83bbd74a3ab6bbcb65e82ccca3992a9879b294a8c94922e57acb690dcc9464879a8994b4b9464a38af5856391a33752465851996a94a4972509168ccd5621cc7706d4cd5ea38b9d06ef2d07714c733255e4ceef5d978792e5191ce0b570b0acab4d0d4754e2e4f9239fa6e439351e4b95253782899d053d524a0a677326614254cfd33b9d865f45)
(k 8 16 0x1244fd474dcf2565171de5e268a15fa9551414ad20a979423ca2e4588717c8f45c9325ca158c50a2d7eb91724c8af11928b6197a8f334dd4a55c9f45d371e4b108b5f95ab92640ee8744d7797ae68295a9bccd0a0ca58c992fd13465423c85893e8bafd195ca3445d19464b735d164092e1750f2fb08bf45d371dd615a50a292acd1d174de4a16e8b9663acbd372928ca8b3d4ca94a992f8ca6e8b97221d5316658c5d32ad36cb4589923c93d2c65a5f8add052f26f2d2de66cf91327a4f6b7412fc2490a9f2a65b8b31b4ef2fb493d2e4bf0ca5f9932fa2892d041750cd44b2d868f3345c166b18ce64a6f4125e653993d26f2f57d143988f2fcce9b85fc752f306b1a46af1d4ef5746844cde5fa64771375bd3f89a8a930d65fa26227474bcfe8d56a0aa9))
(br 130
(k 5 7 0x56da43ba5b232bc6f9eab6b7946a528ab4d0ca34b4872754aa9abd7f51d5b4b6466d)
(br 142
(br 139
(k 8 14 0x12216ec5215754ee34bf2a42a57e5b8c75718324ca349d53af953a78852a57f451264dc874f8e61bcb72155e831cc9304d4ee914b48149afd5a51835ab4b95242165ea5d4c8f306a34eda428d5226ea928c2fd52969442bc9354a5a5192d21c934e53d5f9b55a106af287572c49f0b75097250d2f9a9b4a34ecc4b085fa4d535694620cbd1bed23bab5433142fe9e97d14a7a5e5fa8d0a31e4392689215250bf4988728d2f5e95ead0935189f2050e358771269fada72c54885327c874bc167c1cbd0e57a0cab8ca368ee5e9724fa4d3a97153978de0a9a1d8a299024994258a4451a753e5486f24448a1d5eb3)
(k 7 17 0x1232302ce9749d3729a7e6a05249e27b531d9023bb15224c972871bca959cbc25e6344c9344877011e4f926d33d0bb4954cca892be0ca6b97ab5524b95d59c89a7d230a2a7d124ba4643c9d530989b5574cca98992e418c606e439924195229a4f1ae268925ea60dc25d0a224d2c925ca149c7723d2d4e9526b2623e95a96a1e472f5eadcbf))
(k 7 13 0x89d1d2712d97a72a28d657a7e51b1425a19cbd450bed152d8fa450e899469f24d8a92acc615535a467a3a4e9984f6a69ad1d27a29455758f5a5712829aa5b1f48c263139a8a6c4cc1ccc6322644a665292f5396cbd6ebd))))))))))
(br 112
(k 0 0 0x0)
(br 130
(k 0 0 0x0)
(br 124
(br 90
(k 8 18 0x92af6429b2e41de9325e7610a5355fa29dab75b46f5785fd54a14c51f4bd72832945f9265896e16e28696aeaf65a1325ccc53b76a4490ab2a39624ecb91529ccc4ad2c49796851e429b5c5395a45fa943164252ae64a574ada7337544aa8c59bc84b10935c92ebf8e95d2a54d12645937711364bab44da769797f1d7ac5c4954a5691a4d9392452f2944b6729aac6625cc2c9a9351a4a5244bd5148fce4672ba4ba96a8a9ac78b94c4973166f1d4645297a48ac298d74b12454d1855158c6297b378ea332f08d26e4a5090a9caa25485d1371d1f48d2a57262d1d264fc318fe4c91f2f30633926359322969b0fc5f23cc625d1c2468e1bd4b29f371fe3abd5b9294ec48529a39471474697aac94b3b57539bfa3c469294dd3929552bf0556a2b09029dd756d8ea8a29a9da8f519c9632f73c4d01)
(br 98
(br 84
(k 7 13 0xd628261509329f4944b96213e49cdc27c999094a58c8e8b1704d932bd2c4af4197f0b944e674747d2f145af925a6984994f94b1909c9953e4b8832b54d25abe9f25d3b4fd2f99936498a524d4d5f4ad1e62ee7)
(k 8 18 0x266a139d4f495311721732528491cc6aabf85ca7ec0946a18ec5c739265e8792f449ac4a34189921c57a84586ba4c97ab14fc645b84be2f1d4c542499ce7697a9184c897af68a9da8452b9d2504be6e91a968b173b4f3391ea419365792e39cbd45e722dd25569da494b71f5172f4e71cf3925d23046d1d234beba9d92fa689791e91a9f5551d258ba0c51e323e85362e9da9a4c8fa5d5ca5cbd0875c95ea6a7697d74ba51d131fd7aa115e8da28bf974bd4e471234b77aa7c2e53e9f8fe0ada7d2f43c5caf2647f4ed4273a471d3b4c260c5febae749419760d8f4da764bc4fe0d0ea18e97a738b991c5c999ce15f5d0929757257d349daf50611a57d754d2f53f193b50b21))
(br 94
(k 8 18 0x7aa352f4746f21cb7284929eb211e45f87a468f20a14d8dea7a4a5f8e25ba46619087507198cb46123b253d5235d02e4871945926c9f96d553f23d1a3ca86851259882446d28cb11d66f1d1e5425fce42e4a5aa8a794a14a9f5fd54799885ca347923ca50b948d5b2953ebf26e4a295eaa924228ea8a352f4e57e4295218c909627d2a2cba3abdccc11f47c7a725fc95cf131255c9ea8f899a42acd54474de4a4ca628fae4793d5068994a5744b6ba9da82539e4990f24c962851ea929125290a4c94ea94f9da14d7a8f47a952428f557d5925a469dccc9914a429465c9eaed504a293b9fa26949de7388920cbf145378a95fae4f5a3c952319)
(k 8 15 0xa30b147c914bd0a3fa355b2d02366e9f54a020eaa59629f4065a09b21c9ea10858ba972d195232fe3a21442a6b2108ba7d7e5b8c64ba2611258c5cdb90c9403ad555252c5d7e8586f3450a5fc5c7f27ca952d1a0b7aa9a24294b174bcb55a367352353b475212864bc9144d21aac6496890a265fc6459a395a8ec94bc90a90a6e54921a192d4a49728cbf48496aa6ab177aae42768549559295624b82965d96d551f4c5731948a8a3aa3a9c95aed))))
(br 128
(k 0 0 0x0)
(br 122
(br 133
(k 8 16 0x1252b2b892294a7e5a3aa8e4e94d4d4754c52928c5f92a76a52911625b9464691726d3b52a7ea2855251d12229a5babf490b7adca65a9a88ed25254a4369626ee453125292a3b7523a5aa5aa6cf6a32714d4f5352444ac74754494d5dd474fd354f6b25344492d534612d54a93c74dd4fd3da4ad229a5a8c24f963831d4793fc5596a475355fa46635d09f2c5124895f544478b3595285f8bfaaa94792557f0554510bf7142a7c9e1cac4ff988a5534a6cb4dd0dd536ce9ecc44e91aab89e4891ea6a626ed466a2629ea5a5f09686f3ea7ab14f92289376520de7fa4c531fc751f4469fe9993ebf0ee29512b08dea38eaa42adda9a9024fd271e4ed9e9224c424d364f956a6a4ea38bf1d4d41d5269989fd7d3756eb2a98b9a4d33a6a6aa54ed295f8c79da912e49b4ec469528914d5585a4089fceeb29aa954739)
(k 7 14 0x27d4ac514d4bd8a5fccc6f02551a899498a4094ab509cca5124b94a9091d4ac25c518eb1642a692240d45213152f4ba4a5fca56a49a9a892944896990a7c24d4abf4ec971519ca332f99ae449e5a5493309f9e91a48b17134790899a7b8f5fe524b4a9292b3a564fa4aa5ca69a4b49d2a45fe76b0a4ab8c852f52ac425652ff3b517))
(k 7 12 0x5692a0ab48a64b514b195156216eaf2e49dab4992444895a1863a5c89b98a3ab728cb127a1eae5599ca34263194895a8e86acb66230a44ad484a32553230891c84b09ab3144c7519ae96d5048f92198aa69b164a348c754ea424aabc4de3aaaaaa359475948d2198a0e919caae16ed))))))))
(br 144
(br 127
(k 0 0 0x0)
(br 131
(k 0 0 0x0)
(br 99
(br 125
(k 0 0 0x0)
(br 130
(k 8 16 0x1c4d2528b32965e4accdc8c0ae7991966a55692624a93a73470f6598f251cbc0a3528c292d8d26c99572b1191dd7364d2741a562ae379eca48c51f4bb4c45d8ee93c94f2a5215260bb1ecabb4a75673b27212b5e6da55256cca769b9e5396294b6294a4eeac852545953452d336112739989392ba5292f3cb148510a4e92f4e4a33cab69224c4ecad42db49d30aa58b3310ad49c51a4f4d2be8e1856121526a58cc8d62ef)
(br 128
(k 7 14 0x11d4bcbf2bca14c45496e5c97e0fa5fc757af3294c539c27ebd749f2629334749b21c9d29451d4ac52f5cf130bd1f52349513748854948e902929622fa673f15550d134d91e35a32a52661e449cfd4a58a62aeb14c9a9e8ca9783a1b56b789fd85436ce6689af5ea56c5d1f)
(br 124
(br 137
(br 98
(k 8 21 0x4fd571fca92e40f63a56adc58cad2a6d69da7cae97aa7933474e56d4fd4d0feb6cf4c256a6a2f53d3c98227a99a82acaaab68b7a1cc18bce53513623a994997a5695e0e6338debf9376361c42abd6e2e4a90c245abd3f6b9ba852509b17c8f4c8555b49927e1cd3b63e6e5b47fa5c75414995a09b5da724e4fb5d0ce5dd34264fe92a2e4dab453ed627f555b54fa5af22d63d63c9b2be6f1d5bad42666f8b957534d7b36c1885aba6e99c5d3eb184795e4fcf427c799e96a26a82634aeac6acae6b8d5d1a27d7b2528a4b84bd5cbd92abb4da3c6409fa7cf53bb78acae2a2dbe6ea58c3abc5b479304af9eaaa5aa6b6f11d596da9e97b3f9c85dd74bd05caf542578434fd4745cbb2e47d46a7eaf232722dc45ce4c18e97a1c51d2348913d5c97a8bdd5390faa91639e91a8ea153ee7)
(br 94
(k 8 19 0x2fcb53cc155223c93e3f982e7142749ea568f247c993cce79293f0ad3cd43375d4e7c4add550e95355d4c54261305654a54b2feaa17ea92729f9799baaea5d15759ea824ec4faa64a2a45b952913ccc1738b722e5baea5f8de4ca449fbcc4e5524dbd4a126e9fa96919634fc8b509827ac756b6d2469f95552c654dd4f246a9a76b5a3abf47e7a748a093b506ae8ea969ba66910414f6de8ea664cd4754a7deb51050dbe2e047d1d3b4c8bf8b94f4517755ab879d05372a4abccdea5a93315311258b433f30479596ab1739cf309f1ce5fa4516549d21bce93d4bf3c91727cb92467e60d1e4b19)
(k 7 11 0x9ea3a12e6f2a51a7993eb923ac127a42a7e92843a2e48afd82a093ead2842e4bb8cada14d8cd1d3f7995a296aa9524ccfd6e0de991f6de5bd44c15d5632be8e2bca1264b95367ef39a85b95258a664dd7451e529ba7699a35ea2769ca6f7f2fd4f09b1fd3f5ca64b72c63ab5)))
(br 139
(br 122
(k 7 15 0x2c48ca3a26e8635a86aaa449b4749746982b927ce904697638ecc8f06f5dced46798bb3cc378c22aa355d0834ccf3194f89123d36bd0948a7d0c2eced33a8a5d1a5e85d97536b50c3c74bb4d9825885eaba8ed64aa8e2469036b05d58a153ec5262071216769f4bc998f65d88328cbb4698a4d8c54cd554b48d2153f6b2584193f553cc9b4ed0211e4fa349b4f48331526a9)
(br 142
(k 7 15 0x1828d25e9f97e1513165f872c45f67cbf15b54c9760c93c596e4dcfe86a7ad42a2b52151a5ba9f2d5a450d0ac9982264e930a854564d394b5652144fd2d50adcc15e8b5cfd2f4ed331426097294a67435a89d95b4f8fa4be1c19c974e536cfcfd8b37)
(br 92
(k 8 15 0x2a298d94b5a9e54a9b552c51a54b16aca76339364296e05ba0d2220db65a60c942248d18532b50a6c654f50eaab69194ed6b50d230a1985320d68d53d0b55a2832aa4c5a3e27e8fd1c15d535541a165a464216325f88d44d54613ce4abd1424da9e5496a146a6a7a91b273f4dd4f30e1468525ca99fa3f554cd060bab54f44fcde25903192ba53e7aabc8d764649187d2067aaea9a8ca5cbd06f45a841752e5e8e21021ec6b2ea5ca19f8cea92353ec5)
(k 7 14 0x4fd763ea662ed454dd3e49b145697618b3d46543919454fd373154228f252ed6a4649f4ccbb48d4f13e49a468fcfd06bd15553e4628a718c9a15958716a4496f379285154fa3aa4aadb420eae99abab7d44a6c665a4654f4dc614944890a929128d2aa399769c8c2a1044cb6aa9cad536a29e5455bcdc8124c9f284bd5353d187a3a9aa9a861765ea367b1908f4ccbb232509842eedec39e67b2362cc4e9))))
(k 6 12 0x3d498ad47a96af3514b9314a2a6f5d4fd714ec9fcf58a214794f52f5e931769e7231165a8854bc9aa66c527d471229995e5cad4b1848906b75aa66ed9889eb142ee9ab524448bb6771f)))
(br 133
(k 7 13 0x5bcf62b54a8fc64c99235d4e5192b46109e9ca323098ec61f435b262a8c2a547caf39aac13aa52bd332cafcbb0ce4482faed0a60a4a578be8972b528b72ec2c6a595976bf0a52c72548aae5a2ac4cc9142933472bec49323ca932b1573991842abb2b2ec52d8c4ad4a5792b3cd34ab15e2dcaf2452a58957398ccc45290e4e53fa08aa159aea24995265a30858692bc8c4932aba1d742452a9ace6471d)
(br 143
(k 0 0 0x0)
(br 122
(br 96
(k 8 15 0x549a54f51ca09528ea942a4ce22d3e9c8a92d5398ee8454b06a791e95a2e4f88b93f5d25d475294f2fc8927e3a5bc3e8fe33a575910e558fe4091749d6b4ed6351d7e95d048b85ea2c7d4883f88e8b4fcd41fd7e4ba9e5493e45c753b331125c8890beab51c732e49322e9e22c854f92b23d2d4e44e69e9d24422f5d22cba4ea7c489722e89d4fa7b352fe24d3d4e53351e9e14c8b4fc750254423a7d45d2e4746b43aa6a386b51d165f102438a2398e222ea93ea3c2040f6668724d47298474b2165199d88e6b45a7d4ac512d50cb5245356297aa48224a51a6829d9529f4d5699e8ae17a4654faacd449eab575cd6750f1e127b5a9f55635439aa4a575272a45f8ba7d3b4ae6624c9510a9f0ce4fcf5252b24654949d1654a743f95217dabced412acce525227d29654afe2b92714d5950ca94faf68eb1)
(br 94
(k 0 0 0x0)
(br 180
(k 8 16 0x117166b39132927655b146291726cb74b912087a8a74b70ce4fa3a2dc49a8e5ba5d354eca4d225648a4c9d43922b591e4fa8e9a9268ba5c5d6525a93a9aa2e894951a0b8d44b750d4721c43cccc29d2721f8792833943a3ac552ae4999568b8c5968710ce5b90e4595610b2d4882ea155d4fb1712928874a46f45c379523e8c22568f2345f5bc911848b42b1566049379163e8e24f9225aa338945c95c956152ac4e9)
(k 8 12 0x22e4fa8e45d1d4eae41e6829aade2823d4752d466761f52d475528bb1421c95cec62c5ea2282aed552b998146aec192262cee8eb12ae2e4a92c5174984a57258d04b522e8e172c52d45a9d262917292c41e729468fa62962969bede14abab14585274b4b594a2e23cb72348e8b29c91d469bd8ab925648895ad68562ac69e3a4a94cc6b94a6a5295640a7437a3a4e89d2351d2451e0c4a735d3ea951d21552c5092d25334e8de8b8549bc549228f62ac726b3))))
(k 6 14 0x13f28291a6eab89925d31135a0c967e8ca5abd11aa0a7e5acfd3746531262a7305232e49d5e95f47474286c19b84cdbc16e7d24c993483794da5abd1a8926a47a6f2d4ad6b29))))))))
(br 130
(k 8 18 0x2b4659ba7c9d48c9b93a9554c409264e9029b9bc971a553194b12755a2468b93a651164ea2413516349129192f48ca31fc93409624eab6b6bb46429ca53d9764f94645d2622d234755f45c5cede919472f089a59469f22e134639da5f655c89322e5927c97aa34b53cb1a989f13a96a249cd3c44a72ad9bb142b4c99ba8aa6a3220c7330d2397b3c4ba4e5897612b39a04934e8bb1464eab2b497717464529127d9465996a4f93524c533ed6327a88a1c75531b4932ecb32c404ea2a65625293e4b916bd16224cb32ed32126b7b15169da3b9d2947cdb)
(br 128
(k 8 18 0x3cccf1232fd5923ce34cd5e85891cd4e361bbc226e33cd2f5f99e1234bccf529667ccecf32bc7192fa2a6aaca67874c5de85a5c719e65e98a8592b4ad1f62d4f30caf5756342d2f39933276af42cb471847dbcab08b1fd0b3f3e5934ce765198a61a632302aecabca1a62c8d1f9da56494ab4fcaf5bd231553d31535436624bcbf2acaf2c29c8cf1f4ee8b4b77d1c2ba8b4cde6718a5d1531296570f257a764c9d27194a8d099a8aa597966719e657a1697778f338d1f4950d067a529da663da5d4a7191657bb57f5711d2e4872bdd213998b12baa525869e276bea35894a666c3c8d575145cd5691a8614747d5eab9d82954659aae8b4b76a3317)
(br 134
(br 119
(k 8 16 0x10b230852b5254e47399825ec679a672f5dceca8932a4a6f3313d4791a7eab976286ab96b2f5041e68b0f3a4a5e7ea3c8e8a0f342c8d412b40bd3356932aba5d3709ba0c7355cf34ce5ebb9da94919372c6a4b2aa2adb239f9e60a145a14734e4b68ee98ad666c315a4de6615a9dccd6b55d2e5ad574fd4d2672f2b576e104bd3b4d5953166c8d9296a50cc924a41aa2a48a5a19873b9b8a2a624fada8528cc30a3ac6674bc4f28d7e27c9758ca356a94546c65689f16fb1d969a97aeaa286551575a385ad3a7f165c99174564a6e4727)
(br 147
(k 0 0 0x0)
(br 121
(k 8 15 0x8144ca7554b90ab1d155324aa899761a29b29cc3a2af4af0a930caa689165ca268d09f2a48b1134ed659f8deb942d1a04dc8d379da268d94a8a30cbb5e8506fa49a6657a34bd09b21e67238ea149da2623e6f46abd234dcbb44c8cb0eda458899368d5c89d2f4bb053a7536c9a281bd2e438e6a19273713695c8e3a9513791aa64fc819d89db2537ae8afa6d1d4648cabd4e8988ea5d196185953d655878ccec5953d91ababda865b55f50e6f1d999a2a5)
(br 159
(k 8 14 0x13724ca711aa90ee33a76999165397e85197b1ced29c6a86a691a4e8b19dc1cafc9342a5e97094995522529e9cd4a2785fa329e9cc9494ea0a5e9b8eea927d2a4eb242a52a468a5234c54293730c34882328928de6e3ba1489ac65066e095234f49dabaa4fe4ecaf28249992775ac9d8ee58d5c44c9da0963370c94f52a348694293aa73986f2151944c594a53118f94a2655e476318a898565aca524ce63149d4a551c689d31529b1ced2ead16391a5e2672f2c723b38b1dad2344d6554cb5d066e25ea19dc9319cb1c8eaebb)
(k 8 15 0x528da5891a4a90a8307752b2523252ad0c1d0c50d493b8afa2b176fb3a46bb04f95a8ea5f0e3245d93ea548c2ba4ba96765daaaadb3ccc2d6bb3b992d194e4b85f93a56b24bb1dcb1214979988b2b6475704ec74ee0dcb1dad232955a9e9572a6648ff1d4a52327d259996314364aaa42a3a14b3b4a6c63272e774f450cde23ab29beaa6293e52a520de952349f2950aad5796b28689d05574bd1d505526493aa892691a264954a1026527459252b2ad6b1a970a77162aba3b3d2522349d54ab57737)))))
(br 133
(k 6 12 0x9b5398652af4bf2831d4a4234854293e4391a3e8ca52dbe5a267314e64648c5297643afd3a30c988a543a725faaea0a8c5745c45ce64891748e724fabd56ed)
(br 124
(br 139
(k 8 15 0x15abf21cf5314ef08ccb56a899520593ece4b92b58a554f37a9da9702055283aaa3a7991d4e4a93d57e5c9363d51d5387aa3a9caa28fcec464b553c4d433154624a9b44cb2aa2ab23a92ad4a94645494e8cbd4339062e91a569ea4dd1326ca1d563ac54bcfc554ad4ba6e768b792f1917a62cf5399da26028e86b5aa9933a67e974e52d4be3a22d0a51d74814fc9731423d62a950cf32d2b0aaaaea5f1d3bdeb3306f115725397e5e8ad2c48d324bf898bd3163a255432448525cc53bc2e50a3697a5f92a539529929ea192e62a1deabb)
(k 7 14 0x25e5fbd4af0874ecc32c53f186439225da5ebd7aa7b230392c5470ab3cd5961cb49db149957c7c9298a559e649422d63354a4a95441633f3da3e58af291cfd1f25c7f28d26b55f97a4d4a92a2a3952b7a7a3169e15667244f346551aba5c9ba768ea7a9ca8c504c54f5352ba5ea7b6f47a3a28e9aa2cab276a3a3e9f3373c4cef))
(br 125
(br 139
(br 93
(br 146
(k 8 15 0x27ce75c91f9306f5e98ab34bc2f53e97aae7394e4796622449c7c8fcf4f59fd4c739de2a673d7d2fbd88fa9cefb78b33bd9b4bca7a2a8258973431ce2b57f53cf91e29ca524d1f23cefc59cc13d5a629667693e398c54be8a9bafaa095a6f2c4ed27e862620ee8d22c652cc975695c83a9abc4f95e28f46479da16b66f465e95a738ed42a97452c6872705ea7d128c8ee6494e5295a5fa7abe8c9314a517e5e91e9309ea054a989315ea7ea713)
(br 122
(k 5 8 0x9ba8c8b24d4339a4e27ca548c8b4ecf42168a4492627c855c8ee93575535f4734ea6f51)
(k 8 16 0x12746a82a9acaa5a3e93a5c7344cb1044d3d27b5a7c594ae4fa944c5654a69e3994a53b2e0fa52906918e6654c5139e94f4bc7344e3244c498de15c851726fa7a5c44eaa44c89d4d0a204aba35414be8a52afc296a6918b3214a548c7337abd5b2d2922e4b5ab652b28931bca8cc4af2fcb92ae5cb0a2a6bf25eaaad42a7b1d093a8a6527e7a14b4f50d452fd3d98bb42969baa26f2669e9383792d4e89926153a1a0559145a7a4ea19468ecbcef22623459474571dc3baca3c93e9e93a4c2948113cad0eea314ca0a4649902abace9e6f4b832a2c3285d3b5234b95a528ee8115b5995791a344583b906492247914cb9041328f2abacd1a1b4a52b48d48d026f578931274f2bc46a867681454b9bcca9fa4e3ba3566428c193a278da96d3d274990412249a5857378da938b25ca8c204899eab296c4d3ec5)))
(br 147
(k 8 14 0x3d414b554948d4e5622aabd4968a7995566c9fbcd650952ab45a59e71d2c423d3f4989f3cedea2bd53b3d2e427d3913e24d2e51a8257c75725694e9e8b329c8d474ad28cad9465753d2b4a528ede2b53947526972ca8e8ad90d232ccf651abc8e90a9e91a5ad795c565a5a7e8ac50a1d6e8a928a52b4c54949f28ede79bb4b2a82ae95a2fa6a569686d75516b58a96b2a72c59e9e63cca510a9f274a32b54b768af5a5a110eaa9eb462d69f4e96b62d6cf32c44097a224ad2fc95a590a589d262a9c097b5a92afd2cf329274a153e5fa4e3b29)
(br 87
(k 8 20 0x4e55515c9f32459045aa8578eaf29f8b59149696620c732ccc3aaa8264c963e27a8108ba58b24b90a23a81324de17e813d9cc204a94490a4ab0d2353ab44648d2068a9293d12d2b4574f4814f93c9685d15d125c8f297b8a5230b2fa590aaeaf7292e5535d54348d3f55c24b4b0b76f96d645688b12e812e47922495214ba214790b31dcba4f92a21a5d1b45aa8aea7f6515a5ad1b4548ca99a129439a2a473d9c9491834b946b94e5530de28a37d54134ae3daccad27c8340d2e3ac52722e292993454a53912959a8657a5864ab2b4a5247a92834c45718a98a4ab32729d91698c8ca3b79e6ed)
(br 81
(k 7 16 0xc32525bca925e7a9c85c93a9f62a4c5698a4e9eaa70c530e8a4e9da588f51eb3d314edb7d5c4f8c6619629291330c629da972fc8627656a3ac530697a746f8e97a52a4a4948f2249d5882733bc1a958a9f39cbf2b89c97e4aca4b1314255434e6525551d23a1c57b6b4e67a92892b0a36a8aaddbd3f0b93789e3693b4f62a7d2614530e7ab9a5e5fc75250de4f52f8ea5a28b3d92ab4f50be37b154f4b)
(br 75
(br 165
(k 8 17 0xaaaf54906f2b7071d0ae61a5e56aaf1f5c4f32d69c8ad92ae2106ad524c1c742967b434e4e994a4cf51e61d2815ac53d43aa9d2938e94a7a8ad9271d194a53d53f47cad3cc4992a52a7c8f9ea745e8b5a5e1797e7325239aaa2797e9da4d5a619e67a85e95b2f4f4bf8ea9c024e169e834ed5319d16a547427a86174790ba5f13d06812b94344ca74ecf608edaf66b33783cae4a7129208fa37ab447c37d3d1317c5d29d4124766b316653a7e488f24693a8149827a0c6f16b55706a0922328beb314a279252b89e8f6aadae3e8ec4c2148d024cf706711ec82934fb145693e599e6ed)
(k 8 15 0x4e6dfa33cd5353c5556556d395c966568204a52b964851ee5e4e48eae4a72b4532ccdec51e6ed2a6799862b4bd498bd4e94554cad6285e84b898e644ea6575ac6f14189a9e9c9539e8a55c555a2a4ef676c7c4f57a2b29f1bcb330c818f9327a95a79a2691aaa4094b2d3d4c34e53a2b4890a54a53d56aab2d5c53915a3e9665e903253d526093294e64ea52ad4ecc33d54e50c4e4ad898a67b39c44d3b2ce3e428dea1a7c6352d244be104791f46f1752d164ad53d16274b9204e70ad27a7ef69da4d8b3f))
(k 8 14 0x24d2502064b1f89a86799390b92369ec549a7ce728a4e96627b39a9865274855cf162cd2d9da464949ea73535f6262b4c93d4e6a7056932589e6ef3791e8ea26a7824a852552676ab4f55f8bd3cc56ac44755a5ea4c5e87495b294f63a9d3b4498b78cf835cc93c58a19264f5cc572c69e106762041ec7aa54749389b153e4943d8c64f926c53cd8a329668ca4a799ea1e6bd3d44fa3ac52fd023d4f34ee7c6355723cb39eae29caa28fcecaa8bd0ca3cb14959e9923163a2e62f50353504c5929ea79c4caaae2a1a5e9c85f89e178aead9285fca53d8e9ea799cd4f4b))))))
(br 119
(k 0 0 0x0)
(br 137
(k 7 15 0x9f2acbb09f22d62a5b15252a6b58ad2ed851569997a64cee4a54d374a5630ad5c696b5ced392ee7a2eb2725d6b49c97949129d894c9c89526d6c51415ed374fea6c1cb539172559672ad332e42b5725597a9ea5e77254fc7c9d88fd4d7d09769e3f3b92a46bf3cd1d17d52cb9a0b424094b8eab22d69da7cbea6ea7a471d9e95555d391749309db7cecbec7666a99e6e7)
(k 8 15 0x27725266026abeaa2ed5b33928815358d27eb2a9aae5594f2d62cbc9d2f5454f45ae76798a52558d5154eaa89f953065468ba56d152e99ced8a978539e661a9ec593e53d8b09fb7987872ed573cd2f2f64d4596c7cb1aaa79a8a274b1aaa79dbd455391f09f558a6c7e769ca46d1dbc2be464f8b9ad6afce5794f677456297e978a6a7e9f2f4c30a52f53d55972a293962cec29b6f576aacdcbe4b271274e97655d4f3cd2f0b327d396290a4aae42727f4297a589e6554f324d39398799cd775309daa68122cfe9f976a78d0a5ec7927535f4be4fa7666e7))))
(br 122
(br 153
(br 142
(k 8 14 0x16927d75574bea2499153374e42be692a6d2ac93361322449372d45122d7d25c7f2af424e54f58551052f1b67b0a7abad7ed29317d586d25e8a29c95f0ab23cbd22ce62e5571458b2052f9319c97c99165e961b4aae5cd2cb0a6f39389395859f55c974dc64c772d575bead25a49f13f93b0a6f5f3f877655436bd852e4b0a6e459722e57e3fd553d4e4b5abe5fa8e1ff164b95559c7f2fd8bb0da5529d03fa04a91574ba729f5c827ece7f0994f91e8ba2e6ec5)
(k 8 16 0x1224fa97472c25bd612f672b1a5650cc5afab794e4f9161654b4c83393eab4dd635d256599164f85592e7723c8b27d4a4ad4f5bcbf554349729f4ca7425c8b4faf68f5915d45ce645947555b56322e25a8e5e9572752d224de5610b379c83147f55eba9e97b37af817d9391c71aa8fe42a8e9152cccce57e13a49d747f4b415550e6e62ad35d1169d93a5ab14e4464711feaab1a8e2756312f7d5598a9c87f0652050e34a7a8b9ba153f41185b58b30a69f559165e8afd848b5a45be2e5e99325c5f49d79afacf6b08b25d3a564b9c9ad212f5f45d69162629168b97b270d7c5d165594e5edbed6a1a7eaa928bcad2b106d4ed61479720d2b1294c555d7455abe92ac2bea32b49729d24e4e88f4faf68e2da32b4f5655d9d8fb6f584b084ed169f2a4abb79195549db276f505029d09db7af67335))
(k 8 17 0x5b5594ad2d14e2bb3554d3745a9417244ad493294a72a48b27d2f1d18a29c9f1cc7f51a5613e62d053593ac4af8fe574a08be3ea651d2958a0ee478fe48a5647535b4d7c8eb14245628e97eb89325fc58a3d8a8ba595d4ac9f22c45abaa9a64a509f24472a4ad28c831acc932fc951fc8b525693e8b8912549f4b55044e96a2a4fa7f11e48a923fdf4fab097e5aa4a7322eba57c1f48b479561492588e4c9168f29223aacfe91071458ca55a7d7ab193d1c2c58d4e535518be96aa4ac41126707a9f589734145d354e64e28f7d12728cce3fa86ab93209d2ae4eb12e53f4116b459868ba4a53cd5390ab0a957d2e9daba6a6295729e8ba2cafa9e9728e9a8fea098a67266971db48994e48ea86a7a6a3fd2cc505f57a9a88923c6bb5a2d3e9cc9e473d))
(k 6 11 0x29c8d27c0895aabe52af97b174fc44aa2ae84dec2a71953f2ac93a7f37b0b2e32a2e975ea521768b8a6d85970fe3d8ca9b4baf65b1f)))))))))))
(br 128
(k 0 0 0x0)
(br 112
(k 0 0 0x0)
(br 130
(br 106
(k 0 0 0x0)
(br 139
(k 0 0 0x0)
(br 121
(k 8 15 0x3046089730632afa9e92af5230ccaa367575375e83ca7c972d4c292f91a3abd6095e9695d2bab9535311b48127c1fd164f94ec12d69595914f1d60a620b5234f6a791af53b3d1234e8d63a8c2233855a8fe53a6214f2553725d175d4d4a70aea351640a6a5392a9f2bcb560ca412f91a4aa8c652d4ad4f988aebd2353a48d6aa095ea6bb4a8aa6a6931a38fa91818d44a3cb44965b313b5234285794e96d1ced11f235a812cfe1f0cc8316c9f0fe1f4ca3893e768ed4191a93125a3906408e2469da7b12d24e8e358fe949da3b5255ad294b5069ecc49887f1dc7b204a61b85f4c89eb30aa91e46a4dde4fa5b234e88d194b529d82b1)
(k 6 15 0x2464e5269d5e877528e63692f5320d231a48d4bd6a29ea2a4d6f4ac9894a4ecab4c526164ad263395b4b591c65629689cc653152c634b4b508cac5262c5196153a9696a1853da74b598c8d72ef))))
(br 122
(br 118
(k 0 0 0x0)
(br 133
(br 137
(k 6 9 0x4d4b14a458aa294dfc754b4593eaa292a52bf24a9ca524de9abf829a9a4acb5255285293a6b60a7cb3)
(br 158
(k 7 14 0x13958c92d7d3f3fc47a7e7facc2d566b1aaa998b35489bce47b1d468f2aaa5a57e8294a624e5314a6e66e96e2f87f98c93262a6d44b7b19315351d5049c8f29ab1ec199a7c2e4b34fea26ea520be3fa7eb1199989e4bf54894a74a91e67204ded3491ecd431735b496998d05394758275)
(k 8 14 0x4b5351fc11eb32953a7513a9283eaa5251e65a9f28e2639329a522837114b3951d4d4a51d13e98ada9f862d83498e8a5475414de739349813b714e58281174d0ad71d14d506724ea4a2926b23e3aa54a54654425b5d4b551609bb1dc595d4b69a23b799cd24b9c94a4a9a96a7294d5722bf1264ea4a4c49d54525589fe9c92d3749d2cc8d2dc5f8be43a768b8aaa5b31a68928d739255311a489a0a94499665bca5222a6499474d504c1a0ad25890a3c91aad9bb2529a3c8d28525562b2896d354a2452b469bb3108144a63294f82951eb92a5292aa92ac694afcb315ba8a5aa69829ca7e9ba8e3b75)))
(br 142
(k 0 0 0x0)
(br 137
(br 148
(k 7 12 0x1394d4b10b92a4ea2dd3545d62bacb48b9529996ea3a6b51046d448b9d4b75c89ab1563690f3198d33353ea2932dd723a9565697a53448ad5355c42b95a99a5e408be47c5d52970ea99a6a3e95a18aa922c6b14763533489565493ab12f9330b527a4cb751cb145e5e2a4750813096ab905e999264e88ba3ac51eb3)
(br 88
(k 7 12 0x15c96abab9b14224796655d628af3d0b4b14bf9a857470aae3ed61d44b2b65e8ba573325699a5eaa925a3d24534b557444aba16a592a69b2d524bda8ba454a9aa4df57762d2553c53d6354e561e77f2fd2f50ebb411712feb7ae7a14992f505554ac1ad3e5fa5e9352c5ea22aabbd75455a58d0aed0551aac5d2b9984798566528f3254cc8b2f4a91535ea66a6a92116bd536ba309e6b4b068f19)
(k 8 15 0xb49729f0b99aa5a4ad2fa49d682c12d4a913922ea6a4d7222e43d06aa9ca56a39571925e9597221cbd9ccd458d474ac9fa08ab1516165eb5d543ad1c1f5415a4eb394ae6a936096b333a47482e53e4ad5357569a8a72c13a682548529564f9712aed25c95128ea8e865e53c7d0d28b4b49995696a043fa8214c9f194934595d514a94b4fa759cb0427d73504bd2a55da8ba66a1175497a56d94e922cc104bd6f52d462e5ba8f4d05ea44e940916528ad2acbbac73351cf32724faee56a56b191754d5da8a8ea560d0632c5)))
(k 0 0 0x0)))))
(k 8 20 0x2f4a9a2e11ac5048dfcaf5bd62b525e9a0bfd355358a5e4bad429ab15a98abdaccb45cd4b4fd494bd1a96a56aaa339b52d4f5cd314fcb95ea6a2641fe96b9a7e8d4bc25f9bac96eb9a6aa589faf4b921d35a0aeca6a5eb15ac95231399f9512c42a68f65d512dac65448d4bd054d162bbaa2a09635447f9fd2d4f5aa622e7412c4bd53446a825e89d4ba72a8ae7258ca474709397a9691816d5e71126732447d4a8d62dd592c4c1a98b11668cab2992deba0eac12e72317748d629794cb725e9253caf2644cd4c112b99a6a2489828d9a8aea64934b42c5232dc3b5dcb3534b68fa4ca265a98a341fc9360896a6b2312d91a6e46a6ac1a78991a5238c92f2bc7f51ca89833544ad58b290126b12063ab526d314b6330742cdd))))))))))))))

/-- Zero-based cells; `true` is red. -/
def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp

private lemma redAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 0) :
    Fact 238 (cells c) true 0 (Nat.shiftLeft 1 p) := single_fact (decide_eq_true h)
private lemma blueAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 1) :
    Fact 238 (cells c) false 0 (Nat.shiftLeft 1 p) :=
  single_fact (decide_eq_false (by rw [h]; decide))

private theorem one_case {q : ℕ} (hq : q < 119) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B))
    {c : ℕ → Fin 2} (hA : Fact 238 (cells c) true 0 A) (hB : Fact 238 (cells c) false 0 B)
    (hs : ∀ z : ℕ, q + 1 < z → z ≤ 119 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal (q + 1) 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega]
      by_cases hx : x + 1 ≤ 119
      · rw [hs (x + 1) (by omega) hx]
      · have h := hs (239 - (x + 1)) (by omega) (by omega)
        rw [show 239 - (239 - (x + 1)) = x + 1 by omega] at h
        rw [h]
  exact hcl _ hn hA hB

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1.H2 := by
  intro c _ p hlo hhi hr hb hs h3 h16
  have hp : p = 100 ∨ p = 101 ∨ p = 102 := by omega
  rcases hp with rfl | rfl | rfl
  · exact one_case (q := 99) (c := c) (by decide) closed0 (redAt (p := 99) hr) (blueAt (p := 138) hb) hs h3 h16
  · exact one_case (q := 100) (c := c) (by decide) closed1 (redAt (p := 100) hr) (blueAt (p := 137) hb) hs h3 h16
  · exact one_case (q := 101) (c := c) (by decide) closed2 (redAt (p := 101) hr) (blueAt (p := 136) hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2.result

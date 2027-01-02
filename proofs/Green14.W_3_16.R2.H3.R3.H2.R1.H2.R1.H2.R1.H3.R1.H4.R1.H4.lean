import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
A stronger result. We leave cell 125 unassigned on every input board.
Even then, no extension avoids both progressions. The final theorem
specializes this stronger claim to the stated hypothesis.

Use a search tree whose left edge assigns red and right edge assigns blue.
At a stored leaf the checker alternates forcing from red pairs and from
sixteen-term windows. It also looks ahead at up to 9 more binary choices. After each pass
the checker retains only the unresolved boards. This adapts the compaction
argument of @bigdegenenergy for the 279-cell case to 238 cells.
Source https://github.com/lefttosolve2/open-math-agents/blob/f52030a916d7656d2509e415742eed565a74b1ee/proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
The padding lemma lets the red-triple check apply its mask once per pass.
Adapted from the 238-cell reflection checker by @bigdegenenergy.
Source https://github.com/lefttosolve2/open-math-agents/blob/8f2290c13ec0dd27234bae7203073cf96614d209/proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
A frequency table shortens common branches. Each board uses 480 bits
in the parallel checker, with a gap for shifts between boards.
Only the search uses heuristics. The proof checks both colors of every cell
it branches on and derives a clash in each remaining case.

The search, encoding and certificates here are new. The lane checker,
its soundness lemmas and the conversion of fixed cells into bit masks
are adapted from @bigdegenenergy's proof for a sibling, based in turn
on Michael Siebert's work on W(3,15).
Source https://github.com/lefttosolve2/open-math-agents/blob/447c1230348e167c34a4d588c1a9bc79c8c933a1/proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean
-/

namespace OMA.Board238

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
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
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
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
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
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
-- Each lane has 238 usable bits and 242 padding bits. For red triples
-- it suffices to mask once after gathering all differences. To use
-- an unmasked shift we check the padding on the source, including
-- the previous lane when a left shift crosses a lane boundary.
lemma right_bit {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma left_bit {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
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
def force3 (d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let near := Nat.shiftRight r d
  let far := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land near far)
                   (Nat.shiftLeft (Nat.land r far) d))
          (Nat.shiftLeft (Nat.land r near) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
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
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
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
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 d r0) 118 s.2) M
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
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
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
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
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
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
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
    Nat.shiftLeft (tiles n 1) 238 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 238, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 238 →
    (Bit (Nat.sub (Nat.shiftLeft h 238) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 238) 1 = low 238 := rfl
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
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 238 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 238 ≤ tiles n 1 * 2 ^ 238 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 238) h =
        Nat.sub (Nat.shiftLeft h1 238) h1 + Nat.sub (Nat.shiftLeft h2 238) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 238 = Nat.shiftLeft h1 238 + Nat.shiftLeft h2 238 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
            ← shl_eq h1 238, ← shl_eq h2 238]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 238) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) := by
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
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 238) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) :=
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
/-- Keep the higher-priority candidates in each lane that has any.
Else retain the other candidates in that lane. The outer intersection
makes the subset property independent of how the priorities are computed. -/
private def favor (g M pool priority : Nat) : Nat :=
  let flags := Nat.land (diffuse 8 (Nat.land pool priority)) (tiles g 1)
  let full := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.land pool (Nat.lor priority (Nat.xor M full))

/-- Prefer the central interval [72,166) when breaking ties. -/
private def band (g : Nat) : Nat := tiles g 0x3fffffffffffffffffffffff000000000000000000

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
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
  · exact hp_sub i (bit_and.mp (firstPerLane_sub hm2)).1
  · exact hu_sub i (bit_and.mp (firstPerLane_sub (bit_and.mp hmu).1)).1
lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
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
    have hmy : AtBit j M y := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hz)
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
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hp_lt) hj hy hz hm2y hm2z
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
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hu_lt) hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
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
-- A 7-bit index handles the 124 most frequent splits.
-- Indices 124 through 127 carry another five bits.
def choices : Nat := 0xeae9e8e7e6e5e4e392807f7e7a787675706f6e6d5e5c140b0908070504007991060c01ecebdf0a03ed1102dde1dae2150f100d0ed8dedc77d61213dbe016d9d41f1e171918d1d51a26d7cf1bd2d0c673ce20d3c8221dc221cd28c91c2cca27cc2524bcc7cbc429b8bf3023332bc02dc52fb7c37cbb373ebe4b612a3a382e3632c13dbd34b4533f7d857bb644b2ae46846b7131358a87ad89b1b54f83b0394151a0a56a458c67aa3cb99f9e627460685647ab4a6657a35048ba82b3a642a88e5da743988169644e7288a43baf9c4c585b8fac49975f8b5a86406c598d949995969ba965a1935563524d549d909aa2

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 124 i then Nat.add i (Nat.shiftLeft (Nat.land (Nat.shiftRight a 8) 31) 2) else i
  Nat.land (Nat.shiftRight choices (Nat.shiftLeft j 3)) 255

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 124 (indexOf a) then 13 else 8)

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
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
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
      let off := Nat.shiftLeft 480 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 480 l.count) l.red r.red,
        joinBits (Nat.mul 480 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (480 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 480 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 480 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (480*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (480*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (480*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 480*j' + x + off = 480*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (480*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (480*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)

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

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 480 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (480*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 480))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (480 * j)) : Bit (unresolved a s) (480 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (480 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (480 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (480 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_480 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 480 g')))
        (splitLanes g' (tiles g' (low 238)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 0 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (480 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (480 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 0 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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
    (hk : rejectFast g h c s = true := by decide +kernel) : ClosedState 0 238 s :=
  rejectFast_sound hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x2010040c001000000000000000000000000, 0x10c7210002000000000000000000000000) :=
(br 79
(br 77
(k 7 13 0x11ae32fe8ff6d5631160234804aec7c262f39c200efb9c8d2f6fc818b791a7a421680c4c8d059703a21065e51c02a2a7cf54a01fe9f21310c432118645a8a534f898709a5bf54a2738be34e16fa08dd0805018a84641850060c011186d5c0987fcb6005051c4b1b2ddd07562795282ba29683a06588c898aa2e8c8d809885bd2a8a1b317b)
(k 8 13 0x19a974956e8d826428267901051741fb6e819193f2e0ba542ea39882e01352d1965d4ab79f406df4ded431aea39960d915752a537b04641872d51cfa2280225954e46c7c9c315a8aa1d1f4a88fd258772e7e840fa9a541a8086a0f90d6d59e2e168f21d4a8a62e03960462fc6b5238474558bdaeac8d38706c9e1961073121f188dfe022b8f70e0f8c4077c010261b398712e96768e4c4caaf8200754825a0f6728a22e58640a86f050e01310052eca0a0fe0c97279ece41741036d))
(br 84
(k 7 10 0x955b91fa3d2d463628298a0ff0d572007141f7cdc2db141c2d351ec5a0131d93640c8d91c626e165f9043120ec810a7ae40c312097246027bde00e8c9e00e990503b90149402f083eb6c5230cb12329a80cb447e8d4250d6e784cb1aadb14cb07fed3352d0159)
(br 89
(k 7 10 0x3db9f8722341adefc015ba087e41005820302dfa3f43f0621683bf06c033523f4210098a0ec816eadf88fde15c069e2d6d1624bbca380316a08d8c42cdc11c3e42cf4f0023ede18c044700c7c85040b5047fbc052fc85065881754a1410b3d)
(k 8 14 0x6e0b01662350da6e0d8583b98bf01b9831d90c4dcb2161cefc0b411cd646f004bf3173372ddf0e60b591b8b20ba026a6e177bc5d4f1b904051143642b10b3d2d05cba06e4205008b9740ca6399b2ba266c8dc77b7ae9e90e570186e0d9e9080687152e64cbc80898f64bb7a0c142cc51c02b641f0fd2e0ab20e4395c062b97c53428080207124380c7901131bc00dfb98fc14c41f828cc0302b9a3f41b816b2bb963ac823e2d314c5eb050b562235aac563050b3d95))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch5 : ClosedState 0 238 (0x10040c000040001000000000000000000, 0x10010c7210001000000000000000000000000) :=
(br 156
(br 139
(k 7 10 0x4885550fdea2e2c88e7ea6e607ee64b533647e2f7621d4c4b30ce45fbc10e4b43f77017b71525c2c671ca9faab8238fae94d722e51c5c4c1fa38014ba389c0c1329fa8a6121cc44533f7707)
(k 8 12 0xa6ae96aa00e4ce90c8ee0e274a12fa447e8991a13b08f5e94f07d4c1ec40b9a869827eb6fb7d20f802ab22026ef362ab8827ea7485f29109818880188bb82404fa65fd41cec350798e2280aa8e903db80e5fb1383f048d1c5650612d14d4b439826960711136762baa81c5b0981cae97d2ee0d4ecaa449541c2412fa56c3bfd5483c30108a32355714dd23b30cd696260fd078223fc7fd8f20d322984d9f0c23e0c6a0494d9ddfe4c8cfd67c3c707f525))
(br 162
(k 8 13 0x11188ab2e078b71414d96ae5fb158238bacab46a5a11cfc173528ca70fc986b40c2a9595a429a969965511d235a063ff0df911d9f2e11cd5f6062158c7357d969ca081ff8bfa7c204c4ab21d894d491ad9b38469a3e5c2c6562e596ad0fe83ff252b54d047e12094272e07e50405d041f12cbb38e40a898de3ed6b205d22c60ba084acb97351ffa83927e8738209026209a9c9683f20d68727613031d2260648ac35725f583)
(br 168
(k 8 11 0x2eb95f0590f5fcb245962984b1b91a7ad025f48f96a8d3bafe594e29d147c062296d69090620c640c5320c7c23f4640e9cb908848961723f44104e5878b920fa6945725e5fa82d8d63e97967485d5a8fd2d1307c748fa584b1f7ac981c825bc8fd13024835a076215a354141938352f8b88d2b3ba58780fcd97f0c4de38641c249b1d306965a15c6f862f8d5cc1aaf90635571717c194f89a59868f31d1e6a8307f525)
(br 174
(br 152
(k 7 11 0x15be9324c9ffba6079ca5c68aa0391494cb099551a72129165b05a5cc82e0b3ff5026256712c07259956887769884390895152cad0c55aaa064fd01759670ec4b33ea1886207e5c484cad1892d54e50412fa92c3d494dc07e922418a9aa89444df25384725f50a622075505cc4fc128b807ecc49ccba7097d54c10954c419250f4183)
(k 7 11 0x623656c484fb0c51c0f4b2106c4c931c84b7612838422ae284a1293ad07739498f83b3949878b23f09054761d85567d44e6c039880ead1f08a07ad07e41bb25eb4c484078c6ed5a13f3a60e4a0f97297310789c380c90839e9553b0e40725d464376623d527d3624881c4ba8cc62422cc40f464225ce4194ba083306ab5a4b8a6ad1b07fe658ed5a7283191303))
(br 180
(k 7 13 0xf54b08529b7e5ddca4f90a61229faf08f5168981db5fa908ee2d14fd624e57c2d12e5b8a1554c13246b4bf120ad07c761c48b4ad552509094528ef1c4fd66c18a9863962b089c3837709fb8d2d5706ff3132ca637faa8319884a5f552feb85dc12989543f890987)
(k 7 10 0xf505a824484843ea0f8b41f18c57d418bb863ea422e5dc5a0b94fd624e57c891df143bc4c98131f0cebe29ae44d5b1212164e1c713f59b126ee17e242625098702e72926cf96be4cb2cba17ad127d205cc4777624cc476be16a5eb48419677ea93e924c835b624b95a3608316e9392d02e3ff11fa3b39191303))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch13 : ClosedState 0 238 (0x10040c000040000000000000000000000, 0x10010c7210001000001000000000000000000) :=
(br 82
(br 84
(k 6 8 0x15b1ae93a4ebd95a4f22058171a094aa16b21e03842075d0aeb41685a772c65cf8f616aa04c3b964390ce70131b933)
(br 64
(k 7 10 0x7a826927acd84acb3d57f6358be404550f8955a0be51a2a1301e82490662f946fae58e8c61284a2b9e0cc5d7256ae44b9e16bd4636e261982d4bc525c7fea5c686b9b00877d72f4c12cb63419e583c4e820973c331311c0fce8d45c4b33cbf561)
(br 124
(k 7 10 0x5fd17ed0c17cb78008772cdd0be42c5c57d91f223adf74612fd8aa0e95f2c5f266821ce021db717c3a4b81312f4c180afec05ede74013317c80bba6dc54251883c2ce93d067722dccc2583e91343c508c862a8af9666049132d06286ae161e03525570b15f2c5c4b07a13c5054ae830b43e98d)
(k 8 12 0x2dd542c8087e282587308aa030603f142ad383e342723402ab060661f8a13802ab06bfb17e817c8087418e5e998483718f45fa078b9313d29c1e2b874830155cb27e97ec0cc4ee59605d2ee9cb234334112ee9cb0ae2dbaa89774c6d389c0bf796668d17616332c976e98dc50f4910c1084d2ce9430c22e03c617ed1a836f0253d26c03968e2c8cc4b21c687e29c617c93a099988d128584cd50c12a584abe1095c330fcb61412d))))
(br 97
(br 64
(k 7 12 0x5884c0c03a488f045881a4d8404d5a4f91fc809abf525ac7ab0a58e83b09a4a4c8d24c9f20966c47a6611eb364681b5b7e42313e51a4d925ac9361e7c70bfbf513e4ad04d2e34256104c468dd3097ea3aae7aa34cb098a6aa7a954974c11c8fd771312b091a2ae281b518187e4c1fc8c29609a4c06156bf5118eaf827ca488c0e87c6f136bf501)
(br 68
(k 8 13 0x768e47e846219c97c0210ce4beee6590c73b594ce62625472d10c0fc9723a1d85a261d9cb1d0d1f24d823211291a1187e44f046b47876720ec4a8eb7c7431ac832fc8ef383abe4b90c258301f502ff29ca5945df06a1f47e86c8307cb5c6dc2c1b0e87c76a607ec00ef9dc0099dbf59642d128051f2d5407f4871d0b03b11994f0155ddbb942e34a51d98e0125831541dcb0758e5f0092ac84bc10df23a0fc86be739096d61d5f770f)
(br 80
(k 6 9 0x7a8be66c3d45f28d6b032348c01f2a34e420fd45f2e300e2383df010ed961c97ec462ac68531672d9c720942c59cb99f557)
(k 8 15 0x2a80c3930872865a164430e9be79c612b4744aaeee06c0caea70aef61b12aa80b250f25cc104b063a20c2cee018756cc10e838d6031ef044c3f3ce026d60641ac44a46128ed0f1c4325a4ce4cb10cec05c192ab8210987425614b185f4b912b5affac683dc1847eb2c9ed0f8c2fdc68f6df0dc1510d5c2c0717edee37d48304dac831d21812c189f28e3e15e0c6b6990cbf6aa09f23a0bfabfa60ece4255743f5773f))))
(br 107
(br 139
(k 8 13 0x4388206e70fc8e749c700ce40bc49464a04a4c7242be6289f28d048038920ca6264190b9c3f20188dcf8e15b12259093f4832991f21f914e34e4ad0a95b120668727ea350506424192abe089fcb0bab4115314ea7121c97c83572115c974c172987fce0bb9f1c171dd4ce43b9f82e43a9a0aba18566f6286315a984833271cc432517064df04c387656f68763fb32c0e994947534101)
(k 7 10 0x6298aee22a62c84e222e760f54ec402ed9412735024f4192989e9eb45d01c4411270d40097dc48319110f0826a3d20c44b49411082320ed38220880848180ba08982e4b212d02ff485420d466c200d8db85a081dc5110fcb))
(br 87
(br 129
(k 6 10 0x18a08b8978d03107330c45d05ce0608fd410c4dccc21a08bf1b2e161fc285968c88be3386c941c250b282bee203882be1f8250de0a0ab821c38868e82c5013153)
(k 7 11 0x3f24506b423482075b4e14c89ad12a0938533b0b2a76cb7b14610d40506b4c50d4615f41252d013910bd28ec1ac88b22fbb82306039fa992fa8334102d228525020cb9085d687e11c2cad0adba08b80fc8e44c12a0af8c50fc98abfb04a0e1c8984225578dc103f576f62e987a83e38e47a9dd055d0c0cf64b263094868e82c5015331))
(br 77
(br 142
(k 7 10 0x1540dd544a1e53f58d1542e34dbeab2e04a6e116305ad61d4b1544b2e1f8a299ea07ef8e8f52504a1e18a9b59ea3a2f904c4a47a1c06aa078ec695a210b44c4ac28208266f6318894e7088825630c24bc26e235541d25410f09)
(br 152
(k 7 14 0x3ff50115518f1c181e079e803e0c3635f5250d40eaa183064223fd50cc4dc18a9d3809707d52c2507382f531433f8d0c4aa084c54c0afb8f27e94cc4299895396262597243878a6851931558d0aa2f907f4a6020a6aa960df27e8bc690ea6628600f8d13cb56b095a2650e1f963a0b417f5470c49c53df3b831870c60c61350f2541)
(br 162
(k 6 8 0xa762025543f41fa9298a29a0824c420d383c5a094a6826ff50744a18a9848998a6f8a6610be40c612d41104665309ad)
(br 147
(k 7 11 0x24818c6a4b584b8fd2634138204b081765879eb2e0adc90a831910c065a12feb1a1ee2824432480cff9c3f2708474117c80fc81883c12311fa17438d03c47efa8221211fa8620a496a3e4c51f8279f1c1518bcf5662a7862a75300dada662a19845c98bd4cb0f25c125af2cdf17412d8d39)
(k 7 11 0x311288f044b418e8032198a4cb1658e8019888f041f81a18b13f1de70fc84a12aa84331107d51c4e18ac4591fa1494271c14d0cc56214cc554e4c504831211040c3a08c8419018ef387e44d88f045a237040c2509c70c169989088d035539ad)))))
(br 67
(k 8 12 0x1a31615a14fae80d67d043c5c4be585e742281c7c19f47d43e4a4480c2de88cfd42396f4466172d0b4a9011fcb08e3e659985cc54c0a8b94c308044c3a3e29802030f83c744995a358a4e85ca6822984c4e58a652854dc0c4ac5a8229fa8b92807e455978a19603122501e0619e58ea0a3425078cc24199ed0412a6aabe659746581dec4a120a63b4e08d46017b090314cee15848f8024b80624c42500cae261ac0c099b0e4c2d35f8920c1741012d07b0acdc26442e5355ad)
(k 6 10 0x11bca299888e9dbc77c51a6627e69b1434cc312bf260769c8cac499384f0a2a6d427076c8964418938f4188f913974ea60c55401309688fd271741)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x10040c000040000000000000000000000, 0x10010c7210001000000000000000000000000) :=
(br 72
branch5
branch13)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch32 : ClosedState 0 238 (0x2010008c008000020000000000000000000, 0xc7610000000000000000000000000000) :=
(br 76
(br 133
(k 6 9 0x6fd07ff3c3da1254c20ff0f41f63af20ca6454e7abe1c0e8c86fdc19b1ac9526bc92a4da90113)
(br 73
(k 6 9 0x27f426978f6844fedb9623db083fc151563645865566a6fb0f2ae1d0d88e6b522d8c46b5e6fd16c391b17fe6a2d8d48b1bd716c6b5e0dac463321fd)
(k 8 14 0x10c3b1a064c46b7a5ba685125db86235a90fe80d433044c09d58263223c1f6f205f21a97ead9ffc350d53601138b026527217e286a08f6c339a2d9b6dd598d88e6a6fb17c6135a907c9bf40f45f28e7487f42759f6a7a97483fc0ff22f947046b6350febffc4716c623509ed88e1a87f7a49b1881fd239ad48e50be51c396283fc64dfb5e02474258350c3b1a1a8366201fefa0d0342466f44b4d910bd26a5f7521a06e289ba9158433110d7a6a9b0d0865e97161343407d91a0ff2cc9bc2fa07f416a1c6843e14d2f39cf)))
(br 142
(k 7 11 0x792900809356101f21b07de41f01add98f7992a46b07c851c693f6646c729846fd07c8dc3084c8ad83e768a90e1b3b45487f706c2ad71a54b6d972a0fb0bc82861ab5481fab07e646c0183e46e0187e456c54b6c14a91f791d)
(br 98
(k 6 9 0x1c2708184aca9c6d3783521b4849b88d6f3d06e46c8939ca6913c8cf42304da483007840c24ac00d0e341d1a50ca43081a6c312c91ad28677887c8bfc1fd8d65090d)
(br 65
(k 6 11 0x740a1bbb8729bf6bc6ede7a0fec472bcdfa0d51c1308c06b60fb9167b7801c8ade68488cb48acb35115e2607c81c1be8565109)
(br 186
(br 32
(k 7 12 0x54ae6a2198802720f4d4632e0f5ca6a3151007fc9d3c837d049589e0951144862918424366c308985e0d4305fca3a9614a0c46be8bc610916afa2f049ffd6451048bf4cf10f952a620a41d21c6be8c21322060f53c01c1be8521a01f661130969)
(k 8 13 0x4b944dc970e1e70951591bc517d04ea9aa6f13d4417cb54a418e7984243404ac8fa099101f6953115cb30309b4958de6d6aaf44b0bc0e0c9b2586fb03290f42d53c0df547947d03fe37cb9d3c12148243e94f2818d54f314bd2c14b79aa2b4f18425a4c521af65ce5199360303bcbb61be41d5ef28bf4ca7a007aa9e0eb1be801ac98dbc01acb084a8852773344efe26ef4acd510f15342bb08486cbfcdd31b9426be824430be0f940c7297a5815ef4adf45f2e09dbc0121be856430969df))
(k 8 12 0x4d5e8b29e6ab846901959c25108cd2032b2ff93e404ac8127d2b24491348c73c341f648922a21f41b220623025a6c42d4adf4290d952dc46693d14497289a9a4430ea589e466090d66638eaf66c1b51a5f060b6b2917d2903e503b064300c10cbcdf948c3902784093e922af430307fb0d6c424dda52e13862231c95cbd2c01f64ede4780446690043a0612008355880b483a59decd89a2680919661d24d062301037d2bdf))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch41 : ClosedState 0 238 (0x2010008c000000020000000000000000000, 0xc7610008000000000000000000000000) :=
(br 106
(br 144
(k 7 12 0x1cfd7bce24c46d53fdf0b53d39a8b18465e1ccbfad55eb6803439948732a8c42ad86c2a731f9e70b40332c2c586da300e64a321a1de45f01c0ce428b98f596d4039c8b3359c819587a1c9782301b99f8463985c18d)
(k 8 13 0x3391304c8cc1017db3d5e47820b48f4c4c872f80d54bc13a09447f37d04bc15c98d32bd500caaa29e1fce482da02468cd1b0384e6afe01dae6aaa2d10e013515c722bfdc571cabfd93a60e3e007d7398d11a7f265103b30bc5518ef8aa3b553e24b31c123495df0bdbc9553b6818858d072825e5b8cc5eda5a00af7b99fc687e4693a788d6b399785edafe86145cc2d330b4f40311180efa7bf89d914127bd))
(br 134
(br 95
(k 7 12 0x350d9bec95a90047c0c9bed520188e64d95b9ae551b09dae6a76b94c232bff07c81584ac82544ea424e19d4110c7f048ad7fe1842594310fa686e797e3280243310d2fd3a1341c906500d584e551b2d88a1b1a8c9bec5593d48b601794c23d1041f63621af4d75c39b3f94c23c96c231b1883ee64dc01895a90113cb)
(br 98
(k 7 12 0x3688cd33787b03ece672436dd518cca438d1a43d13a59489e0d39a88008a58cf4290a6343fc85272c61e4e5b49c5f234e46121a597a0858aa597c4653710c0ca219536861a7398cac008694443690469bd3308d60257c209f207dac4bfa5903fe07fbc40fb794109)
(k 8 14 0x11b4fca0d06c5ff83e407f5e2bff17fe8f5ec907907d95e8e836a03fa3fb238c2361a86c1f66e4e002c63194a08c512e3794bcf49d1bc03ecad4282c6308568e18c1a560fb2acb107fa77c424788064bd96f037e24b1ba0b9c88df238df941a15f7ccf1ba3a08b80559c692a5200806656b2d5153c3953dfd4e5acab98063280813e5632203ba2c644344687645dc25442f6754434948d65aa29e9bf3a9e1393bbe5acab788a5e8be49a15a78681160c0cbe23e503fa4d412fe9)))
(br 78
(k 8 12 0x13f1798934019f848122b1beaa4d04bd80307c9e35e1e8340183ecaf247198c1f66e4e660dc7baa13df8121a26c47060ea595c281f806de85951f2f486621c9942b9b23d0a961c8b7262937d0c0d5406e284656229fa68ca4b118963292cffe1ff0fffaf01f60fe9b81b07d84f92587fed75c5e35a14372595e07be864fd200807c80848589eda90aee091f04f9013116604809a93a3a13e562292d6740d5544399c6433f0fc7ffde1f9cc543f39e69ca08c04077e0051413e4077cfc290d277f)
(br 71
(br 169
(k 7 13 0x1514fc5c119781c6380cdfa0f904fb952ffc2697a752adf37ed78df2f3707e56950fc829b9fd215a540192a8a7e9a209380be59e1a41614a849984d3f0c60280775442404ef904a14527910ac029fca85f4e354823290e34fd3407c91a6e9157938650526c51c33484567eb2ab9363a289192200647c413cb030985)
(br 139
(k 7 12 0x870189806864c9d2511503828d74308610e3c37d97f257fe38281cc97a01a18c785050707c95e2181454bd0541426eba1bc8794d355ee0abd23c0685439923135aabd13f24cea829224cb5e150c6c6d0ff6ab3e85fda4f91ae361566fb3dc3fdd79fc8a891f7993a42ef20fb145d204c2b79d2159061417cad54654c90f20a43f70701)
(br 129
(k 5 7 0x1c030383e4364c96e371b16f920e6600ebc1140c1f3326d8d95e1c834060f907e9)
(k 8 11 0xc9910553214ac57f248ebdb9228e214fca32a0030a122fa700f9850021273b6c8938488db48a90bf5ae36960e634599fa1a4c8500644240c33748030ad92140ae561704e9072860185d779234d08a853f0028aa203a0f900cc812a7138a86d7c0ff552b645122b62dbcc8a2b466b8df66ad4996a915114c7659907c9aa36061e57c8a6a8d864d4a8c6cc97914e279145010a22bd74aa9c91429383e41c26b74fce92f18d44271c27e2b95852305))))
(br 64
(br 162
(k 7 11 0x633d1b4c64e03fee10908a8e07db1812c902474094d3f911bc51a0c24fc5c17c8c6fa3f05f20be4636e9bf6446e12a23689b3a03ec07d83ff6b2a0696a837dcfe933c3f570dc9ccc4d00c2a230900612d608cbe12118e49c2f88c14f58c1eb19b4124d410f44e4d97c9503098385)
(br 169
(k 7 11 0x1ac70409b04d606520a40d844299e26ae216c40d3404e3e6c8f23bd036238f09a3f9304c34602645acf7245ae0c0c14309a8af03e4dfa1fc883a6c1f634e4a2292460c0ecc018cc24bd1180df4e5628a59e13c88681204a284188e540f8e03abef9f8aeef18e0d4420cfc0309c726c96ae0d851d)
(k 7 11 0x2a84b05fabe3b320282882af8e8a8be0505fa0fe180abe3a0e04ca566bd13aaa1f1d9b275664d14414599f9f5b40d290cc028771e44240c00f2704c1bd0e81d85478a341ada641d1503050fc09854d2304d0ed3c299fd2429983a4de0c8966d2668bd916493bf837053d1b)))
(br 57
(k 8 13 0xbc0c2f7f18cde3f236145e0a1790a1f3f4d04d3f9119803d51944d431be6d03833f13506141e8fc1ead87e0e3ffef162073f1e8ab34410693bf8bde700b2a7f17c8a42a8bf4ee42829fd8d4404375666d4d3f198273b8826da71f08c140d0341cd50325aa8d5219f90536141feceeaa0309f2e10f58c1544731e8e63d0f43fe2a2ccfce79a4893bf8d8663d09c2e51428cc6fd07c8660cd34ff3c13414511d3f29cfe7b96198f4dc21534fc0d279119)
(k 8 13 0x2443e13f4c485318bc624891b0a4f820f9442431809ca3f2f7f0fd0a1d144011f21764243f2f031ce63010191a098505105b6d90cf3f851f06685217b7c4429f9c90a96f29a5385e62050ef429f81944246695cfc65854d09a093f20c5c151055c1f2ac1f4837411f998c65aca99a18e446eae12a26f9340d950fcda41a70e1cf3f38434635112be282130a02288132274946d402934fdd204a88a89a0ffc04e7b245f62a8feccca20c432124cd3c8ab817e8cd60aa39a4a8416da733d223709851bdd)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch56 : ClosedState 0 238 (0x2010008c002000000000000000000000000, 0xc7610000000020000000000000000000) :=
(br 69
(br 63
(k 6 9 0x1693c159053e742b0432fd99a789a259880decfc3b0c5193b0adec7f20c784560307c9c20195dabe8d2411889f3e07edba0f471f445c57b0d)
(br 143
(k 6 12 0x27839364b1340a2da91a4640e03dfb08670a2bc321e5796814f41ffe655e4dd48d64b1a6a4644c01f2335e2c962ca58b4d480a0bec0423430703)
(br 73
(k 7 11 0x1260460fd57867ae030a0740a27fc0ea4231a4460605d75b2fca519c288e7a7b88e07d89f6b6a535d15620632118641e3491407c60640c477e19c2cc86122a7fc07dbcaa419c2cc86218de8076605d71b)
(br 53
(k 7 10 0xca611f086a311b38382fb1890a03671ec2fb139907d4618918263d0f7910c2626d149b3ddae02ce3e07c5f6310622fb7924c7ace0e27fcf23c83827522883fbae37f49ff0ce03ae131f1bdb08a22eb807523603fb7e851f40e6415dfa148720df40c1c1f208a2fb990c4060e7b8c44b11bc83ff8083d9c8a08de4f47c4b1348c450313af)
(br 43
(k 7 14 0x13f3946872d87fc0287fea40ff8f8f67d39c9e4c9309c7e140fad91c790d939e8294675c1ba910c7c23b788a4f33ce0b89d6e0675c2b06cc8d3521ff1309e4cdd4984e3e014641b0da585037ae0dd4962791f3d1fd80ceb8b7523d91e64274183f380286d2c283e42709c4b37ca3c3f9130624520d6c0c691180c4f9c0f3d09ca57b85af)
(k 7 11 0x1188e5a13fc1fd0f43fe9e11cf43c1301a14930c44c061ff7b00a4d8985a053c84c6ea43d42a4c1c22dfa4c26851f1322383df952991ec1c0d0a0f91e20ff9389e6604c3d1c09f3b8d0af75e6fd))))))
(br 149
(br 153
(k 6 11 0x674185e4e328c4312b011cd9e363286095945dc2b279b09cce1b768ee4d654b0ce6221f68cf46069e09fac3c99c9c037d1ecf8790210c0c029e4d23)
(k 8 14 0x1cc6f27ac8015881a4c2785eb678ce194c2ce79b51e407d99c673c03dbc9eb2cf019b12b07f59bf55fe10cca1fead9e49fa90274fd9db13e4fb0b4461880ecd79b29f27facd9739104b03fb5e9e39db51c9c07b780ff81f667274f9f134eee76a6ca7d6b9fae2c90a45eb3ac27d9af09e445fa39cc2d0780633d7a7acda856411f9f41b9f325f8565aa7ec96a2fcb49fb2e657a440f27daac9b2489fe7ac4fcf55))
(br 101
(k 6 9 0x3f06806232f09e566228dba332b0bd1cb44b19e728200cac8213fd6e9f3a00cadf44e95882c57b0d4d0acf61bbac7b873e89a03934f27)
(br 157
(k 7 11 0x28c841b0cd9836191d19c3390eb808f628cbca3eb0741fca8d8674ac1400c85ec8e2b313ac05f28703217b03fd6a10e9e07b24e288da4f0d09fb227dadf8363b8ac064c5abdc283630874ac457b81f203e7641b03e6d5ec3d83e416fb5464207cec87b4eeb8bc876a9e06aa4eb744606a780deb05526039d2b4d)
(br 165
(br 53
(k 7 10 0x3d840f168989d7b4291c6109e29bfc019785e6e7318426039d8b05a4d411549a7e3bb980f1509ce86e4727a3037274f155ec6f0f87154234d0428a5e934541cbd899881b8d2883601830bc8c6743037d)
(k 8 12 0x1583c1583fac2b3707d86e15e7999d609cea38bf719b97e8e4e03c1fb6d0561a4fcf4e80fb2388e4fd6078560fb1980fd83dbdc6bf67a380f4742afc0fd91f8c9cdc67c88b6158bfc66c5006da8f1e1584e0f030bd3a01b6a68fe442aa83c5a4d37c83086af88c73a38cc0c15ec9f6278141993fc2fb72745e8e5a5b85e8e9a2152c7b5f2447b450355026032f0ac34476f3113d0e36a38316d3327d9))
(br 173
(k 8 11 0x403e4849c0109d3c27234d09d471397fc219a8860113d72d00401131ec46378084e9e426200d6c4f06202a300c1f2f642aa349549a019889a4608d3491118189abd0098958e69f2751c4e5a104bc417d38d9e1a1e0ff01f2a319dae020864249eba7938037b09fe274f027ae49b391a684611898232f08d34d7628bd3c843b44f5c17a79cc8404c41cd9e9e13603d73100d15ec8554c52389d478b0274f1789d19699e118a93a7d930985e9d33df41479df5bc0c11c85bc9e9d3d0fb5)
(br 181
(k 7 11 0x169344d671341e84e74b51c488ecbfe0dd2237ae3d9269e424e018274f01f2f642279aaa89a2d35c0a4e9683649b3a69fe4108086c0a0da693a5a8e15843034f16938a303e5ec4b01a785a2298459034f35550846a3ee78546f39c2bcf7d0312c7d691313bca693d0fb5)
(k 7 11 0x872180218bc8980a2180d544301f291032d5b04d012b13487274f26cbd6519c04915b2d35134c20149a1a25994060f97b2044e551893404812691893271896a8f5284f464d9940601df808060f95509682c54d4f21014b7239681a7331274e6aa4e842cf0d4d11c6693271b))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch71 : ClosedState 0 238 (0x2010008c020000000000000000000000000, 0xc7610002000020000000000000000000) :=
(br 82
(br 162
(k 7 11 0x8320959a4189c8868303e70ad4e4d1043f2c057224ec61bb6817ca0978030718904d29fc609eda8651bf0caa215a78419500706412b6d8522cae0bf5162b3ffc1c4f1ba0837670381fb1d8de54c4dd02ff41f5a74ac15ee80e8ef7221f8b1370f6909)
(k 8 13 0x1fc9a951fc8e4e2f8745f0501861135e8f703050bcbd20826747464ac330c46e8481b3e40300c1754430483a9a0481803f70245fa0b4613669018489d916fffb8da05d500e0a2fd197b0076226824840326cca2181a3ec0917eb3e44301ea803e473d181f2428e4e6a9e75a752a19a145fa198130a2ff2f48605d52f43a42a19a968210e79c4c2103a6a5e8766c5417e82fd4b349d6591b9ab080f8cbd2f7dcc55e8bfdab960953132a1b680a438d8508d3717e8184d51cdd046206317e90b088d374369090f))
(br 57
(k 7 12 0xc519372fe544b018dcc5410f4e809ac8dd2c3f83d6423019bf298a009195860bd9659e19c3b9685370f07c8e5a10c470f8084ce53504bcc90072a0a00654c4179b8038cc6ce8029efe7e00639813785646b540c214b4fbf1b44b004ac0fd91419c01450ff93ec840d3cfc24fc7b42b78d48194309952429603fe196cadc4c0126dfa4c1f85394127)
(br 67
(k 7 10 0x953144b03f62dc2818bfc3c6600f94f010572a3e218954f0131234014f7f08c560a7e5e904a218dfc0fd905348c269b94428b54040d3cbd00c746d1fc62c60211802069a5613ede23f937841d0095856e501f39eb5030f7d09efe11a69ca23a0968134b16abfd006de2ff1bf28cfb72ad326e821e26cbf8a0e8050402e78fa4101232b2f)
(br 72
(k 7 10 0x411f8dd412d035654d9b8869608e4f7e10f7cfc0d3ca70244e82304c40a24c1f2a327ec0cfdec00f94dcb71ba087817808027e724b02782bd2f5dae1019b01402be3081310e09460a6187d87d4180ef80e2ff032b)
(k 7 11 0x1ba6c72820cafa094d04dcf7d05f932b84dc24048c19404254410a823e38d057efe4e158232b372f102462b3d83e00bf8466fa181a79f8d22317c51cc8048c5f23c02469f92b30cca5f34d48d5a706fd854895afc9528cb70868f75ecfc0c2106f338fec04dfa1bf4310ac8c3f72a7b0040685eb5109ef)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch77 : ClosedState 0 238 (0x2010008c000000000000000000000000000, 0xc7610022000020000000000000000000) :=
(br 89
(br 82
(k 8 14 0xf68e12218040c261f5ec7b07fcc80ac241fe8e3dc397efa0e002436d148187b4709cd08e9f0fda5c07f958fc88cd4ac3826489a4240ff0f65433848f4279a8e66a55f4415087b2a3e1e01483208090db4d9788483615a84041e530a3086e3d8dc9f732025ec4fb0250a0ff0706d2083fd1d3ea11f00d4201bd8865734969040fd8482f92bd933052c69f07cad2a4d8d272254da5207ce6a90c82bde309e8632dedf877ca9480129633d254692d11c6e1e4f097f)
(br 57
(br 149
(k 8 11 0x411bfef1951147f428c89e4287f2835209626320d936275245db0fd86537d839670f5e41c1b12c93429c8f59c3d26ce514e735c26723da9dbb53b49ba9001415fbf97f0285390045206339e4f7246d8d82603310020630803366c9c9ffc9b1c8c297b6ce328c5b2f2197b47a518182347fa58a3d71beca332ed9ca28ce1b00d37ca650294fa30ca72361ccba292600606fcc4f126c8a498f43d851b3941a921)
(br 157
(k 7 10 0x428667f0149b2649a17c47f0064cafb43fdfa14db3c4560f90ce02972148c9d487f152444d00bf8cefc2b1fad523261f80b270a721d89381429fc660f901f23fb380f96510c0f9008729397a919c8b464291030ecd9213d)
(k 7 12 0x4c4b1e8ded88779098fe3fb648c84b1eed88e7f1fcec640d87ec1b911d926333f90eceb8014d8987a3607c8263f8d87ec851ee48ec48c3810b386e15232633084931b7fd90f4bf1e87a8f465f8067b0e4294e41819300279132fc935f8f504849b368abfdad482603205228e206fca91301c381b10df83233914840ca9137fcd)))
(br 72
(k 7 13 0x1a5604429ca0801a3c09fc677e238fe6bc9ecc88d7691a407ce331a5fd0a6e01fb411b999ca375f905fcb4499f8953f20c2927224a8728266f60ccfc1cdf8fc0c9b215a4e71a4e40cdc934292a66969e11c7f49daa54dc7092f352a821e03f0ffc9824956cdf99801692f801939b01bf89604a4e6c136923435c3ef9dbe07223acb5a73907282660e46c6b0193852b)
(br 62
(k 7 11 0xbf04e381fe950125fd2bc391bdb06407665f8247b8f9a4ba076404c883c3d0466fce1e9cc0826bf204f4910947a30033d4f02bd909910951b0fd8ac11959053e14410f0036f231bd0c832e3e037b3ae42a040280ed65ea4046cf6a2a04cc406035e3286223011f2150204c883c987e10c0c60cb8fc576e1fa5c07c69e2652615b700487c631a34f5057e548f4bf03097f)
(k 7 12 0x409fc06fd949120cd8151e809348c419704bdac698db28203fdb37e27e9c911ec1fb81bf0329c199fc4d268225e06fd2c330b52d07ec014f417f35c13e6fc8c5b2207dbc21c995ea90f89a0cbf887f2d0fb02337b1fd3c8719a4c827f973773)))))
(br 81
(br 99
(k 7 10 0x748223b7e59e8476f11c0195daa79044109ef1042d644adf412da4ca5400f8ea56f9a18a567621fa56f647cb0f64717c065651e71458ce746b484ac83758425ece3136c2120989b01b084d783fc239eca87a1ed4e687d7b0753221470f63a2179014034d99474ec0317feef1913cb0d)
(br 95
(k 6 10 0xc9511bca9ae288f57e0f423481c6596a0b68aa1909824069909a679689ffae2680c996b96a3ec85a04cb51c6519cb01406268760bae029346415c795c097b55070d)
(br 100
(k 6 9 0x28470532cb4cb5abf9e871d9bf9be0a09e06aa66bfbe801e71ed8c25643fbe89f2d2440ef6121a3e807950529d2a5a0bfcc5b54faa8e7c53ea7c67b57f73)
(br 103
(k 6 10 0x658bfc9903b2decb53dd08464b2f812049581f78cb17f84db081c25ec3402e582caaa9c1d962ff134092687eccba57b00e6d4db53f13e0ff6c80793098da7703b573)
(k 7 11 0x46814412d2a8ee6296814f40d057de463081ce36287fccd6594a3b0717f99a072bf2d1d64c55a80e8e7300c15f187fc6eb9f8c5fe32d9c764b88f351d642853714121a2d6c4b39514ef24b8ac0101a7e3acc1fbcfc2d65ddc7e412d684257145fe14cf8cb67364ec5a5ee6a3868af03ca92ad9474f8022b16a5cc76c91e68412d4b85e4601b5ef3d7f)))))
(br 73
(br 99
(k 7 13 0x162f6b2123d8cc34079cdb084bd8cc340468e7b2f198185b17f8ce141bac21af6124fb99047038b43906b74297857909467fd7ef10edf427b6a67a14660d1eca80a02cc833f30fec842124dec1d55a642f214767074336baac642a0ecc9d80a1d1085f61eda8123147442870d7b79cb)
(br 95
(k 6 9 0x394c239614c208eda3fe78693ee64996b91c269fdcce50d31d90b4639613c01f7c7bf420280db4fc8f2b92f0a2d7395)
(br 91
(k 6 9 0x4ba9fbd420d952cd031972ccd0245695d723050e7ae9511e84b4086d42dcd7302fcd5aeb9ba2b4b90a57bcb5a17f)
(br 103
(k 6 10 0x1af63dc284812fa11a345266db9b2018468a1b1ae6e78830a26cacda00d36f61a125e27f640dd492f5e4bccda80a0175c35550129c6d4216d541fe56c3635d72dcd73)
(k 8 12 0x12a08f3c125efe3e825442f04835874d231dd092786c2801cbb688e7b1142a1bb5a1810b5e304bf8623dcc813b271aded4bf04e68b503ee6417f8460fb5b0a46e55449501f6951b12a0fb38ed6845538dfe5c5a81806121324ff6b9b2ce469a3137d55ee042d1887b5b52cc8d309539376454abe4c1b57863334b6a0d4ce1b45ee94e72aaade6845eea9664230b4462ff5b0620fb1b958573)))))
(br 69
(br 133
(k 7 11 0x9fa883a6d268341182817f8fed9a02130a13d64daa1810823e0f868822d785644d074267fd0d7d0f00f9584ac84b829fb699803e845face05ff1fb54f80fde0786bcaf43dc640ece77a84070d5b21c0ef20a5083401ef133d)
(k 7 10 0xfd6a5ac087b3f048361425c0807f1086da9603f6da1b0a06da7be4b86c141bf49fc917c83f6b501517315e6fd08501b69f9cf240c4fc82da59cf3333c3f5aa8a045b850b6dd8536cc907ef645a8283a8b98dd0d0b70cac81be87827c815cc0508e321e1a13e59e0388c14190fef3dcd))
(k 8 12 0x47672af59786e84c2a0401c8817fadc285b4caf9328a0188c85fcbe9c2d024fece144250aaa1ff8c122dc2d3b982305168238690bf9e83510b981a06d38e76b5e2069c210514f3da5c875c4b90d7b9ec881a7006fa090f05a1a66002a29e28a44b46722cbb98f816e86069c0e75b0309acbe882578a2033b59090f0a75b850b644550ce421324442b74ea2e60ac460a158e646977f064aff17fc6304eb9685bef0f3dcd9f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch97 : ClosedState 0 238 (0x30008c002000000000000000000000000, 0x200c7610000000000000000000000000000) :=
(br 77
(br 149
(k 7 11 0x12c5b566a558d90ab60d8be1e8a06c9c0381d9836962daf2642d07a286a18532723645db00ef216a280e375f6a0e46c0f2597de40fee64f20b55ff566a418b411169c97d173c1b12d3c41e78881fd20c1f61e5a9dc5b832d71)
(k 8 11 0xcc664b53500a3507db88320c6d41cb5679a9980e9bec03d771146dbb512602a37107a51da0e0141c1f203cd4dc018140fe9aeb82f815ec1f202d183b8ad83a064020600c064c1c010041f8e0bdec9e0f264720206635e2acab1d2ba58039aa8a6c574b114220703b305f66012180fd006bd142f030514f0133eac51bdd7310430d39288c3ea4c81c6bd703051aee236807b59d001d7b54fdb0f73a3693cfc4f27af931b))
(br 149
(k 7 11 0x1692cbe278681a2fbe866b545cf2ac2d599c81bb3072f8b34f13566220113cb71c4f072965f1113c045ac37e5a95c08d9c182cf3d9b796210d3efc0703ec4bfce4e138cc6fb52d03072360036a7fde0029e661f49e036ace022016d3f0044b5f9ca793c980105ada4f73b50045a1680fd8d9fcaa392a66008070fda846c412d12c39414f2785)
(br 131
(k 7 10 0x5f12c1c8d988e20a0041d7efc8b16a5bc588eb87b08b8886a422d98c6bc21804c4be438e41b83b3070301bd7d90c6bc032bc6e541fd997c1e142100c1c039f842074fa32742b7d12ada1c6540e9e7e0208b2a1ffa16bcdb071b3bcf6108034f07b51193)
(br 95
(k 7 9 0x33da84b672d8882111042cf320040ebcc49916b7e00e2f3c44d418e79266798da8574b004066332019b6370ff3c1fa114c5275f2a4996b7e00e2c27b0a4c1fb9e22362d6fc052fc2817dd98855e0606ed4423d92ab54faf9307)
(k 8 11 0x4a95e4200f903b328c0f95f21407c8182803a303f64c1c5acc96b5e01c0c07939d12c6207007663149d7ca80fd578637e0292d8425ee8624b478515e07b335c07c838295e01f20fce579c98819ae110df2b5af2bc657107937b1b014965f0c4050e4c46c3108c58319906332071b00f661798d7f38180a5f084635e4a83507d88c58474520c7206377e0d40e1b0bfe8c071a84b6d1b4785022422a422420083b380107af12a0fd0475c3f1cd795e71071b9327)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch103 : ClosedState 0 238 (0x2000010008c002000000000000000000000000, 0x202c7610000000000000000000000000000) :=
(br 147
(br 134
(k 7 11 0x4b12c7282002034f0ac4b412f39590062fb17e8c69b0ed52c0ac825fea516b1349e1ad84df2178a47f21852c836a72ee1336bb63b08ac222cc8673c4508852ed59a0b8998036f069ea4b0197c18615f05)
(br 99
(k 7 12 0xd3792a82088871cab872760197e0df49b2583f9036f9f08146cfa55bcda4f2540fdecbc5dc956c91d049c1767db21ff2382a83cf0fa2f8337ac8592606272560639456fabe1065eee4f07139b36f4bb5)
(br 155
(k 6 11 0xe57ddc0a02b7805950142c1fca8065f25bbda92a670a1dd2b6a2ea551e0c0ca08444baf0b508c59c8640fff6a8211a917d14846ba543f7224d83a965fdb27)
(br 162
(k 7 10 0x44a331770ad64330ee333113d65ff29fd24c6249932627218fa86b3b9b255eabe6f908220989c863ea0ee65533648844620615986390dff5282bf6a0d63239f52f8282be6d4e291d70ac16475d07a0bece6d4475d0722fb3ba1086a92bc393b17dc5942330ce8c33430fd067a9a6726ff30d16922fbdb9507)
(k 8 12 0x40833070cc7f230a049b6ada314af92645f63bb52f102be0a05662209dcd8ee4d4b598f5270ac386135a488bea43034f05433272143300666f258c393a78ee051b403fe66f29e27979386bb6d5f21ff2d8a87e35b6ccc4b2fcc89ab33902c283a01d9c195d189f05b693e46a3ae8662b80b0a179e0e80b3f19d981654679c9dc7e03fe163b590eccd3c330ed6433cf1100b3e2716506599f84b59aebb8151c3b33a119)))))
(br 135
(br 162
(k 7 9 0x9f0341467974d7847d13e9e0b5d59104a20aa4cc3ea27f54a074881bb8824093d444ff531c8c459162fb391dd9c6a0bee640ed47a8cff54f1584f422a19472da1c88cca9f261d8a90c99e569417d99c21a901cb2918bb5033f)
(k 8 13 0x6a032d80a0e599c895a509a770d9f072764e1247366038e9225b039227206563200ccb9e211943b03ed08465019d8c806b60640c65db1a9b65d870721c6b2188a4206b302a6187186cc07031912cca26c384127b3ed394f016721c9a9265a9e96a16964887657244e53fa2c8fe56a061e0a40cca30a64caae5b0866a3b89f6a06725a0fc0c0a0e43943034f0950fc81c08410f4af04065e5595c3f394d23))
(br 143
(br 153
(k 6 11 0x3296c65390c2ee2d53fb444834c8e4ab07a96473937c814035b0c2be03670f0ca7a32b089665c71940c6406426a0b3b5cd80c01b583fd1531134150187ff61776501)
(br 165
(k 5 8 0x10b4bebf0bc650d034473d840bfcbf07dadfacb2cf150cc4e4785)
(br 177
(k 6 9 0xc46018c203111680630e98c88320ce45f63080cd406cc03329be220f3b4064611994853907fa1fc8cbeeed032d01a3d651182a7209f9f70703014300c07e43f903191d)
(k 7 11 0x124ed35818be0c8b4030f39611948549ad81c1430a1406720b61526035b4326cca032f8e9d6cf2bc32279362d7424c066fb00e2c0367fb38396101c0c668445b080b0a219964c1bed9d5e194581ca808061686a1ec210a96035b430036741878e82d6511828cf00651771453d65741ac57b4610a8682a8b03a100f8e9306fb67578181fdc2a4f6c071adc407038b9501f7))))
(br 139
(br 153
(k 7 10 0x32627ce4546b0ff48b76bc9460167030023fd0060fb79304be198080d9c338a8ef268519c0dff29fd19445572f82a026793e2a9313e14e4df221406720a806ce034a2f8af1fe9da0367010856f6b39934008aa4d0abf07fa67034f39b5)
(k 7 10 0x9b7a88cac1a0324c3f20c296a2a727a885ab4b0cf65ab0387e021a01e1191ab0fc040c4cb5c2c4d450340b4d1513c6f2096c287e2453f2008fec340fec46fc0ce50c3912c79390e516fc0e655e44b28d58a2219ca290e28808860139d70b144961691401ed39850f2ab3fc95e00bc85a83abe715692798b1462d8b3903b3))
(k 6 9 0x76ac00bbaf82b2785a147920c040c77a0c2c1c8813f01830301cbe011cc2bbd9871010561a115f05)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch117 : ClosedState 0 238 (0x10008c002000000000000000000000000, 0x200202c7610000000000000000000000000000) :=
(br 153
(br 139
(br 101
(k 5 9 0x1391c56da1597b5842bd97a682201a4c9c8f021f50e932709339c10fc9f33012b4f)
(br 85
(k 6 9 0x268269989efd143d89e675e261592c4d39931344f269589a1a179cc2b06a7a0407e9ed34e4546bb38555e5287b52eb8a84d3fe867ae2faf392946610d3c1fd278b03)
(k 7 13 0x7300694011b08fba2695807c99c4ff7b0be940ffb845e4e00cbccf64005b44b0197b599e369c22bcf7d17a6817bb935edcc030bc0419ebb14cf01979ca7dad782b2702b157b1f48e4e4fb0cc27c2916061327d90bc6d1cef65ed6072f65e9a13867be8cce5ed3c7b73b5990e74a330acb524f653c9caf2bc9301b39fe56af60e06d1c07f61fd4f0789e76a59f5d)))
(br 131
(k 6 10 0xba112cce41907007579dacd248159c19032602088ba113900c46392b0503a1a0119d6e2a038040700f380f6e06368016701c01d7b74f93f5)
(br 143
(k 7 10 0xce9e2383e432d781c041996ebc6403bd844070640cac1433c447fa30a4c06ce0ca6ff611f46b5b0319f50035e07082b74f26c0665011fe803f6a786c20cd80c059c7b4f85c65347b5089efa28422da21a780e5e6605d6a074f2a46c030380c9938329260335af316a76413194d35e04f14e534bed4da84b3d4989f4fb70f5947d695d0cf8127cf81301be8394f93b5110f)
(k 7 11 0x2bccc1b1acac145a95e055b0abdfa8171fe8663d9fe41b47d727c2e329a2ea7c1a6a6d4b61557bd879260fec660cd3e8c17038083c231607f5b299394b5411ec1fd113640560dab4d48d819691140e0634bd64c694baf2700e03ed455ec67b38ce9a2e24c1f649b39173213c1f60e00d3d0e7d072034f931727b1))))
(br 157
(br 139
(br 154
(k 6 8 0x1dc5966434f2bc76218869f160f904c0a03e50e8cc128c146c292195e15559fe433aacec4319d241f21ff6bf9c6b95fef1fb05f60a8ed5fef560d854f73dc5f75e5ff3901)
(k 7 12 0xd50dfaad208af8014904f7cee08a6a098600fa802b3005877b3617af966bd2cc0abd5fed2b0269309efe843ba08fd7e697b0fc82695f8881b24c068403e6cc5e017b254ee4d11e123c09cd95c0b824284ecc1313e4c2a025672489744302886050bc7016141709e84f60b150f62a00d7898687747de8140b4284eccc74995e26150151))
(br 143
(k 7 11 0x611b0cac4558d81f20bec66cc279170232670398b17dca808ce308c8c25621822cb2a0a0c82303431841401918644fd4330d93a461e846bf9470f406348cfb409d49946c46019510c93016713a2e33194d0263da104c7a50c5a38f6098f655f4035b8f4266627826051b1180649019327)
(k 8 15 0x3303ff0fe507663605493348d8595e2e5a99a68db1b49fa80cbd8a816474888eba360a0452a02fb49010c8bd49608168e8522718b03fe17d8e2f62a30d240a02872936a6bbd43269b0c5fa34928c143f65580a5494347b6dfd911b0320725ff0103b30871c80a4c9d7938039516bea2a17464b70c8bb2ab6166b80d4d16c16545c118168d2600e8d0e2fb284717b1500fb2b24c0f938a7c593d886b8d87257c180866ccb119d62931df5a5)))
(br 161
(br 139
(br 77
(k 7 10 0x10cbc0f050265f5604e0f432f03c143fa0061e8615806b5ae8782c682e8081839c100898f539434f01457372c44300817d434e558818208689f682b2fe9e42b04c8683da03c02261fa181a0bea03e46c4e53406e781bca06d89ca0d6fbd)
(k 7 12 0xe5ec4c0033efa27bd0983fc21cdc9c1b9390e46bebd93ec3ea1c9c872dd9e01f3bebddacc89a02af4ac2f5b45e4fe327f3c3406014bfeab17b575e0db56f6aff122b567bd813af48b3e7f5c2719efaf7327222529c2279b94400bb8681fd2c95cfae9ea0091a0abd2b1f5264e3e834b5114d17))
(br 147
(k 7 11 0x3d5ec442e26817ea0b85e5d0b2d0d29a3497cb47fb6e1ec165a119a4694d872476e9a2e844117b3c41fd3cdb671b70bf5d70444d7aae9ae5ecebd89a2e3493467958283db8a4674f12caeb3cb42c647abe8ba119f0397df52f88dec4fad43fe5bad5ece115945642fbe8bc410dcf0b0f12742af4c8f62e13fc9f0fd89e3ea4db43fa7b113c46d0fe83f717b0b27)
(k 8 11 0x675f077d4b70d7a15d1b445dc4e85844ba560a014034d01132b65a7a9742d028b8b732005348b2656cb47fb6e174057a16d745b172ff8c8114cbe803264e2a6d49d2741f20d6f43b56221f6d47d9f5d19efa5b990f3b02d078585c0b0b802ca19f51d05c393c9b42c192b8e46501f51ec5ad20a005742e1c8baa9019303f016b1759c741cd18645d0e42fc736858782e5d03c2c04140c1683d744d28cb45c052dcb40ff878598e6d31f5c2e992735b1)))
(k 6 9 0xf60a350072a42939182d431344e028c8b5850a7608cac0c88a6832b72751c0d952d12a1fd3d95e8e4e2600b1caf0b004870a458183fb00c26979185ff01af1331))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch132 : ClosedState 0 238 (0x110008c000000000000000000000000000, 0x200c7610002000000000000000000000000) :=
(br 129
(br 100
(k 7 9 0xe76acb9f1cc1b9da500ebe05cd02d5f9917c6b9a04a4c1c05cbd116acb371420f3a4486cb5079533067b6992746619988d95c334c8e81501334b6038aaf8d71b2dd98e6092d3501a6625efcc6e618cac65dd09050b)
(k 8 12 0xa028680a35970357c3881e9409cd17c35bf17c240793279106cb335037260d988166a820280a8889c2cd65c351c21243be8aaf99a2701565051ca4db08aaf83615310b0d0f04e439de4c72824981b1b454444e0b2e4381c1e9708f87a566871e515115f81074937d0492605bf06e6293012cb3159a4e6c93394101461059acb8329a81c1445659886808c3cc803f4461e240496c44166a2d6a417d96cce560d075f33))
(br 133
(br 161
(k 7 10 0x8a5c46fe29cdc3102858237f02cea894e024ffa2a73712efe230229cfe4d7d04d390295862050d1120c00a8834153a122e1182f88c0624249f059881a11848a205cbbb80151068b72e560a4d5d01f64388c06ac81b420b9a7b284b2076745f8719414345c0eb58f2721180d895f871452e329b6795f0d050b0f)
(br 169
(k 7 10 0x21c5c3a26d6c3917131e426c3c6867371e4e56428ad8124d179d2312f025d12eba810051ea2b601eca1a2323c6b0151cd002a204594345c1415d37828f1441a3a2fb15d361da926dac5b05c1e9ff76aa40ae0b3eba1ae740a1e1a27e750662846975b053d653b)
(br 81
(k 7 11 0x764ff0d110082e1445f2b010cc444613120e856115f04e5c46fe05c8d342b1125b0d1111876289b56e5c28e68ec08868b81a665ff1747a51db0515e161045f0d1766c487701ffab11cd186231cc4872935e2604ca107ec48470bacd789201388db6589ab3b0f)
(k 8 12 0x68ca86616048b97e9713c23092b28ae866221d8130fcd03c5c05c514be8828380fcd0445c4c2e839dc5d08b624a1c4c33846b6f20ecf5945796c052f53120e20a31570444e2c3306533018908c26fe11a68893331ab9f023cd9901466af710155e044460b9a142020f4b8282e46cf1203d640f71066b33201facb12760be51058701462af160795c671d19c4d5b2315c0083d962433233bab37))))
(br 125
(br 147
(k 7 12 0x5a169c9452e078410f390b5449d13cbb88a224cb838972709e249a1561559045dce5060ac3897c1db0f9b1fd2e0a8ee0ddb0f102221b07828921b0f44ee203c443087ed8a96af8fe14624990a96e18992d02c7a5c0f4d23)
(br 143
(k 6 9 0x9c5d0443c4ec2005440f28cd8028f6a91e1a80e391e4d1fc918fe6ba4af8483503c580a0f5b3f89a7f028b6ab0fd505b9d0f0d3d)
(k 8 12 0x2ac7a0b6ad14a11fc0a0482f6cdc3f858f674913f82c0b3d27d70140285878cefe2abe2acf48f03ca2164e9eeb80519450ff1e2a46308008ca28548c670ce2a92be1fd02be0b8f4340d0540544141c154d802004649c976186715017f0c786972d26918564b938021b2d85497491e49d01677f07a0593bc8ba27990fe2a28eb8096af8463f82302be09e8c1ed187f25a2389d7c3d650d1ac23858f42b0901510535)))
(br 101
(k 8 13 0xd57c3bcf05f0048f54dc1183ecaca201f66a310d090b54ab11166e62160a36e324d97c473a1b262110d27130240c42d26138ba102cb70922d5e3b131909a0505b087726035fc4c3d8443426740684a4c2b15f461a264e0e0dc05ca08a04fa095f0ec26009bc127d23024fabe5602b0f16b590387ca24c9d8c3e9d83287310107faa904ce535040b202fefa31804254409c1e6b621356cfe0656c24ec00a1ce4879b6197c07090dfa370b310bf264974c419072bc9b3b11130d15)
(k 6 11 0x1887726c5d0807e91cec0eede2c2ffd10c42c64529242405868012b970526ce828745441a1d8085be882dde5c149a16694014b85988a839bf4b87727cb9586217cac9e97130d27)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch143 : ClosedState 0 238 (0x40030008c000000000000000000000000000, 0x210c7610002000000000000000000000000) :=
(br 99
(k 7 11 0x890a64ccb64e8233e27153cc855b059091115cd0253e024349ccf16424447c15fe6eb610f96f242ad84ce7ad7b429e532d6ac28a0ffa2fb2d96a0fb711f39c378d06b8d99166aca4f53d6ac042f0442f8df7395ead60a1d2dd9621c24dc711161150b)
(br 106
(k 6 9 0x85104cc19a0944853548266da020cd04fa5142d98ee271991b0a39a88280515018f633cb039a73fc6904496f9ff142cbc18b6e1cf1b696fde222700d26857381)
(br 85
(k 7 11 0x2b68240aac8590b893d4123a732f00fd6d048090d2f2959a9f73910a4952cccb49808fa03fa56fe71b3c35841fa005f77db42b0198a0d4b4af9e1a12661ef256a5f999925f82417bc0376861631780bca0fd6d09796e30496603bf5981)
(k 8 11 0x3bc25440142f444f0a03e07616d0130a16661980f0a1cefc71418109c03ce80e4f2205c284f021081ccc1f2f6058564e1ee74cd3702542e603a849e440b159ba120540504e6eeb9a899228829ecd5034a40d5120d080720e88824e570a0ffc6165b3a14f606d081a592142caccc042f02409c7c25cccd0f97c88cd02a1f3bace886a050b095100a2a8909c0501f602166a13834e6236646a148c2839222994142c7e14571048b03890b78b0b350da630d0489d2a6992c29bf0b1f332d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch147 : ClosedState 0 238 (0x40010008c000000000000000000000000000, 0x212c7610002000000000000000000000000) :=
(br 133
(br 153
(k 7 11 0x101e124697b582a01403a2175b0fc4889028a87c23008416b0f0268d9c7477810747f2f07ca4234ae8d2e6685c3cc5418a444142b05dec69208781e1bf41fd17314cc442434613d83e199880c047f970143e1987f403f45c5b3389014055a4e5fe04442759c5c171519f34111f0f6d)
(br 144
(br 161
(k 8 12 0x25ac09288e94a1eadc4a045d4e81fd449063981116d2a5da7b9e51272112c3420783ec1fa4f9120fa1f311ace338f6241c88b0ad811f7070d21468a7c257405cad8dc61488f852e5e073c23711815901f207cc94e3187bc87a110c66517d81f61e178f42f1e87c6fb80f07db947a0a4bc7bce2e8f41cf68f43e35ac1f01c7b4e0f1d07fa7b812f23e179469c4885faf21ec22e85fca07fc0f17d8a34a2e83ecbfe17809f70f28b08232b3f82fb0f3d890b)
(k 7 12 0x3342e26308392e228883928b39e4047c2d8984945338f7015b1f3441586ae8462405b887b80b389ff453885901791f0042227173e336641705b8807e9980fda589022570461e645b05b8c59b8e22942e640e0b99d4b121b9129225ddc33f78d5b224ce388cf122e01c4f3403f62694bfe02ece0e0ba96240682e565e515bdb9d))
(br 150
(k 7 11 0x990023e89db00781b3ac912008fa640fd0b3bb80307a243e166756448023e0f002a90040d659c1bac803a74483c2e645459058221a034156d9dece022309890670151848185ea30344446fe669b600d64032486d59d86685eac34b2ce1e9425967150f9d)
(br 159
(br 161
(k 6 9 0x8219c247f21ff8e407b5c083907e89d0b0f27c07d8f42cb4a4970a45e5a0b90e161ec20483e33adf793ada0e4bfe610e5520367591741c93e40fb2ff984293d0b01)
(k 7 10 0x6984a045200fda91f1ac9ba95b2a59c0407e85d4a30804ecdc1d8781e2d0561ba6123dc22b20b2f03ca403f5b4160b584022e00d280f6123cce02765ff01a610925c2b2d2f03ca467034a2b63b01db9d08c672d1041225f14120f8ccaf4cbc970883e040b1983c0b199694809a50172ab605f91bedb63ff6b3b0dc2e02fd4db5994267d9c0f41fa679b0a46b2bd31f01ab))
(k 6 10 0x16c5b0bb52023e204442eb0968a91f010c4012d1747a111fa18b001ac84ae8441a74c24522f0b1a6128114cf85f435636d8409ab0b63b61008186103185c45b012d9d)))))
(br 125
(br 153
(k 7 11 0x1ac04246b2f1aecc28b58a3920a00cbc079e80c250a3a3f8ee111f0441604f503c51d580849923f825acbc8d10422123a51851a3c919409a31d0fe2262a34121ed60a1a12ec272409843c4b8474d060ac9c1e11391f0250618444e40c1cbfa14610f0348bf8444e60414008b82f04b59843fd5b43d848c5a70447e041f85023c61b84846113d7f73)
(br 147
(k 7 11 0x21502028b4a91f5d03efa090f001455d204462c2d08869090f176843d28d746b0fb7ab107460f36dfc308743fd4359cc0469612d01e165d21c72223e0473c11db08c22695d051505c0696424db2e82a882aab5495276069b5c45a97edbf86d712ad746d074376c3e746d8ed92104221ae22f903cfe81e528ca34701ee216038e2823f0a5b88cf5695d27)
(br 144
(k 8 12 0x48a00ad88b164c9420254bc8cff4527022b208b99e435859cd14db046445715aead8a885c91441f228ce801f73c81f22a229e47f42a041f24e0e2e9cc2235cce0475d6f6cdc519d0045a6b888a33a4085a2b85a18b05b1fedb8e6005466e15aeadeb8018b0ae8c37489756c2d08bfb38ba40888f8a80fb039cc85a104456164e6a5499281d70e612850d673d70bdb0f42ff81b5e7403c8fe7543426441f05c28d6048fe5fd024e1ce8cfe0f41f2d7074516ba7074516b0f0b151b)
(k 8 10 0x20403b08480206008026a5a179024e13bc8811116a5d84285deac105b615024e023e018d755a4828bb89eac0c6ca9125fc41808183822339e4047100cf92e1125c233e2e84686ac20e4a348583271fb306c350d4546107fe2315677f0ff560247f236139a8fe2a921e81e12008365e0f15f501501350390655c69221236060cf46220bcf24e36138037741d588367150109c67150f1f1d))))
(br 149
(br 89
(k 8 14 0xe3b834116dab1529ff038ee331ad5d088107e9435673214013c81d99885e01b2ad9730fd807e83ed560b2b03407f5b6ac16220a4341b19482030a1c80c7b0343925f88a07204528236c1c8203420bcdb4603992620ffb86a30c96d3ff8dbb67264d4a08095806149c8eec20e50404b4488c434d907f3b619a0cef52821e0e302832e18c5e090b02f90914869021ae45dc7148a041444843036a6640a44b533c96d1113)
(br 85
(k 7 11 0xe8e3925f82c564b06c4833450ed6ca37120467522602ecc0a3982e242d1d898c200876c3665f8c3920a2fc34963d893bc012d1d89d0c58d16d3242c419dc09b6834cced93421d84c09c99fab1c5ee1d8e8ba1c9dc4986a330a640914c39460a028a444da97a04e44c542f409120b8cc3fa67a9cff0219e4b687ab0b68bc52198bf0999cf8486809337321)
(k 8 13 0x245e0267c42048a842152b346840405848bc8c0aaac245e5a0a8843c13002275209a285ab650964a173670052e19424b4b3029665b81c146c2882cb80a5a1ffc59a904f6c4a8690a8333d385651770701a18b05a970a402560fdb05acfb1885a2b07acd4b642ce897e2b0b074521b4237456126885612b23bb9856da418570a099685dbd59122842d3e26166243113a900a0117fa841c1d25c142c849dc56036e2a099567331215d)))
(br 153
(br 101
(k 7 10 0x17823020880462028985b5180c4724242b1128209f24c4041e187d4068903907ec4a04c405131264e09c9116d0c4312b1927ab0b68bc61358634607f5920fd091104c9d1884c243c18bd58c313f80deada4eb4c263109010d)
(k 7 12 0xdd4a64a1284cc4400b386c5083db4e76a01fa4fb00c2a0fb02af69773990ce4fb0036d8107d926bfa1110e68167073125c07d8cc4453cc80a222a045520a3626194c2b5a94c8f35583ec261985fb6b4bfd08892e01073b02a1b0509c9f1509c6cc4311ea3b826250222da0480dea3598866470f0d3b5d))
(k 8 11 0xec5fe7ac58361605813037a8260b174209a94773a028a83615a5c2b151aa0636263b2705a6e27112234a408040b0500fd07d939893a2701e3a42c4d59d81e2d164d291118da233a01352d908868f60f08b6938980208826023fd5d081200c75134a009d912030289ce83db885f608c5898ec9c1c16b0804012743c7481008220279dac0b894082988c21a8e404813108c610189184b476b5a25020adb4110d6105131517)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch164 : ClosedState 0 238 (0x800012008c000000000000000000000000000, 0x4210c7610002000000000000000000000000) :=
(br 134
(k 8 11 0x112e99239975a4cb02272062e9a8e63ca2575a62e840188f240f10d75a4119a614690f06a920151db9f0441171044d43d0e575a473186179ced85e05c70b231525c7a088b82395ac835741c80db439019c4343c5906846e6a33a1c5ea3fb48d2648881b68473f9a80ca30f9fdc421a3a8cfed21a005a485c91a446ba0221fd788fec34b6c1fa03d040f6908c583ec7f7b710b27)
(br 144
(k 8 11 0x8388b0128c8b01cb0525101073905d01510043fd40108e270da301b460e0021b160d8db0da32710a280f0ad0a7c7f07ce8fe2e858c92e86d193d4815844368c7f1b6040485408d8da4e89c421a1e72d21441e5ff1142299114a36908d481c9c111744e185743fb1dd0808b206b48445d450f8b045b6a2d190818999d0a8431e783464244a9c55cc2649f6ca31c90a0fc7150b23)
(br 133
(k 7 10 0x1eb20443c2c4da680d87490042686c38f8ba110307203111a50e1f5742088011f26c4693b73e4d80c43878074626d3406d61a421182b59368789711bf81a1e925392e237f1641a34b687c485ff03eac1a0bdfc1eb22e822690f6d039d)
(k 8 10 0xe41c80b4800a0939822a43da4466c692ac07b49ae2c440c20845c44ea08466c010709b360169002d200838d622061a03e2c1108c69030fab0464a82ff8917dbf84654cd811a9030f9d5925c514b858a20e47c932e0e2883c9a39956b270a5db5242a5b724ab39899b0da1e1ca68e24e8524f52079cc4b48fe5101d3a2ff8455d8b19236a34bd58586b491494697392141f06da0a34e0faf174a71743e762c97ab5903b3))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch168 : ClosedState 0 238 (0x800010008c000000000000000000000000000, 0x4210e7610002000000000000000000000000) :=
(br 133
(br 77
(br 81
(k 6 9 0x890781e448fe09190783f45c3dcb40312ab11ceebf91ac3d77012d60232b611924062d124062d95046121e96c482d3dbf8dd3d9f944246404b5b7c234911c0ff410faf)
(br 169
(k 7 13 0x17fa0c95572542ff5b968ba1a5060fb024cc5fe47f4b22e99db8f607dd081583ec5fe00db80fba18b170b4852b8618b2d15e34008fed64e4852b9f801510065c149b1680c01b580c19062d0b6dccc7c07fa541adecbfe3d8ce545ff5e60814d360a589a0194803f705a30d2a101a905e061c9a4060a76906ba41d08850920807065195016b5b)
(k 7 10 0xb44d94406a411866032b5e008bade00c28025ab61349f1fb05a3eba14466021996ca8620f10e01a926d0e8a20d0b460e3e2e8f43580d3add0c58da4f1185b5d1996866220443943a0d7fa0ea6d0fb63f421681e2fb0cc5cb1368bd6c2d1fb7ab)))
(br 82
(k 7 12 0x1114674063b659a15d10e052460d767c7c23ae8440f088471945aed08015e322591ada465767c95078926b1fc1f5e8e28cfce9d81edac84446105a03edac24467c679ca8e2ff064b73e07d7ce9988d5929cf63d88908b27b014d22342004845380c58de348cd840a333e02861197f0483d4e0396c2daf479d17)
(k 7 11 0x3335d01e9e2e2dccc3311003091ac969e66ba0564b4fb717190ec3e0462c11378c8bd0833408882b4f0ac25767c2e9fc57a3879d8232f05a5f1a25872012b4f179d24401c088a745d08a7c7c05fe329f5d0f617f8ca7c442387ce9d92a1103e17f889086b2588cf9cabf25444833a66104e43f9b1352c050ac7e728303176d)))
(br 101
(br 82
(br 153
(k 6 8 0x43029c8322698cd8ed318700a8a071b21e45d1988440c048880a4d0f10c5b0519691a4199a53c9ac93101)
(k 8 12 0x1a4df6a9088836900fb03f68f163ba905a8245988124f69d9089388a111762c00ce25a018b9f05a8a25a085b2221804c4224e3e001055d8b08b01059d0874fed0af4f3dd88168c17dabc761c8f95e3b2ff942058b012707254f64711c9107e8ee742ec581fb1fd8ec5fe02a2d5e3b0700fd83ee548e01f61647235640107816545fe008167cc916401315d001592ffaa4ee847c644f84822070b4d44d0090cc70c16c884416c89a80a0e4f86a1100d0989c8322698cd80131004b4b100a691a09056915))
(br 72
(k 8 13 0x11711580c82c780719b300e4e03828566202598b4274c9223248ad4540097f5c2426249acc5ae25985fd708ac041d04e44e89a5fd712cc03c20c405667e608d6020642a21c10644202620842b821080c995cd88b274e82b494184fce13864e46b4c87e72838b1f10c220bfe4e24c580805274e80b17461d8c8381c90d3efc07189f886158fce444840c3313566728302f19b74e84da30f93cc89213505ca1793447041103214b)
(k 8 11 0x16e5fc95e5fc838a11f0bb420f160b6dc230703c5a3f5633c5fe2e8d2e36e246de2caf070145d83284fc2d331f190d21234d480523032a70969710fce49b1340205230fa9a05692b29c630161407118084a88a84f5d1740f42168060a0edfc3b458283ce80f16db81ca3078b47eac0bfcac2d512585db70bfe2c4b3b0baa28b578ec1c18a8877361d8181ecf17a58f8c9c21f8d25fd709c85da7510748f3484669014f0c4bc69052b1559)))
(br 93
(br 149
(br 157
(k 7 10 0x8f696636428ee5c618e45f60cc1fa0e6ce16a40483016168c3b12f663ba1ab0cc036850d1c21c280ab3830b192d4002c1f7a157c8618e5bfa57c808bec2c549701f6f1539b4ac4bd8819fb809888b01050d27)
(br 139
(k 7 11 0x24507203520b6dc51a4a6e7eac471990843a6c8601db0b0adb400ed8d37680d48693806ede1822016023fb0bef6ce43d49c7f6138beea454591a63fe9da72990b1fd8aeb3168f7a9014702c5936ca85bea15d64010ded3319)
(k 7 11 0x176c04012d1da8b0513eb7592d1907f82138081a2a43ff93fe1feb58cac9dcd8971685850858c9661d609be44b85dba280d27910436a33110660b1911c1bf464ce841c936398b0c81fb69f3eb29605b3e7ff05a7ffab05ab19f01fc83eedc2d58cf9ffc6416d4aac8b0ff49f39d49382d0b02c9c1686cf8cc893e210cc64b519c58884e191ac270ccca0d2c491b60ca339b34503)))
(k 8 13 0x1a00c3251a74320a3635c140045f6608d82d380a325083fe17d988a858150c83ec19473b10a1605db805834162e840d9d332fcbf1e27f424f2365c2ce2c2a0fb217c54e56161f97e3fa107e069e23a9cadb40162c36148f51c82c580d080a1d0d9067d01074623482d19593c0295cb869380d8cefc9c03c44ec313301b69471f8691ba7276d0d2348da3a7c03a389a3234878c4cc1d83801af3100a364f04fb47508da8dd90f69270d21))
(br 89
(br 149
(br 82
(k 6 8 0x1220e0640c027608b390701051ea004bf272e208a440cb420d84865a488440c3a961490e2d431dc7e330a5ea39c90131)
(br 72
(k 7 13 0x7045c459804c4b3204041c00d980ca4d9876e495b8404c476d98025ae282720cc3595c880fa81f8ccaf0470a08fc246a64cac066c19888326128c361949b30452239444cc3b889043f04332d4b05722207244b99110fd23ce244fc1133244633218a460e2c1d8387e62598ec442b913903)
(k 8 14 0x1dcb44fa75f89bf10b4e496822d5bc59b8a0cb87ee103cac9607e39b3970e4c5ea168c40c9725ccd2ebc312dd14018e5e49715070068a31039521c8397febc1c839b30e4165c1c218065c72629b1338eef12537aa5992f827297b76a0186663920724f94118d0a332b027c9fafccd3c072cc5e832e116394107d8784f07d8c61fd11710631ba707f636e546fc407c68724b630ff8410f0891b2e46824c6560fb910b)))
(k 7 12 0x1037e06f64667f4101d6ad9971a40e159fc660ff12c062580c33ed4f06656021a6a46c1f6a2580c0ae2e8c370a498782b4133d900ffdaa784b00fb17f81c582ff3e8d3267302019ca1ddab4bf80192c1f60fec580ffda81bb52fe9c9988b680098d48d232014bdbfb493ee6418d78ec1c0168e14471061c3c00b685f2e533d90d2fe33110d))
(k 7 12 0x51fb6964c900e72764d9c4db03ec50b5db4ec0f1c65c5f6722a07807023fb990da8915b8c8fe0fa119e717f1c43ccf0dfa0fb91150b1920c9dd086d571d909986f06c88961e8112c4b57325b6712d19f62593fc1a593b339f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch186 : ClosedState 0 238 (0x10000010008c000000000000000000000000000, 0x84210c7610002000000000000000000000000) :=
(br 77
(br 133
(k 8 13 0x99ad8f82a62156622a60cd63e0221c54551c9570e3e1f620bec55af00454048091832078b4a52c4d917040200aa8c36b418130e39151f890198ca58784b992d0e21f8a8c38922d5b58322887c38f8e8975b02fb8922674bfe1946b32c29456d5499388650116a5d6e2c1899b1244add488f512140c89691465c5f62db28c8852b20cd63906b01f23f92feb54259434096903a76b584a34fc830058d4451971505)
(br 129
(k 8 12 0x6201d664b064c4fc2b0639e121b8e06b08090d06fb6c1d9819e3053f0306766a10ca0ab32bcc4041ac0ecc0a3600aca125aa20681fd0ee79626e2bcc4711fc706bf5035941460abfc37af3115304b30280b1bee20c0453560a4121fd0145209e70bc0b1ad6060d564f51101594b341610f0ca020f0433f28838193941b305fa0c86c1c28808b632ca0a0d504208fb2969160c8a80fd1b06c1e3580d79885a198c86b3f1a8cc65991b4b85)
(br 125
(k 7 12 0x2ae2449c84f320a90cd41e49e47247c16d58642d351147c3a03ca4192f01c4a5803649a6ac0f19156194507ff0cbc832ab450301e4e27fc65c47c006da7e4e514b83d9832d08683e07069093b835747e2a0492a1a1a424890d5d1128a7e33221a406361e064d419075105)
(k 7 12 0x54af0a8c86cc42d01eb79d0478d0f370382da70dc3c56c40289af200d880fb890072454c45c199683d4208c1f622dab0c4460f192122f68968a8642281e8421804c6ac1bf522b703d888610fef5202622a5990c6574a106a5b565086464d0fb86600c8d598888489a9c4b40112c0697b30441e9743310ac26c891835912d09f6d90fb1271f))))
(br 87
(k 7 9 0x2149cc4842d16f3e6216a5c9c18cf888f82d91015446928922510300cd22d15e3044512d09204f734510b502511507e660dc0802a2063d8cc3328828a25a120146202254cc6c512d8555)
(br 82
(br 133
(k 8 12 0xd21fc823068ff1a489c3631121ed60b6244484b597912078cc1107848bc7d84110ec3e1e520548933311138643a0ea483650a43fe93e2a12d63e022a90e330f0661e328090e4fa859c647c1047f24b332d1d08f396300e0cd528cb86963419aa5197a920d2e2a354a2092d4385e061d1fc88b710e4d242438a8723e00c44458180a5d6dac308d7aada1b5ad251a19a360c008ee22ba0f879483e045ad6c6617096505)
(br 129
(k 6 9 0x14cc05358780a029345e060c40b2208878af181e3099e781116939447b138786788828c4cc24af1a32b1668a7c01c1746556c0733004272d1f85)
(br 125
(k 6 9 0x10cd451c91f01e86031ea59161f10c3a3f91e8d60a4df20206760f884192c81fc62a0e8d45b691a41c247a7a8268cf18fe41900b2832018316c2a8b6b0305)
(k 8 12 0x10a0881cf4ec03c29882731214ec1943fb85134138e0399584ec47199890ae831a14b865b11d95662022a67cb400cf93e0a2545fe15cf885590399684ec4300988c8a133012663d9f110020607848123d0c49f60fd0025697063b21e0488d580597070bbc63d0a42d00b6c2d0938f962011793407051340a0f8b42103c7ec42683ccc0f1f3b6107c5a03e1cb61fb1086011f03e1cc4578c07c682db11896c0f168fb6c28222d1ec5a0fb1032cff27ccc3e760541f607310917))))
(br 133
(k 7 9 0x22c3c1900c336909274661f120862c177d084ccc42056c66aa067045a33894b05b120978603115512d2e35b29092e329f808f86b2160cac16dac0c951c92594fc8b2056c093369102b6409025fb49204ba33d59705)
(br 149
(k 7 11 0xcc5a0f244090fcd002562d078b87e00c0403192b124872eba20885b32b031c884a140656020f10a825a4e188c2014c87356060a87207c60a842ab45284b2ab03cf1361de1959568b030911)
(k 7 11 0x8b85214cc310250a4b9660519033b069613b0ccc48574079f40f5bb12140601be8ccec210a988b80caac0e07661080f161a454690903c0d6c14f51eafb9e0561ed2125580e309e7123264d5be95655a24656c9716c3e2c0cef3427458033f5b2cdf40881c08c2088a822cd030f2bc958b04b95d15b85062120c4fc970a1881cdf11033355))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch198 : ClosedState 0 238 (0x200000010008c000000000000000000000000000, 0x1084210c7610002000000000000000000000000) :=
(br 82
(br 144
(br 162
(k 7 11 0x1923b5d0bb2c5142e699a2ea54ecc71f076ba1d8b90b9a638fd08c822170561617fae8ba158bd08a83b170ec2b9628e6ce946158bed16150c2563e31214927605ff03910ae17349c339149ffe77583ee21d0fe36548f84e0b156110a3e15c955)
(k 8 13 0x33674311db349c2d8186685655519a154e8c24ed230a742a27334840ccd3349dee8c270bb24031d0fc4e85950baeda30e906a3032b1ea5f9269ea3a2168c6a19977b5a4630cca3ce6910c929a468761594668ec5fe7710f9bee5503a1190d2ba0e8f2079a0e8338303551b05c3a24b8cc6433359746d20243f60247f3c633e45f0676a199610e6d18198a62a698c335fb68a413ecbbc63d509651123492511aada28b1816278d650aa278d0397))
(br 143
(k 7 10 0x224420662443a606624d7448648584212685d0bd094b3a2706485840c5d02444088183e4279743065cb950a8091711d74843f8889a7f1703f2a418a5dc9abb4215606890926803048bbfce87f691a9942a0182bee3f92407564d432701)
(k 8 12 0x45434c5342ce323a1e40554170ad2e1742f0e9e4e0c89739030bac20bac24e9e978702e10717eebb4255056a1f727011f09c272abd83e03a314a1517e80c3e024e9741f27191db1054272905597a6268aba635c2596430e0e5340c0585c540b908545fe02d74151707f2e84198890a16aa07f1c2a1f5b49232a8c2452064e0213b5c5507c9f1c5501f221270305ca55d154331)))
(br 77
(br 129
(k 8 12 0xe48d03b3028399701fb53924c0ae24e34eccb32cc032605ed043019302b886293029c9fbf80d8ca02e249f69f80571970971fb34982b3f4b829c815e89cefc73970c5264ba0c87662d86c14fc0e1402fa926b39b2cc9793126053ff125cb349cd95f684b8fd996b261fa5c14e4bf07f241f388683c15a9f812e351a5c3f832b033300562310741983f5de850a80c98334eed92e72831ad980239d08061d009586373970551)
(br 89
(k 6 7 0x392ac0c914313d2e236cc0a56ba134192b911e3424f29c8e066441f656bb622152ee20f90607220ac1b039105cd)
(br 81
(k 6 7 0xa511cf195b1033624491e9574030f67e5105cd0044d19a9b12460ca247407e8195b0aef801894905cb)
(br 161
(k 7 9 0x58803a7cb9301d5db105ff50d3e69ee308a23a4d190dfa14d0d3e5828438ee582223046f20297050ba0e80cae8c4f508032b50ae8c807ebdf2cf75d01b11f00b96326845c4325c360a5ba84f12b015d31)
(k 8 10 0x18d294a2e52e58a22b08a5ccb83062ba448072e147c05f63f679a062bb4acd19ba218e4862ba4383a42809fa0f2c7c346c4622e0287b808fd8ae85105cd0011fb118401f705cb8ba1091311703ab603f4de30c1851051ac28f9ae0fe38a20295c298ae851214a343a291056a128547443f0fe8644173421ec47c4d34cafc189009199aaf1e47c746516c8b461c944062fb22c17de688a15bc8f8ba0beccb2ab62ff10a51cd1149742bc8f8f717d91346655ba105cb19)))))
(k 7 11 0x150c40864ce4a22fc840e9574f12fce4970a16721bf03272147a0d8a202062144215a14e89c17341384a142a528023606102729728df92f0a20ca2364194404a51989e5c0ecc85194727ef51470a0dc08366606510b6157b1997e4f2e0a36814851994404912896a673a5a8b5817b2d4cc4440df8728297279355)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch208 : ClosedState 0 238 (0x10008c000000000000000000000000000, 0x21084210c7610002000000000000000000000000) :=
(br 162
(br 87
(br 129
(k 7 11 0xa2215221a38a0812a23e051851f7110a3e4b904a2166a25cbf621eaa0c3554a881d9808eb9225115030121a3f7a8872e04a89a8a5a906e64244469428db8446f5c28b087251851f710507c1f650a2362a59c7e6c09244fc1b0f855440c4a9f81f67511961408d287e45c64c212649c01cc9b21121a5364a51981d78224b9442c54852892a3e9b9990a51b51b31)
(k 7 12 0xd90690393a516b4a5099866b507f19ecb396a2b325d326bc9cc416d58542d02eda94670665bb3cfd596a425b8a9888ba116a62422d4c454971c4063dbf0c4367c440b5bd037e24ce5041a00c1bce06afce5e2624e3e04e288a9a8f8ab0f8840ecc0ab482a0636c8c7c338f8673750c587f91afba7f671447c0f9fd9e24540d273505cd))
(br 149
(br 133
(k 7 12 0x2c97fd56162c888caba165e4912cb5906cb2a112792ff8ca39ab0b05644ed85ae82e679065616c25642cdfa2a2e8b61983ec44841110aca16aa19414044a575dc1148c184132849988509599f12e65396a80f593ba094417830baee0529a1)
(br 139
(k 6 8 0x542d4213fa0b025667c05e380c2915a15d13f56019084d3915112841600cdf263ab214fa1c95887ce29c927)
(k 8 12 0x8d0832b6aecf906f518d049c216845d9f3d455644321504a3939a214e4e230cd80c0f184cd0acaaa4f809410063215591736427d6d42ca4fac8cae8109e93e13361be54a06220ce6f903048018ca7fe8410cdf26335ab273b091270b29eba6a488195d5903b102b5d18444640c2a311f52fc8c29108f68611105644e423f22ad68918c539233f52e836117e9a8279108b89b619738abd6219447316509486155716505)))
(br 144
(br 133
(k 6 9 0x2a523a14652d214b299a03f4ce6edb0c83ff52a8c54e6248308b6b193b518650a27fd6b19022d6658b5b1e74604d2852830b03ff892687ab16b5b1503)
(k 7 13 0x3b0dc4e62167d476329a6c47f3d42cc4541ac640c1b64e15456928c51ebaa4bfe15031b06ea18b1359c9d35c6e9ddb2862d1c216862c03e42c56242e84d5da18b3f82223aead8f51d0b1901f6a1284632b0b2735cd114068518c852906c2a5b0906b9a05564cd453283615310be700c1b85956b0b66a044168a3615c90150903147d4ca3a4a81b0a9bec2c33116155))
(br 143
(k 8 12 0x6b6957a64a1110444d0df606ca269c212d23798ae85b6b84a14bf4285121a7862da4d0319432d59ac1961690921009035b0bfded58985fc545c2266c896906ad3ae123f9e8130a1c8a4864586fbab0c8ab0cac8096b697fca7f44db44a43e9c90db5066f903cd004b581806ca3a00f99b348caac79ce93bb62685b694d848c80639ab6b05b9fdb1a7e607e8caad940f17694695b1589cb)
(k 7 10 0x1500fd1a59c84509383c545c024094135cd024a24da0aa80ad184944839605c84af2bc2d5415cbb11d0b20b02c0c54af558faa50242c572c2ac175e058a8186ed94a866220accc2c6d54d90cf2c331127ca1a519ae827cc9759c64f9807575e3fa1c549c693240f19d3d3fbe6297cccb428241fa0fb32c8715a1172131)))))
(br 129
(k 7 11 0x136030a3360eb880c7c1fc2cbc039d21484112fd0b9a0e8bc2cd436ca85b3e5f888da36d0cfe5e163e961a8e235bf19a421a85a298410a5c28114ff8a9519d25dca5e66866224207660d8372a0aa142c971f37d223dc0821673d9988c985117e720d11012a25a05cb9a897d74a85a970b0a25a971f0fc9305cb88b895207c902220475c6cd7548f60b99970305)
(k 7 10 0x114b1180a2dcb6ac2d150ce5596cf888f80a99c74d443326ac11151f03e3a8910aee1e80d0b4e1ebf90a583fa580c86cc370f86e6a0ce6e5b160ce1c9975cb4d454068e47a031110a6e031bb4e7a51232105cd)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch219 : ClosedState 0 238 (0x211000c002000000000000000000000000, 0xc7690000000000000000000000000000) :=
(br 150
(br 162
(k 7 11 0x146f03a6d9c9b1e40f6c34cfcff62a48a5f9771d4346fb7803df3f2782a1305514f2a50d7fdf18a2069598a1ec7e22a44acbddc05f38a8a1bc21f93c1bc6d60067fbe6e93aee521fed3c0acc8df3f00ddc4fd494a337be1671bee10fc803dd709483e099c4cc5f2d65e05f33a279986a087e1dca5bc1bfebc2a388f93ad3674f65)
(br 152
(k 7 10 0x46be88d7d4788d3f057be2fed3c99329c635f5af941987c1f204cce664a0a70cd65aee61a6c8211038052fca3d86028a41ed68a1a0a8ec2661b88153204725334130df41f4b6708a0bf5c41f7feb1e349122958e117eb0d367103e2f91fc93671c7416b2f)
(br 147
(k 6 9 0xa95da9461aa664ec3b036bc9fa2bdec876f09facf72228e35e4c9c4ec4967250f487a92650e490d26492064619cd69203504966b992d)
(k 8 13 0x1bc7e4f09fedd3c868e20461a0a871501a1e2d990fc46b0f949afa62a34e12b2f1142de50888c35d71c3f104bc5c93cfc4f3784a2d7708c9e7e5f9e71f44697e5df543f3e8fa1683d04bc7dd51bc9e09fe0f23a097b7e4469f9bc9e2f39406fbcf8e0f8ca3fe9f8e26507d7206ce1dccf788d61935f4ee46b148f119597ba82d451f5b61687d17942203e44a2d4111a827d230dab04efb8fd2833a78f83e40fb8a940d79b9172a58f1c54a2a1edc44769d2b3928670d15e67a523c67c779032307))))
(br 144
(br 80
(k 7 11 0x20e3c83012f23c1ada5c88a9f52cb86381be88f2383006732e4fd8d04446011f5a4a90a9e67c150faec20c36efdc87054049fa8a21c8b035b01ff73b8de4e38b1062a1ff701a59505e4671a0cca020fa965d4c479948465070b71eae16d1ca9910125)
(br 82
(k 7 12 0x72c7358a825c751838763586b39389156c840be5ad5e3ca505b8f0ac693f4234ba8fdc07ca5c03f3d1b09061d855f5469a2d947ca6908b581816d348de42e2daa92e26d183c38794d00edb2e1181e0c073542f92bf4a68c0c5b45c188be554e1296b01)
(k 8 11 0x691ca22da0033a528d194b75480829118f752365ddc010a60092b29adb46972c680e3b4d003c2008063f90f2028fbe3172a1372a85e8cb9088aa17016bdf3f23c0223ec03dc818a52b36814bd85cadac0784031db8a03061ba340111c0db65cbc01838ca3e01c1801c687e4ea3280f951819cbc88d69254f70edae340c2b2f355371c2f2683b03e0cb9a411dec1f20f01c8d3b97036d7d)))
(br 114
(k 7 12 0x278447c5187b07c83cec0c01f206874f1f0653bab0f26e171dad9760e476202e2a4181a82f2462a8ce8e171f010ec495b00906150345c693ad9ee4473b07250f4472a92cf2f6008626e2a08c347f762d5f45e18868b825a7844e417011f211061a3dbe9760e0080786dd87d72f23e8fc43a088c35251c9b6087e069603e6c06233b13)
(br 108
(k 7 10 0xcec3c808f81f0306b7681a783d5ec41ae6cae0aa9404c432968ce8b69808f908b616d4ad202294ce020e338b332750bccd5c945c978925a51b484bed082c25a12d3c694ca093f45d99d3e8c0ce113c69254101a694fa30113)
(br 102
(k 6 10 0x8f802ae1d9183c808faa82d858cc0d1716ced5c11d6c2c0d170c4ce6600d28392823ad858654b1f12e9423d5984472517210460107258ae9b3b13)
(br 90
(br 162
(k 6 9 0xc253129c20f9ccb813250067fb607f49e52a987e7725671e42a19cb68e4b328215fae16d628210987d1c2e56018c3255711c7c2682d60928e6f1319d6e55294f75b472583)
(k 7 11 0xae41ad9084b610e2d6922611962212e4665b250ce4ac2af1e0f8ec1c8f90857ed0ec1f3622343b6ded13007c9dd886ded136103076ae12e0f3b030d6762da5ab8765b23b10960e238ceb23f0ac33a0a39988f06ae4a4190616150fd062ea521076d7a4a394a2b80ebdbc8d2dc1e9e253b00eda034d87212bb5b5245b574b13c1))
(br 78
(k 7 10 0x26d2031620609b4abec970686713034b05b033b2b88469253715c1f870ec0d543b04c4287118b1c7298b29d19b6abcb84a529084da43b108965096ceec40cd9cae961e56ceca12db78981e081f09d183313972094a7b19838b6118c4842303929b8d247d9a69d652765dbcbb094cc671f5501)
(k 7 10 0x962211c7e74573b83bc143cb8133b6900fb13b037d0aa3e03c0caa760b41fe5c8b51c4c57169a49434093aa5577114e8f72989895bc93152aa3e1315c0e4a7e20c826b1f184d6262b84ca507250d01))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch233 : ClosedState 0 238 (0x20011000c002000000000000040000000000, 0x20c7690000000000000000000000000000) :=
(br 162
(k 8 12 0xcd060ad243a0effed4329772f0f6ce328cace32b5bb8861387e40eb281ea4f66614b4a783de2f0829a311462074335bb8133103998076d0ed17ca6d0ca5a4c501cbc4503b6c1868ce013ed436714c26d6ee1e9145322a388a531e8a5371519488287a13690e2450b298da2706de08d240e418e8831d27e8328e8ffc92a327c89a32a787e46b328db3883d18289217c3f254a4c180b298543f2cada0b8a632bb51554c70713c1531dff6ef6d0fc86b768c89f90709f9ed4549433f)
(br 142
(k 6 8 0xd21a6f83c42ea039940386d18ab1e0a23c34a41fc78d68f77005c737f805456b08ad64b8f0d1d00705a32483a09cc9466b456103ad64b8f2f)
(br 147
(k 6 9 0x22a4877ed4305336039da5286d203d3c9734b680e492597e0870bea69dc0dee3cae1c7096164f096c2ee5f92f1242fc8ffc99339bfc2967e389b456b0d1d)
(br 157
(k 7 11 0x8f00b828f0838f0db71502a3a0d98405156514a9222ad86c17817dc570438a48e22a38ad8d34b8e0e90c830965ef62fd2a83a43778f0b05ef61c56c361606cce6e71335300aca1d93)
(br 167
(k 8 12 0x4d8029087a86298eb286534a198e3b361d81a3a47e61a66c49b1c748c932989a7acb527583b8e248754c29014ec01f2d7e6671d1526c430eac88c6f0740aeeca7a322181f931e3c74616080b1e2fd23c3b224791ee5068e918058f075224b6b26b2b89263087e6c0fc9189a16b59a4292ac7a187a731c41a2e2919554148f1c5ac6b47f08d6ca288f4bf207f26ff26dac6b8f0d1d45)
(k 7 11 0x14fc1b886728eb8859783b3d2bc05fbca3a23710b0a8686125a4c84609a5246c14b49d43e1863d8237361781f975269191e67b086245388a8ca1912cc44ce3855c48f348d85263a491eaa8a161a4848f2f149ea18c72f26a3c19135c7943587e46b26a3dd5944f20cbc9b0ed4a6765772fc8d6db1c7944607c2b326b450d1dab))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch239 : ClosedState 0 238 (0x20011000c002000000000000000000000000, 0x20c7690000000000000000040000000000) :=
(br 68
(br 147
(k 7 11 0x1da1875491142fed432d1847514cd80e29436900acc97b0af8694f269d41a50d37e27125b684df89c496da752fc101b9e619489a0d0f3bcea5f06ff35a186978e847dbd9bc751c4ccd25a1183a324c9a70cdb0715023ed08ea6bcba03dcb3815078301)
(br 162
(br 91
(k 5 9 0x6606c2a16349dee466dfb17c85b0b198c85206ba8b61b2f47)
(k 8 12 0x2e6553e7b0d09e23b68681a2bc6339c4361485c541b0a4546f90bc551486c78550d0545cf1234a5780f1e6257867360388e3dc48f37b040534f98d8e2b10db080f79ad92219a503e320fcc81a0e62418cc07e474fdc71c291d47fde1485caaf62d1542f060be4e1df6f4500ff35b00a1e8a1145f236c8866940703f6c6c17378da6e622a162481c2f0ff84607e41c542f1ff785ef726066473f6d3a89a27da788ef11580e19189b8667b712f53))
(br 142
(k 6 9 0x290347429107460dc78291e068bf1c742c0514874f4051488d0145f21a2f1d152945b1159c849906b670d17a28f87115294e31e13f61a2f671d61)
(br 157
(k 6 10 0xe201f72a7b0d0ed1e63834578c6531c764c17bd80fd33530d34a1b03f42f34bd80a696f294a55b83144e20d153bc8d17869b40d758f0b)
(br 167
(k 8 11 0x19536074ceca01e2a1a239e918d24891dd66fcc6702c3c298ed2926360be405148bd1cf6a41b7098e752b2882f9239e8461d52827e99d0c3b1e050d4519c4187bacc7590b014860343c74542b164dd4c052382c759f0ecccf4642d0763cc347935d46d1991e4d753fe8c24300f5be3978ec191e1d10c3a4fb074641d4b33d359c9b1145a63b2a198e17ba83475ac651b4230d8f0571)
(k 7 12 0x1a5ca6185bb885f2979c608dc42c151d9e86876170343b0e8af19721b20c7c6d1a435843b0b8ae781b292a8d237d0cffbc696f07c691b2d08c1743114760c0f83d146226b88a8583a34a78a43377834bc4708cedd4f46507fc2a17934d3de1183ae2653b93ab))))))
(br 55
(br 147
(k 7 12 0x11488af1d4513e9e6f1140eeece609a638864ce6b2f1d032456b013f08c4d9d8c9c427fcce3a29450ec1ccc52c8896234bc76bc2f305b4edd40d0081a9a1183a8a072f831cc9b2903336760769)
(br 157
(k 6 8 0x2957238a94365ca94578c00a78025e328ca02db26533cc198bec83028ab8922479ff4d21bc1d280a691b0b)
(br 162
(k 7 11 0x320a853af0af98461f10d48165319a51943d49d48d847af0d88f1b332bc2ad60da960c57a1884c3248db486fd0cf3cbab92e48e42ce4887f61ee1fd858cd782a288a26b28af338e88a861f591bc7f222371)
(k 7 12 0x321da94544885fca3a23711943e22a1815d5068e87132bbb3926231b50cef1d3f06c320da2865430e88dc4cc931e821455295e15711c46c2dd452bcc32452126c6c1b06c2a8a86d3560a84215451146c074ff94ee0d244465ee2be0ce05193d07ec4a91b0855e199ff5060f82e2ad60e828ba210cc2f9eb9674557))))
(br 198
(br 91
(k 7 9 0x2091ade7d0cc3b4d4b9a53c29279d42fa48d2b62b96e3e3434059f9d40022f9474105741478d0dc8e56665e2e5cc751bcbf0c5b3385e753119d1401db490b6ca2d8c88e27eaa28e81f6516e6c1d4d80a3357193b77)
(br 147
(k 7 12 0x12e1491a3a5e37b487629005bc7720802df53c2075341d14bb800bb904a4de01fb2ebbdb94d9e8e5e563489e2977510826d379ecaf0b2f4b03f6af1d93ebab901fb5c975b78c07f6c3f65d03f6f33b266e6dcaf5c9742c0ee7f69fd0d232bf9114d23f9cf0d)
(br 105
(k 6 8 0x2dde7e6f25cd29e15836a537770aa1d37f0836960d8bf4a5286d1cdc0da383137332b2f)
(k 8 12 0xee0de341bf082f977c8be0134abedb4694f0d0b61e11ea59c365c96fcc292a7845f00959441d0cd54520d87c21b6a4874528e1a8b9e00fe67987ad8072148d28db91014d3e63606d542e0bd5d2c5747839884df9ad906efa53cc6d8403b521e4d88c0fe6b6a50e12f372585e4f0be49923c1e3434c71c2917c020ed4f089a23bb959440ff71a1fd2349fc64693f5467c6f085207719040fe101c02862f90d450b092654d8d2375625d943b695b05e3a1d4daeeca28b48382d8bec9a9e2f0193))))
(br 211
(br 29
(k 8 13 0x9e7d1d49e19a7dd6da1a2e54a8a348d8ea8334cf8765787fccc4c13c3fece1ff789f4f3b0969e6d758dc9e4c9f02f0137a50e3d6730fc0c989c4bcdccd4c1dcf89c6902dc81b9597837a12ca7999e84e5787ab6ae26847ef11e865b572f08a22adabb59f8bff5784ee2139b99803e47d5e0bcffa6b5b0dab8013f12cbfbc5a13fe364eea5288a13af3bc5a6f5b0dc2936a38db48710bd147d5e3a9b45f4a19baca6269b4712f455b830b)
(br 16
(k 7 12 0xa5dcfa3a868969e078a44fa7829698e805dedc01078a42847402ee5e1ff130025f2606eee0bc05be941b9f801372f2799a981f474f8fa1f2705eee3f34816e41d258ec2f3714999e8ee3783407868ec691a03e3434573f4d1dca44691a2f90d0420157139fba81587fc1f63a1939bc00cc8450ff88ab6d6ae3496a780feb7cfc2f90af8231e0c6163ab8e83a4b8f8d2f0b)
(k 8 14 0x3aa35dc8d0d034969e03a1b1a2912d3c2b0cc8e825e1991c2e8b9e4a91d3e1391c0f8e2193b2dbbcfdb834a79de7d2a1ff09d3e3553c1a679e2603a012f410bcea017712daa75134d3de1380a7c9837a506e9e66a606c9c3b07d6e7c1f1d86d1c9f6ca54ccf47725cee35868ee07868ec68ee5219fab0603e343446ab9fa688d0be434df3f750cc5737a18deb646b54332b0ff8d25a9e37827cefa09062f911e1a7510c831dc70971ebe70a0d326b578d2f0b)))
(br 29
(br 224
(br 91
(k 5 7 0x2686941069487e690a4291b8099a780a239f80be51d0456665e1b8635e3b75)
(k 8 13 0x3d8177d591d61b22dca94c30ebe8e64f3e8ea4f01c0380a2b686b0f18369f198363aa0cd2679fb72945d2cb39d50652b495e71330ff898ca131943a0e1f904064c1f0f6372fa5071372f032af389b9f99a98a5f70d891131904c3691a915e2f804640e038ad297215131fe807a51a46fcc4783e41f0dd583e320bc02de17234dc543597814035e620049a2f54f0906565102f475d0d450540eb59f85f06008281a2f33710b))
(k 8 12 0xd51eca42e3e80a3886c8ada1a1f9f49f007ac34578c1c474d3565292236710759c1c2f01930191febce9434f98d95e005bc6e17153120cbe0120c2333c7711c41b21074213897af9060e82ab8156b2bd4b06690bc1405142c3795836962bc334a6e1f8f65ee2a62c4520e2ce3a5f560daf8522f114ca0aae1c436671d0cce21b2294809e81e3090db40ebb886d25210c925a5f37c2f90dfe6b8d1d2f01c3a2919d06696f0113))
(k 7 13 0xca10c34eb1e3b82fc97f78ee1597ba8347426834744d779d594758f0710c5a17834744c7d2789eea38474bc290178c4d874868a0290cc4e216349e86e38190385e0d451d25c9aca0f4cd72578862f1b0b8f571d4522097af8df3f378ea05948681ff2957233a1168526f434f02e6f148ff4aa1d2f01))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch261 : ClosedState 0 238 (0x31000c002000000000000000000000000, 0x2020c7690000000000000000000000000000) :=
(br 140
(k 8 13 0x16f040c1f108761df58434a0387242620fd1109e06019323a5e1e19c7c420b6d65e20a688d2f0503a321c0a0297cb80ffbc7fe32b0c0603f514e2f6bb5b1c40601a1c7f60e80c3f3563a89ac14f00d825e721d49b0e65018a6309976c17a5d78ea629043f2e23a0e360f81bb5db48884bb710171ff97eddebb138fecc53689e821f91d4da23a94bc272d695769f520d65600c9fe825e0e4d7711b0c4840e034f7b01)
(br 105
(k 7 11 0x1761b0716a0b3f378f8071b09a2f1b570574f0326a5c5e3e96004fc008f97af82d65dcc22ee07e5c36116f0221b03086da35a8f7c04fc11d6c1c3e1edc694479c8077b710640c6cbc140700e7f76a506e0e6af3c2c2b8e20217ae11e867223c3fb4301990cc710b071b31)
(br 154
(k 8 13 0x335b0d8cf79002df4a1c84fb6363e00fe75d83e4835d8cad932db03f2178ffc1c6c1b2d94607e4c2360e3e264d6520cd3c321b4d574b39cfa0103ed65e178345b0fa09483e0fb891ebb5b00694757c2ec862c28d141ebc6512e0f0b4508817db2ed16c400f9f7e77b033ee164bdd83ad85b2112eb64880b8d2857a8d6c72b7db22839db1128c1c6c14198c891e71ec3fe06d973ebc3e1769e0f922c2e3248cb83ea45596f6de6a9067161719113b)
(br 77
(k 7 10 0xf8e358e30e8a3a195c436c706ce23e09e0e1a01c371c752c0ded9941b1916c360e25dac3586b0b88361fc8034623fdd0c9765002e203d6c843ed68a0a0c20eb610a28074bdec1e7fd715f10e0a269770e26c7abc84bb198675eae1d6acc100a78ca4325a68d80a47a1916af210869a0e50eac6d144381c1445b886632af57c731)
(k 7 10 0x407eabd3443ab1b310024fd0843ed61d052ec17210faf83e2d87c360a5f0360a548e87ec427906740b8c932e2fa3145fa0e97d043422760081a67438e90e0440e1a3a963e801710c8020e1a0a09b86ae1ccd80d191d3b03e07c3478221a015fe361)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch266 : ClosedState 0 238 (0x811000c002000000000000000000000000, 0x2022c7690000000000000000000000000000) :=
(br 157
(br 105
(k 5 7 0xa8b6099c45453b8a446c2c25675bc370c44ff0b3fbb1c41b058aebb8b3733)
(br 77
(k 7 11 0x176356d46e0e9b5c52236174557603ba02984190146c74a33546d769a3a9460a0256148af901f38e6df70bcdac26e94eaf90171c75ec018ca0d07c0d248a0f9006016d16d4b8ee278869d5595d08c62df529b94abb6eb64016d214f)
(br 140
(k 5 9 0x6269944dc3018b53d89f6c746c4d019180b2e208fc372f0bbaa374f01)
(k 8 13 0x827d25cd29e4689a016d278680143a1a1fbdb2ec1f25d014ec1b7121cae25e1d822680828bb1914bb63643808ef18a87107de44d0e8146d1f6308363aee29464a5232752a37ee0e934434fbb28c391f0101f2528c83ea5231ec0fda96546c7b1e54a32a30140fc87fe3a36ee518cd4a1f011bcda0e90d3eef9c33076b3e611805c4009853c3b4a0f9c4766f9054a3d87ef6c6c6dbbb70310c068703a2a019d8c8f64382f279381bb89f77465298276465a81d7b0fd84f222540cec6c13ea81fe6f0113))))
(br 149
(k 8 13 0x6d2cae2308c191bce50cb40d0526119ab0988aae066841497e44b0d26a7a5ce61c1b03b3d0dd587ab627d9db624b5898c8e8ea3a85ad7ca168c2963a8196b4fd5378a5dd2e1183d4b4f4d6505c2d05fe77196f05c172f1565b4b4f6136c8a6a9bc4c27b79ca186da7a5846098c9d85d341876c6c671accf566d876d626323a064371a2099819eb04f46261b77290300d314f06457db28e9b63117000c1fd9cf3b58744c163d2a472a65e1888c3d654f6f01)
(br 161
(br 101
(k 4 7 0xb61c61a2b05a3169d622dd80a213101)
(br 77
(k 6 9 0xd29e0293203ec57c3d7313707286010044c4abd88a1979dac6d0fc8782b78d2638294865a92283607d48874531c5fa0fd710ba715b0150e2eb58082671c7191d)
(k 8 12 0x1d1dbe8772603ded4f4a3d89c764f9ec4e620ef6c4d3107f8f26d8d8db39130724e7b31b599007ecf63297056f00cb586829492643ab867869482857711d06472760fd07613db228361331990a56f148287e051d14a7dc76e81e135da95b4eea6541bc044f39a50349e27bb819374ab7dd86e7d1a4621a158045a73a343dbc719ba7cf869a70756469a906eb2320ea285237317b5d)))
(k 8 13 0x464fd487e6f950876fbb5d0626e4b06d763a00aedbc2c570b40c95559348e64930feeca7a503cec1b1be94932707a0c899d87f4b53b25d8133b9f097263683fc93d92704c9309c58c236bb04ceed664099d8b600d48061329f9d28de0d27ddae807f7653c6d6c87813fc3fcc8a1912cc6ec7129c690fa90cd28727112cc432065a4653937d8c3321c524524bd709b323934d48d81fd1e8034993fc3c4bd70cbaee20ea2896228e8cad8586267a2802c2118184601931721))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch275 : ClosedState 0 238 (0x11000c002000000000000000000000000, 0x20a2c7690000000000000000000000000000) :=
(br 139
(br 147
(k 8 12 0x1249611c6b25b3cc819c13b61c24b580d7938924b14dd9080260864bba38b0cc4ece0c89b467b80d7838455d0888bd719d74649b21926ac71248530e3c8ded6035e558029e4d07b90994f0128c5301005720ff070d24f035b50cc134828bc0fec2c06b693e1cf7b9016f1ee1fd469320fec1a229e522a2195c295f00d4543268a61c35ab83239432d05f6149cc7f60ded7da990fc86b33bbae88e114f94732330d011f)
(br 153
(br 105
(k 5 9 0x6f0b0924b0b1b04d65571c97c1ca4808f8ea2f1c892034a1b9bc374fbb)
(k 8 12 0x27a2dbcb9528389a2e32a1c2f26e0a583e14936bcaf559bec0b8b07c4f0b1b07c6fb07c60a585c596a0b1bd73d15e0a6e57473148f9e8860f8035ed68b0578d6b268b85a28016d178d2520bc52be248a4079c14f3d5843439c982ae5f0a48f43ab0876f0b4b8de1714dc90e5fa36b8d0392bb5b4994349c95f04298706e9229014f017163b0ba68a827b59c8359c97af89b0e1a6ac4b01faed6b39c11ac2e268387b6b730193))
(br 144
(k 7 15 0x1e4043d1e400d2b7a98c8869306d4e64a30d807ca6973ef8e00a8c73659306d4c1c1485e2e148022e07f70fe8d21cc7872990585c1b07f708aba176b8d1a4996b9e63c790100ff8b17e64224557f828d3f70e1a9705186f69c97d8ed21d85cdf1e06fc6de518680fb8722f8f2030e2290f1679576b9522c0b071d86380714345d343702c01a56f5315)
(k 8 12 0x15570d82e3e0aa4c1c0a43464291f057d7194c88bd7070e42f678692c7c2c15f675cba05976ac0c8527945571345e72ab1563fb1cf5c047cf40b52aec360e41b87e4046e640e05ee66f391bcf42f4b1f530a4de0585c0ee222d5c024ce7916992646c2c3f17a99b81fc72acf2d75707c04f4d74c84c9dbae398e6b61ab91e0e6186f1f56256e49f5d1b8c529cf010d1e4c330fb41fdc5eb98676a64047c294c8d8a58f3b391543))))
(br 143
(br 153
(k 8 14 0xbb528721e0e9a472572f8c82208b4f98a519072ec1e238dfe27f40afa1f1911dd61b08f9e784f392941f52f31522dd60227352070fd8ce1a4e469ab1903f883e07c0fd6ce088784f3903d28ff4a52399e6783febc695d0b81c5b5da9447cc0c6d85e971103e0807615f023da038462c0c1ccd6720a571858207ffa90f0cb5cd85a08a7c640da44c9b018c14f3925c390bc9c6ea46906ebc2e0188f981e4c8b036ce2707da88ed904e0fa9b5af01e199f5d36c9f191f3d)
(br 161
(k 8 12 0x60c981f5ac65a46dcc81c693ad4e0cd89a461485a458cb0af81e2312f8e1cb59684bc892bb6724b83e087203c592a0f5b03e963ced6d956d635bb48bc7830b4e40d0c170f8ca6923ccbcec2609948f0193f4270787fdc0fcb8ba1e0f8cb5c685b8f01913110d88da4390380f90cad81ca91e0332a6828529e41eb61308c951b07afed807cd284c41ca89c6c2f84df54a5b0fa90076e4993f992a0f9687502ca9192a36e2022d62604c44135d8b04c7ceb4597613115b191d)
(k 7 11 0x673d261e87a2af6c0d0c01968f2cf156ce790331c32b3d58aec7793d191d006220b56ddb4397045ed9ca18c2060e985c4b448f8a64a11653e7c591843a826630806d6199ac7444644c7c0bc8c0f9030f70fd8c11cfbef8360d83e5cc0c14265167ffc130c33d4e080c8c30aa70c392ad16c20604fef538236305a64da2d8694034b191307)))
(br 147
(br 157
(k 7 11 0x10e28e1ca42497e99461153c578cfb81a18da291a5d48d55806e65e258972e690826f0fc9b4671ee1ff47dc681a7e08da369ffd723a8069e0197d190e17818d82f0fc852f6085a434658478835cc01a92db2a4ac8ae4835df70e42f27d490e694186b0808ce06833979e6bc0c8c0ae1806c23aa0f046c19ebd040383011d)
(k 8 12 0xa062780b7d78455d1bc0b4aeb844643581872028723ec009f8ffc8701bcc3214875159ebee439438d7396919d16060cee6220048c8b03aff31b35e124df634d78589622324d98441979a70461030a61c731480d490854918e872118e76c069180273e600876a4c12540465bcaf0342cba522a4b82a020d8c24d80a0873670a9bc440e8886c4fb780c8d4833b98882346970e4de01c18ded9060db7a286120c4f6f43032bc429101191f))
(br 144
(k 7 10 0x7201b880600d1e016f5300fcb79e54c6c6401074de1639802dea63e018c29315e17e711e2c0d6c359cc0c650a5a5843f37a99c908ba38abcbaf200654398d0071a950b25400cabc91e012540c3f3ce2d8e401923c3be02a6de0e402de2f1a486b70d2931c0788c2cba115b1f4ee4e868bd7c32f995e5d4501f2f7a9011d15)
(k 7 13 0x601a9663836c74b0b0043c8da588c0c1e41fa6777018654f0129c2300b397c9838360d8c202be3e03f2752f0082f2fc85f29136ce206c1cdc0d299d5f151d02f38c347584a603818da1a704031d0d2e634822ce0e029e00ece025e0e872d201759321)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch287 : ClosedState 0 238 (0x211000c040002000000000000000000000, 0xc7690002000000000000000000000000) :=
(br 136
(k 7 10 0xb64210cd8b6211ac4cc389572d0260e2d85ec2421d84e6c4da279489c317abe084a1356c84619dcec3f12ca1a86b578901976adb590c380fec1f944f2a784203e98a5dc3f0af86565e0be5aae301d8e572b0d1d)
(br 82
(k 7 9 0x5700a1c3a1284c29052bf68c0bf6aeda2b017560c284bf6da17ee7c5b85f25616c66e90e1dd50bfb1d0773cadf41db4842258f23c8f610771ed6ae108aa3e138715425170106fd2fed8512250503f92d0b81ecfc31de3)
(br 100
(k 7 10 0x77d1a7804cbf3469ec3dd03ac37de50249e02beb4819008e851948087d2fc88ad63ee18edb8d31d075ac0a68cbf202008a70e245538cdcbb298f7702c1d075acd22b8770df487284745b8b712027fb04c4a1dc37763)
(br 91
(k 6 8 0x143121619b8c332958e8370aa7c9415328e8d69f893b0cc27958588f23e6c8901bf9f29)
(br 73
(k 7 11 0x15c46b215db74494190faa369071199414cd19b440099414e4d11fec484fb3acbac1e01432a3e2c95b744b707dd9a86105065ab354d88f195737c1c94c7057cd563a31986fa03f5941783d9fe079cb5c49d87d892241f637c422a16bb0cadae33e998190a81c946b02fbdf398909a0fb211731)
(br 64
(k 7 12 0x559b0a4043a4d804c334bbed5f609875fc34b0d5cc30edae6c6b618e8d209e180c48ae3b0e86a0b1e41986fa632304b8612c780f189284e6c4660a3c143ee18e9c663014fc81f1d8d6a3139b06b3b8909ab877ddb8170189194c71e0a722b84c0a0294857008289a422e0f8ec0a5755ed)
(k 7 11 0x292fcfc7f1543fa0845d4c550840a2e9a1d9ca4f939595c67d02ca1d11f43b0fb563896d27c9f07daac550b5d862bb528394a3b13355c6729f9121345c840a9ac864c328b82852260981fc9af94d265893b6d3904c421b49477849b4845c19cd45c31155502736153bedf1)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch294 : ClosedState 0 238 (0x11000c040002000000000000000000000, 0x20c7690002000000000000000000000000) :=
(br 141
(br 55
(k 8 14 0x1df583c62a5f32941c7303c37560693c2feb6f9836a5073cc0e2bc6114040107930cd3e273d0c4198cac82ff1ba7c7b4f93ec17facf993e00aa885cc3518a8c9f0bee8cb260ec64ceac17138cc3fdd2838483f988ba954cab06d3b17f8773e3248832762a530bfa2798c5fe4e26138f4621b5782a0a86c1f2afb5024ee6d9116f560daae487ac909c6c07a51cc2e6242648ab355484e0e36478928f8b0d98f5e6f9b42f91531370b)
(br 185
(br 91
(k 6 9 0xac2cd1f31366ed1ab0bc52090dcac7f18d441203ec3185da95c7fd3f6158d28f04fd4301bf05ff9585b197f4178be4775113ee6122d45fbbf02d8ca45fa509126e9f59)
(br 82
(k 6 7 0x31689a2266a8ac17fb6df8966315858566eb567c240110814370f03f62fe8eb3707ec5fe596de3)
(br 136
(k 6 11 0x5bb68294f0865709e0b685305b6e1f297e36b5b0d8c2b9360bfa16af8215c2ca6cada9a498271b188584ddc09db84ed1530fcb76d0b2f)
(k 8 12 0x64998b50b0f27f81727f4c54a2442c3c1f6298242d81c14b501bf0fe817d62d42d6468f98c4b7932982f91f817fb7cdf23197f5b40f2c9585817f83fa57eb2a0cd51a5b50c6d63bf01c3260a3cc46334a3d3f21a8c7b4690fec317f006247fa07ec1fda9e302c0f2ccf8013fdf1849b868a78c6fa143a22a1377b700203fd8452efc62798c72a798edc758bfcb25650bb859ba6f8cbaa2c93e429e3770951))))
(br 159
(k 8 15 0x212994aaa9f0a4133b2a82ea502426760a4762ff151edd64209cf95417531fe958290b91e76325523c621bf5a28a2a5f824630b210d1cc210c9d8599f293d07629190ec9f291516ef69f18c2c8448b440555442bb58b613c30845f8265124c2be9619b440cc659feb23f8cdcc548d854e33180862618c83752ae578571c2c6395f34cd17c2c6c760cb0c6b6530d7c57cc3b33839e6058385ff29d49a20f1e869df2f8133e6b59195b37)
(br 198
(k 7 12 0x1b46926df8dac63687e17f5b42ca62bf4c77e3498c6129bbf19b8c332b68dac63697a580b6317c16930644ddd44134c68a34e3df817f8ca7c63271305cb51f53052d22bedbe9a14bb80ff87bacf659630b2b076ee3ba88c65200463494fd8165fd2c959e85609c4c7baa2fc16960ac2d8c5f22780bfcb2c2da2f9e30d)
(k 8 13 0xf695319aa3f71824dc14bb8fd2c2794824f469186fac60291e52eea26a8240f02f1868ae178a474296b26c6b4901084170f148bd84ac091482f7f1fa586a2982526ce01d56fe366e2ac1f6590cc1c9f138984f91083c52df0b2b0273e07edeac3d0482c64aa215118c13d502cac430903f8c34e5268fc297717852093d18c31808140929775104f9f13898f4a6090ae1e290b2b0621d96c64f4a61a96cdf1b0b02c24dc6a8acf4318be42c0fe338c24361f27ff)))))
(br 129
(br 140
(k 6 10 0xfc65609458c698ea1c5112db594138ed9f607546d4dfe1be45fd04842a2d6ee0e57cbc9a3f94b520dbc4a3161086f04195b4e4670d9b9440fe4a942131a9b501)
(br 136
(k 6 8 0x30ddc1a1a8421f0da2e786137f8228fb2a6df81e07d140f4a1a90e1d451b06cd757310b14b12312947c2f1b53)
(br 142
(k 7 13 0x1cc35c903fac93747f212084acbf7897ecf2ba902c01bf391f5c61a51450e56da97881272b69b8a50cfa9dd31e483f4b2563ba88fa02e6ab21dd280393c61ac207f40f1893f40fe887ed288a507e85fb524fd255121d87fee94a3e529852a768043fada1f4374454315282be23732462a52b53)
(k 7 9 0xcac22d8acd835e3064541932848e81b651143bc735085822a0e46c358082a72430e1994c60be8f70e2a22443160fe4ca36137040221150b57310c2870b65f96577074bc0738c74340a8c46b06a302a5377658f0bfc706d15cc328a9147471995dcc60d6128d0665530105))))
(br 125
(k 8 11 0x52730363216c558e6a3a1147c6a0d42e241a9e8e83561304ca15dae1d14852c0a8d8c20c8a9a8c2308e83ee642be0656c8a1cd14840c914a43a364489a2e30803125245b98155f00b1cb63a6a2f9cc5b44e383221450b7eebb0db084ddf074c2be26a28a838288626e248f0507f23a03a184803ceafe4a903c5aac420841fa078bfcb232c201f2ab1d2ad0c19213d3b06a520bf04020e228921d352d0cf2b6339af89f138fa1f9da93b13)
(br 149
(br 139
(k 6 11 0xe5942d0561c4c6b31c730e26b2801f296163d29d08570d0c434d8d613134e61c871caf873771dc07eb1b593594840132b2763491576a0e5ab985c210a81539272901)
(k 7 11 0x1da9050b3b084c64273520c010a5843a0e8993d4af81714d483a290b8c8d4b41d1cc322d6741d15071313a19671160c070e8aaf986328a621b507e8e3612983a26ce0ec1a5d28a961084c3364303da98934c1939130a90d4fd9daa92fc86303f6a70c108cb5b0af9ca11b18aba924c7a0fd192c232eeca092614d87aca0fda9054261bfd866b3d191d3b))
(br 105
(k 7 10 0x17c0388a5b175f499083a07132a4134b0a96e892105c96334a39aec210973221a51cc6e4b1b0a8580e6305e42964e02cdc21814dc5437070ac0587f4de641b848b5ebbf0b505c7f882b2f05673ca0fb6d211731)
(k 8 12 0x10614896299b41896376d4f24c6d4fd83eafed84bfa344dac21d142d29e2ff3b02c059f4a57c629324cef240de657d260ac8f090ad848abe54c990864afa4c1c9321a52744e0ff6ac0f139a85961191da52d48bf17f9c60907e8cb0a4c8406586fc129307176895b07512fe34c98a9d86e270c80932513266f321b86b37432681cdad08166fd00feeba67cd766eb1c4ff09fe07db683f4de2454729ca2ff5089a6e1602ffe50be42d140b268a81200b24014d6d93213117))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch311 : ClosedState 0 238 (0x11000c040080000000000000000000000, 0xc7690002002000000000000000000000) :=
(br 125
(br 141
(k 7 13 0x13e0eeac3b1305db9e66e138be013701d25db8594c4e197ccb66f3fd2fe8628eb889625dba28ae30a3d7c032224805a43fe8e7aec300715953f60e21621b72989cd111401dbc59f1c46a01178ca426e0fd16daa03fc8e3a068bd2c9f730e60ea2fccd479af8046c571a81442b66e2fd12a228e292176e6291d4cd10747673c59f0145eb13759)
(k 8 11 0x2fb0c29b18dde49204b14744b248848a028757c531a67437c9a4dc4e1fb1b04c0a2c5952202b48d9623c828ca9127d6474645f6180af2490beb291328e80958651d02db2bb834852c65349d81d0745fa25a2db83245592347726832d63147406dd96c53c2db8864ca4b2f814490e898eb9f05feaf9d3b0f035a49ad882fd12ce68a69210d263793996e92262d84c351be45fa36dc44eed9a8f2b119590ad8a09911d2d))
(br 133
(br 65
(k 6 11 0x14828ae053147522650ec8f050ed08c9867907ca46b328e83a29a103e52328e9580876210044c911d2d05b17e81faca02ca476d223a256494318dde4af0a8e879953b23)
(k 7 12 0xae23098460a4d854943ca3ed46021b8761f9d2981a62d6c19bb37284273a5da9b7f43f60a684d11983a893b9d03e3aa60d495120df2ca59118e9b83f4155081d150a43b42160e83a2ad119896290b26501164b4747c773a12c4c4b1f2ec2b808b47c754c2c8c40169352c44aae0df2ca5dac8e9bb58a622cdc1f2da9e8823189bdd82d07fbac0f8ed889e0f07d94d2318b0b21))
(br 141
(br 89
(k 7 12 0x2c0bf31a2c63714d5852260d48a1600898c6291bd5bcc7d09a9e775fb292c37c83e56c71ff4fd8eeeb2acdc46a492c52165fd0190d278621b0a5159ff421f8aec78d0b0a46fe611a9e31d0d883c4f18c34a6ac5fa235dc6cc6b0d8ca9086dc74d91dedd2c318693ca4108a41f66e0fd)
(br 77
(k 8 12 0x311a9155c2d193bc45570b44b17e8cad8472f12c8f6211c6c3e52489a3de2d36c1f4491ea6d62c2b8bf466841f316bda33e3647f60bf51c2d0c48aae3e548c41591ea684508b53f62b8b45fabfd1b08b6e0d6dc1fa0c88fb225db8bf56c841887f6236c51c675e4781fa2c9ae1fc8bf55c192d5b2241e458ae8fab311b3716e0fd2c8320ff003b60bf4b23238915b60c85b8b62a28e803876ec60076c591908a036e520c62c719f588e2311b3715)
(k 5 8 0x16aee3e8e0ff26e2d5dc7e7c660b2eec51d2598c2c8ff2a1672847f95b37d1)))
(k 7 11 0x310c43ba9b50099a916bec48b0934fabaf31d903622d7a0ec44b310b0c65a03a16132b1568a9e688640d45a1b12ac267604b14c3a7868abb11084d8c15b18a404c47c139082d631f16b5217633b213dad7865a90ac647ec409c842b521cd0c42168989273011f3153))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch319 : ClosedState 0 238 (0x11000c040000000000000000000000000, 0xc7690002082000000000000000000000) :=
(br 103
(br 89
(k 7 10 0x239583d8932073103f612ddcb4b104cb43a5880958f80a24d460ef63d80a56020f5517c07849d876350e46c145303c2ec734bf2fcda0ba902c0be7711dd2ce35f9267d7b24ddc8d284fc47090bf10f6126d285dc31db81ce5c70c852d216565f80e7309499920f0b3725)
(br 105
(k 7 12 0x1284aee1687701250902d12ac84a6fa27b00297d5785ec2a895ecdc24d13db681c9c7444337e5c514b3a371554a2a9dc95ecacbc3af371439375c40732c3e0712a3802abc24bd115d1ecd02507f958e84f90ac74010747095cc254b0b3f)
(br 125
(k 7 10 0xbf730dd9e68e5978e534ca825b73ada20a8dd0859f82f8978c5f128a9b81db12f8141d5083a32148a8dc942df419095542aa8ca852150a24a2f8edb85870979ccfa4a2b04bbe17afbd85f7ddd3709)
(k 8 12 0x2ff2b0aca4e76e9b8155b949c66ea212318a42ba108e15b1c19ec6422cad8c522a1896c7b1b37cdd6d15377d12c32238369742008a9f9423773007fe8848fc05544240078474967e01f5619570a26195b18a455f42c078542c9f1f18c97a208c4c231da50ac3e95918b415be879dcee58e63e8257d3b07612b1d13703e07a52c5420fd100f4a01c14995f151dbdce89365978990f7d9f55))))
(br 79
(br 133
(k 7 10 0x1546e37404173742c3c24348293c1d72934d20d2338417690694605fb4213765dd013f16216a9e885a239f107ba230543c4b2d0b2f0d20a4fa782a874542c2e1e0981c171b97fc174fed83a42028c3c71d15237d)
(br 129
(k 8 14 0xaf0f80786e3c020a3dd84a6be1ecbc9a5180c9ed87b07804144d9317e82a4b004140f00afa4d94d909c7c0f170beb10112c6c5f2587859a838808e83a960e86c1b019303c391b20cca020a35d32a90b808161ebe8a04b0b4997926faf617dec5f2ba303a5305114a6be28ccb6a7193010741d4b074020a34c74ca01931b0715e1676a7843c685878d613b182a9365010dc3729ccb64bb9524ca60e1f46543804fc9fe194fc6537f70b1b31)
(k 8 11 0x16389144c1305af8394515236e3267982c451303d8813ee64162a16847d94f131ac6900a7c99892616b89420b07342134513c1ec4279aec4862124c0415808b44cc47c2108a420596c54008e9341ec403c26644e1142c011cd142401932107e462d016121e2a622e09c1f5f711767e0e0bc7c0b0b855c47b0df440d858368e37dde03a27e4681338a7b45249c1ec4bb0b87c05a6e36165e00e36170047d1cdd1189636167e05c842d278ae642d008f8014f07273153)))
(br 88
(br 133
(k 8 11 0x1af740447760b7dd37042a638404466e8f77d60288423278392c508c8e8050e80aa85807d9db342c8e92caa16a504c2cb395c7d9a3b1642bf1a5479d11caa329b8ae4a9341425f283474551b80d081a6f843ba6e4612caa162a92d4c8d004d3be70d08ca0115daf74dc97441f029941d6b112ae050e8f10b0680a29989b80d080a1d5183a11ec4dd3a025614e7421085428a1614c84dc8c005b6dcb2188058f00f7862ae16285bbe20be3c3101533446201e3c670147b1372517)
(br 139
(br 101
(k 7 11 0x2983ecdcb2108142c0a976a66e1b8842e8421c24c915f110e1332457b19043e78f178348c3d815710bb71ec0adb81c71190bf12c91e096388bf1588a91ea66e4a10e1270c9bd853d90642b6e2a8e2321510f88582a937bac4950543fb320568415dd533701)
(k 7 9 0x5b8dc0d8f1191944bc31b1acca037616aa759deb501bb5990041eecdc2b258e31b11c5777b2066ec0caa8af88dde30d7c261f18a8e3709584301ddbb370b5308e0e3b258aa4bd90564be500e56d222825470941fe261a1fb01c532100554552592f8815253727))
(br 73
(br 157
(k 7 11 0x742a022e1642cddd1066ecbb4753b11d84da30d8530506ce32602aa0d2560a0a8be0553190be05531bcd0022e271162e5193849e227688a8a3019322cb6588a86c2c2c91c5c710d85877eeb3e41fbd15325)
(k 7 12 0x193210462f623b0d2379a0bf44980b29655417e2ecdc50919a2e27150064cb10db342c2c8b8ef3fcb7744590b53250ec57250b64a69118aab1334942f5c09c24164b8e02d545fcd3acb20ff31add5087f96eefe8928a805cd0155408eec2d9b62238dd5917059be0fda84cd2beee892a98c83b006c45caa0c93c379a3488b66e385805c709c7f212932535))
(k 8 11 0x9d09421cd05436aa160971cf213f344a4fd2711d921f0b84b272504b8e4509e680d0b5516ee62284f34a558b245c050989f620d929380093a284e12933254a712ed1493228d85aa87375e685c6d11d3c9cb10d95e26c909caae216a60fb24e8aa251702a2e66ce87b9d24c5c49808942d5412e8825550b0474a0c52fb7d105928ba9b8803fc94aa1624d567493094545c12b88a313e5c616564b530759))))
(br 82
(br 133
(k 8 12 0x2d8a0045a6e4ee28b33e6e8b42c5c02874941d232dd8a023196e89780a02c38b23a0aed21d9d2b08dd11d252348df41b9671425c6b1447f0817b72cf1848582c8e9d99b3a315645c46ab85be8a127d8aa21d91b82e37230dda403f784fa0ea1d2edf443cb72a8961712c2eabb720d542c16a585c12acaacf83a130745f9e53483a46294ac1fb2783ce84a0040187e83f46911cf9af74469b45fee34f0620fd0ece3576b0f04ad238635c6b2128aed6621fb3733)
(br 139
(k 7 11 0x6e0543c06eecafc64b419985aa80207ec7cbf2dc6e164a1a86cd905908863e2dc2c9514b719e564f0025600a7db83f63e3d83f6ef102d0e168fa2f64844c1f059ed9e07812e37b370044225f115271427b73138e627c72dc6e62a28aa469be3858aa38c3cdc0fda280fd938ae87550d7326f8e1202c21bfa1deedc0b02cbc4e7d371517)
(br 73
(k 8 12 0x1db08762e048573405f282ab2aa79b94d22d9ca23f317f912334ce15b7f32d8bf43eb8c545b0b04ac9280ad88ec5c5f1de69ca05acaa80789edc557e628482fd00a1d17ef291e0123349642c95c4b1132153b0840f15b1170b3320d85aa81200814be2d15cd09c69bf2dcd261638582e2d8bf446692c84929a811d88b8661b014be02aa638be2b9a1384e13f1b08471711c9c24271534466270b2507)
(k 7 11 0x27251ccc7228d2071327cd2fcc509058b83189d89a2c91f043622e108120b0993928e534898e60993a2e696e05f2aa8b1171cf3473550be260daa8f634514438990a7d881b7168929383ec96e02edd3e09cee682509456dc5c9d0b896052f8942d540967c16aa4e93ae79a12afc16151735073010ce6816aa095847d15170759))))
(k 7 11 0x2dac8e76e9b84b44b71bb9807376889ee6274c30b5924c166efa05616378f3b8620212aa00f3ab23713ab237091640937d106e6ae79a34b957e04cb5dc0b5af94d29e03c5b1e05947ba0216bb816d2120d25634a7ce802a1c3bca699d16fca161efa5f85fd180ee82d00dbbb9a44f0df37257d03b957d0fe5d1cb)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch337 : ClosedState 0 238 (0x11000c800000000000000000000000000, 0xc7690042000000000000000000000000) :=
(br 133
(br 91
(k 8 11 0x230193b030555c4f009a801090dd348ec4110644f8ba10566f4d1482223099f134630153130026a710042d9f0d6862c2338a98021a91d580233918a8c5670249e6687191d0345309044150dc2232dfd0fd8127705435ac2e98d1ade119ba02123c8231608e545423088c86cf8289e2c4648e27d3b284693d1cdca6821352426a9bc86a671d2322c9229310b550b393fc29311121)
(br 93
(br 82
(k 8 13 0x4518e792a1fb33fc4232c426d23100e0a1d45d9254440a71564f1088bfc541a8e8da291304762008986117da8c876b0512cd63a320a40b170518c7456dc0088ec4694a8226961268b6150cb58280f16ac88c223a6e0d4ae23b111c2bb708887454c96c3f614d588eb708c58524d18c04644c11118e85200a5c991a96c462c971189ff111504d00a7fcf22a319368c2b6b19059f08c9f0a4dcc49f1100e5602c58a4571db721)
(k 7 10 0xc6438034aee31863012b0f7ba6abb819066abb9b848d5f1004ac6e9e07762130ec4213c10dc053e5c10818240a1d00b8e029ca683a0e85c73958a61ddd37090dd47536d1428e6f16c0a31374d0b6a147023475b374f013f))
(br 95
(k 6 10 0x6d2791a14c05b45316cdd3cfc023209b878ec6807829bb681d374f0d03a22558d514a0ca8ab130e88db8004444ca441068ecf800a08ea98030b2883b03410c4019f0d5509)
(br 99
(k 7 8 0x144821a45fe5500a1d8db70d01feeb0548b35b13700501a72dc822ad3805b715564342c2ccc8461d8707457e93c04d4a770829b848036acd47419130ce56478362c090dd3ed48431b781ff18c5c63c50d0511)
(k 7 10 0x6a16a9a6a04c1908743184807074d432c61a0a468116b0d7ce6ea980b681d7b0740c7b0d1ced608d59ba3a374dc22a602127e027c8085a78550b0067c0c86a021637070027e8712a1d7b1bad6020b6e0163c0aa8cd6160262120053c521ac240fc8353c8421c02c61fd22c43b18c88a5b1595050344b771dc4ff631d1151)))))
(br 129
(k 7 11 0x78fc0f254166609ee6375942544208487b89b81e05c247f261f89c0f210d8289f0107af81e078e84e07848dd013f930a2020f5f03697510045c375ce165b8b848782b8d382f8142544b513c965f034144f933733070042d664dc46d38b8022c90f1a1a161e730124f0b07b0901173f01a1e1fa99389f2c8de64370702654af2bfc56e1f834434f370b3331)
(br 125
(br 91
(k 7 10 0x2fe2a1c7419050192d02212be3a06474118b0535079091c411350c8eaf92c2308829083a11844246308f3a9e1aa7424b423085168a0a2611c8423a9023871302a29aeb705fcced7b6c07c9080101f23fd9d8b4735023871d0568b01350742b6f0519b1)
(k 7 11 0x34d54e58823070a66e320a7e01a120a015148430f189b7e18c1a0a126a2202212be17c444c210c8126a0047ba3090702c27c848120b6311055109d2f814269c5f0288426221e028476212d142622064fcb70d13a117136e2a4f9136e321ab2284649e2302a461a973701496bf17c244bb711355d))
(br 105
(k 8 10 0x2127006122e2201c32095f0020e0a7e03745c14fc64dc10d48422e234a08d7411c32b208d1c2319373f070841588dbc9e1b93e546f0483a9eba327b621e80a22008cc775d16a427a9e0ba9c5a9dd7400486d45c4415109e848121a6341b6d1a53d0c154c82e3207051bce6218852c0e9a379cc21a7a483215821dd3709043bada2e177c44f06f04d26e7119409a32b07013f31)
(br 101
(br 139
(k 7 11 0x44e0475c640881aa70884cf8124e4998631f9e3c218171c349a359340424de6426888220069c732688cf89908b5934dc24012682216478870d6b2687e02128a2687e03264238e8d0e0b1386336c481a9a22005b4fc2102b0ce78f00a0285c78630511a9fb43045ae1c349a10ea30d384dc14893f010915)
(k 7 13 0x27710c80d6a303dd095f00309192282a4c441d1486e908884803424062242068fc54141088c983711e2242125a6a2f8e20a0644484024057c01931183d280999009379971019079bcc9a81c2d8a80d610af188629bf4997e01c3207ba1a81c32c65283b8a1a12227609c1e6e0c35639009b9085b8081a1e6e2a2e89db2374ba0e9f89c0409233707b1))
(br 93
(br 157
(k 7 12 0x189b8b10ed63ba6e4622592021d802629a56349b4588c4dc25ec2b09fc43100c03626e9e5886d048a407741374cc201828c8524d324168c3120f1592025616427d911cdec401314f0d01430805b40a1a27565b2589ba7cb84e9266f12955bd292a4e886240d04db85261028c9d83221d461293371080a01153111)
(k 6 10 0x76588611c806c4d4dc0ca2d940e93d1c35c69849e2d8e8cd89e82952713520183cd40998714b63276220ac2209279ea5c01269f8499f1b88601e72b8053b259587701290d31))
(k 4 5 0x621888822b10171a4f313d)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch352 : ClosedState 0 238 (0x11000c000008000000000000000000000, 0xc7690842000000000000000000000000) :=
(br 157
(br 105
(k 7 11 0x461b1d0085e17c89727e0a278365e963683a5e758f6b66712c6e36339ec4ee3265c8e202be06c0c3884808861fd1978da019c5be5c155433f888f17d86cce961382eb20d96e45c45b1ec3da3ee45f65cadb899c8302866aa671b372504e338b0952e088b800d3a7a5c9d9c38808f98225008e237051b31)
(br 100
(k 6 9 0x9d2843b529b8764bd290ae80a313d8210911170be4213043420b9a02e6885c5d08b70b08908d70b3725036251d09467930100c0225034c622970555)
(br 103
(k 7 9 0x1712f346681c580d8592b34dca50445e741b18805230de68768b0d40a364a4e1d79a24ed694441f9712aa86106cf2060a00d7c0901828ce5ab8c9aa81d5f0043b266b942b56713a536c711bcc8d4710525b9)
(br 101
(k 7 11 0x364b91293edc4232c8184a960848c211392ae7c4789189459b93f2e44a17d1e4ab918e866301bf08c00d0ae5640c7b5c8486893b9a701aaba116f933a3385b1deb806cf9201a4e9409499890893a5b911)
(k 8 11 0x29306e8212eddb4129ba3e342c02aa818115c868860508572376d975d0945f12ec203e4468676062e5654e779ec215c87fdc622260e8974f318bc064c0225e96aa09e68220d9b9281b01310b7f0768ba14e89c0362e844e24e94626eba3649cbf499123113859b928499b92dc80b3116b72b201f1b07c87ec1f05e48b372b511014310c71c2c12b6815840d828185e6d93375533)))))
(br 147
(br 125
(k 6 8 0x42a2109754c02aa544442c85b4e07fc45fc033493e68ce8840544d4633485efe5384fb0976d1c01108bc0a8aa9533d)
(br 141
(k 7 11 0x7a910b03f6a0b112447a5d03bbe2f1488891288f42cb5058cc462e841eae876068f401518b002a233db119f0032ed925cb70d313c6449c25c67e26a1785f2e293d16fe2009fa64893591b90890fdad48011f31153e24b91244912f03e5b9101710690927808b9772f3d53)
(k 7 12 0x29dfc31530cea7a518ae908e204f925a13cbc8956009092e5a8cc049c2d1c4b5a90153312945ace829c99fdb0bf6a1be2c213c522a76b4a769dd491445cf8a92126d0e76aa4a602cf6a3331111f066225787cf499a5b9)))
(br 162
(br 139
(k 8 11 0x1382e6d9b81b0bab2fc0d4527251741fd83d9f5d0ce1fdcf88d589c7c7f2894a1e8f8889c498fa95741107e6911090fd9231444c91fdfb3a28f7262e422d45c66578a236160345c66578589905bfc70d4086fc5d9d5e199446d140fc5c8433288dc9aa8424c93225272643f211767067712504f3743991e2373f21a51aeaa0a941b527d96a6f321e8dc946c79023b5112d7b59c774396ace7a00f933da889c8b527daddc478a1c725ab3bb8ccd33fa91f53)
(br 141
(br 91
(k 6 10 0x27c67531f114351f117429f1b83e42b6108dc6c2c339b88a22b3a9e68479704ff0fb1bf8c62f0376a1322229c4db3f1125b0969028896511aa48a716753b9)
(k 7 11 0x3346619e48662ea9d2926531b324670df882e330d034c6a28a05d5417b925c1793ecfd4c512fccc2f5337710330bb682ec61a02f92712e46fc4d7370b0b90d33034222e7798d9aa212034e23733086630d1716546fcd4530f3afa54491437e22aa888b4496f45922dd284e348d75c6cdc0baa89c935f97e5bac8dc26e4a50596edfd13bcdf7227537191))
(k 8 12 0x5c86a5f05e4c8408b082291031e816612e4f414276d81ae21e9ae07caadb6066a5a16a235213b8c98f83e2e85c8454dc87e441ba454c2669c5c378f3320b2372e34a0ce4e8fee2c031d3512236019a88a00c7b166a42be0f6a423f6c53a9911b1224e08edae4518b3505cd2948a910bc03b902f9267113514c1f913db88a9910446c971337322e2044cc11172fd4466a647f68f0257f53226a0a648434a0b8d703f46c45146719c7e443f85d04516509cce9791719355)))
(br 142
(br 150
(k 7 10 0xed4aaacd09352451f1107c530f207239a3607a3635cd231223d7d11b223d2f0f4340d11e97be2f3fb900a1a18cef22160a31e6a71488482f715306c1dc6b9a3fd5b3388a711f3d25)
(br 144
(k 7 10 0x123722998811170222e1b3121044b92a46a23923e48884360b9ae68350347c44350d43f2372aa2d8b6ae154d53208ac66ff115adc68c28b187aee1ab4b28a2a9488f4e20f99ab6068f4a2ce6ac205c71533f0cc35170d0c612a23d8f25)
(k 7 12 0x1545108c222e42318c6ca1c4848b358f250425a324844402eb6d2424a06a1b720ccc9170d1101aa911488478b869a92b6b08a60844aa71a0952cfc16c955c1ea4d1efe18a9909724792c48aa3f90a240dac088fa24112103e353d25612f0115ce48f8220445f24624223c848f1b2b8922d99d841eb58b967618f352529)))
(br 152
(k 8 11 0x3a617110cd47c388f88a420a228d489108d52c1adc8b9911b05cd0914d244bc0c7153172e206c0cd41554353881148aa8184f35488553506ea44424088fb34f4ec02c844b53450375206d92162da9f997225a9a2c8829b2a6fcd52178a48b05453d0123d6b3298e02848527a5485fdac31e6a4a558918b2514554088b81117452108b8f25006c3888228a2e42328f61988c7aa848211f3d06c1b2501636422a4724b8bd142fed431f5331)
(br 141
(k 7 12 0x6e298d89f059b94e9433c91744228e4a297213ed4c511985ea66ee22e57fa5c93ed6e174340d51d9325162101276c95511025c78758526ce30aa88619b49975cdcd4b9298aaa25ca58955bdc8b2d95ba9b8855a566ae453d12dd12166f2202e84cd2dc2c841fe734166e148dcbb3e1df354c093f93e377705aeeefb7b93d)
(k 7 10 0x8408968f83882dc886941eed808a19a8857410888b9d8451f091031d35156b91f2e43a6a1ce066a3d214b0226a911e9d845111e9732210ae4d417342479c0c3a0742cc20bf9c0cd497024062276648211145488f697719312ee24b9a82890a286651351108f7101dc8036f97910555)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch370 : ClosedState 0 238 (0x200000011000c000000400000000000000000000, 0xc7690842008000000000000000000000) :=
(br 95
(br 133
(k 6 12 0x10e2f003194b82772256d00d3c250197b090e0a1184c4493d9d066a2ac249f46172126d8f0da6ece4a0223e341fc90424c54f0b737412f1d)
(k 8 17 0x76344ba3fc5fe7268be0d9280b693c04eda4a020504ada12825c0fd372fd89c95b40400b6a3414014dc7134014f04b1e3b13b6b0df85da510c0a765285c4f6217c0a6e115503106278d2791a7f0c4ba55b7139785819c76336e15ece3b190b3063b8ba116ecfb23ceae8d95d27000b6ec928860131b913174170623b195db7176742c8599222aa0881fb2eec93819c051c0ffd911e863641fa410131b909))
(br 101
(br 162
(k 7 11 0x4528d8407920548b9a0a0844fb204d387b09018f6c21537b10bcb9090a4da0b224271c1a46fb7bf8baf2454c433848da2dc8e5e16294dc271c112e565148f014d346c233b24b96d988a9287b0902a1aa3ec278c1d0143af219c745415ae9a2226a0291ed22e54b0ff672563274352f4103ef22c91da26a0a99c960c2ea6825116307c4a0509a3cb)
(br 85
(k 6 11 0x4d1493a1d3246925290743164c382b199225218060a12a942f896df2584128172d35b43101825c780e244a050ee582cbc38e77ad4a20e24c347929889df107f4377bc909)
(k 8 15 0x3b00cc987052c4744d17d845f018280af746658ec6218e480a0548a0305c9528ecc701454c401828f23b974217f4c3b64b09963a018638e0a5632648bc8611e439607eec53405fa1203b105fe4ed78ce6b963a00d34cb1d11724148c2f03abf4a274772c2fc490cc6e402417065e148245182e3b48a3051a4b235615f09b623090db4c91a964a43148e6e120bfc6a16418c2d335cb2f8f02a6e0642c0515590d43567cb1d25)))
(k 8 12 0x8d0b0229d1389b2c16020990c3b6102818e31d00812808758c1db0895b401004fc3b9d4f2704fce00874262ac3b9ac903b718406258ee598a4c8d5922f90b2f7f08f1db6b0806860503fe1511da2da1395808d10874a034251959a22216694a50b04c9c5bac96e23a24a09867592518dc94ae8b18701825831ec1605aeb1808c64f1d12eba28e844a978d01622c60a0c6e45b82d2c7b05b18893a117d290c21d2e48fb01e302cf6c60c62aef66858229d7ba30951)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch376 : ClosedState 0 238 (0x800011000c000000400000000000000000000, 0x20000000c7690842008000000000000000000000) :=
(br 133
(k 8 12 0x220ac828f3a5e0a4f4358184b31ce8e97bf9a272876d33a12ca49d34b188a8916250051462669bc76d211076c20518c065c251479a22518094ae94a164d32a113b022761a4b39b576e16734af19023a20b1a4b39b17420f2d243c6e69089908d2822762bc028e009b63ac60e94e6ce89a1164527f859a81d3502e650f1a20ce83d9491d3fa148747f207403862d6359b90f05e8e278bd2c110bc0b3e1841fe78a3ce9d81117466dc4f17cf89fd0fe6e4479d1d33)
(br 113
(k 7 11 0x660f03a5a4b0bb6e198668b2287ec814b3ae8cc4581feb6330f59253503acd2d25936230cdc46712401db59208af1259c748cd4b70bc523f900392309248b01356345253d18c295f25a94444b0bdbc5d08948865f0a61c4914808865f0a61c49174a4067febf908d430ccbd244d6f258356480a1ca53fa2f85193f4a429d3870ce21326bc352545016331)
(br 125
(k 6 10 0x13a0a6743c16ed88cd22ea7c29211fc9d169c03c4e52d2770a6748a2203a4efe511243a1294ae9a85e17cb83a3b014b22a469089c2bc741d01639d0f3d)
(k 8 12 0x11a2f031c59a8ec8b31d9088794e117f0767a548654a220a5566b279398ae8413d3246697311648a438b479248a404c5741ee88cc4e1447ba227198c866450cc66940f7444f9203ee74053334c03613587464ec14a7f4c662223e198666a31029c9a14f854f42dabc64595bc596e9f3d0cc1a4a67c54c5748b0cf640a4ba33e2078cf6400b18d2536e6218c0433cf078a4f49c00a78245e2905e4d4b0bc74c93494a7f426a59bc0f1d074a47f20cd284fa8e480f0169631125))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch380 : ClosedState 0 238 (0x11000c000000400000000000000000000, 0x20080000c7690842008000000000000000000000) :=
(br 162
(br 133
(br 101
(br 66
(k 6 9 0x4eb443c31276dc1d07f417c92ac97883b71886b07f484211a92b4850a3b6833e6dd1c1656e3595d00a1fd1d66a02d1414b3122c8d474064844635694185fb592511)
(k 7 12 0x976cb2269888c0969031089ab680a0a95cc4570ab0cf24612165b4330c4466a690947df1852096a80be4bd64ac199888b73828ae4ab2da04adab202415a42f1ec249f2ca85b4c7840957425116d0d22b814c454278dac71a68a4029880531e309a3056ba08f14bc0286a4ab2116d044260c29095b405f20fd334182517cac9786fd07ec6e0cdec8e2f90941))
(k 8 12 0x59631640a15ce978632b0b28eda27c472867f85ac050fb1802cf8a88905cda3295d1143182b480b0fae989d6d10c6526222a24e83156454173411b4a74f35082d283525188256323b9022e1350441450b1b4e88461288a39438aaca7425693440fd4581d27f8521ff688a9a8a304462d62a0aa2a94142c3c0967db44f36a3825410ae4ada12a2d3c2f053703e056b09e5fb13e0c315735062ae4aaa71809596b0b25e09411d33))
(br 139
(br 161
(k 7 11 0x378a451370f8882c8587aa8a2149e8b21f720c792fe4e1e58c6e6f03fe16714ef7227284b33e52ba7584ff64bd8c99f3c5326e4fdb809696493efcc110868c3e0dc24c70e08dc83ec3f70b8c3f64bcc0fdb7a105e5db771ac815aea698a412f09fe691f9e3c2122c85fddb13fcc91f630b17)
(br 175
(k 7 10 0xccba36d242c3f94939285950824163204a84af0b211705e6d3ca389279630bca20587b781e5d0955612d0964f4a463094240917858bdc866078cc12d093e78270f0b84e661205d0c0f1f8cdecde270b55)
(k 7 11 0x1493928523e18d2455b4b24b253722e822661086e5c8841fa0fb03fa890cd344be62e14253727a6181957dc85e4c84908b86f1b1ac871e0b8cd5d542f5c1989c430320fb09058b928ab5d0645cc919938f8de33ed425214df8af0f998dc35349482507e84be62e121ad5c4a350bb902e3338cd616ae3c9c4a5994355c7)))
(br 141
(br 91
(k 6 8 0x5e8e34b1a4859632e43dbce3015ac8f41014fec63a164d59202a8aba0a3bcde150b11c9c412188a1b08fb453563b96929)
(br 85
(k 7 11 0x333242c0491e385b52cdb0879ada942c418156d4b8e7995f124dd2b0805e8f9a9413f3e7a219c7f6b202c4a2d6c5464ab2d85b55249a316161985c330b8481e170bc718c521d09c673355156b66717613513e33cf05819e7b2554648be45c356494c78de170679ec955a5074521732554140505fe0b5905c1792836345)
(k 7 12 0x164d20a0491e39126752b081603fb1dc96d90447e607fa46b627c16ba0f591505c6911858478e05f6c334134b08b92bcb6161e3302f92f5f97e8a6117597105c2aa2f648b3441eb61b370b0cc295d0cc239b8b849b2209b81e5db70cc1e17590bc71741d17e866174101692d22e85c0eb399acb084e0d858ba270cc1b458785ec855330a5746317594535)))
(k 8 12 0x2e422082eb2111f06a3b9a0031735b900b11172102911611e8f80fb907c5e941a8ee681aed916dc35b880fe17198cd5641983a610f354138c649482504648b86a1ec622aabe1662d4a119643511046947c228d83a51164f20a8e8b9ae6817a701ee2078ccd6dc7103c66173559114318e866172db082f926a22aa0a05c3a2a2103aaacd1900f05556682137177100a078ee69e84e13d747c990f8660f0b550f43d7f2e9473427daa40ba722caa30909a357b20a9b9a20fb71735b1))))
(br 142
(br 150
(k 7 12 0x1734a553344a154760615db0d62a2fd118c80fb715514462e44a0fb70941e8223373341707aa82f170543c9565c417003048c8b9d82e17dc82e0b0f55668238f23cb609c71241ff87f22d93f63d141589fb1ec24a6a00a1f9a23cd4195909d042b8542c14ac81f6f722745172e233a499ac347ad8548c94f4209799252079c6a2c619eaa25330b866821fec27fabec8f9630911)
(br 144
(k 7 9 0x94cd7907d045ad840f49fac71e4a5208822661858ce77d044193896c11150b6b0f551542d928c8232c9282559557101eaa11e4869372c929a94a2d8d48a4a1a9140919c91123d8e094c707d83f4242128e646b190b28d0e51c78198b5182f9876b153117)
(br 108
(k 7 10 0x190f81531b9099b900c645f243586ac2220f42a6b3902ad70e62063091117c921022a22cae404e4888b93221018e20a98c38221716c2cd43d5422a656457c906da46b248228fa7ec5b6b34b088202f923e47f24fd633444e0b6b8f3525)
(k 7 14 0x4a08aa8784a38c4554cc5c894d42c85fbc9e31117094362ac4817d7210840f558718c8c0c6222e18c44ec841a8b9281151198821eaac2122342c7a18e3c24891142a4200f1503c2c12aa25929a82e431e0245c551287ab9122103d540dac109d81117c9044173525612f))))
(br 133
(k 8 11 0x1f29712b12c4472512d140b25d1cc63c07d88d71203f2960884a8ad71e52198d22e2aac47c20d88975b25cce3cd2761985c97e4d4290ba2c792b08c2c701e2ed61843f64bcf8d20a96c45ac0c0445d84710b955ae1c0fc833550445e0c4f9dcb88a05ddf60fc87177dbb49fa2f96b8f050cc890c8785e619c432660c89655b5b88781544e1912325f95913a870f2a489c3389868f19334106435e1c488887028b85e6602c140a8bae564b9330f451d)
(br 139
(k 8 12 0xba0f9388f2503c6687722e6342f9007e3c48845d341911a2e72469065f1e10ae43e079345e2e8a03ee43f8e860b954142c5d11eaa6621fcc19087731e0fb172218f10c642c5c5c948b910858ba28860b9286b891e51e877205e1c1719c7aae3848211750c7c19c79283787a68a44b14a1dc9e8b917168648ba6e186189fa2e9a02e1e44dc94b58ba76934d62e862a8d6ed17058715)
(br 91
(k 5 8 0x2e40e9dac47c1093b6222864143f3412d0cb42ea3852160a4d6e4671e0cd1433191d25)
(br 151
(k 7 10 0x45252c40c0d64a8b1e2a8ec6bb103291544a0f1620609174d1a40f08e38aa0f089a424b11da1fcc792a2a180f5511eaa760a514555c97e49584cd02c556122c78190de686b11550305)
(k 7 11 0x28d954332501e1202819d821a5817342883f340b17b100b9a078b41383c2c671e3592c7494451403c15541d0182ec27600a5f91d16c171e4a06c15920181d1b05550740607c5f6a9613b033090142e3c04e491ec7051d251119334aa03f342f620150f17b11d82d17cd2a9b80543ec7345c8b9623b0f555971)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch399 : ClosedState 0 238 (0x40011000c000000000000000000000000000, 0xc7690842008400000000000000000000) :=
(br 72
(br 90
(k 8 11 0x9b83857e8bb58a696154cc03f4b24a00e48b8625905fb0137534119a550f01c07c9005540b138d77262a74e2a8b24a1acadfc5a8fcb3122c9285a67c8092b01b5e48b84f90f792820addc04ea4026b2bc9630fd2d4c44932984c89099ca3c5ca3ecc67d0500ea5056484b115c898e2372592b086e172a8392fe81387f8ee47ca3ef858c47cb75c282020bae40b92c45723ecd0122e4b256b91)
(br 88
(k 7 10 0xeedd14c533703806aa0d632062e0a09d720e372a8065ca38caab223886c62c912483074704a313337195554ca53841ffb284b07ce3244a1f93244a3ff02a931ffb283e258302a1f9055263ff6bdd1701)
(k 8 11 0x566f81e483c35f298c9ce51be23ba663949cdd1af94445d04bca4e0abca9fb23fc0945f95ac4584110478c0fc87fe396504ed219eea080bf80e49fb22c6738182e0aa063ff910500beeb5856c62207d9a256b1e23737c8bfac722c2fa07b74c614c04cd1cec2aa1f4e00355330c26b030846e022fba7709f63716a2e56c6226e8aa0206c2a2a80f6f881ee2078bbba6e03f9c5ddd039109)))
(br 67
(br 90
(k 8 12 0x4e8de9476074ec62c91702a6204466954c4e854324731ae86216a398d4c1112cfcc941171f0a60e1e4e2323883879358c9d8338a919a617eb1cd6326a3a2383c03a3a989e680e014ae8c6b258a6823dc88c807931040c73c88a815415301234151d0f1fc0915a988aa817a314d2c0dc2d9e2e0c4dce2a68214cac3f15a58882e530157b0937912ac0b668c8522a3342bbac7689b88e33533d25)
(br 84
(k 6 9 0x78e8665d1e8099a149295453077340f55030959a28aa80f38a601c4f34071492b48375d1999a0e8dc9413e7445a93e4455545dc12b343ccd3d05b0a8592816aa028942501cd5163)
(k 8 14 0x7a33573c60b1107188a8bb904145df0c0793e41f9037d394ee4780c021f904bdd3be1a3c024f90048fe524ca6efa67e0ba03dd729f87ae52e41e06fb1a1720222158aa2509fa1fb9517d631d39d7e08bb87ac605da42ab35440c038d0ac651bfcd6a2c6fa00c74aa2445b3302ad203818b8ffc691141715013345515037fdef9f829c2e76e8c77e1ea09725515c95ca2a8aa13b9054958c02fbad6e755037d29)))
(br 77
(br 90
(k 7 12 0x70848cd7f334391ae65543c38b192d4e3419b6e313fde281a86a2fd25b7118c634f43bbf8c6120b8524f93192f14440112805b9004947fa1299831372a85dac473259a18b0c0e4a6e19aa9de2e314049f3460d9ec226992a59f855350626a169ef245c252a9994e3c7244471528c47bc9375341)
(br 84
(k 8 13 0x310aa666c815c785603cedd31173f1541283ec8aa174045cc544188b83c65039a417315137154438633235550f19ac6ba0692101310fd545e9c2a99814958dc94aa1e1a77ca51898603c9dd0626ec62e1c6026bdd2d58d44440b80814530bd283f9206c0f711dcd0271fef88173f3c49dc4010e98c3187466dc02ea80a2ff014536e2aa218dec13fd8c4418a9574a3ba4c80a691b0f372591)
(k 7 13 0x19a128e33fd8df227cbb88862ba394fc48ee923cafa28bb8c30221e06fa34f9407ffa7bb868f018d669a944b06027fbe1587a4188a8b18e803c8c69babf156346b2e8f42505f2d6131163510cd031d2a855334891edd28da45f7cfc141a4f422c631df84a1111bca632719800ee98c94f50435f2825511eb180f55037d29)))
(k 8 13 0xe327094f4a504669e824c1fe37701631151234a346829f8220e9e802669e83192b08744987f84049e4455047343c95257341d2a96ac622a20e992c632a8c51638f0740c10e998407e81cb60ad22a8224aa507d4662022e12051dcb341ca331375300718a99b8b80ee6bf8cd4507cc45caa97392cd0753a719e091712dfc2b531119afe088c54cf4335ed72250fe7843f3087e034607a13c24687a125fd63334aa254b912f))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch409 : ClosedState 0 238 (0x800011000c000000000000000000000000000, 0x4000c7690842008400000000000000000000) :=
(br 72
(br 103
(k 7 11 0x1421dcee58fa6fb9016a6b9274ec29ae5352cfc3b5084bcb9f097a252bda98f66337dc9780c83eced4a0a8594a0b038942b420c805964b8047e747b53003961f9f5d04b93530025664888f803722587e83c110da42b012527)
(br 85
(k 8 14 0x299bc30b480b82298a60fd4bc38a652ae8cc041c12e18042569290c697c115d36d2763e9aad23f8cc1fca2f03d8c071dcb8004bd8d2400bf85f2e0e07b78056903fb8276292fe9c8632f1539a1e648ec192565ae4cc3eb48bd2e17f52ec6bbe2304020e0bf0400fa9b503beb0815a4ec01290bcba34b0c3d8caccb0bb4a0e32c3dbc2ee6b2ca47f0783943308f85d612105d17b58f8c85d97070c23217d9564d8bb1632d79676060b23f2f532e835250f1342e65f04cb034f334b)
(br 79
(k 6 11 0x1ec16668c4010765a3801cb05fd708ac041f454cbccd0f062020187d9a5a33514013103a993869cd0a6b252b4e584e334054c01214504e3e0049c54c415225923fec43495301075d)
(k 7 13 0x129938b9312772c3c14cbf64b2183bb86691780c0396660b759d13642cbc530c6e4167454c3b25cee5998b71895bc423a7ec829e58a60fa21d80e7203818739c80e068f6eb97d17203a9a3983aa9e11c1e7565765c27106430747258a603dc8ba004949c1283a989773b21060e4b5312ee5643b25896a6b9cb333f))))
(br 67
(br 105
(br 90
(k 7 11 0xef092092d5f60b72c323883eaf00d9f2c25658c8e82a3309744f6cd0707f8ae2bbbf0457778e87b2856ba25602c600fa25612f2ccd073f0039682668c4cd070b403974e335740c92e882b9f15c0282689dd272cf51c5287e24f60f82fdc4725c7c2da717f85a7b77007f9591e74164f91cf42da7af00c68a39e80a565a94a1fd1e1016f)
(k 7 12 0x569e3553c038084a086ae89ec2b470044425e2807012b974f05700b19580c257404934df1d07f81dcb0ac720307473783a4d4b3f0430113e5629e6684f0300e58d332c053a65866c53d251c3b84802034f1d0069e9623813a2c608e46a256f2f4447cd2849e89136347c9d0288c058db96f3d))
(br 113
(k 7 13 0x9e0241fe6f9106341090f09e09112088e4b3f330030725a78fc63258a445741d05f91d07794c6d612f040b2e318a41d3184e194a038281837cba788b7773848a411630151024097010fcb7874968a3065c07a5c3f25d01494f03d341fec04065211602827b8441d168062c2dcd490b43a8733467250145633d)
(br 125
(k 6 8 0x2e8767a088220f0d596bb17420881e7a2e82f710fdb9f1745107574d44a9e83dc40e2a13c038d2f0bdfc149a9323cedaaf2d74cb0f08901353892e0107519d)
(br 133
(k 6 9 0x1987e0cd24f42c330788833558592e058caedb82245aed080a53c44cc14888f5767c1e83ebc5da50032217cb8f82bd1e5cbc7f3d2ac32ba0f3b9d)
(k 7 12 0xa1330740a01510afb4f17bf8b145054c4b1004c491089d8c8d21629e05399714404970ec6400a88adb94a3b2bcd11f1911c66d18b032013915a102b620c81fa7608852034b3a0eba0783f91199236e320a402a23d151467c45a7c6a8a53c1232664f8798209148746301511100452528b616d108b5b0b193c456dc198c9a31742258f401519f5d25)))))
(br 108
(k 6 9 0xfd9d33cb3645d199a72d445132c3c4e34aed38618049514cb00495040092b49e83502e6877510783267960e9a4331e9440494440793a3e5b52e5986648086301692591)
(br 150
(k 8 12 0x2389d4f659616e9d33cb4100ee5cb510bca20f0bd4e9c07928c755a48a77097cf9181be56e5e4a8a07a09e8c92f1de5efe510ee1200a799833250cf2c3c447d1f432df43daf946f033b86af2b0c06fa01804ff7cb1008a503e70fb862e81ee9dc2403fdab1a0932506de066c4027e9a0a25f9e71ac2716e19861f904a1eb12fceabbcc31961ed6ae27e4e22ed48f42551016391)
(br 136
(k 6 8 0x1f8e54be0996113090c0d3c1f15c9461cb2959606498af5e11c12f0825e4698e8614f0d5c57033f4d)
(br 157
(k 7 10 0xcc7230866861471c15a4c7308729a6382c392e5106c2a48b7ffdc298cdc4a35e3bcbcc62225d74a3ab821793a2fa55895e1b0848b460a060264427a98c7224e0454ea6972f045aa663c4fcf19114c4e15a75d1461241a78a75d635101)
(br 80
(k 7 13 0x4b9e806120197e09362c6455d3400f07bc228d352d6c15712e7a18d49c4078e189ca18349e87a5c220a4887a118901e7a1148d4922ba020a2699eb18092e5e05f28d914d49044c93d04b223d430c722124b804bc0f37d9eb10780645370c1e23d2fc1233055c3925f041466b4a1867a2e694ccd3d07e4405cb08819962e94e9c51111b627fa0c3cf44d0487ac722021f9)
(k 6 9 0x489582b9115d4424392f03495c8848bc2f19afe827a3ba74d2a2021e87e4b9ea79343f25d04bc01be8a2144065d3c7d4dd50469ea78bf040c44afe7a1dd06ba1151016349))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch425 : ClosedState 0 238 (0x11000c000000000000000000000000000, 0x84000c7690842008400000000000000000000) :=
(br 77
(br 152
(br 139
(br 162
(k 7 9 0x8b920a9bf720a06465af54dcb481217b78d20f857258f0c11d04de5e0642a6a69633b40a9a9a6a5b52418d75bc31828cc210ab4849be195b79cfc64a08fcbc5c270787e2e0bd047e373306a6b095155)
(br 144
(k 6 10 0x108435e15194652bdae3ee40be4f4a2972981e53378b0650e14da48b2165608385e28c7aa8193f194098f631f53403854e27bd7dc87e32d22f17)
(k 8 13 0x428917312449288e431e72a5c09592873728b18492e371e837831c8c8413364a0c9f619abd2cbf0433156c429ae5bfae0bb6986c12e5acbc1f120cc447a488aa6f9b999f92834888b90a68330bf280b9fb6813ba77c304b255cb94fc729dcfdb4131e5c89ea605432122ed29707a330ccff5c4221cd2de1e9a358e46b1c9685533418533f39c106c2e35dc84a55338f2f43)))
(br 141
(br 91
(k 6 10 0x61c4922b625a28fc450c998149523a8b5b6503ab63231a2c1f9bd6c5e3a294505123e614a2e488f0517848a3fc3fb6f24808c62f2935)
(br 103
(k 7 10 0x13a081a8db249dbc18d95ac14e4e186e358cac3452b4d7d06a0231c799386039864c8d4051f20fd0050464f88054180934ac05514502ab66565807b19594405e14522cd5ac241d028021260805b4648ff5524b4d3f)
(k 7 13 0x1446c4b28ac8a24b947c43f4b802a2b26a078aa688b9f8662f9728e581e23ad933120281f32078018302acad8c823d82c35b59f70b2d15bf364866360e358af03e2dad9417e3952c31e2a4bf22da3b34326387fe1fdc5809a9b8a61abdde622e48b8da0906d3ccc00a798c12a2015063201465e6b61b0a20a2799861959458c97068a2d8324b8b350f11)))
(br 135
(k 7 11 0x1732ccc371a85f961e002ab9603a9996d11edc45cfc35804d4318083f2d4438979a2ba38b445c631a40212a26685e35550842b961f4e4c8543ea10ff7401269183e5a1394c6c38a642b9a1f220b7e6ba2a5747c91084e21f9a1788c214f0c62f150fcb3d)
(br 133
(k 8 12 0x1821c4047c0be883c1fff45e63d5b0023ee2421a469a91a8086b2d0c36b9b011f25c2d0cc1f825e1794a5c490e9902f41334ca1c0f4d87a0fa912d147717e1b5c4822b5a883cab10464cdc474329171fee79a7d84551962dac15584d7e60bec2a07e867be018046a659f155afdd6c1d0747f65483ad60bef801155c952333fee03a328f3fe8198c8e9796fce244b9da5119f70e4a3e6159443d145c9f8cc010ca894e1e977105)
(k 7 11 0x149a8f82a388f88a422981f2975c86c1c1410dbc1ae89c4a47c3a05e8b82022d6c12f891dd2e25d14a65e86298ea588a891143a48948d85129351441c173423c446c1b0703c7e517102206010c222518f35033111b03a360e00ca4866a134fc0f2f714b55)))))
(br 100
(k 7 10 0x21439a40612e0834c98958582122c47c4a520895521ec4264c22484244910a79889741a798c1b2664c1b0ab4849280815012588a00b8e58d1190d806c47761a3c8f0a86c049425dc8aa4b4a3a0ea5c3130495a470848080246812b2b49c202120fd47c81b193dc3a25152355514312105)
(br 95
(k 7 11 0x6f8484e9e0053c47e28b2378d2f36cb8325303125372943626872370107eaada86e557b13dbe00f7cbc256d0e2a52501830c49cfc2f0a42f47ce3853aa1dc7bdd093146e5e02498c437256d41)
(br 93
(k 6 11 0xdc94830ad888b2d928278b2d94e37afb102a4ab3e653e888f922f7c8a488dc97243c4fc53a7b9003275e1f10c656082817da99ef621ff8808a988b2372e69c588aa74b13791a5)
(br 101
(k 8 12 0xc918c887fcb96f0b2f123e71c256d32411cdc960c04bc011a4ef378082877b48288fe7778ec681ecc7c4040137cf101ef6910c588ec794a061efc41ff01e7007ce60b0c07de07f407742412c780c7b1ed0d06648941ffb290d07ba02da32462f63254bce58f79199631b919fa1fe9283112e1843ef0311f8404bcfc20e274425e892813fd6d124225c907fde6fa504ad2c12186084b4828dd14da424c60212f0415012f3bd066f4d3111)
(br 90
(k 7 11 0x979ab90861d009a8894612a18061d4b3f2e4c918ec88e23b3ec47e107f4dc00ee8022581a7ac9b2239b802b282688364ac923d82622206c7b719306ce270e4b3414d10dd8802e0a3ee402634ea61284a96129ca728de34da0b82498140c6f209b439c50197)
(k 7 12 0x3b1a00a780187e58e011d014e71d8d0751e770140c0c54d720ff238084825430285347016d01f011186c1b31535c846f3528c72c6f0a92a6c88e2588946c6229c6ca7711c405b905f649c59098a98a1b1095c411c1ff2b50d880a4a360284a5301319127)))))))
(br 103
(br 86
(k 7 11 0x3055417891a50c54691542435e68c2aa06764bd885571b08aae35b8a8d2120541d81d8512339a0667d540c14788ac8337c10b913a2e78271bb584b2928c2b10973bc10640e2415e0928d66913e32550305cb)
(k 7 11 0x8edeba21c111f14ee5bc9c18b18aa12dc879742b209dc01f68f92b6304b73c24e126e9ca77430061fb2282ed60a29ae46525aaa686520aa8efe717013f27c5509c95961b92c4b03cd32c13958484aa7168e65803cd6591eaa0a1540d96765b94c6e4ab606b9601bb454a91ac0ec4047c1a9886a4a10d2f8238424a6cb8f05b92f))
(br 106
(k 7 10 0x668fb965c94c8904a6ec20102e599811b7063739e06eb3a201cdccc590288e584759648073705007cb104c51ccd4cbc4b0c876220a8018c9db09a829acb46c4762507188c2238dc609d82be8b14708eb22d99e08053c3306a0147592fcb5d)
(br 85
(k 7 11 0xc407f4034f5512c02818b752779a30c9afa04ad928037d0ef347dd1cb0f3247d4d0051e6585612ca013126225c36309adfca1880d9e09f247c958481fd128960389cb2f170dd26be93f3c770ec2b01aaee8491e4a8286e4a1c80c971396662a82e4b0bc7f2c270f82eb64a18c9c2f173153)
(k 8 12 0x4f01f4b452e41c70dc989785c2f0aa0a31090f00f4503d89a20fcb07c4529dc98ae85e04a6ac911d64bc5c2501b8d9e12849a27dcb0f17255cf0ec4a5c988486088e025e62a6148291b95775cac20d1a9551bee808591651d4c599f1ba562fd8b28e6e5f96668206eaa065c9542423dc80239d1cbcdf2c0132c06328c4079dca0c424060163cb93b4970403965e2e669549603d880e4a608ca251aee414492a8ca2e03961385c54aa85c2b470bd2c384adbe0fb238bf6dd373331533f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch445 : ClosedState 0 238 (0x212000c000080000000000000000000000, 0xd7690000000000000000000000000000) :=
(br 147
(br 157
(k 6 8 0x164b88cc553d1a98230503abd234bbf92e010468c7e743f8581a3facb38051fe745f62cbc8f89da303f6417947b9)
(br 164
(k 6 10 0x298fe0fb90f2ab1f07916af55a39ffc4f16ae49d970573a1fb60785b3e530b41f3a03d641a0bb9412e44db19081b3a226bb6c53036e442ce5c94ebc0ed181e2fbab23)
(k 8 13 0x43bf936234d26cb987008f8e22080969360797e49b2fac8871f16a081c809683da402c3a6c064380f6c871b6720203d9e6c298481ac85ca6cd972062d134a602824b83c032d2b4a602d28ef21c4062fb0b41f520b76416b92986a43161366c061683ea44d35c30149a009693a1ef2de0f96ce22743e6c0d03d640c410db5b45b495ab2f20276079c4020d6e23ebe172ad0f6714756078059d523f360beb21203e74a6820621eac87af26ca90167231d)))
(br 132
(k 8 13 0xbe01d7c6a1e57c741d0391bf842838ec8d34230545f711d2b4ec3c5c8043a958f21e1aca1a81d445c9e41d7c2d9d80d0fd97d0a0e460a12a0ff0717c74de1e6ac220b16d743b03fb1ffc1f2b67995190c3015b16c540040ab60f93dec4f2321d92f6279ab9f00446975335c055b034b2f372389e4710bfece4bbcac8e20abc8580fc30c33ffac9042fd79004eeac2308f04491daf87679015b18208d6f0ccfeeab13d729779079d1f)
(br 144
(k 7 12 0x785aec5427434ac17d918381d7502a928bbb005720091839a89a108510116ae4de2c5f064421a1088eed244d2981b462546445721ff45340e990ec107ed0a5ff723075b1ad3e03ce80e0120d8acaea0788eb4ec831a42456caa880634af81a0e4293407031911eeabb0b23e075f0c72a1a3dc1eb404ac1343594a210b4842be5ab91d41508e1642be2f81d0d65ad0f79)
(br 150
(k 7 11 0x3f95c10412b20243e740411ae4239d7f070d032389e47dac5cbb8ff3a03e74347f2e43d659d7c0f01f563201833918aa6c025a6a01b365a728965f59315940c85a087bcd6810547ba12064d15a33909a96dd80f03c5ba71a3f83c5a2f8b47f38a4f8fc2c844366c0f5f0975)
(k 7 14 0xd118ec009a84fa740434ea3e4e89d010d5d918062ac0416751f57b116cf21684b2d5b0b5e6b425c22237f2b43cbc0fbb83d3c16d395a1f024d0b00e2335978049a1a08c9212568026a5a4dbb05a1f0b57de40e3f83c512d4b7521)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch452 : ClosedState 0 238 (0x212000c000000000000000000000000000, 0xd7690000080000000000000000000000) :=
(br 85
(br 147
(br 176
(k 6 11 0x1a3a80b02079450292018eea855885c604214e8780aa2c64081a03348793a693aa89494e07c584d1680edc9b01eb8fe4d1640d9c9b1c80e2406ce87d584d6700c1a1ea72117)
(br 186
(k 6 9 0x7a04a206812063a458e24901d59d834c083dc44bc0904e40f0d2243e05a4a8b191207c58fe2d07d585101b3a9c0d0f2117)
(k 8 12 0x26c06d20380c141824fd4945039c87680d659c12515dc1f05c3d64e48907b48723f17c4d9b75113e601a6c7fad36f56248075e01b0c731208e243e0e309255e5b1841f6c074d80c7b1bfe0fb1fe81fe60f9ffc49507acd5ce8034dc581c67171833603290152484810fd3a055117d36eb723385d4919e776ca78b13a2ffb385107eabe26e48b2d893aea734c9281125340361672135)))
(br 159
(k 8 12 0x1a44b8f814e40643a590251084030a4e454961e204a3a271070b024592540fb9d0f0b2ba04a88122e0a4671d97c80a2e2adacec3c047f345444d084145c1c3403c8e1c0543c7c0f23391a80123004013903d94340f5105bd0217101c527214994299b0a4e4340f511f0831486b280ea20c7295968fbbcc0714b39c8289f59072d665ab0e2b250878c9d81d1455cb41947cae1dab0f4b75)
(br 153
(k 7 9 0x1d56c07284160745d105c0b87f41c03896b61fd5f1dda2eace12c2c3c07d5c2c078e8682d4b03a163eea05eac04bab085b023a8eafb889a22d34141d7108c45a682ad805074b49acea735bb)
(k 8 13 0x345c8c02e9a6a46079d863378d477a2148ec3cd3008438aa7fe5428fbceb5dc47ef40eb429ff190ca1a03ab29c755db39a81f0cba83caff03c0f14baca8b201f61e1a04bace85f7f0b5d48732854b700fb0d9d6b0fab711d1242ecbfe320e6883c1605fdd640344743a24a8230fefbb38380fa1f32f4234d14656ec543a85fdc2048165070bfbf583dcaff0d150fe8951504a868abafbacb38a12ea5456ed6c2cd796c65070d69ff6b8c9d80e5b2cbcc03fb9afe7a22681c2687435d59c5bc596ea715bb3505))))
(br 88
(br 144
(k 7 13 0x115e66ea705d6491eb0160d072fe88374d53dd8063151f7c6018fe4037d0754dd324b286a108b26937792480389268d20353070e803530e807122f465675aec7905eec27467986b0eafab5e44d40dd8cbd9e63ea8c347bacbaeb4596880eb6be22674595313074a62b0746e9a4094e9eec8c492b84c1460ed3beea5fb9)
(k 8 12 0x4d0fc381a8f3df0576460300d5c519ec034f2ec8c24279d51dfcad01c8d34841a3824616408255c1f7504da321135644b01f5d6c484611a9e248725d7c7c11848465e757f0b91184e081840e8dc88d344ca717d5abb7b01a124d034069e13714752fc681a5f092ba338c5f411045681848fe43cafa484b0d2b9d57644d697f4c64132f89a0975b90a3130303409d181848be2fac8060d137f2b5760d4d231d))
(br 100
(br 84
(k 8 12 0x18cef0e238b70382e883c0402808d20b82af94e131751c1f5bde4ea9c7b0fe87b172e95a13a7003ba7b5ccea38ba9d0f0d03cb76c8df45d45881427ec48008b7c67522f28e1a7c56e789bab978add1e74519ac855b4e261720faa099460e04ee5e51c6fa203e052fbc8be93c2149b2f25a08e2431db89e18d231dbae55b4e1e160169c2dc169e5413ec05b77b2b4235b82d38b8320790843e202a7e9c0382db858be231bba2790537bb)
(k 8 11 0x5253a78bb95016f49e5d91a0a37821774b750eef43f4409aee9c950587805950780269a72856e2e414dddf46049f1b81e05014be8700ded0852bd08c53b46540456ca878286823ceb441478ade74ad2dc4e543dd44a9428e0a7f04e9c5f3c9bc570080ca43c2df40294fdf5a3cb44050f29c31a48a6dc4c2c34a781300879480f291ae340f2032b420f63050d04c3e7f04da20a0fbd5d))
(br 103
(k 8 12 0x5eb0742b05950da02755ee880d2d1d4ebad2b0902456112b34e2efa2f844d3ac913d75a75009eb3d8b94f3e1a5e0573e1a25435e49f5081aae5f285e77a0359eb51c3fbe8f62b090740abd16ea14f95824043565748917479016242c3bb7190590d950be14868280617cea2ff5b868e858a80d1903a3bab890520a1d4347456840fbc8ae0e8a87ec4750743626e40e80d6b5d89ad0f)
(k 7 11 0xaea1684c29890ac8d2d1182c2852448083b0105c4d345189932190add89a8901055d09d0e46b9bad3b890390a66de6b4843b066245721050426f0b40ac6f250a74ec8d279345c05019489878bdd1002da3fa7859773fdeae80b5d68c0856891bc4c04d6675fcbc09e28136d610130b8d04d644485d6978d1d9811e4de2744d249d3b0109d134900d599d3bbd0f97)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch464 : ClosedState 0 238 (0x52000c000000000000000000000000000, 0x20d7690000000000000000000000000000) :=
(br 91
(br 144
(br 157
(k 6 11 0x28a34c504944a906958089517fcdc60985478aa79d03f64e365ba544e22398bfe578bfe5d9cf6e744e1cd6c84675394e3f01f2bf2a2a39a9918160d47ea77f73b9)
(k 8 12 0x2488a86b60b5cc288597cea2f95c4708d734eb6e7e64227572217311552f20722be6059cea4270aa2a48d88a5f08421456d93a53a94708c214554b7842118a8428a23d4b98980186c4ea40d0428ee675f33b16c0211a16be2dbaaecdc5cb18eabb3706c1300eda2c42b9477906e635f11cc6ea11e74c77692004b6ea761b8093fcb388b0a8ff43f9beb93fc9d0b485728e1084663b752454b98ba77335))
(br 114
(k 6 9 0x108c66f05442e62610649571b1ccea423bd050627662edbc1fbaaed24940083c34798d405cc0d4d79b0109753b)
(br 134
(k 8 13 0x20af4b1ae8ef35a6a86024354fad0681ad6a7830a5a29e4ae5f810b1b25f798026a8e2057c09366051421ad804d69dcc9b12cd411f4de57dd4840f12404d3024098b0ea73094901351375a5f08ee60224ba908e60d3a84b35ad3646a9b0143251535a54c584f01db108025f1d43fa080e1b18b20d2042dbcc90546aba2750cf36189f673501db1e4d94523c024335217313)
(k 8 13 0x135910c34ea01310b7858dfdf5a75c117c028109642ea08716cc2304abec28101a13e441dd730902621ad6301002e7666293601097567051b30c5976308efe042c8104b984a1375c17f0ea425f1d43fba909d821095d97c06ea48a356306a1a228d5cc24042d8486a021a9083dd494085c48d1b0b3a8e60d81d7ceafe3a87d9a482109826c2288ec04869e00842431bcdd7301ad090a3ce4f016731b8db303))))
(br 103
(br 137
(k 6 8 0xfe02452365a02c6c3c078d8b6148d81d980b0f00cd414968da185a0c84833d669876da1394f981496827290135671b4022e8164e523601807e600616de3b190f89)
(br 142
(k 6 7 0xb4d43f9246ecc0086cb4b301e36ea0d74c351146c0425249422a48150cbc9ae0ca28e62a92360a232f228cc61a51493505)
(k 8 14 0x1d9124a0d6e42a0a0926a0a0320a06760a71c2945092322a03f4196b05d1435490925015f3050339b89f6d72248a829a85313f98d4ec7f138449be884e89f309c6e36124ae602006378fd242ecc793681979065242c15730500b026e5e40b4905350a60a0641424ed5c4b1a84e009685a03eac0292360781eb609f9490901432506186404539b09893b0f3450cc487996c6624ec2704e3f909fcce45b44984646c2b2e4c700832675b37091720b4927350575)))
(br 85
(br 147
(k 8 12 0x2bf6c1feabc29672102e292d05c520a2a07fbe20b80a52562df5cce89138685a8902a88a329038b13e014dfa2ca85bfe2ace1fcec2d3f94805168a83fdab17b7077565a81f640946862c73344b75d2915891174278877573e27ce8786785b78ec2e1b5fccf0b2927a92245a0570c1c9840f432d8b6f1fcab0f139d82d811d49c53eda2d56210f290ab0b456df5d4e108787f7527177107621672682e0613c4872a90d84a9bf76da22a4e89c435e3267495409cc54d127a30507)
(br 157
(k 7 11 0x9d2f8633dd12ea92c10509a428959902248e5d4142dd9a248964828585b892f8b20ba07ad920a138e112127f3b2f81276aa47f22b1d5027207f212a20ac2092ff66339a3ee3dcdd7207cad8a751408d828a8b302a8966051703)
(br 151
(k 7 11 0x49291e14b2984d1490501405c7bb084210c92902515d98e612ef5dd4156c89124a24596c24155c399865dc58a292163f89c270b164271c09ea5258494399dfe52024178e28b09462a9219dda511501c582839eb8642473033b01024d32122c92090a80892c2398c209170510b04eb854516149055f)
(k 8 11 0x577122b80c16c3d5c0975893b15cbe2afc403fb73e613f885eb876012eecc0a061fecc0a02c48a8d88107ad8bf922ed8410a1d7c24058098f77121d5778e155b2500f0b3ad981530a48297c6c1ac140c09571857c610b7925909753b1917c2730854076601e160abad9815054196b09175f2100c0f2b812eb12760b82f8e0245c92be35c2c120482fc512ea558c23215bb2571))))
(br 79
(br 157
(k 7 11 0x2c9c268145c290a4120b0a1a6093401b380696861265c361901d9853235c90209a9f690a56048470a5c88d4cdc850d05d87e68c8c6091ae44487e68d0c0c14fcad2f84c7304e247d3981d99ceb7428e60d090dc42b90b0551)
(br 151
(k 7 9 0x2be990c6f145cc0d171489867215d95d2c2d409842d2480af89a611849a4219f4cc31201a5c27c285c350c00d122602426bacf16035a215242e2ea142e1a0c292be1489aec248b4840fd8ce61dddb735105)
(k 7 14 0x138280abfae12414be2a19c3601731160a4b5700a2d735f210d300abc48964592c40a5a3b386c86b401b2d8590ab43f203d7fa16ecc5b78062e8695a005ac8545cc10a88d9210d1709ca44c1021696ae5f03461d990296160dc16ec5182af8d81bb32185d5789ad190079085aeeccbe09dbc52171371)))
(br 73
(br 88
(k 7 12 0x9b02924843b02adaec0d828ed5c21598360abe3c894794337cdb135a1daec3b57124febee25697d0212424feea56a182521d6a6942bb2eceab6124d636b95705c40c799547160dbc9257c14d41dc48069717c644d232109a03ad4306c0577f4cf23c909b466cc32959a253a102aea3290d4ee436639f50243230f22a034286ae9924ac672353a30507)
(k 7 14 0x363537b4604fe10236164e3197eda16b25c212037714d50c449af184b98e1718493ba82384938b852bb001297713934126aba1685a4a3a8a6242d430b66a0705850d073b37f0648120404d4b45f344640b350517c050157c1c3ae88c8688088c5f0096908d35f1a2ce024a3449479ad891f4c96305350951))
(br 67
(k 7 11 0x638cae494261e1a03c940f2245b3a26a200d12267e1cc73170161418cac14c54d1725212ba1a1d4245d4d27432b9053f0525a7f173a21e6b572ba44ce8482a23953133ab9174641544d4025cc0517428687d39828235cce84a88892184966fe4d0519d29959a251e3854a646298c8a253b9053f07)
(k 8 11 0x2e858470b3ace8fe097351095022249dd45693a184e5d4d0bb49038593aa15cb9829f8852151c5142c4ce89f4ea3b989a03ecce12ba02804ce710144a36094a44c9c3404812ea7f05cfe4e019920b0a1a084260509510b349272cdfc29d984d3443066cc0c4ee49ccf108c0c56a681053f04204baa3812a4848865a0251c16147f02426ea04c4a5203a1816149c4d028064ea68759d0547043a210b9b3805d11917d5a218940aea13273f1cc2d02ce81084b9b3809d1195135d9)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch483 : ClosedState 0 238 (0x1012000c000000000000000000000000000, 0x24d7690000000000000000000000000000) :=
(br 91
(br 102
(k 7 11 0x9d1b2112109442108bc66dd3e15cebb803a7c190c830af0c86320aedc12bbc684a430d49271aaee085dd44b31669e61210ad77831d2b0f2348617928d324958eea2425a0e83ba623484e4250aecd243f5f91aee0d437f)
(br 138
(k 7 13 0x9203084642138872323e2340c274e8f81fcc3bf8383f419dc7cfe438326baac330e3621d06324201838320beac871c90a28429d711f0b01cab0bc647d657c01ddc7c2127442b60ceef720efee6bb)
(br 150
(k 7 9 0xd4b4211abf87c033f8037f731fc341c2d064e23eae20c6406c7fe838d0308dd367418faf841338b6c7352dbb0360616c9417ad91806191b7f16c10ad9e7cc2f3c8c82fcea807de409071c69b18bd1a1a6a5a2d801858d8018590adf980d07ef6d9e5d190fad)
(k 8 12 0x3481575d80fad0350b570d57d7607d6c0887ad21c3ebe572f252b44bab9cc0fadc10febe15a47a6612d1044161030ae163fb9aef04bc7707e115addd5c7f16839d314482d6eebe163fb9aec08f05fc6111594b6b604844bb784e56bf9f8162e5fdcd76ee019ce5a0f0d07cae1dc85cd761683eb604018391e6b570b45b03ad4f15a1f90e6fe56969c94e0f3f868412d572f43))))
(br 103
(br 102
(k 6 10 0x2207eac9c1a938439b23eee4e2fe361079470d9386cbb9384a891117c343c2c37938aa7e0b634bd4c1f2a83c2493635436f2d85)
(k 7 11 0x892e79c0c162ac281f39c0d0a06e9d4dcc7f0f8e21b270b0710c1f6d0876db3030bcdaa623474ab00c1a772729003876f145dc7f6616ae34c61252f06aaa20a0c7c0da0818e8aa711d8d7492ac0c6c55018388203c0d0aee1394cfc7ecd7c8500b8912939480d73138fc1e2903c06da8614d0ba62910a1a1e3a0b5850a16a981683c46b61b1d0a6240f43032fad))
(br 88
(br 154
(k 7 10 0x462b925062ba08ef2b91e09785f27e8362f832b427c83f20e460befe3ff11c68e8be06565c406d5cbebb45a717d762207f20fca8a0c0dd5a483d986a044aa10d3addd86b5a08d2f1a1c562213cbfa781f90697832976d0743)
(br 105
(k 6 10 0x17cae7f05f2baaacb881b9783766aa1783766fe0e5d8595f5db88598de5f12ae06ecd7d1423f4d830247a18745f0e847825e4b892d31bb307a7)
(k 8 13 0x3a8aa7f4300eaa0881c7ecc710eae2fe3c89db310b88f87907074d4810b31aeae2aa2197cbb1a9c4dc40aedc69c0c8d46c25279bf02e223ae1630dd475b30ad2bcb9795a6fa555e0424a246c8e4e539c4a7472c90275d11f124a20d80e8ebb8114492eaaa0bcb34fe8d91cb2fe163a924757f204b35f3a8f97608baaae7a280e90dd9661d07076b405c0892ea4e274d9270703a0e0eafd38f80e1a60e92be3ab281b071d5585)))
(k 7 11 0xee16da222b53c9c2c845b57401d0db61408965b40b4074eda863791845ad1857c0f1a308fe0f0b29e2978230886a10c383858da00f1b4e1a8885af843908d69eec02c9cdc2121d3d6c09a27134427aab9838ea813500e57292fc6315ddc2e04085157c7307b3a71d475cf2cc0ca713c4f297704a2187418210d318428977750f0b1151))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch493 : ClosedState 0 238 (0x12000c400000000000000000000000000, 0x124d7690000000000000000000000000000) :=
(br 142
(br 132
(k 7 10 0x32968191b04e652d350d43d631f7903c137f265360d4f4047f045dd847cec0f59dfcd334e6c773fb082a61011f07054a6851e8c9711312211002ee7a721ee48f84e0e214633d772147a5a1ebf8824e6a92488b20b7109c9d850709c27853555)
(br 138
(k 7 11 0xc2c9ea4456bf9bbc80330bf9d8d31f1440c517f0704e0e1fd659c468f9c805c08bf14820bdfc190f6d8703f4f926aa9c4e13e473b6c2e35fcfd242d83e2145a71659201d49925945110ad41039100c9108b6aec6488858033f00cbd65c41ff90ba64ea88cec9490755)
(k 7 11 0x12574038f81dc2d44444eaa0371427410447aa2920687f53a4ae811552487b68081cbf8b484377900cfe0e185fcec15928072b1305641130834f92c2159fc05241921f94681a088201c69c815c5324a682022342ca7a6aa5e071d3212d0dde47f3b1fc1ca71683185888270b370e2c91a859e9294e31888630b3d134904e6e0d40e1605909869c1a8d3dfc90b115581)))
(br 151
(k 8 12 0x15c3ff11a067209a490e026825aaf022bab411ab968572521eb4118982223572d81d315d623b6115d761e4925a263f90aaa0f4dc3d792a968aa179747b16075a860f9fcaa0164e9213a1554941e80c34ec07018064e618ec0e1b8f5e5fc2f13aad6808892493902aa08d5b9e31df84616699e4f5fc2149f4e9ebb8f8ee42a083d772b27076ba270238be43675020c9249d1f633d7f09d540463047be22532461eb2a6d8f0c2718cf5e40b428f49d1389a482227552dbd)
(br 148
(k 7 11 0xd86139fc1cc31778204e1d9202924a1779302432d07f010d3b000d397819025a3f90c11b4ede067f2fc31fcec0313d02fe0f5a3f84e2d2047afec63f9d9820087e9c4e1170415017f07bd)
(k 7 13 0x5ede862610c341c565bc430713b127446a186922570981db4ec8d2450401e34e70429cbd0407510100f6d91067c9210743ad00e721247c21836923fe9fa1c1fa1e499213bc9c83858221c839b41cb786dceb8a48a7392483ac8986f0bcbada3f491bc553f4328dd837872515545a70b2de3b3d2346f4309c592f419114421009c8192d99c3f2f74307adb3))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch499 : ClosedState 0 238 (0x12000c080000000000000000000000000, 0x124d7690400000000000000000000000000) :=
(br 142
(br 144
(br 157
(k 7 11 0x4503e44906454d30f41f2b6154d42b8c8bec011545f7185466886100d1a3a294e55064468eb7e60a82a464280c00fb8ad084572ce064d41900b287b09a3c903f90ab381507ca284517d8a65b1fce982ffa28542f0dfe1a3f901d18d8a27f068474a9b94c1fb1b20ca2138d8a201868cd082f3e8c87eaa277b79)
(br 151
(k 6 11 0x2bfc19d3f26e429c97e3f6a9e8c6a27589435246a848327a048182a01b1c643474db13816a11979000ea849b87e7203164e6a21b8a33e1b928ca5a128668409110d55)
(k 8 11 0x3c2cfb8c87d5975f98f31979165141d0ce2a1705555140041e06aa08fcc0fdb0c8eadd680aa495d140ca495455034c73d191d15c35e9c398e3a3fd5b250194906b0d191d2aad8150fc8d50f492aa28590b42c65e47c9929c540ad184b1e0a9ced84a6b80855140e5722ac6830542545a31ae53f30940f96ba28fe52403264a315f305406323a29854270e7ba7b37db006bd0e9ac0fd0b19791b)))
(br 129
(k 8 12 0x6a8841df03e347439a88b26fb9a09be12c69fd987f7d0680d4185bd030bbbea89be7eea07e5a6428922a0e5e40ecc491c8fe03416107249d512406820206a16f5b48d0722b8a0e6c90fc81b3d0a2ca9a0978353b3f9d671d516c8a1b834d4592db899201f66e9571dd1c49f24a2d80cc91f17af2d32f4377301352d0075bc91321f8be1d920ef20d787250aad964150087f460ee2f60ea1fd711dc7fd62d8e667ad9a8e23e5183e4888ad4108932389285b711fd90f09)
(br 150
(k 8 13 0xd8555a03454353d0540d090540e7acefe37d047b090c215c515a7a8208f250b711e98e150d090f1c20d097f19015e1090ff42509cd4f40d4247f21ae386a2a1a0274cf206979061ee292036b90700fde752c8f216327a064f50a15374220f090d004d32509445722e42ab60545f607cb6c2c3dc47c41c685687c6b7c3ffa2cbd043c8c8440bf5e46c0bf78456eea0808820d0f0903)
(br 132
(k 7 11 0x6d37d047b08848da410d436107ae3635250949092363b0f06c2503c381a5f83404d5fc065e46c13a2c0d197935c49191461316026a5a02c642286809851143755245313838220f3b09c5a0884b18a6b9731f)
(k 8 11 0xf6359783eea1685a5e0f8b5d5e4048187c5ac2082da062d1b46dcf89ca6c63e0206309c30245c645b0eb86366985184e187a518b01352d0a20200849921b731f106438d58c2403d458c5ec21143c516109c1e8ff7502a361cf6c468a0675c1913a29a80a4928360706d243b248789233838a249877f16c558f3b6e6360d803566dbc8f21f905ac64ec41809e41c0c791e446a08e2dbaa63490321e7608ae41c250883941b9731fb3)))))
(br 148
(br 132
(k 7 12 0x51904245f84c780b5f94c3d13f3b79042294cff66af3be81fe1208b2fa07a1807df22f3b7424045f8ca012b7d2fc56de1fc0a8a3d511827fb70962058f13289d7266c70cc30320aad17d80aad2cd498ec335010963082731cc7f2120b66cc330e1c023e7a328ca9fb4799e0fc301c051434078865ade15a3a5a8228c3e7f92b40bba0f0985)
(br 137
(k 7 12 0x2c44a01ac44b822f03c19f270dfc01a0978a60f4649424042d01802638040c1a12005041a5e861e8428178e560d190f01b8efe2145e5631a145e8231c64c75b03c5434b477804245e054b619c7027bc0282179f88dc70d031d006851791f38e318bce41fac82c4780efc7ee7ce29c73bf37d83a32021f41203aa0ec0e328eee85b3b0383f9519f4771c63830d05)
(k 8 11 0x350125126c4244300c7453091be06648081263804ae14141c318480c8ed882ac91ee3206428e828380959418b2833b0831aa49fd8c0c9661c6a124a1a80712f98566a4e0fa3a6a2a01f965115f45f2124548a6a945078ec621848c8280868ab430e86a02648d4b404ad8fe1a84809283fb90d4548505434299f9820bf55e0afbf3df818380ab3838c9bf37d97215f3067a71535010573)))
(br 137
(k 7 10 0x430e8d8f40bf4323a148243d19144bd2b67017f039eb1fd9e68e145421c90a099b2b0167890fa73138084a09ce602ce8e1cc0564011287e57d6aa0e82f50b087464068e8d8292fc277413a0d0912048e9580818ba2f00d361244bdd6407486065fd603a065e0351cb2ba2880206e6ce0189b35c04970c3a36218e637011a77a0482b63bd01c318d36031d3d2d)
(br 132
(k 7 10 0x2a8480855024b4040ac146396b79fc0596fc16b0f94650f41386c613aa409890142a08d616e1a14169b60a6e319742c9b848c99e7316425540544250e80a02a284e7aca13a141c82eb84a2a82a28084e09079d79f139e87a73450dd3709852d0d)
(br 102
(k 7 10 0xc202aa0a10d49270f8021d55b1089370c848ca24cd95c0d01271378e571440554941f8e602720fa2fd7680a884e3d1f944b747a24ac08bb89c50939586b28281d02404c504cd8c505219c8683709512d)
(k 8 12 0x63a5a32554943915572ca5c81828148281806019d895042514e2a5faa82a881239874ec048ed88855504963c34d93863c34d84929da054a5940928456520631456c66ab6855152939050d0103b62054735101002e60082c7a850a86b28283828b98090c00aa9d8438d154010316b5806c362052164e55144d335986021a124a00216a22d9f41914859cc0c3c8599fe32a3c0203191245409152021903550d0557))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch513 : ClosedState 0 238 (0x12000c000000000000000000000000000, 0x124d7690480000000000000000000000000) :=
(br 142
(br 157
(k 8 12 0x30ce899a2025e87367b37f1a6261e5a6619dbd1e53b661fd842a4eae44c047c01004e69db3031f4c9730487300df4068404d380109d12f4033a562f4c33b7216593c60b165921222aa0dc247a34d24ca08b08dfeee228469fb0d0ed153cc38450fcb4c3d07ca483209dcb0d98a32314612570a3e8338e61192f261a3030229ff49f97d40f68494537f80ab3916547922b9b243f204e2c47df680f93feb083fe916f50209e491603e5e67fd61a30105)
(br 85
(k 7 13 0x1f40f4a86b7c33dc6b273dfb3375be59be92a1a77bd01fdeb3810ac67ca868aa719bbbba8e13a808bd30e19c64101dd06befe12099fc61a01659b5551bbb84835010ec4f92a48782b2f4c2098b20b61017733d6a138609824ec6159861a901491f08a2c82dc47cc92102c126aaa06c27520d8c9160d87c269255450129255350563)
(br 91
(k 7 10 0xf0b18ce64fb2e53f520146c4a16909b8213702a0a936e409d57a1a86a9256885e42573056505aeabd1fc770fb305a0207bb98c247304c6a921683de41564811def473b307d8d0431de805a4b1828764086a4563490123)
(br 151
(k 7 12 0x105cd3a024aba200155410973d91b6123f8125a550aacfb05451540aca004240a466e0084f930828c2815e8c20a0162c81492a80b3ecbd09f26730ae415944080af504248082bc3bd0ce421519c5c675ca48291d382b004b44a120f885732d01202ab7a08e1f0116865e40931a485c15731f4e609550559)
(k 7 10 0x3aaae88761847c06ab3a274ec0f550900c5a087453aaa084243f048b8b2ba408274464dc1f108aa215b1246c0f9258c6e17084826507d6555c40b484dc050f84d24211737c0a9186c1402d680802409690b980f1f1024f95c9020961215545a7)))))
(br 132
(k 7 11 0x8510b4e2b46e8a3d0350a6a3fd73002d6a2d386437fa147f0135170659d710b38e32024fe026a7601435828f0fe054507c54041c2b6087a31d38f83c0d7f1be6a5a4283407004d774648f47c01896309c3)
(k 7 11 0x735d80626319c60961d8c343b2eec4132b92e084825588b70d1f0203cff5a3f9d8c3248ec3c251d8335afec607c089da91a86a7626c32c35930c926a4a00ecefe031746e2519ad09012ec3290855cc399ed483f730fc44195cc8401151cee6018043f35b4e8a128775a0bdd8c82489c787631a052404d40645f6639a90253e48a808df39be8df0fc8e78289a3030705)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch520 : ClosedState 0 238 (0x210002c002000000000000000000000000, 0xf7690000000000000000000000000000) :=
(br 144
(k 8 13 0xc5efd3604440e5e5c656230a729e15f4b9782e288ac34e29465f38e1f29c5383f4629451b4ecf6a118a9aaf6f24b9a5b5f4018bcac81771acc511ef8f62f357ac3723b6a4a6847791e4e23a348e2394d355dd2654fc0f054b1207ade4713c96c1fa1fb11ea200918fad2205e40f7c2d9c6a440c5874d41f36b2801979591d4e95799f0810117919947d692565d242d8576c1c8a96ce24ff368c21fca874038179a56f)
(br 114
(k 8 14 0x9b08d0d79231052634c36868fc794139313511c2e3e1f87f020c45c3549038b2b51fbca0918082a794983c9b92e64795b2305c960e402ab67373512c7ec44b2482e4b2335c8e21c1fe43f59886e06f5b3839283f1ff9360311b38b407f8381e4e504bc7e26c9b01c7a081c46a0a486a38cf0e5ed04fa111ec345c67892da223d80c5a46c78691e7e96263e897022b48c3cb292c7923c50d075b3e287fc31f7e56d46288d1413497b3f1d)
(br 134
(k 7 11 0x3a8652911ede0d01350412f470b825c07be230201a7a5897209793235006b4ef022588dd5bc2097803df13ddc44a44c0d3ac1ea22ac02ce06879a81a40a885296e2258520623131d)
(br 139
(k 8 12 0x8026a248048c1506b0d2940bc9020694d589e810103124ab6508b370b8a5adc4d300aacd433bdf040234dbc53562aae0053cab359780e4abc9add401b7c08be4093c0ca44c11979a6118083f2de0bcac5c358af825e5799c131aa280a48ae523dc1fe3334c03d60e4a43860b7dbf970ce58f046722f88e1c1f48de6b46602970be0e13054de3eee43802870050e6ff2fd91a334900e66752b10e261f770dbd)
(br 99
(k 7 12 0xa505024f0dc2b1d2f0f63d93f4bf62b04c3aee3b8f8520670b14f614bba48697a00caca21442c1fe339248d03d51d7d08a3e0930246002ab372cb39a9d65919e547ec400b3845675719cd49472918eee5512583ba2b3924340156818e88700b39ca41c103524409192a825903136f)
(k 7 9 0x2df0206844a44c71124a2291300e3fd790bc5209bc8525101671d0bc1aa659c99713c8ed39de258a48ece148a88e592f7adbc2c83face38801d767035e6f43c99cdfaa11da7052e2790a4791659dbec406a5802de260a5c46f791dc060d671d951f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch526 : ClosedState 0 238 (0x210002c000000400000000000000000000, 0xf7690002000000000000000000000000) :=
(br 150
(br 100
(k 6 10 0x89dc8d00df69c229c4cfd600ac74554255d444b4fe098063b80c5a5f9e50ea5a3a9be413b7452346346bec886346be91878265684d14131118e44a5070e3a3eb2309)
(k 8 11 0x2917ba8b2048a5d42c9581fb099d170cf13093302462bf91a9a17ac69c1343ff8a099d751989e2ac688e122e7e026565a26c44ca230905907fb18b211cf178bd2b18dc4113294cebf8d65f2755aca2497d64461e7a34f54269f84a7d7f0fc0ead3a959187d7fbd01e9a3eba8755687b18bf1411b18ae6f7d0fc7a971a26cafda3186231fcf0827f9e48d8c3d0efe10b0f650991))
(br 132
(k 8 12 0x4386602154890f250d7361d466138635924173a8cc2594c55c0483d079ace52419989346b2087cdc791e6f02e624d07cd87a0fc3224173c98a8c38980b83dbc550b9be6c6f2be182a5737a8c38b1390faf204b5f68d736023e3c817091e5fc174d8734c0e18bcc789a3c93a331709011fc3d4d0f6efeb07d12ae1386460b875153dbe89d7f3d0ee2b3113a6d2fdaa998aa490f5f)
(br 162
(br 114
(k 5 7 0xbcc56a9f84611beba8416aa48dc416f0f1a41f1b41226231117)
(br 84
(k 7 11 0x589860a82ad634aa4c301fb36d71262ae1e93e4547156ae30d5cd3126227d89a8d6651accbda1555e6c57b11f06357197ac3c87e5a6248c47d8c389350a201a0b0bc87b9ba311cc64e9cef62ed62602e441fbdbac5c01f65b0fd9667c2398d2764cc59164d49b130826349230f25)
(k 7 11 0x1f0a4a71731385c63488d8c821e2b97d54038a59c0f2abd8299b11b783e14988755f550797ecdfe1e84a669515c155f551469c43af8c646118c66d35690f4900f411ad2e41514f03ca40c1983f14330793c5e6d410829ea25a38cfaa20cc1faada2977)))
(br 147
(k 7 10 0x2f0ed621f0c8723630b416a3cb91a25630bec63f8245dacbc7f0781eda2383cfe5e4db0c470b8184b082fdb38ae6f87384c71e2b8afa6612d7503c0f5f0f40ca4679e9d4679e8be4426d0eda222e3792c8b3d0f4d)
(br 141
(k 6 8 0x874d81f9269190ebe699d4616d10fa65e290bd341c55158620f491d4b4699ae1c9b8f34cd786650957)
(k 8 11 0x43a5ba9a839874d9a619b0838f8591a92c0f3a8ccc6acd361570aeea2911ad67514d58a21983db452c2be2ac4dd30e47e1c47d59348c8f34cc25630a485206148c7a628b084abd8833470a4f4330f03cc36b5700e698a6b66c29030a434b1a5f4cc33a812492f14b5ab988ad872b8c357d302e5b363e038bcc34d02f9468ca128ff0ca122d0fc8c7a6ea46078c528ce83dd4629051f60bfb84446b5857a6aa5e699ac3d08c3ec3d0883f42ff295f89))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch535 : ClosedState 0 238 (0x210002c000000000000000000000000000, 0xf7690002000400000000000000000000) :=
(br 102
(br 100
(br 130
(k 5 6 0x5f2b86f7d3191c4809e15198c07002f2c76f7d05)
(br 162
(k 6 10 0x1c6e109409f4097189e3f3bc268c6884c093e37cabe9fec090df204ea9aaafd024224f9a302423c60df4604892bf467b57d7714e07e9ca76a87e1805155f7d186eea71163)
(k 8 14 0x17ec7d08da9bc1d12e1c1f2f8750f6a0eb7809cd80e0b8230af8ce1537c3815449140fa2c50adb57da70e3a69b2d1d2fcbb81316a1c1c4b4bf23a0eafbb8555716a1c551f43c112d1de56b1f4232b849a21103a1efbca0e8443e550c1872b87fb158ebe87b193637c385abe024236a08f79bc895683f9132d1d77c30a3053f13623a311caa6fe1090c50fd1088ff941d0146e73948d137c8255fb46048aa224397c2d53844747f24f9770620511638f)))
(br 88
(k 7 12 0x258747c6225bf8d10583fd62df4eaa8233103a46fe11848460748e8cca0a0e85f11bf8bf2c78aa32d38711bb284805932548c70f7849fec041d07f3c211c2dd7c60b8123a68aab59786f86e3fd3883c487937378a62e2f8fa44d1ef8382b481d6ae9832e9828ca3b8a4d8ca3a122590e011f12c4c6f52829c81e427da0e4bdf0746e4b45234d)
(k 7 14 0x25b69bc2b09030c9f2de63232b2f134be37b481d37cd8d20e9bf0c8cadf4a30e23e268b69f27e4dc1480a3dc4268b9c82b29e240824dfc23f824dc8c14df8e2d5f11f50217bf8523f9cb6f0895290bdfcdd7c89024de0ad2052448382b48591f2f4c48f139b06947df8bca57abe09a248f2683912bdc30e91959a20f8d59c9314b89a6291d0b4fe4d134b11)))
(br 132
(br 100
(k 8 13 0x1dc1ad46ef863a72812c61bfcd604e1bbc38de568bf451c383e573307c635a12039863a3792a2a3eee0790384a7e403bc9ff7b4720bf2e1095f8bf414040283aee7a07426ee051130c058f186ee0e88d875a76828084f78e21315a771d098c8c18702fd771d7f1fcc300849deef120eaa8dd72812c677873102ad67780a3c54ab9be7c5b1dc551ebe0a16105dcd181087e56b4b8be1ae6c744d8ec3bb87fb2777cbf052fddc05f48911c566272879fc63053da1)
(k 7 11 0x2b090025fd5729044d2b0043df4870282b63269c90e1fd7c46b218d7c1604412f831633bea97e2b59331116438aa828fe31829df4436828fa620faa99cb8ce00a3c144d0489a772b9b0315765394097704d366d040901edf1ee523d8c0920a6919021aa3afeeebe014d51f771f407777f973d))
(br 137
(br 91
(k 7 9 0xa40eb61be1c0ef22ac0c6b4fb38656b3bc3f628cfbc8e850a08582941f1198b220a3a98ee091bd1e7c4c1e6d7ac23cea98f21d14cf9e22ff593aab9f0b065057929cfe0e1f97c9f511da189)
(k 8 11 0x198018e9583a3795c5df42b2085697ef3697c886603c0478913d61e3a458f23a0a0743c0a01815bc01878155c2df402877547b374b4043504cdd896b570794c85bac3c03fd1cf66cf58b806010285fb118ed3f784a892200c5c96260cc5f1fe8ae013928802060e018045e24eb0062e0721c230179df01d7c6f00c5e941448f59d74e0980689a50b08af201899124c81d2f7832a5a6899a503591d3f))
(br 142
(br 72
(k 7 9 0x5f45e689f44b014de04492a97cb92a890b8ee4b8e58a0a5e02b7c97951ac5e1ccbbfc0888248bd54ef020729355771526254aaa48081725c1f4c550b9c872171f4cc7d534086e17a385b33d59749053f)
(k 8 12 0xac6a222149e80a7e1dd4420bb9e86305111a32a0b60ffd1773f811ca2b3d384172b114b82e55093536b4ba04dcfcbc249dd44511f8e88d7d01d7d8d1f422c6a20b8fe978d3f050447a524b90e31828881516bb9e8fe047f104f4559703bedf45560423aa8b83a6b7f3f2f0b03a468287a52fa3fa342325d24f72ac6829f8773d00312fa6e2f6aa953f888e595004c505773f8159))
(br 147
(br 67
(k 7 11 0xdf41bc1274cb52f46065c14a78061226896fe00d3cac5c7f004953923003aa2903006ce4d3fa552e044471014814d390ffe48d096c0c0ebf9229a963f8b9f81214de48f08c1fa0e3153d02962947c91a812fc267cb525c978d0748dbc0f04ab92e232d0cc14fcebc3ffc5a385f61f92d2ecf1e92004e44d4b102f2011483c0c4d9b004520a66203fd9de4020f4d8f413d)
(k 7 12 0x6561efb2221c01c4824fe6a11a5c1604444d205dc8f16bbdfc20c5879e8007de124ff350f4c30184c681e099d00c012d7727d4a00a3d24490bb582a889a28a78ef7f2f0072270a887b013be3c1ac7fe8fef2b818b848f657813f12c26c38e1158bcd8812d26a58884d071352417848b88e1739259f83f88c088e5e3548e924b33976d))
(br 152
(k 7 12 0x4c883534814442f007fbd91cc4efd1093f170f49500c24fd2f0234554812d204c481318288eeb0140200ee803366200805e169004d3ce588177744254415848827a348297d374d2128f93746963492350404da9a31a6945510f0334498a09a4960adf45f22349825e24808d2df05dac6949053f09262179682d9f4cd022f4905976d)
(k 7 10 0x448086901311a81a704021251bbd36248c81488f426c088adf7f3f01fa3ca2a9544740a4d101095109ba66d304bc4d2a8c404fc4d004c4f494515790291204f4a22a40a452e00a883f48148a5ca325d03de6f1fd2e81153fdf113e612988ca69714905)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch550 : ClosedState 0 238 (0x8010002c002000000000000000000000000, 0x20f7690000000000000000000000000000) :=
(br 147
(br 59
(br 95
(k 5 7 0xee4a84fb1297a0807fe7897c520978021285cdf20b8963c27076d0d)
(k 8 12 0x1ac640712b389a0080daebc1287c0ece4d87293562ea546407096de3f1d43526bc09d9c1c5fc87f603b38c8020705fb6b312db526bc1ffee205ae21236ac2c0ceb85c0e0b4790bee3d246f871ac0ebc1ff16378ba950d174f412b7839812ac4a5e16bfd02c79249f8a2738183eaf396f1250e43094042556abe3c7924afe4343fe8a06787235e504bc1be51f5a7723e343419558ad5d37d90e6cd6eb88757c8f8ce4a3586b3949438d60235872018103af6f9f))
(br 80
(k 7 10 0x3fa1622ca8320789fe77af9f12a1fb09c1557ca87f49f08ac8fec3d22d62110fe8e305b9e55645f62542215cf87f4955905e779f3d670112b1395600b39ef5f2a1fd1620100d2e7f92cce5cf2ab21165407de55f201d7cf8787fcc12b63d0e0078c950ffb7ecbf0ad2a1ffc50acee07fe54e4951744a1757cf8ba17b1056ba171284603af45e77b)
(k 7 11 0xd2d0a3da39011444139b32cd02061ec3fe07f4f6223d9997a23cfc1a02cbd05341fe0e2fec47a7a19d40347c084f4a9dc444f36a051a4127b30446a88a793620a363c343dab80ff8f3f4d4b0441a02b33034f2d4337b412733c117b772901cbda09f46d2088813fd6edaf61a9a07f4b203fa5ef6560080c5716455f47b0d9517)))
(br 154
(br 172
(k 7 12 0x1703a0814eb8812bfde45c5417205bc7907e58217e42fb6b291fb10f2451f038378f85daf620b81c8dd78b11a816f14a28ad98170446bb11362f5c54d7af0382822abfc4dd71526c07e5bc2e29451f00f98b074306fe729041472f14d59664316647d90dbc524fd0bf2476b8d0d6436f09f671c3afca53c03938deee1e514d90b82e2d1e04174d21)
(br 42
(k 7 10 0x171632abd2c2e2921ad10c9a3ac840a4381072049a2907ec4291a526cc3ad1cfc229d7bef22117b781a5287566a82e07249f89e815107fe4087e4812308a1f907de40e8640836d692de1dc3481bf2901)
(k 8 14 0xf22e2a3c86fb5d0b9082100b384243453c8f8491ade406bc4d003d61b81071ad62248a4056622a1d5879b32bc0e0a03a195e5f3ac1c8428a78ce2fcc080bb3a0a6809261b005660fed0da41b3509a021bed0d9eac05ff6725514040179150020f9005e47c08de406bc07c902f20e268ef02038053c8457b596243670a4d6adbf67f900b1bc53b3af563785c6b2f0bed65687e6049a5581ca4843c8790baf570239e0bab03d982a074991a8151204a4140b908291103f24786ebd583387e60467ab07438b)))
(br 140
(k 7 10 0xe82194023f620041c292ac020e361dc047ef425ccb0f5e008a8390134902ca0e0a01dc4073d1867e5581da4dc01faf35a328389a249e5a6ad2d0c51258e40e52ddc9b1c97e0852be5583960a5a7b48770715e67ed1ca48082e4b4d21)
(br 161
(br 101
(k 6 8 0x15a9c5f00816540295a9c11be8fe578c4d5380fb03fcac0141feb13f01fe1b2a162c9ecb1008a22b7d00457b10d951621b4e2cc8605d711b7)
(br 108
(k 6 9 0xbe0f8952a5b888fec412f96677510fc84e2f2548ff6281fd4a9c88bd80e6cf145f4e17b4ea2ee1a6fdbd74348caea43c68bf4693173d1a922b21ccf01770d)
(br 80
(k 7 14 0x2f4860103f2792f4878608c0a1190c0acf8e016fd9fe487147042301e72562c60ab8857a169dd0c0a175dc419501391ecb2a70e436230e41656fc2e87f542129b96407ff59e856df2c827feb81f5615aeda821a706c3c711bef87f42b11a3217ca1c3c1fe0e55c691b0a2394905950b)
(k 7 11 0x5e814bd219680ad22883e2139b318a1a2cd0205c5510420fd5787ce40443de90c3d288e6cc117581a36026b894ba0a2c82cbbc0807dbbde93469b07dc942c3bc0af43f06a684e0d25eb07f8388b07fbac11beeb8bd0287287ee03ec02c583fc03ed5ec4c31bd70b015d6450dd79d6558d97a4d23d1a0df707f839d6b110d1455939dd8a365888ff628de19828f09fac771b072537))))
(br 91
(br 141
(k 7 11 0x49af5701f217b38393e33f58cc57d9742f8f1bab36c2b8d83e4571245202ce0cd24236180a524901af01f7734cf8cc239f8cc47691bab1fd817a381ffee208af0f2ad5e8edf3e056de1ff03eccfd62389ccf1c1b08f86de2ba588e520efd6ce1b07d70010fcb78b300ea85e016f0ce352f47490026a3306f901692945)
(br 157
(k 5 7 0x2c6aac9e4d0a4f2430a6f481051fc88e26a041fe331046c03fddc414debd7)
(k 8 11 0x79558de3237909562595ade420d487560fec841fa0280af20dd5807f9b92c27f81fede324592c875c2c79022925bd1c6eac2bbdc1fe1dd1adf3e23a28456ba38d8c81fdcf837a9ca497ae363794e528a42ba0f23557b31ac2915de67c5749050476f9f01b6f2587f42f470b12c8d27a05bc53b24093429012049a720ff21af1664e05fda45794709e862bd9a58472f0047366078044579bd03fb1b03f28a42de13d041a06de836452108d4541b3291f)))
(br 175
(k 8 13 0xf8360e5247ecc148d8526f1fbd0f246578d9566a020a594299b2f41bab4906c6a024a1028ede1711d4e52425eabc1b21d586a4a2c9ae2527f9b8e19f5a89fe2be569dd6094ad79232b8f242f64aacb78950121894422e1441bab0d6becc232b86ef40d0347356862bd2494394585c37dbc90a385802bd5787c691cd586a69252bc3e251743ef28e578354973929b86a2ad5f6636036ad0c218697a43599c8f84e0d2529cf)
(br 77
(br 189
(k 8 13 0x710d8ae0290dc4571b8b0ae431915d0e057111c84a723b7c6c710ac71df1bc310c55ab5ac6c47218b6f08eae21c95c45715c140d431929c5647211706d660d92847d6aac6c37aac6c8126ab8ca183f3a8cad35613596b4b33487e9aae0aeccee2ba69c90a58af0df3f5a46569ec0fb13f5e20a7e2d1d5de44711c3fe03ecf745a383fc0fe888052b0f67e6f47eb10e6925182d287b3028ae6fbd1b07)
(k 7 9 0x10edb71250d2ae3ab880fd35ab06b662bde8ea35b105c6b490df68b790519079bd571a896f72521c16bc218155fe0d6cc875603fc3f06f5928389a03f447af2b4df73e378bc1a2bd1cffac0ba79344407f617da4b785c2686a5d886f1fd84e6f17d82e4b07d91a4d478b21))
(k 6 9 0x10e011fb1092871f21c026b660fde800b39c47cab009a892d314839286a26838287514d58945995a782e4b4d21))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch569 : ClosedState 0 238 (0x8010002c000080000000000000000000000, 0x20f7690002000000000000000000000000) :=
(br 77
(br 157
(k 7 13 0x32447810265f028bec17da89c1f6105e45f248bed5e8fee028bc57cb6e062c2fabe49e2f05f62fabe48f03e20145f64f17a0444d503fcbe05f51770c6d507ebfda9024e0fb0140fd01524b3008157c44bfa04845f7d611c572e014acf7475104e1ff88f1ebf918c5e0fd0eb468bfdc1fe63157f0ff9a617f4cbc07fde85f662884a815eaf8db15492050404512cd24a35f051b)
(br 80
(k 7 10 0x25c8d81270032e5da70849a1e55ecc0abd2b027c8093c8d2f970157a248093d44635d27d7a46b855c79ad814727c07fa7c7f65abac0ff17d805bd1a45ad48655f2ae1aef33f5a1ff0b335029a55c05bd2f48221ad1b0f)
(k 8 12 0xa178155c4082af81f7a01ff022357cae5e09af45ec0e99661e0997cae5e408461b7f0163c315d7a454f81fe4f8320ff04c1345758260ff17d826570841feeb4f83ec0548ef43510d680fd0ad5f2ae1ff63104132b9082d2bc0a295a56a287fc206b4b67c195783fd1de42ac2b6655807ea292808157c438d816f4630a82d638b09cc62fb0b51c4c27a075407c0966052b632051d5d2440a195e430d4948121571349e0785a572181134b)))
(br 82
(k 8 12 0xc3635718c4c4483fc420e2488912a392ede0ce244a8d63d32f09442128841c0926c7fe469c89646269a0f28e4b0bdbc4cd92ed68422f07430bc9e6c974244f1566192a384a485e4f06607fa3848380f2f6f0bf60bf45a34a4e281e824484792257f1a425c309630106647490040fe78070cf2c607b780ff07bd09427d91b2111293e5fb670a8be2c9a59203de277f3bc50d3b7a7c34d591a267795d645fc8df263ad475d29)
(br 67
(k 7 13 0x83e07104a99f7943028ba1e48ea46719c5494c3248195111a5de47c4ba485261a6c05041ef41ce067380934c77e12027548e4b31bb892633152c229249f28e294f284631281c9f6678a6d43c8fabc010707fa09b2115a96a9f670075327dad5b24683fd1dbc4c129b9664098c040a920c6ee023b828382541295f)
(br 132
(k 7 13 0x1fa3b8539356131afb214ae8023f5a25c1fa5fa9d04055f0709433c3b2466128d300a49e47c1f60fd0222a25124f23e2609fd0107bb8ca24b0c04cc3cd980726ac796c974011fad10e3cb292e02328061fa0fd25d24b36193602820143ff598c05dd7c1f5414ede2a4bbcb66a40ab7ae82a1b19814942fa6ca4231366dbc7c13d1f20fd25d24be4107a1)
(k 7 13 0x25372cc8101144141ca70e47f01412908447791bf640a4ac27da3b7ae8962794829212182947016f1f1fd4e10a38384fb2853e219fe44f04a9c9f63e1e50c293c80861b78a50c290110de6a444eb8841ed4010245e294314c145481d4d022921d92fc29a3bb821474f01c974e288364210a2440a380a281ff9f6f5defad)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch576 : ClosedState 0 238 (0x8010002c000000000000000000000000000, 0x20f7690002080000000000000000000000) :=
(br 100
(br 77
(br 85
(k 6 11 0x84021229d8cd318c0431e99de63053bcc6026fd098900102d39dd8cea029ba02b1ab9d4264d9de638901090fe8050921c0ac77a2f4279e2a809e2cf024ee1fd214f001dd0981)
(br 93
(k 6 9 0x1b0fe8420146c1d1c473145a924b0380ff3c88e020517590156644ab40e06e24042407bda7102925ea045c9669884020507f1)
(k 8 13 0x1aab21e1258c632b3b850eaa480cabdbaa9bc3c15a543fe15ab9bc5c2b8358aaf8d6ae0a01631ba0feb1a35d42bbc81c0d82aaded3be83bedc053c474a92a8da7751ba8f027e0d45ab204ff19d70d4b4dc050ca6c77809f9626e2e0163c0203fc82bfd4d88907faac4a6a3bc5cfc6904d7a056b01fa3cb59240756441091e0b5a58857b482fb8e7050d31ae7216b014216b00fd7b87fd3ef312ae070ab2a35f392a3191d14369f890100b1e0da1c630501bda709)))
(br 82
(k 8 12 0xba8e372a96ebf170222edfa29c259150b233493f89b1808e7a287da7078445411137515c1101002bb7e21c0f53808bf40f2369d240177150993e77088c90103d4ed6fa065215ca11b0fe78ba3a9dc4454872f89de813871ac0c11d949b876b57224420723c4c8f538d7c66357d3195c6ea26e3c3cd19ae1cdd19faf3615f5de596f427c8e2e9e2bde819570d84e543dbad4fde03fd1c1953aa4ab3f121742e8e19a9c69179fe70109)
(br 102
(k 7 10 0x1f4b53da546e124a895b715098b538c94dc243c5a92a0f81edc55f4b52240402cab484d396a1303e085ec1edc24cc011becc0701c5bc60ab4efa18e9dbf3c540861ccac11acca02ef2612e54b7771307bdd448080a210df77e3b7c4b489b6b3bd9401e3770911)
(br 132
(k 7 10 0x12a26171997e0036e2e9e67afdbd74595096a0fd392a1fc7bf0cc2e262c801591701c07fe55641f2a9e40f434e2afa02871bb81454779309ea9c6cf591121c02eab2802b2b1b58a70518c071e66f9d663c3c81f54ad26f562403ab69ced4dea807a759e70109)
(k 7 15 0x4a92afa0905a12663e8b831a3fc01e7091629f07fd1c2bc33beb14731a4847df07258f207fcede701174f5d0df4f00adf2a1ff678297731848887e1102969d982a0a0184c1715017d0c79e22b2be3e817e705c4c3f93176fd3c0034206fa521f9f41402e7f6e019bd08060089acc0801170f62f6e9123cca01828458901a704c030505aa7e7015909ad)))))
(br 103
(br 88
(k 8 12 0xa60307eb027bc4aa6807fbd9780981dec1fe09ca848692a03fd62df01c163407fc1c578d15e5431487be0fd69a00849574700626068095c5c00ea8560d2240d1c030683fc1c242c03915490102a9255055f05ca65581f6122385c9616ae3d82eb415834252613a98c347a1814f101014ae9a160e3d8f600a4ea8f695172589b68af0b1ec0b47491ec250ae169a0ff14c050090c2d1c1c134ad4c263c5c3be16de14e9c937b5504a2ada49a8616134b75)
(br 90
(k 6 9 0x2b22426824b97fbc04ce5052e24855110f85ce57db43e9ac24c3233858abeea10c463acde3812431aa342575152340c7b130d)
(br 89
(k 7 15 0x4311afa0d4736a6946b791a836601df4de0a1dd044969090b0773480848680d070d20d152988921b484ab802055f0349626da208142fc38820d398dbd0937e1c88cbf4915298962646afc6f97cbf49d51518c96263492d4d26da00123df04a0ff0be447e1490b047be12be216922a08cac96a618c8c960d136f0abd50adbc128583643ab376933cb1470d0975)
(k 7 10 0x1b209f6eaad370346901ff03fc04358c019a4adbc09ffae251b17b5e2507f9b858bd092f56a3502b6888570a8560d630bfdcf4f8576a578560d1907fb78583775b688d0ff81ff03ed5cde162e0d537096904c4d150d1bd4e0489bb5533704dec6308cdcf15a9360ff6f0b2b757d))))
(br 106
(br 93
(k 7 12 0x98430dad4779034056269eb209b695e1915ea42c015e8566d130d470daae5f0c3d3095147fa03204dbda26014acd3228ff405a976deeaa480b13eea4b302af4acd50310d7a1a0e05305a1b6ab85305a1d6849815981a47a78478f6d43134b)
(k 8 13 0x13d651c25ac8afe27e1607e2a4aa98de4b136d01189b7ca9fd640717a5f55df3f8588c085f18c536f2ad681a0f4e092aada0d1101c13ed577cfe47082ae08752036f2ad69925307a70b2f102411f8020521c0aaabe14f6440ea9bc97e23792c444c6327807f764fe045e366048d5305070b068aa6702de9383c504fa20a044756f47d04cfd64bf025a3ab9fa98e24b136d1142f0300486bd130d33))
(br 130
(br 82
(k 8 12 0x210705c17e32258d5c25a1c06420b806660e6aa34070845c255d340f02abeba520480b0f0ba28540b848ba1703ad0122e3307430524e0a80c23b558c250df092a2543095d124520b0a40c31a49de52121e019b231a49ae0e12661053cc520a68a40853cd571a6a3fc210550f141ad24331ff90f547fce122e02036024305d5c240084a926a1382c9b24994248432b8c255f1c33085564e21ca8942e15c92438d0485a28433e8b8445390d245207271575)
(br 88
(k 8 11 0x12278b802d1a3fbc05219388628f7c920a2aa611c6e4b5311c8d2788e122e16ae05183a9a482af84d210dc04019989e091743ad05c6990c1c2e5fd0492185b7816154994c1c0b538872a2fe238cca120380a2fa634c27e71c1594fa92561cedd096526c095734c12020082f198afa058aea65588ed3079300ff58f38ae7bdd05c0727df094337053a9a4893264215d4c0793434b75)
(k 7 12 0x14c02a9b5c298493c845c0147b2109170c60725938c666daae00e377f6d14af8070510886160924256085242593a1b6a9802ea9c82102959bc10a24fbaada9237a19124f37afca454027deaa48af5593eca40e4b276d93021d5938860faa6f113c22b2910cdf893710c2b21170975)))
(k 7 10 0x5682e265691e5681858340344e3cad034f04ce54991e262e72a9b6a18ad09bf86d13334d086068f0064d0b57006875a086496dc122d62062c9622bef859b63c4e040864f042321824ab90d4c27bb860d14c430b4d75)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch593 : ClosedState 0 238 (0x50002c000000000000000000000000000, 0x820f7690000000000000000000000000000) :=
(br 137
(br 91
(k 7 10 0x12ad8dea91b08410dbcd5741b12c526a4ace1485242b301b22f790e081a948087309149080107b3677f05207b3096293513c12294521030f26a10c2294809a92825a2952f29e239bce612228026a52425a08e4fb0526bb6ba285bc6e04b989f0d39949286fb32781abcd988a35016306a5a521618c77a9a7d3852fe09d4753ef090789)
(br 97
(k 6 8 0xb319d0c39dbecc9f4e719821693166de29030f1d4034f08406525a279f467a3868d5d31ca4db43dbe81617f40c35043d886ae16033f4d)
(br 103
(k 6 11 0x896f063708584b866e5a9121626c6a6e4ade1e1715c6e26889018587b785df409269f82301ad8d435c2d346c258973)
(k 8 11 0x33024067e1e62444a885df4e6042ea9a28c49f8064d11e25740585df409019f81e1155de436ba334e288241ff799dfc2b9988f2b9994cfd342942486b3031742ba99fa68ea3ca9574b324c0212a3134e0e0ba3289790665d191b0cee65d02d0d3302d090d5dd90ccdd1c19812a25a7f07909330ccfd356401c254458bc8b801d8a39e458a3b380636bb4e04825370b096c2030d0f35))))
(br 141
(br 97
(k 7 11 0xf454d595202149b41c6c0706e54350393828452107a8a86228f4d4b43d08bd649b388e363d490b81bab2da5815498d926ce3d074d0da068f5052406d596d2c3d016921a5221845012d85852238093e8d5b3d6f0f)
(br 157
(k 7 11 0x752242423fc02eafe0433727754d056b20aa4ca7e23998ec1518a60949b3ba9b829f8fe095100059ccf6425123a8a412fe0b9746c8499a68684d3acef00b1bf8580ff88e75b3da813defee626812297f0d3d)
(br 142
(k 6 10 0xa1487e0a6e2245a02c6d86df80a4a28490d28b09a85a00acc0f75490713f4902ae2e60b22126cc491ddcc143f8b5047f0d293d)
(br 102
(k 7 10 0x34053f052019b28801231350c5b053f37027bf09c2c37090d344162acdc9cfcd4012c4c31a80a48923792cfd345a005c4011b270fa1ab78586a70e189b1a9bb78863549090f024e60d71c355b490591)
(k 7 13 0x16a274cda123882c88fe10815dcf437037e23ad4a5f8d849b80a028b51212e3220e289530918aee0918d05fcf40a66cdc4903cf34dbf949e8494d112e6172484c8833b087f16b1e38ff42d05fb8e448522fd458b16cce138528f523df4404d496cf40b2d8783d16426a59f1c07d4882318bf59d8417ffb41fdfb83d670783f40fdb4549350d01)))))
(br 135
(br 97
(k 6 11 0xd48a0281e6ac20648cae11cc819d71b09c63ccaac3cd41492c3c842c0d9a86a255bce414544f1349e82269f8064f32bbe8d0512a16e7b32cd3dbcab2903)
(k 8 11 0x9509115342ebc81e992e82d244f268245cd4078583f0b0a2174e048cc1eb2e203c095d0245c34a707809470c2134e0f510b3513412028a61a84a4b681246dbc9c29e34149afa12534fc6303f44d4504dd57d13784c692121722ae1180a02c8c64dc29828a6462b8429923450a7b20b19a715e154cab871af02c642685826648e4432d582e5585a282e4900aac5457a649c1ad26340924a68680f0b51c73575))
(k 8 12 0x2f8145f190669c93029265fa90c888be05071d42a445d64c0f42ce60e0a0a4b40abe423a95726399d6cc5d1e95c1e83b98293207138525a1e82af9a80774839a080fe76fe903b31c415912447f4488baba42cdcc0c1469dd624754d07930020223fd0115910428905ce6e23785c6444378d8f349255cc5645d401b7864399c9085d39d3808c0472de32a99515e905005a2864752883d3c4912990f33988a45d2922915055fa5))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch605 : ClosedState 0 238 (0x1010002c000000000000000000000000000, 0x824f7690000000000000000000000000000) :=
(br 137
(br 91
(k 7 11 0x6c10b4070200cb4a414969fc1b184d43c9403117040fbb816777f07c08037f16949089e0840ddc791aa9c81772d3949e77234343c0d1ca8277bbc6a05fd0c46d3869b78429d67771f0ba32778636f3953f1c1a6a0973c4229452d18c67237bddc290d7f1d3b62e894d45d190f1d)
(k 8 11 0x154ddce040d01922d38eaea05440303a063a89a42109e475169c06a5d54206950c67108e818810b0840c1b29de54d341c1f11554060980d34d4fc4ebb8346fb78e9d421b55bc829a26b689d0336803df1d3a8a60d8584d34fe440d0981b4e37873679309bb8130d0f0421d1a8588621611cc1a265a0a48409eb884520687a180d290343c740c10b080c03309a91e9303482c2031b03ad70b075841d93790ae8f3f08f79230d134de9))
(br 129
(k 7 13 0xcc1a88859077318a22bf0206a16ae4085281115f0cc0b4988baa88064094c810357007be1265cee03815f10c3a3065c7903810ae167f1994d341c468594c0d6342ca6057711ac68582326d7ca0d124160e91aaea69aea7e07e3ab35f00e5fdf24e74936d730a2c20ae9a7ea6937591)
(br 141
(k 8 11 0x10cd604b4fe271fc04c34d43d447f0f8530583a69f8570b3a8fee64ca1c24b69a80b3644dbc496d75270ea3e2bc0e570b08f496d134d3f911fc0d42c1afe4d0701eb61fa289a6aae09f3a62ce78a4169a867350d2c878983eb30b4fe0f811fc5a52be7a026da1a0384ddc548dd98c2930981a4e1e97cb63889bb8f96604c9c5f3d770ea921eb386878c23d05f77611eb887a6a16d326a3b8351ee2265a06cfc3885e3a4c81208fcf4079b43430c078f496d3f134de9)
(br 135
(k 7 11 0x122a60d09a7e2bd320d271aa9a7f22161f84d3f3509a7e0687eda4f22261fc08c2e9c6a9a7e0af0b4d3f013490b03607f5c536bc4d992ac263e4f22ea4c81613191322606acd82599dc8d0d190b0f102108d426824e3082e99130d1aaae4c899fa68131904d578b73cc84d0d2049a7e21f5d324f560609cb6139bce584279309cb65703007b619131fe9)
(k 6 9 0xc7403045d5d20c8757c6c1d2cc33bc8ebb8031d7f075341c0340c1c19c1ddc0b0fe9212447910f487e19c1c751911166e722fe0f0e63f914d13)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch611 : ClosedState 0 238 (0x10002c000000000000000000000000000, 0x924f7690000000000000000000000000000) :=
(br 142
(br 103
(br 129
(k 8 14 0x141f03b094c59a08181ccc8fec996704fb5bccfb82232070942202ccf98a80ef300203b6b9ac8166d545f4208080edae637c74fc0ab98744a5fd60f87a28ce034dafa731f839932feb05e720d24d4407a3122281a390454584173de64222a033503a039921c9417bce6487253cc44540af185f2639df83d28b297126da02035447e3a055f47e1fb983f536d05104a20d14df6f47d0a693273eb68faa200834fdd4032980e73932f71)
(k 7 11 0x642a0ecc8796603de80e01cc8ebf824899c664950ff499490e8a828027501c2e5e00e9c1e7fb31122e0d838281a3f07aee0f51126ce0bc1c7fefe3b5a2646a38b68fd24370c6fa2f0d4ea1a921e4a8731577138f8ee8d1dc8366bd082bd730d525b4232497bf851752d0bc7d17e28a369b8b68518ab88f4fc3d510525))
(br 97
(k 7 13 0x149683c03b308a3e0d99c0c7401b383c7a1e8d828071b06cce6a7104c8e3d4518a511d19e1a52139f41ba09788a873b9d46a1a921e19e679486ca81eb388a2ae6ee14938f8071b0ee7a6a28cdb8f151eb88281aa3a485cc520b98e517a094969285e208080d2902aeaad1d0f152b61b3898e610184c641d0ba3fd539532ae6291505a5)
(br 100
(br 129
(k 7 11 0x34764d441016e23565228339d00ffb75f82f441cdc03df40abece80ffcaa053ba2e223503a21be2afb3a0e3e99fa20a98674d5640b1d4fc070028a0fd02cb303570195482b281c0f2ca28abed3818ddc541a31f79d6dc0d02aeeea6f82b3ab3c60b22ab60a8c8b28a2c9ae799e3bf59d659630b11)
(k 8 12 0x5081c038e8534e0609884ef0705015569910822265a3bcb22209a9c7a322cb88526a0f4074e01fbde1eb3bb838f81e71174224063a8b320b8c6cf0b19a71fc0a3f814547f028c8886fa7453134e2f675fc1e940b05c3a17475169c8900c74d42040ddc5d7f075b57d0063a055da7070dc2cd49147402d043ca4773f8141cf6b4078580a0f590381e6103c4cd405075fc5980ac6161e237546e01c14591f63773d25))
(br 129
(k 6 9 0x71a844cc02cd45349839b9265280ee31a08b92710b41a703fe39f5a94c5c9112f16401fbd4c6d73138d3072f3700f4a16a176f92590e46e03eb073c653032d3df0b711181)
(k 7 10 0xbc64220b4a198f6b419414f4940f6b44a8a1fe9405257108a3fd49e805a571094d62c0fa9c253771094d407e05dcfe7a3fd73032264c9a87c065fc444c97d3d2853370c21613350bc232cd49022f3533c5e8a7a4a921797a03204bd469e82bb87e6d1e889a56497d389205270027a0fc045f4a38c166e02846492f3d257f07)))))
(br 106
(br 154
(k 8 11 0xf81dcecc03b9829020db26cc210506801930bc1b0719282036610c72b63886c1c15cd5417a04041fc1dcdd3664892202204e7a4169422e6473cc87c40df803cf2adfd36205ee65a0501e941332bd2df62261fcbc43598162c3be34bc2b205dd2a17d3c58e9774a8990597d387e5bc6df49532217841a701452cc02433573002d0514be9c6a91550552fc11261ffa78ef020232514363386c5f60be9e96ccc91dd9d0c6719f24731b0507ad)
(br 151
(k 7 12 0x55cc8f130515c0ff5cc1149132d07cae37f49323cae89d88fe2d03d2d570b44e2c2dc303d2d571fc4e0210cb48b749389a480149044978c6027a1604e164499dcf4c6101377f028392816039e8793b9e8f802b50263d01ef0263d01677f027a632c0acc133ca196d684a03766160e00494008e45414309b815375b0c282020a82ce6cdcc2c8599e0b45ad55)
(k 7 11 0x74c0af45697af69c8900525624e0f43409404355a0fc955ae65e095cd5b0206b0c911ebc9be631be8a13c1114041ef5fcbd0447a2674af6c4811e6f47943ad2d3a4bd01ba73dad09bc924a914c26e23bcc6fe7ae614c2782010705)))
(br 103
(br 148
(br 137
(k 7 11 0x91780c00a284aa50956c263fd7317a25091d4122f6f025cc09098943dbd16afe02c607dcd370c21af49be60197a8acea50450c859cc249a262e0037afe0059c369a050700f371e84831878484d01bd9bdf416ba97958fa00f9cc612a23f9ceef0300d34fc0ffccefe1149fa9a2d374af5493f407c7030d1d)
(br 141
(k 7 13 0x8bc9a17ac7868f074345e0fc2dd2bd04c353403c256409269f80cc889270343cfe18cc31f80859cc1f4486848e95ea08fcd70a84c35361c2f218747f07c45490901026450d4d350bc021140624011c5249c3e618090d490f1f4120041c3a7e9aea038c78f7523ef45484944093edf8ea733f0105)
(k 8 12 0xebd1d41a030fdfcaf0f1300653710983647898c800b78023aea5fb98a8288a2f269ce12025341a80732121fa685ab81d0b2545c4a868d90f1385d792a4d991641d295bc2c644c10e1a01510903e024d7d2fc1a4127bd08e27078582718c1ade163202764175213809b793ec8fa3f03fe47270baf2f4794d99124de3eea0789c1fca8e706b7858c892172549af3321fe9b1)))
(br 137
(k 7 12 0x1f4122f09ba66100813377e1e83d2f9b1343d2f39410375226874ac4d391e9f8308e9047f21ff8c64d8ca631dc503b871ba6184bc0209a69c80f6105c4c7a8603c7aca778025a05abe18472fd83fe2296cd848680b7d18cf443a6f4c8f15f0d842fdac4740ea2c5fa0d99d945703fb1625c30109511540f00562ce1bb52cc0f1d0b10c03fd0e2c45458ed7886b1399547c131703)
(k 8 12 0x4388fb983eea185d43f2640dcc1428ba806e7660f3ce3e170b4922a474242c2a9320ff09f63e170d12409030b5703e248586807fccb6459558f82cfc04ec87c0e8785a8ba839411bc0c7e0786f4807e8c8190baf00e642e27620e81202548ac9309b88f416e289a6d4103ba626a48924d438d0dc1623938486e18ea1c47a127e024050430b4d8cda679640717f2028e121aca1cdc441371e816e9369d4ac2f18426da01d1c24366c15c3c2c090d0dc0f0b755125)))
(k 8 12 0x2f4ea3aaf7741d3f8b41d052f4ad098297a0b828768cbd2f55a0aca04c0f3c78fadf1f6f4ea07c09de1204ee86f8101edf7a1bdf4140b0deb35a13ce020e814160e817a4b11090202038287de7204e709ef1dad0315a1e2d03cfe0996de812a4878b5d471e980f7a12808ca039d625a3e31d090d12a0a2e8f5fc3d0955a6a1e15abd8f17eb61a86784041289ab57b86b20e84a02bd0d092f4448640e028aded28ea22ded881159c043afe008f8123d05ada763))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch627 : ClosedState 0 238 (0x50800c000000000000000000000000000, 0xf76b0000000000000000000000000000) :=
(br 141
(br 89
(k 7 11 0x159880949aac16ea6e004458c8988729b70a764c414af82a67d59cc16026e1a0e216810baf82e2650aac8b0b0ed1629137501a6a0ec5267520a4cdc6ec44148688b350dba8358b0daf8e22b0a4344e44290521a265f0dc7629753d)
(br 85
(k 7 12 0x16e0b070a57c0390ca45b10c1c3242ea108be071580e124ff00eee22c1c26dd2a0b6be12320a17c840d4dc733a90eb86a371d4847fa4ff4a80b0106d7d760d6ac4205c5ad8358b13b7021750903ff698090c4c64b41e82526ea49dd95610dbc0e008b8c89a681080842be0710e9b8b133300e12131731)
(k 8 11 0x732ecbfbfa6168c5b44581a2a0e0a09a1b7e930b43231130ecf40437188b20998a880c82ac8fe4d0040e0a0937012be638541c2647b1c26038a8098868010d2842ae7222e0455b212c8380b86828b4d402838a52d838ff4330b4d44d3f83eb9b8268b6deac6dcaadc5473379107f370ff49fe428b4073cc4d07d715b708a02838aca9e88b1704ebc618083dc31322c3df70715310b)))
(br 105
(k 7 11 0x2f866174c854c40be755d9f9b827755d888c9d8021e8a86427528f4ec188b232222e2604822da0622e221653802623d07b09170c4ec45d4840442c142ee2cce21a8ebc2a0a2602854ec330b811753b3107)
(br 101
(br 157
(k 7 10 0xe66209166fe12b3a4a8cac8dc14010c989f8009dbf811809da6852211e2eb15013105631ebc6b423228cd48c190d4540414341302831bf0c42c21134d17c6b99c841463b64c707e909889d0d190911)
(k 8 12 0x268c81a4e222611d6f3e268b4dc08968b2bb3b190449cd4018090ebe00464148693899882d0145a1991130fc1a0ff26e48836df5c570761a022c898c89cd4014344c3a9f8b75f83f7e63e8c8766a3f0d01311517c0c89c376415202190fd809098c8b43fb989c076434c418ba8fe2717c2434dc130580a312b0637e15cc42d2626cc432269a0298427f8ae62160c86b6730af8310fe89869ae6719cae5f31730b43249817cec8598ba8489375271121))
(k 8 11 0x4da188fe09a690a3d0582c5d091619d79763bb70363b6d5d8bfc64bb00a36559d8bfc335d8f47b0907e876058b29453828d859b9665f032a71b050058bb7116b28e0a209591ec584624ee7403616ff663f9d9e2450a202978b1760b3702e9c6c147885988a8ea0b0ea3f93ee64160ccef64340d3a82d290b3d0522614858260d05998660b0a47626024a43f0e463a96d4993751121))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch634 : ClosedState 0 238 (0x10800c400000000000000000000000000, 0x4f76b0000000000000000000000000000) :=
(br 129
(br 142
(k 7 11 0x2f198668167b087b3f19966a24693e825e1b9c623020600a63e9c689243a280d04dfc52f072710193e40fb30871496983c0859021d9f8825ea639a746a399883e36868fe44a518cda811fa785)
(k 7 12 0x5285514360883e0fd4808a22da1914360ee605eb2e22286c1eeecc1106c0471bb16c2a28ce4a2360e0a0725145a700a411ff802b3029c89d05510cd0c1c59a087e87235a0ee7c1bcfe510456e7c7c08809db98e642ce846f402809660ebd0b3502c0b330ec9f058ab98538a85838113bbd00a03af0e63303994a94c038289943030bad31))
(br 105
(k 8 12 0xada71681b10ab4548d8475a0e0a409685948a3807e95d0a32047bd0b52923b07aee1e95838faf81b0500e161f1dab892071d8980e00eda02b3495f0f4761bc8121a3d383d681853b780fb070b099496d0581ccc5d124f2161b41692261520292be1747a937a2a4ba8e10da71a15ae97a43458dfa752160e3e2f87b7a762051c039bcfc5e1605998f23b00c1d746f3dad31)
(br 137
(k 8 12 0x3e2d0076a85a280f0a3d050f40d8f20745a7052447a5a1169d220f26e8a7a0dc7b820a82a8a020efe462442c208584685a29e86d5d05c8b98ec9914e954529dbc3f22448b67863b370842fc1598a2539c88c04c10cd4428d18e46c058aa8d14143313afe95f74ca1838183d23bc842f6acb647a76069440aa650c0c7ae62381fff700e64d933071743d6305e81a76f104ab0a92332864a90a66054f3daa907d83e7947f101f67ae60f43fe01f3da03247dd160ff00e648533070b31)
(br 141
(k 7 11 0x17c1d8c87cd4398f8ccc4028c6542ddb44c7aee221a81c16d25940224af80e9523050261b490871616edc8e926a5a0e292be049b75704985b7018b351f001619523d49ab1f0af5621af092b7130936eae078b03d13493787ae607a1fff70715310b)
(k 7 12 0x39826730842e9c7300ccca23d770cc7b2a08cbf520ed7c642fbc8be920889d5bdeac9d93e45dbb99a8e6126dc491d802e73f56098c8730b4f8a9883b538182a0043080deafbb9661862d7e9c7c02a02477a0a80ecc733b7f0cc1119f69149d0c94e2a36125da17e8e404156502d0a3d5f8b050cc321eef60ff1531075d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch640 : ClosedState 0 238 (0x10800c000000000000000000000000000, 0x4f76b0400000000000000000000000000) :=
(br 103
(br 142
(br 149
(k 7 11 0x13a556742853778314c7300c2939db04c649c41ae94f746c63014345e138091832ad255544e4a308aae2178a612195542e1ba65585c09559b04ee6291b0bfd37d8260bdb1a6e2651c5845101b70a42e33165a07fc5301d56d4091709f613035ce7c530b18c01b6836ac019c5b41a26148e23d630b2711)
(br 137
(k 7 10 0x7414032d0955400968b60ea2828d81b169bec370eae84e2d178906c0103146f6114dc95542331990f64e4cec81222939286e1ec2475744eaa88a4e019b43db398434245c6402946074e045a1a30100c6c537b12bb8035941f20dd946546f62306c8a55250907)
(k 7 10 0x4701fa4e36a529403388470911c9c646c370dc240988938bcc8031b528031b530a34e8888c9d1b8c848b8383602d285a0c82d02869b848b899388bec05248d9322d2494213198b272502ff03f41c110940d118b2709f731121c94253d97e5a848883d28990c988022d024462401168095b113501ac2851b4717315d0e5b0d09251755)))
(br 148
(br 137
(k 8 11 0x538093200a281627a919c3e11c2d3eb61bcc8ff5cc3a868fa412f27478a685b98994d0af049dbd0c4671ebf80b18150c8089404efb3c5f326f860c454338a8b62d8644c1fe6fb067accf13404412f9909a022f02a28b80ff56cbfe0b8942545151340732264368e1ba759c1b4cd38369927a92644a170de123d5d191d00c020054c01050040e9c068288622828184863c31780a063385405fcbf2742403fe20f92db980183450b4d07)
(k 7 11 0x552862028380a02a644c18c5e1a33b980988a8b8008a81c2d7a138b462eaa604e022d02868028b8a89dcc499383101537510e1a06e198e3d2980de8f8b605a942e1fab05c640fe4d010d170147f188086e074d0b1502a1a134355c26752725))
(br 139
(br 137
(k 7 11 0xa40e640e09815f70300e0a225ad8203828195d18c132ab80b868282e26f602e0a2a13a11918a290d00d3682511f8a20b82c347ef60b8645d0b8a852171303d088fb1364e5201aa8d7498f84c2903c300c1cac0400803363e288980229032d)
(k 8 11 0x9407e022d5300e7e22c4cae079b250b150ce22098c82d0b1515e99010af1622aa0540d8b5711736264a4e05a1406339bc0b951512603550d4062ae64cde83201aa81286c382c555c044024f321926416986021b3e2a26024166e058dc7d39d08a838b82a5d2989b0189af4ab03936263227d7406cf827324e2481d4c04ac398b85e8bc367c654dc59394cb430c139b150b0033209c593928325302c671339cf86f0b33c549c87fc0d671327111f))
(k 7 12 0x15408d985b55146565081a56022a0a458fe0b152d171440a1b0830d0d80a4d6656144076613c9888820290c3d09c639f6f010d1861a510d763c30b9566ef4ea0e4077e13a09442722dba3fccf84435ccb47c0f85856711b8e6a2064dceb2b822eb5b550d171d475651cc0f95bacd80d87f0c478b5706c4703ee2c048b130d2725))))
(br 100
(br 139
(br 101
(k 7 10 0x1161f0901fb759ec24051f47e03435a23c241104ea827437a37c4dd680ae8fc006fe55f422b223a5417e9fd8c85bd17e6ec2ca82826c32030b2a520077b872900ef60a121a5095af622c84bfad47054aa54d6ca855266b51d6421168948502b2b7e03e227c24441f07c0e258b2a8262280803335a1293cf60115b773)
(k 7 10 0x1cc893c8320a19867aea901951e4661180dce64190f4041c5aa7c051f40656b412cfb984a952fd260337335524d3e398e6aa6610942665e834e73e3e22032760e152843215022e73e3e34c7779815e82b19118281eb2854ec31cd97c32f22159546150701ad5d))
(br 142
(br 129
(k 7 9 0x2e013a233193726442a5264d94a8cd687e9c3b02d599d1f0c2b22e6a5687c00e76b4ad2147c0684049b9773a560ccdc941c59229c4631d5dcdf03b7075776101f1966dd1858c1b9e03eef6a0fcf81a2e330911)
(k 8 11 0x3d0123e0329cb23d05072553209514f43d048c80a5480346060e6f5a0eedd090504c125a13fc60ce7d393f2a01feea04c3f6274f6d58ddc330c6333e123e22028054508cb2335a08850932b28f4e11192745908cf9a8f801ad5288177030428da3d394211771f37d3a120d87c50e88ce2c7b428f42b3d84d68283ae80e142b237070fcfa112b051ba85415f834b4214fa74118641f643180e318ceedd9ba7b0d3713a2081ee8e6ef630dc639f0d110917))
(k 7 11 0x1527a02a02fe051b23a01030707463010f4b4010304a3200946060e0a6f5a03409731f1117a3e03a01028ab980263bd068380a3d11c7a37190020a028040c1eb574064165471088d4b400b1803068e8ad59014f5ebf8211a84222e601dd86e210467463050d0917)))
(br 137
(k 7 11 0x524a974149397684643f208a4271041aff420eef4ea2f24d8c525602004e4190ac933f016508629ed0fc040c35959045214d1864199d81c5203369e009cc2f056c603862e864ecd90fa547f198593ebaf2460dca7b21bd4c7c299527d745fb98a1bf790b2d)
(k 7 12 0xab4f8854266198420704901ab108f93e21af30c07d9f8eb362a164a27c5415f22a1639cf8fae8633797b3e3e1423e07bd003d6b5753b095758f81dd4cd4c110a8eaaf142137511066f208c58590852790ecf202318a4750683ec7506d083f411068f22913c22a101bd33ccf007acecc62975ab18cde06948989e0097e8b796337858f81985ab84c295f0950d29752527))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch655 : ClosedState 0 238 (0x50004c000000000000000000000000000, 0xff6b0000000000000000000000000000) :=
(br 137
(br 97
(br 88
(k 7 10 0x231d9a600c18038a00aa48c87e22b87b830108ef246430d0b643071d8198a4300c86217b0e3d5d320806869e7580e4367251ba59f710d63763db759c9523bc919b8650190821231311e363553c460647836f22653434b)
(br 96
(k 6 8 0x18a12efc2c0fd85c764b1b93806316fd2c7b37730e42507bb473c21eefc431cea81838de48c3f67b377d)
(k 8 12 0xcf4333f8c0fdc687602d74e60f67eabe839f887fb77b552d3cb5418ecd57b7d12c4a04d632a65ce8233bcf0fd823bcce8979ef65d96fb221bca786e28390c203934b4f057831ca4cdf2002af0693004afa639d57d18a0961cae0380eae989672128b44b7b830d6d04b93271ecc549a58ddcc678082e3682e03c3521eed49e721d85c0c6793c04da6efa19e2f936bd8799500c276e36f1b2c255968ef39e1fb0ec0b4b0f314d5874f0d41)))
(br 103
(k 8 14 0xb8186759370905c7630a5868021b079168ec510c074a026438bcf0d0c4678c906020f132fdaa3616deba1b5fc170921c114b44c27c8d83c2dbc9cf115cac1589447866e079aa1f90dc5786de0655c83010048cec25118dec5048ac045df4832184e7586e74ec1189906d38902ca686967e05a74130d50cb41323006a93f02e1a6fb1b6d9d7548df0c2845c345d37350173)
(br 88
(k 8 12 0x1a1235c842c3ce08f3ae675300342108075c860602406ba225754d640380e4bd92700dbff111d6574d4952bc4b210b1bc96ba2e9a833c2cba2696321740c11bca9436162780415f680c9646a60f4e3a843573d99803015312c0604808960d435d3104206109193a0b408de3b5d01cb10602430944638f4c1202fe1280ff75d09ee040ef14e309012b90c65dd88ef246ea1180103433337)
(k 7 10 0xe3989dd4270c41d83f60221357317047961e62819d91b838090b7542cc41871413b2271b85cd4cc2fcd5960ff4eb3c230c26a07c508ef2313641c24ccc53642419ec9df2421ace821cb08c026a07ec641fe2e08f2c436f0f5d))))
(br 141
(br 97
(br 136
(k 5 9 0x7312d9e6071b01a827a5303756072dc9892249a833059f8921a0f8e35c1e869b13)
(k 8 13 0x6c047de1ed04ece1b5dd4819b386c0435c702d96b61a1a88a0f6a6ac6c3f1e88acb0d5b47177962105d0b1387faa9f109c161baa1e81fb0d4707041017d049d57d314fc0051c26fa3fdf1126137da908e7e23a09e8a17d198496d26c0306b60028f961509e2869d9e262868b8420a9242e0548ceeac675785409f9af43451a83d3313b3a485ceb0799693671e9d80859673ac7b673f068767ab6758f415310cc2e27670737))
(br 82
(k 8 12 0x2490c23b1079b4cb12487a26d03e6d6c1084e6a938e1e823191767f2c3d0b8add832cb1a8862187e5bc4504415229b8c8455d2ec9cd40fcb4907f07d848f4155d156195dcb3b136124d8d71c218d63c350545063e6188c8a820a78883cc55d21cba13962e024391e1045f26d47f82e8304b5cd84bcf07a18194307e4233b0545093f41f923d4a3ff191701130095093bf86e111bd7616118d9d7492193ba8211b8589ccc77c8840aba0985596798d5362e8cb2ddf20471c8a08e59099762689a649c7051707)
(br 102
(k 7 10 0x16377d001f11b8493823370ec6e2598a6fa2a603892436f12446434b1b8589603f880e6e4e7e07612a65f93c470927007f83f4420e1190d2c08634fd242c23499631a03fd62126e7a2fcfc3f2fd8a7aa2fcfcbf6f430ac2ddfc08967e4618201bf810a938eaa486a2bd164f3696db263682e6f1b8082e07210911)
(k 7 13 0x6c19354de960471084c45c04c189ccc13bf82a278100ff6a8626f0627333f02a5b7f09c4115813d03c9f05c64a602142177c50c041ccf4b02f9e37878de388b80888679fa58f1276f91004f42c534881209c1c972622da26002562e2fd741ede20a049f13b79e81e36e0f023d0b0546f1e92e8574111e9389673b54026d07533fbb))))
(br 133
(br 147
(k 7 12 0xf4d88c2e8693e7a0f67c5d9ea987b5b5df4a3bc823e914f4429cfd4c23e9bb042234a0e046944222c3e845d1ecfb781e911e84f868cae87aa620c0447d2760240091959c405a08240cab26c02a3358c94c427222e904180ae8441f42ab1361e052840464107443c9f5d104122242e90d17)
(br 97
(k 7 10 0x3108c230291c11bc9bbdad823070c41618bd9b8a8204dc048c0d1f82dd8338a8d48c23b11e40d3121204145c2d9181e23050f4c53f10641470d4478a1a1a95e670b879475b0312a0f79237d013b)
(k 8 12 0x230880a828882a47020c4845c0882246b1056ba11051700ade4e942ba761d8780490988fa7662829067d2317010d05c0b88c982e6a24e2402b9dc5d33f13e127a027602e2208ea9c87f8a1b4464c14071e56c0711c3d630b4dd6f440715042222e068fc9f3d3b23750d42e9f9267a760bb061a411fa048c1a84147233db10c6de3d0f40a95b157434c52480e49233f05bb)))
(br 143
(br 97
(k 7 12 0x2babcba0994e64131740d95010638b1608c4c508692af662ae87a4602fa09806230193152910ff47b2ab62a0795c260d83ed4471421a660d8b41fe1efcc6209d4dad7815498096c273211cfc0109e2ae85c84317cfac6213174031e98a1b420262893e1619278a1fb02a034949d08d815010991869999f684b624a4db413d096c2e8206826614bc54f07)
(k 7 10 0xe1a3a9e818ba68335010d2ec7a04e84341d740484c00be835017f2d8a97e091a80262422788c19a7833c5a1158083868b8321a2e675006ecdc1c5d86ee60262398239975911d4421d41f23a918ea7301073d53))
(br 139
(br 101
(k 7 12 0x1cc0084d4c005c40107ca9838a6489c44c642ba184c750507b0b5dd79ba531fd808a832af478e4ae478381cf9858df7e60a3c0e572fc0425cc434985612ea4222018011913026320e1e44d620c8441407ecbbe62e8c8d40454570370911070877e218593617f51f607090129c5d19ec8122226421a18a2302264421088a0a791afa04c4282098860115c50de9)
(k 7 11 0x34a50223fd150db980d330327eaf5285436160a8226f760e0452c13ebd2ccc1ca58d8f6175ede516088c5992ebdb98a822088a89f760084222219b58a9e660e40d26360fd2064fc11109d69439cc8113f00f9388de2c0fd4f07bb0757485aecdc1be41373f2e858381fe81c9ea101168750b11731553))
(k 7 12 0x1324c0a884444c1c244644c1307075b34994ea919d1e322622422e04e4410c98e60a1cc2f520b8c8988a98ea0138bd9350d1d415d2fcc2cf419a7838191d4190088c2c591bdd839f807755d9ea98085c69d22118384e07004264215350d170fa0b1506a2a6e16c662d952191b0b214b04c1315108b8a1010d82e370ccb61b4b4f176b61b2307e9b1))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch674 : ClosedState 0 238 (0x210004c000010000000000000000000000, 0x4ff6b0000000000000000000000000000) :=
(br 148
(br 107
(k 7 11 0xeb74801dd3700ff5308d75dd37d11aa3a4b21cb6b1377b175d200442ba15ba9be2932ed5882d818330faa0e1d5aa323a5bba4a7210428a5ba86c4652c1d51437eadd5e5bb1191169c626e16124b64210ae8df992aec4426e0afb5413d1d7ac0705fef34e0b71fd3fcad40158d79ba98df3733c5e821cb5403d60de947)
(k 8 11 0xec1a0b6fac5316d40d104051cec133aa924b5b2c532132d96299013b7be911c0dd1e14ec1e91c1c3a299d8cac14b14232eec6b14df45d442ba832260bec3cce87fc1c09ca8c7a43c9c80442bc838f8f2008e81c54371d3aa8541a486ac1e093206109e63c1c6560a3d2d6c2c0d4059c4789a5865013b084ca871d63c3b1b88a8e02f20efac6eb64a68ece00898ea0d791dad))
(br 162
(br 154
(k 7 12 0x568bf41da3077d21dddab43f2384bb05ab77e84bf70bd9021db6ee8ffcbb4282fd16c3f20ed193f442958a51d1dbd8518e85ee8ffc24a50f95a0f87e4de820c54b5e155687f54e41326c7c458ffce99b3b8303f26b1e6a94127e86a1ed05ad5f21f4d6263a5f4ece91fed36c74130de264fd8b14a6b139949)
(k 7 11 0x2b4d4e9386ec940a37d05a6491bb027d37504bf262824e95da0f08e852f09c2822943faa3a4eacf928cce1f0dc5d31d6515a6a2841cde2601e84ed111f05e5fb2ec7b472ec07a1089ecdc7d6fc5045427bd50539146a55796c94528387404a0c83762ed2c58983a33aa8722242c1b060e3e16d947096d94e16b093a504bb01f77d3e9833b9b))
(br 141
(k 7 10 0x106b63df480e24e38e1070fcdd9d61ce90c5e10fcb1eecc5751d092639b4bb0dd30701da62d9760e920a036ec1552838eb28265d8386d132ec1e3c210cfa60eca28eec752c69dd88b1a876eeac69988ec4397dd9a74a0e02316920352694c13b131a6ca03906bb49875b9b)
(br 85
(k 6 10 0x296d507027f02ab88f8c42cf7d2014e412ea25874039c82dd80601839bc3a1c9aa3b704a58f6d494b13)
(k 8 12 0xe845154282858761c82875d40e92c2c4c0382876b42100c4c019b828923b7607f4c3b09cd81d90a0fa6ca0a568240d36c180e72060247f23ae98e842098266c0a068e4120690adb0606195a60962ba8ed19583a3b0920a6398f462e8c8edd83b0500ccaa30c8ed6803e9248745d74a581d0b11574644dece90843eca0f803dd9887c8427e849bb1de089cd8721cd68d45681d946f2a9c8f86fed138701a121efa5765189a48ad5d83e48da339034f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch681 : ClosedState 0 238 (0x210004c000000000000000000000000000, 0x4ff6b0000010000000000000000000000) :=
(br 97
(br 76
(br 82
(k 7 11 0xee7c2d15a3a1e160ff095cf9f315ec03ff1a1e17aa5d9ec13fc3c2cdc07d9ec8727c7fac5c0e9ee8c09a65d6f61166a7633a0c7e84041ad687cbd009d87899872590eca16e1e6c9417c969ca0fc877cd6a76f43cd68be44181fb798f0bfa791d8d2347)
(br 86
(k 7 10 0xa312c39aa011d01771b704b8e1dde806a470ea8ddee6c9304213a38705c13ad11c7c04e4950b5014767158594180af4dc43daa0cf427c82f7a61c69c9180fc83b8e3907c883c71c826b16da311a47c87e427e83f272462b784359dac8233db38d532188995967adb508e2f9830103)
(k 7 10 0x5a817b54f06d03dd1688e4603f659174f9d2d57600447033e0b2751cf40b8c2df901e386a8723c239ae1a58172383e40db4371eb84b707ea4f78619d52719ee191870dac98f619d645f746ec18588379124d41ec5f2ce616b4703010470307c8b40b81f94713589186e00f7c7be1171be5687f869f26d4701392f)))
(br 82
(br 68
(k 7 12 0xf8b7848303fc20fc1de809767b0960e1c793847f23a1063e022f68c7b7d0460e1cc7709f414e40f14fb05c70842d3505c760ada03bed050e87805e40e87fc2a3b168f85a0fe4070b4ecdf216ea876072b05836507c8f35109244183fa642ca01f4c752c0ec3c5fddb0c47c053a9c71a2383b470fdcebc887131089f2287e4041e7b61c03f6f3da2287e4043b650ad47798f058323)
(k 8 12 0x12c258055b0587d974f540303ff654b8d072021dcd936cb7a0f28eca23d460bc634d6c03790fa58f64f9dbe9188e239c93615fa8eca4d9961c43bd9f4e44ff09dd27541cc380c971a07c047d8702e1f879b11cf78605c146a3e9db2deb68017b1a7364a4d968010fc91e0a4633c04871184523010fc8ca8700de8990115e79ed030b4227b6505d514223a7c3f6471a0779e379f0b51c8711f3c0343f2bdb693a6d00876070500aca03e511d747d3d82c4547cf2b83))
(br 136
(k 7 9 0x44ee0262e1f116d428130b1e8f6b5628e213bf11811266f935444bf6ae28131947ce416fb54607263a9827246569e01fed61a4b68c249c503e8f01b6f081f33f48cda0fa4c9923392b2f)
(br 148
(k 7 11 0x41e285f02278f6370e46f8a05876f600f7cde0df7541d9edf46abec187aa7354720bfab202fa0188c0df90a09f29d174f17867ad1d80ab6328151d97f70dd40cef3831a27e814e4070ed96f42d8622a47790541c151d2d45c32bb5861fb00ddbbe9f3b017d2b)
(k 7 12 0x7b106fa560ac5c4414812d0fbaa2ddf5b441bba140587ef5269e1ae4cbc6d03e3b019319c2a0b9dde8261f1dc1be95cd85e4f0d5a108bea0c7b05c49d51181bf03e0b519da2ad18d603269e01fff0859e16b01932f02e00ea9c86ded042db461e7853a339c46279b503b6d6b5901930556da307d5a3b01837d2b03)))))
(br 85
(br 107
(k 7 12 0x25856410a7de9f09004832102b79e80740b16319286e28250d091061ade6180a0e10a595ae8560962ff12c6fc213fd8c371477410348210a5b78780941842132b9b0569e6f048180090642569e1a9d4248c10b68da5e419d5bd2c3163c462d4bedcd42183410ea2620edd3e4a1a9d42518c190863c5050d17)
(br 102
(k 7 10 0xe471831705012831727c0907e0c2c37de8de120fc18b95cd883870e805bd02e0b06ca0483f0736355066f1f0fade0a721a1b81c0b688e8bf06bf97f02068496a03d1442169f3e958b918651f0e8ed169946f32ea8f9c81c5b5847e0c36c4803f4e5b4843b260357efe04c5cacbf81234b)
(k 8 12 0xa388c60c5cef296d5070235474aa6f1bda237d2878461598bc26a62828573a62ac83e0511c18b8a5910d4b2008624306167141def9d315060a2e0e1a1061cee0511f0e1166a2f360428b35028b8180f093162e6a774b6d01256048188c689161917a14f8c52f534b590bca122e7e440fe8845d0bbd2878ab109a87223050bf6c559170d1305463378f9a2ba1b9bc3c131a81339411f4124123083871f21d3a4613124ca37c38de150135031e8bafdc1e3165050d17bd)))
(br 91
(br 107
(k 7 10 0x23a79bfc4a18b286540bfc5423d886316424584d6231a10b0425610a085a2307f802190843247626e07426212d12c824a194d44210cd80901032b04b2b0d208ea12473e1aa460866c060851c8cad3c4d80efc23a7dd48c244743b78ee3904c4706128794723874153)
(br 77
(k 7 14 0x11246ea08e748908ec6841c9f130f2138b5884b751044c843a958265b3e3a9ee0e310019f75d5c480a8313a12f4414283ce8f8237508ef42511924232c40a570a0e6c5041c540d500d08945a0acb7e378684a4189a581319415e4962c40b0a58908395841d089895040383fdd64e8142b759f0ebde831aa2b8385b1235b)
(k 7 9 0x4b20e8a981f539f344082832b01919f0d0262514c075b0a91e889f209c80e6f9b13a5307231f004a12093a9f0d65214a60f9b0146a46777a0ae748e08cdc2b9d26c9623533b274bf3705b1d91dfa9e897e0e8ec341f4b0963e151aa122b3b239f75)))
(k 8 13 0x4a7614ba4f94c17a980ce8904bc5cbab242824fa5d0b130012b0311816177d0172b1b5040c2ca09182d894b2f0463e824de06564b5dad0ec0edf4ae6c1cc29f50415a142400856ca76fa477a00e8591958489d0270616059195beba84f95ce80041ff0656165080ffce958b96ea10555a161dce878c52c870a080ab7acad7b1718a2e15cf9ee74bc0033fce0d40449138b2d235c603b3fce7d07427178b421d9175a6f0f2842a4a0553aadf101fb35a96b41fe02af42f1320dce2f019f2b5d0d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch696 : ClosedState 0 238 (0x1010004c000000000000000000000000000, 0x24ff6b0000000000000000000000000000) :=
(br 97
(br 137
(br 147
(k 7 10 0x16cc210d32193ffb6d642f1f8ce610d9100c866206d323a23c6d461903032250db38618dbcca879d5778e7b50c47678bfa5906436f2c2821c83c86d18e80c2186c0fccca0e18b63acce08725720c67790d8f23)
(br 156
(k 7 12 0x18f7e63eaa78bc1b66ff6396b086e2862478d84b8e3d84a7b7709f37f0a128ca364a82d3d4c18a781a46067e0781fa32b0de40335b0c536530de40f3c87e75424fb5ff3de128b41e1e5cd3a9f8e0583f0a0da99c8060b0d41)
(k 7 11 0x6351941883e664c5499ae1abca0b08d89957085d31b65251842dc99e6c38219c1eb608cc6640c0f03d6c0f11bc8e61198e7223fc7ff3227c598e53d3311a70a0c53ceaa6611b6521064c21a81c3097ac85e418b51c7797acf99be03f25eb2ce0687ad83232a8c32f630a4c3c9323790c53f20a984641031058441931b1d)))
(br 141
(br 88
(k 7 12 0x26ab494c9d86cbbc51ecc7099388509b6ddd186b8da39ec05ffd70a3dbb5b0ae75c2a389c7c29839ae36c289ea6ae188bf6d59c733c9b15eb292da26661c44c0709243621300f1ee3766388c3a2b988338f4c89d784dab989c49b4c898f8c5d31868f314304d24491270c576547eb8d84911b15ed0a09bae0cf3389623207bb5b0b)
(k 6 10 0x42b69049c24a4db475811135433c502cba3d0848d119e999591a59414f18241c7bb857de2085946a0b85251eda41ab97906418ea10c185e38827a26f0c3a469b46d838f130d))
(br 129
(k 8 12 0x15c085392160c2c655cc4278456c4e3cd6cce792bcc4cd760e338f6f20ae222e01fd110b0badb88b17b16dd932171eeec195199989080708998c511278b6c203428b9a87e01f2e22b99d653c6709d0620c2c1f2e22215c6139712d1f061db0b07c1617e9943dcc87c16823d82c456c6ddb9e66b9cdc46a8238889368f265060663560c7cc3f5320e1483035703eca1fd8621f5307d84312d51a83267201f96547c289203e5951fae0eb0a4c1fed807c8ffe640d8303071b)
(br 135
(k 8 12 0x4a8361615c069e0991cc8661983633b5a927c4e0d8ced66418a788c5c06d5d94991ca082fb0d94eb6462ee8cae1b310b2105d761987656322b89c2e248842124c596c8f07e9980347927b433193b4f0068f17d982766080d6c8c490c22fd0c8e8c2ca6282cdb338f00fc85cc8926606360e4283b2b1900e39b5138d85e0d0f0e492548920f82208185b639b60fa6139cb2a79325b13c82059fe08a6856501cb65703231f)
(br 143
(k 7 10 0x98ae490b4462087a181e2d0c898f87a3174d3c611b08d0c0db69825e260e4994c2d07e38b2db4881c4627324c85737c8bf43096b048b0322d338e822b988626101a141f3d29b29da190721)
(k 7 12 0x11e5734c6c1c3e198331107156ca193c816eb858f4a685391f4303247d1838060ca1907363e260d81e429cb1c7c338475e2e018f89cc93e8b3b40e75110f6eb324581b3205a4c445cc729bb45d9b4985a118bbb18e5707e8ae03d18bec46d1c58b54f018b59c03d19363223af330ca41cdd59362669ab87fb5fbb5666980fd8b76b29c8f8ae2bd985339651b21))))))
(br 91
(k 7 13 0x1637613013baaeec427ba9da983805a781befcc32160cd781e849c5dae9880e03a981aba76421d49c01d3dd54c1310c19131d4844475533100e0d07e9e03d0ba93d88f84e0b02b330458d3fe9acfc2d5c2714d64330b130d4530bc2cfeec430fd241e2b87526608ae5b65230fd26c48149982464305db2df8aebb3f0b8d217525)
(br 103
(br 137
(k 7 11 0x2d34cafbdbcd74e8161e0e84c8661cf0d5d2744600bd3d56f06904b5cc6d3399e6d130946c4cea8d43c9c0f868260747836c20afbc256d99d90ef932b24c26538d0e504db4e28e24698e90d6c1310cb4e51e07b09a9790601a8dec0309845d31d14d0c6c5314d0c67858991822a388bd64489865d71b0b253f)
(k 7 13 0x27c4e261d85e26a60393f5313ba80fb1570233e08a989c4c7c274294c8306c0dd0d589c58f0a99f8580dad73f0b8ba12983541868451aa4a4db49c4c15e16a67e1108d0b3f02692936d27752503f5342ab86a570447dd554532a81fd8a98d9820167ea627b1231544429e885c752709c273f0b2507))
(br 105
(k 8 13 0x254165d1b08532475a3aaecb1a719176aa5d9b94a5d92acb88ae2b8da264a5d84e9444032256d3308a4a4aa2c64391b064b2111f0b572943e0447c2376423861cb28d85ba80605a1a8c8f08486ca3621a648eb40cec9740d908cf2b508c858440655c368f0b25bb31037aa08fb2a72c85d78af23bb0363a0d8cd5c68888faa976088f9663662138cc8f4586c2c23c3616479262f6ccf764a399d4dbbb3b112213b50d3c1d1b129821d23ad07)
(br 137
(k 7 11 0xe88410859746c2e898790b21232541144ebc0e8d846279e165d08f32c2a18c785228e83a430337190468642b4d46c71d04b0a5d8f019a8250950f1c0db2a3c51907a63a8a3ce38588612b28cad3638ec2819c68ffd06109184686060e01843192648cdcbf0184d7426485ed4618312ae60a3d0c6434cd943d765018d88f431ca756521230b31)
(k 8 12 0x29419138981189d38460e3b0570b114377662ba421889c0986475ab15c842c13a5111f1d57645428b7113640cd25b4449c4c08dd5761399e3226222bd1e2608445108c99ab8360dd588633e2d5c645bebb1c86ecc48f062671623f6eec13a48d8b2799c4dd6c1c2c94bb03e3549752ecea3ae7a2857710193357311a692391d4fe336514eb7820e1d5c457310998d753f862793307c70660e75194421dbb450b15d760455c4341839981831094360e1601f9071b73125d40da9c621637bb8555))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch711 : ClosedState 0 238 (0x10004c000000000000000000000000000, 0x124ff6b0000000000000000000000000000) :=
(br 139
(br 97
(br 88
(br 73
(k 7 11 0x50195962f656aecd94a839531e8399870ab9585962f632194cc299fe4ad0a9ceab1403411869b07e95a15d723c1c01ee8eaf73286025d82c1e40516b43e82c0454423d8ccad790e70c013b9923003ec1c542c0730c0707eb3857c3af3325)
(k 8 16 0x23af0720223ad006463e166ec6d4abaccc1b03615712508806d31ca0d8a56165d90a3d01998430883e44d80aca563d1665672320a8082a4a0cbae15d31c8d85ea8390180894031b47070368e08c0c1a661335a150306bdb9832c6a0d5c2146bb5ab8d85aedc406d0d14572185868429095ccc23a98d95aaf0832b1908ab81fda98868a361672568044199ab577461af1a3ff0bce503ebc195e3d82cbce46c0d54003d6a69f915c151b118a602e2254f62a1a01c6c4611809e8021b033b))
(br 82
(br 154
(k 6 7 0xf20a466d0afd3e95c684fd21b84210090eb4059fe427e90e2c0b779cc6a08361189884d5430555a070583)
(k 8 13 0x8d5e88c2305a6cc79ca183ecb8a237958a3767c185e9567a35040ac1f5cf400f06ca0a9b0ca39c5430ec667a4686ae9b28089ec84e50f1482218144306178e5687c56e782cdc1f1eb981b9b044170e33c6d0d54c500b2a162e8a2b48c009ca6c1c1f08eb5cc434d9224f21ce101c5390cf3219e3c8441ccd7918b898164f80f410b3727cf6e600aca017d0033e3e76047c70e1f3e856160450c87009c80aca3a90e8f8323c51715))
(br 76
(k 8 12 0x15363a1be98e0101ef4f4670ee02bded1e8560bb88767b6e5ec79aa2b05ce6e2377b9b0e6132b2022ee22f5f45e6e07cecf48c0fc81f59568080fc1d59060e0110cc3229f406b40fd581c21ad0ce4557d680b7ecff219fbde2384c0e10d6b683fb46a3c0fadc72655a1f98b00380a38022e5f760608c7c08ea8368e0e02cbcfa6e5d9ec1611550bf5bdaa784f36a36d5f4b5498e20fd893990adadb8f6118051e14e50b2f1711c2e7b7339)
(k 8 12 0x393683611832f0e53c1bc085f8a20d8afbaa46398e6117504f9cf00e35f43dbe93c1bb993cfa478a1953c0e6de6c06fada418e4832d1147a86399c43db99b8f48ca11f5ec6a9c8881c0df8071dbe8b403be82822852f465d54f003265e066aa172f4ec7f62f4ed740daa8ededf66c0064c729e004172ad1c997845b68153fc80c98572b5b62e0c468b9cbe8181d45405f47d05430c55f6b4dde40064f958a7be8bc5c14c7515017d3b232b))))
(br 91
(k 7 12 0x1ade20839cc335d837cdc5811ba95904de1d454df0c1b0fd0a43a08a8385928bbc3032165f8367c7c792ecec84473c4151b0b042567b86cfeec1d743783637cddf88c0fcf83e8e837a2fccc4d8f81cedd43b0a9aa41df8fc7dcc110ec6442250437e159b29e7e4107bb53)
(br 137
(k 7 10 0x73178e628416ba004b5cefd942e9d80109178b9e20aa64ddcc8c36848bf0b36be8bc41006fdcc0c03a64dc50b98b81e161d99c0f15b78560eba1a00dccba06fc4066f06ca101070b3f)
(k 8 11 0x4fb781c0045fe2a9f732947d02a0e7e164a1cc7c158150546cfe842c1d740ecfdd43a959f4234adbd7415cadbc11354542b018e46c1cfc2c3b00c6c00d1c16360e5aa7c3adf9e27e162a20811833adf8020071444fc7dcd4c01d28ae4c809daa8260a82a263e8441c2c2320de855411048dcc20c0a32162841f1c070321c250706a4ff70808a8a14f8c9420042272239f15130d17))))
(br 148
(br 137
(k 8 11 0xe4562e869b222ac60cdc45002ce1b09e180b131feb98b1f33ad32b1015322380a2b3867012d86701450bc0332b113171b3ae850a802262180562060ff54cec1bbe82405d480cfcd5027bc339b95e0609fa0fcb3d480a0867eea813de0335f620ff552ce02049f5d4acc50593209d7864ce45055a61ff8675b05c797f49fa1a3a02c65d604ea68fe6374dc99591ba2fd6499428a53476730447e9a65836201828060d1d1b07)
(k 8 13 0x2c23858519f858d83a983c95f49d2af1e45f60e2e0fc2c0b039385dd23e398990d03ae841731322602a6454345c0184c1c031f24c0f4aad81efa1f15e907ee60adf47fd2316fc7d2b314fdd54cec355241957854742e1fab81fa9ad80a2a0e160adf4870921d06f462afc56fa20df45e8204ea4071db89ff482709314009384df8127d2b04e5b0a8e8ecfdd44502c2f5620c3e015156c2c13171905b0b0f85d141713e910e353d07d1441d78ec4c9c8301c1703a0c38020705150d25))
(br 137
(k 7 12 0x10e1d024042b34c15b0de82a098733c123a5e8242500c1ab813a107a186e18fa411f85a413710a094fcbb4ac1283abb9e2f45dd32d21df84e121aca168561b10cb417e7afd0a020f410acfc00df82e261a720b82e0c22fd6132b1920c19ed6a4130fb42ddeb170fa08083e5d1b2bc3e5d0f03)
(k 7 11 0x783fd25eba44106808b45c13e5a0f0d07a021b075d03c1b070045a0f1fe9056ca030ac1a0226c7cb45cec2b2fc062202fd20d01b105c037ac5c2b1f0ae6404ec74df97a820245c219c8873621b4d947c34b554e909c27e934409170247a13270dc3027bdbf1e824a184e8b7e13848a1273d0d6502e6e5505fa4372848bcf0d279b25))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch724 : ClosedState 0 238 (0x210000c000000000000000000000000000, 0xff6f0000000000000000000000000000) :=
(br 134
(br 97
(k 6 10 0x2009a806b0ad93756011f00dc34d9a4049461148ee0d7508206231a6b6965e8121069010d0021aea1a5be042325978965f1840ca44c0045faa2009dc1abe2305)
(k 8 12 0x9011846d0ec2404cc158481580b19e207f8486c882c84998122e0cc0d170940af80a024cc2f848b90dd81a87c43361a1084a8910cda58421c92e257c0523751105f904da46ab486808ee0d0503401378340102bb88ba8063780c0a883b11ba876810edd452be07dbc9601948522f9974c759b3bad0eaa2232257c14293a88b37378ea96ee0626f761222d6c8bbb06e5d8b09ef26f53ad472122c198cab65445d0ab48b210b3c4673a03e8ef249258ec52006562e7c03248ecde4b53133d))
(br 129
(br 85
(k 8 13 0x198686603ed433eeae9054029985d6c0d448f80d65019d80d019df98961986b3ac8a21707c7b3be9eb00e4a3a936c303928ca03055b0040d051d52cd4bd3a8ea330d3bd10b6ae0870b5b0a83928170d16c0c2d85a882816c045c357a26d6dd5d27603af40f9014755ee0f685f900fb6b9d1afb4e98b1446b0dd3011f71003810433687750b15ce965019d80dbd1ca3206c3ab8b875e5318121a033331)
(k 7 10 0x81c102500db704bc0185c0ab8ae0d65e4b0e03bb066161645c3576022b83405bb18cee8f752ec1a6881a66ea02a200c7c030501a2d81828067602d1bd85603288476738832a3c5bc8f8b24da08615e86b29d8085b0716cfa3f30c355c751495e5b1d97cd83d979f892050d8725e9))
(br 144
(br 100
(k 7 12 0x8d18a030217c04465d97c458e9c1d4c61b0e0471a1a24b1af8df1e3e834de060ff78a6a86817c9d423df3fdb9c1ade0348cbec6032a0ba7b072fc80e57ed478077b08818f20968c1c039bfd1e2fca4af892070186f610977d03da3c8ec456f838bf405dc851ad0abe1195cea31afc79be8d03384e117e892075f018dddfed012b)
(br 148
(k 6 10 0x3a4343a88807d25f9f4f41e7a5aa6f7501fbe98d0d9500307e5204eb7e0a6fa810100e998103d5234369c0187ae9016f0ea63017d428c70ffc051e32a3e348f630d2b)
(br 142
(k 7 11 0xed018255d0d01af61dc07950d25002fa0049207470b80701290d2be902fd6aca9aa021880147792491e01290eb4601072b3d0c60381204637d950c6fa5618f840923203ba632b090c67507770bb29950ce2e1fc84863071498ad1172b0d11)
(k 7 10 0x3a43abb888d51e891d501a10525eb6f4bd8850707fd01f71d4031200bbdac2481e8c037a561aa52759519f26d2f5d4ac2becec6e290bfa07f4ac5c2444340d0081a01c03320bf941bdbd2f6265750a1481c29e0916d632048531909c5809e8d61ac368c65038fa999101e92b00fca37424ac951789f95159482e29090d1103))))
(br 139
(br 132
(k 6 9 0x10e1261c058cd5c0987c30d0110d350355d9423cacf46b024ef868f1113cae3a41f27604c384acf3cc786cd80edddf40a9286f48192b3d0641534cec1c098702b0dd31f115f)
(k 8 14 0x1448b4f94c1f223570190cc45b40b8c82e2a16ae0c8461181044a57c2f8c8ae05db452be221791ba806a30c30b5719ad890f41f8b903d2f61760d9b4fa30207c42c6e2e7e512ecf4642ecea1f97a3e09188f751acbe03291d452ee00c1c35cd994d2ae03f2d3358baf8488908a204a045346348791485f066c8114af8c8790be091899a6098122f070aca2eb821d7048c22c5c2c753301256231f947055c750175d9f97a38075d9f86626f4c5c34261c18c441a2e8102e22ea093d21a11295f25))
(br 149
(br 162
(k 8 11 0x1441f85a74bb221593cf4292f51cbd2b04cbd47a1e90bb7a1474e2444164f4ac3d410821ff4ac631485e6c443429a74ec5d29a385cfc241eaf8ce790d186390d1f9443f24434a2149ecdc4850c5af942064881fb43b03cd8987e31a88a215c886d8ca81a035e5a6be339c66c5313ecf222c836741e97cac1a039f95aa3a71236c0ebe204a6be158534207160a67eb2910c34a0fda1481e6c4c3f02d440d23b1a7)
(k 7 10 0x589eca8bdb117cc1358189d396235b040626bd006520857dd42485c7abf7b4656288a20486c381aca9e2c7048c5f0ea963ab280cbeee1573611b2a1dd42588f0d5c359480fdd35f8903d779b4387a715fbd11))
(br 154
(k 7 11 0x56b08225228eb41242048a417825ac290a69c15f22da572b09c1191189829ad1d82be93a4a67e2f409d252261324ac58495b45a9b68696f8116d1652274e0823fdd244aeb4895f03403859f9041d85cfdec349460e7e3d1333a53912b130901)
(br 159
(k 8 11 0x3dafaa4059d66cac05d7dc444011a55c1d85f4c17015f3f0d2761a406b4010ec457cf43b0955cca0ed5c3301691ac0c9db28261092c788ee30cc2e5fb1ff4066c34cac645d0b928ba170106676290b88af86832ad01701ad3512cc19b34835c795b83363201e6c296901130813a8a41fa220afa7020bde822ea08948c8922485e1ca507015f30417e0ba8530c6162a8a690123a7)
(k 6 10 0x5ea78d2022b9377a76004ae00dd9f8d68f05d23860cc2e02d21a4a5e8344c00839a61da02b70e0c6223f06e98041c94250fc1a3d01135f))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch739 : ClosedState 0 238 (0x50000c000000000000000000000000000, 0x20ff6f0000000000000000000000000000) :=
(br 141
(br 139
(k 7 11 0x9b02a6e0d4310eec01a130fa60a69e0987c11a782639d2db1e08ba526cc5323f5c6d068aa1838710fc9d2da14cd8af408a4121f9698e251c1870fdd21385c350c4c330441a2e28a1c2103a1f4e0419044df3f8f10a360749b301a09871d2170d49295f)
(br 134
(k 6 8 0x41a80c086e0b82e863682404d4341cc350c522c856167300434264402e121a02bb02502295f110021a005bca4026df0b6f0181e9)
(k 8 13 0x5641a5694c155685c8806ea41a29b8b9808e6295f1114c6e2a4fc0b8c86617350d010e2a50b05c162210d742e1a0e0d41107d30452202be9201d76222fab4a913913646e0a6ec440a42c4e4443056c609010bb8b17fa1c1647290d11427d2320d434b3244040d8694af817037b30a1a0e14c46ec1480e456d1be9492703713af81a90c6512175b220a524170902eec441dd82decf61086011dc6582de260a497be776094a5b490be90f)))
(br 137
(br 139
(k 6 9 0x1f49c810b0520614cd898c10911e395f0f55c070201a6ca4847d0480781b7806fbd21b80cfc2d0787e394f3d0b41274b6836524f0d43)
(br 134
(k 7 11 0xa26a1750232009ad38260d3541a863994806aec481a86018984c884b610e4004e49626c20e44d0dbc7307286de523985fa390802458189b7c0f482126ea44b1df985d01354f174de37398485d05b79cc77026ca5423b7ae842350b293d)
(k 8 13 0x58a39d2911324411d7404f402c4c37220382cf49c0086e4402cba02ae2e8da292a488597464008587aba6a174645333aec1f20107a7890420d84e081b6d6103619132908d0ce903a8c917489d4e32538ec52071bb30fc73e9244519ff4b680ffc1cfcdde981244dde929016524e0380eda4581e069c0b9f9ba7a4d8fc572212020609c00dbdf40995848581aa242dbc12bb224a9740a4d40c1ab78a6242cf408606deda11606df664e8f4130868e5b0581b7948fa098b63b2d52a0b8b036f81e90f)))
(br 139
(k 7 10 0x7058f44085888340d8b42911006f61107430ab951b16f2a223d80622304a4c1d71b07b32ace68d06c220fb32ac2d08b9948a207844e47a1c81c090f4811b32189e2d130236608a1ac41c03a1852811399081110b0be22e604c0e121a40f4908b83f158c8b41c68c4c19571760e7a9e205b42f95c540f662ba18da0385812e6e9211153)
(k 7 13 0x53d9818394c0c281012069c1c4c008a849012106c3fe808381b0083d3d9805b78987f48a50102312120041b0083d98b41fd203c4c5c05fa7e6d408080f5cc4624245aa601aba6a01a122d07ae9e80669203672a625cc241e22304640711d4aba020a9476f290616f47812d185021fd242760b4f41a034920eba0a49e1a090780d53a444cb45c2d53b1))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch747 : ClosedState 0 238 (0x1010000c000000000000000000000000000, 0x24ff6f0000000000000000000000000000) :=
(br 97
(br 138
(k 8 11 0x1846c1c1e7b8ac1300cc20e361104c3c7c0d83856111f0c23e1e7601c6c3209878c20c9c44c7c9404d8e9208c586c8406d26ac720790a5319571f036920d90eaf1e4a027ee531900ca62247928928f018d8398842468940f128471c2ccf0d4751bbf611c43f178da98561080f9077b01c945b05faae249851e0e370a03822b6078b623161a96c7b0883f68b608d595eae0ffc2fd071b0355)
(br 150
(k 6 11 0x1e1de8c1c0c00c26ee3611078f809bb8bc3c09985dc5604ddc3c7c09bb8825e5a31dbc7e03dbe34522f03ad03c09bb8f85e5a4a01a14032f55)
(k 8 11 0xe142d0b44c2d250369fb0b51fe03f3aa8686123c4ddc18c58a3c1131b4c15755030620321275544b0a1884c3125214110d8958418431956b1b03550d291557e36c2839b2c281e0fb28b5840447d85544a097045a26ee1ad0e622d0985a4a6381bcf610c2370aaa1aea03c5331c114cad612d15ad656b0818621183f0420b59840c6118434825a260998277313049c131b5843c134d8470d612d2501f1a254283e60aba991a3b5041ad63688d5741c103552f)))
(br 91
(k 7 11 0x1881d86eccc41c00eea923a95e16324e079d80b53dd49cc4841ddd45e21157db6622530a6ea0455ecc5313310522ba79742c1a003c695bb86a1903a793bad88f9822d0186531078ea2f2d2102fd3bb2a3d82068079d1365a0f0b77750b4bc0f1694c482789018451b0c8f8449bec2c3c77bb9bc5272a78bc488210b4577752d1dad)
(br 103
(k 7 9 0x530c41c08cf885099dce8e6851fa982607d8938f81f0b508626e5316609948583407c4eccc2da298c6770685a15d49c94890188927751cc13272901b8901d3841732d04c364e0f1dad)
(k 8 12 0x11e09e080f25063a75dad044e6aa3a0447c0442c3c9408abaecdf7355b30e6aa6784a550b117505cee0a73fd8190be58518f5a07be3a01d545daa85c2b53312ec0c6842c6473156ec6c272ec17573125df02e622a8a6620e29b981731134f05f929381603553306fab98858193113018b80dabaa8074925856db300bbb170190bbb533b8ad53a706245198581117030ae3b0a0740636e083806df5753552f3f))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch753 : ClosedState 0 238 (0x10000c000000000000000000000000000, 0x124ff6f0000000000000000000000000000) :=
(br 139
(br 97
(br 154
(br 138
(k 6 8 0xd710abc1115146be5703c5a723e0441f22dc7c210a8fee8c1f0e454b62c2bb8857713c8f8af11070ae3fb15ed093566b8a87c24d583f9c1071b)
(k 8 13 0x6cf20786e640e50439e507c883462d210b44c4cf284ca31690c082355426afb6d036aa7e5f81b5508c84fe07041ccc811ab0e41b32d6036ae0d9ca0aff044c93f44c0b8174545d194624c5a64b5ac738bf472078462c399927e90948ef368232fc702d472f39e531cda11f38118139bf0476d7b5188cfc2908fcea3088b5b411a39786a180e0f1186c210a95b5e073fc92a5340dd98e072b55e0715d19321e569195a51838df38077d1ac3417c8895e2fcc8d7a3071b15c26ad0f8b05))
(br 138
(k 8 11 0x17a2983f25e5fadc1510f2a3e8aed2901d7a734ab68360701e1d1e40ab91e57c323c5603bd82b6d11393f15c056fc3832070d85a8a92639d4af1e0840e9263c380f1e4087b1aae2fd0eb1e0f21f9d53ac395fb4150f884df7387e4dfd3044e50f81395109243b8928089cb88527987056ea28ca8367a923e0ca8c193922c8b0e0bc79083287027a6921286e3c1c4912472efb28c1139248fec396f81492398dddc3f2094dce6178f155f)
(br 90
(k 6 10 0x16a18144390e4213394111c06c462547371ee088f0e7e08cbf6490280a73b5a34137308f8e150992c384a432d0d)
(br 82
(br 102
(k 7 11 0x8c920df239431c68736ee33ef4ac6291828721c8bf66ff04a422fd04225c709a48161c148f8362a0391e2a0a1bfd1e6b399084c213689224c78290a524abe0d9a669b981b0cbb91a56d642115dd0c67a28362b7a11844158bf32bee11b98222bbd056504c4a1bfd0c73212d)
(k 7 10 0xdb288c42b28e5b4248ffc172b0446b2b650498f23284562492af8f723658d050051b1599e4abe33c6d94790285a16cd97c1565cfe703f9e850b454a311fe924115af8adcf33c55940a84d24562d396dbd1ac1eb5cd892722fc7a850aa3fc112f46d3f60a8f42b856b650f4267b07d322121c146c227382ad656214a5438aca8e7492b255f29))
(k 7 14 0x518717a5605652043d295f0ea4a1fa18837a0adac2d15baf2e18bf8128805bf6f1f80a02c097eebcb1e2f66c02a8827c84b8637f8ac1297e4d6a2ea09f2c3bfbd9bc10c515bacd8fca31e136ea81211b4393adfa18144107a6a478ddfdeb28d3359089439b589426ea0f51c3d731bde88e373982afbb802959e846bddf87b29410a40a564e374f77ee63f85)))))
(br 100
(k 7 9 0x4dbc5f09a481c2f82b98210b026169085ba91e030f4e6160b5a17cea73b31ae162b81cbe2a4a2223dd442e0ab982062b4af1e6506c1e1103051d57623c1c470cab85d9aa90a08815df10b9d9812dfb9828b30b2cc5426038117)
(br 91
(k 8 11 0x6501d58bf660a436f45f210220775046ec5fc08bb6f22d37aa9e1601d3d0214868d549038a5d406cd80f7914afde8f938077d1bc03291f01d1c6b83752074300cbe0a06ed5b2426e205e45e118285a4200dbc3c2eb410d68bb371d8555b2a10ab437952ec36150fadf5b6b521384376225e84c56bca3821ad5eb797a763c8bc4721731f0154200f04eabd02accac27110431eb34f0753)
(br 105
(k 6 9 0x16560dd7df407de51c75632fc8201958395a6d0aef41195bab7938755f08c5a2f92846fcb3417300c0b398481673b33f)
(k 8 12 0x7355acd7a0e607660a80d0d7a1689938a5152ac5f038c892191f1bd4237af0eb363f0157c542c0ae2a1b865e9d4290d9b1d48c1b0521b160281a522abe4e4a1b42f8158c2f82af5b413290d2702c12d9b69f812869387e02868ab9826bd0444abe0a8dc7b01d1c9c34245c050250b7a0b5cc5c07848460f7d1f9cc2c43448861344f8801bed787e7c473e80707f83fe17ee0f8d80a5f1180a29039927ad)))))
(br 142
(br 97
(br 141
(k 7 11 0x1c4151306c911335da6e2920d84ce206874e61714a1a532a0fc1a9206b9bb8f81dc75f44c0c8e8a4dd3ba485878ea8100282525a00b94471b9cddd0a228e2450fc85c27ee34856d490ce1b4fd8041c0d8028b2a0028a928f2b290d05)
(br 137
(k 7 10 0x3c812d06c1e2047a8529808f8a31506c1eb6358c88117e8e54602076602a1e32115dc563e06c023ff1f4823f40d1818e82a01c54a9994780e1d191b1cc2e291cafa28bb8ac742328c6c1d6c1b0a802728d88ea4c70a8c8f60e94cac1de462ca80f4e2308efa1486bd81a5a0021a521d2b4505)
(k 7 12 0x23a0e8780ff1532a5d37034a411730515102020e159660108b660108aba26924880abaf20d83ca9011d4702685a7045ddcc04c6c09958086948f81b22c66cc191d01c0423088a5150184c040309813a1470881f92e834e61740c07134701771f00601210543f7a5a0f47c9d08892037d150f3b)))
(br 103
(br 141
(k 7 10 0xa875491c4741d54dc5cddc850162a1a089740d7377051ccb4055c463517d2e8151b8588878530a42e32020a82a8a0585c64528cf6f882e319cd4dc40097f40f17eafc0f413704463148580a6e017ace213170d0903fdf11142d1b3711415d107d1626017cc051480205d5450040a0e361a044543ea48b46c111f7127)
(k 7 10 0x1183cbd39874447c0c8283623088fa980a81a32122e00312369d464245aa604974a61d4daee0f0751212223e760f83601ddc040c1e0c81e3e0c852363b824041e063a0e8ce0e758f46404b38f404272e8d8ea292d1741e8e87a52161f120ff40d049480967170a2ee0fa65f4123a11fcc7a3db3802a31b0705ad))
(k 7 9 0x1cecc0a0a8e888f8063d01d742e761aa02b18585d640f3701e160743c3b98edc14544494050141c2d079a9027508b1203b3214063a0dcba8a1b9741c169c1d03ecc0b2e88a0737053dad)))
(br 103
(br 148
(k 7 12 0x7c2ec4272556825270d006569686a196207928e74298c3c5a01f8e1bfc3ff01df03ad1d03e7603e4ea7620743e4e0f034b6b458856024e18c2d0a1e4aea2b4057e15b1e03e701fecafa77cc602de019aa05ba4299fef7cc65602fa8518c6a829e39fecadf4299fedbc050aea5691e4a2b63c1556894058c130387607ad8d0d05)
(k 8 10 0xd09cbd1f5d03e022d172ac1f5d0245c01bb8b41fd276027010906e126885a364e1b86078125a1f0eabd009599e290d279b2846ea24a058368e0080b0d0911c723d278902b6709c6c7a023e00874270a43a168205975443c095f9661d0e40504b3512f43943072c36304808696912610525a0f430525a1b1843ecc39c58a473a91cc7cf7758b8080b2e87809a9011d03ad))
(k 7 10 0x2c404ada70018ef49d8ea098e8e915098c616024a18c043d04c7a3274818ed6878ad750075a3a5a02bd34a0b82b01e93b23c850a809283d1923c0639a04069c5183b8e06639d41b1e779cf8a2b01e9ad05))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x10000c000000000000000000000000000, 0xc7610000000000000000000000000000) :=
(br 115
(br 137
(br 77
(br 99
branch32
branch41)
(br 97
branch56
(br 101
branch71
branch77)))
(br 97
(br 129
branch97
(br 149
branch103
branch117))
(br 132
branch132
(br 142
(br 129
branch143
branch147)
(br 147
(br 125
branch164
branch168)
(br 152
branch186
(br 157
branch198
branch208)))))))
(br 124
(br 97
(br 133
branch219
(br 141
(br 42
branch233
branch239)
(br 129
branch261
(br 135
branch266
branch275))))
(br 102
(br 85
(br 133
branch287
branch294)
(br 91
branch311
branch319))
(br 107
branch337
(br 87
branch352
(br 82
(br 157
branch370
(br 147
branch376
branch380))
(br 142
branch399
(br 147
branch409
branch425)))))))
(br 125
(br 133
(br 91
branch445
branch452)
(br 130
branch464
(br 136
branch483
(br 106
branch493
(br 103
branch499
branch513)))))
(br 113
(br 133
(br 97
branch520
(br 82
branch526
branch535))
(br 139
(br 97
branch550
(br 91
branch569
branch576))
(br 130
branch593
(br 136
branch605
branch611))))
(br 123
(br 130
branch627
(br 106
branch634
branch640))
(br 114
(br 130
branch655
(br 133
(br 88
branch674
branch681)
(br 136
branch696
branch711)))
(br 133
branch724
(br 130
branch739
(br 136
branch747
branch753)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed3 : ClosedState 0 238 (0x100000050004002000401000000000000000000, 0x10081119140151110000000000000000000) :=
(k 8 13 0x3bf4553bb7344d15d5cd3fce3112e44dd10fa772fdb84ab65ee8efc6ba658dc4726e88631923936e45097edc25df19c68eba5fd610b10112e8ae465e8a9a745dbb80ba2ba2f904a762a4cee53a0b744761d84c2771d4dcb9877eaeddce1d15de50039629facb014be88bb192c4efd5d809632eba098e677730e589dfa3bf43fa19b88739f3d9725533130760ff6a8dcdd199ed56ec07f5543dafef7417edcc1987f4f6aaafdd14f)

set_option maxHeartbeats 2000000 in
private theorem freeCell : ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,true),(118,true),(96,true),(97,false),(132,false),(137,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,true),(118,true),(96,false),(144,false),(132,false),(90,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,true),(118,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false),(76,false),(72,true),(90,false),(82,true),(97,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False := by
  intro c hr hb b0 b1 b2 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, false), (132, false), (137, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, false), (132, false), (90, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, false)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, false), (82, true), (97, true)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  exact freeCell c hr hb b0 b1 b2 b4 hc

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := OMA.Board238.result

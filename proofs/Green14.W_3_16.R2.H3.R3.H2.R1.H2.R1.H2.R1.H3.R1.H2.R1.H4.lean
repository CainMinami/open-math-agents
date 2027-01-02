import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
def choices : Nat := 0xede7e67f7e7c7b78706f6e140c0b0a09080605020100e4e504ecdde9eae80e07dfeb0313e30d11e00fd976e2e1db1c15d1dc1619de171026751b1ad8d71d12da1ed5d67a29211f18cfc9cecdd4222327d0d3c728d220842dcccb2f25c38077ca2e37c524be333066c6c8bf2bbc2cbbc468327972b53f38c23d34352ac1b7bd4bc03ead83b66d4631b17db4853969413a3c5ab936824a4c813bacb38949aeb2a553446a8c5b92b8a667574042baab47aa7191878e4e9f65738896994556525998584394a7af5086a4936274a98b6bb04d8aa3518d979c6c5d64545c5f4f9d61908f5ea0a19a639e60a2a89b954855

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
private theorem branch0 : ClosedState 0 238 (0x40080c002200000000000000000000000, 0x1df210000000000000000000000000000) :=
(br 96
(br 157
(k 7 11 0x498475332288bd23b10fe8abb10bfb73cc918864a9741c1fcab9e83e40380f0723b1318a606c2edc4b265563a0ea3861d3325124ec595d60fe49927c9eb98d5511ce4627c8bff3202356843a008c986318ff81b2183f92fed2e856225aac74ac313a6641d0483c63daab91b58ce1d3b80729f4e18160319dafd2625e9cfd246260d882ee02c0fe81c196ece0bf9a767f9ffb6a964f97f)
(br 161
(k 8 11 0xfe021fe648cc61fc04c63f91c082180cc9e221bf8f34b2093e58c6c01bf80feb3c07e23a55c6237fbfb180613e66407f7c40618dabf80976b104b013fd4cc918c97e009ce47322782787622580ffd5062262b437f890c4ba1d2b8060e95f4c6ff09f927c89f62fed48ae1d09f2967e17fc3f91052643f4df94b27cdbcc98606cb54b27cb28977e0dfe3127caec4347ebfb181de912c0c312b859862fe83b310e95f3c7f07f4e3234ba9d551)
(br 153
(k 7 10 0x2cba3988c1e8121fd91bfd5c084a81bf817f7a44f97f631aa957f2a6648c6410dfd8ce63613c0c4f00f53876201c3fa2fd2cffe5301d7e86ff1209e3d5d2b02c05a58ba3822a5ed97409a1859880b2ecf9abb681571fc1b12c1e647a1ff3f540fe827ddf81f0c5310e7447fa1fee5077faba951)
(k 7 11 0x326b4b2186c41afd2c861cefc6d143302e0404dfd8c0223190a957712793b225d5124c6f14264bf0fea88b507f5448d5c4c81756a29e0a7125147f93c2fe8acd73207f43ba883fc8662258d70246fe20544931b2fd02031c40f31b56b73a5))))
(br 88
(br 156
(k 7 12 0x5b388b4a0bed0644858bfc013d82aa53bb52f59e358ff476210c2ceb33ea1d55c409ebd83bedf4850bfee04761b8cec94619751561907caebfdd80707c827c90808297647fe7d2ed5bd865e94480e2990d1fe27cd587fd5d89f232fe063f813e767ac13e60406fe423a765ad1209f2fe4ab57668c0fc9b20b135173)
(k 8 12 0x2392a09737a8ae762592a470b084574ab392a574b7312fd4952382aae763392a162559c950b7319fd4a5339d8ce2edfc84751f28ff0caa20bffd6f1b13c4f47bab01d51655895606448ba57517347f876009ec745735b9abf77c4a91c473b254b1470b030d656319ad5c0b95730acae47f59f0968e25b58b1470b03fd5728d1cd6763f9ec7b2f5fc0c13e404f76a3a1ec74635701b0b090255d1c076bf599))
(br 80
(br 132
(k 7 13 0x738f47683eb8ab1bb70c6ab1ffb9c910ddb823aeafd23fe25eb83a19574ff82181844ee0481683d720d0a7e3a0fc6388ccba19c897e49cc81611ab1bc5074930392c19ed064fe640d995342ba3f4740382cae3a06c3b521774a687e4c35d8cb18a8a11fe87aab1b9dc430b7f2c5cc3d09633b7ab11a5074807cc8a5fd1b006771342c1c211d437b)
(br 144
(br 60
(k 6 11 0x8ffe9ab6a9d27e25933523a44fb2ac3fac3a96700fd01fdd7a9831ac1fed484908381226aa7147487ec62a967111524b15063da63054fc855c331d3566b2109f61dd9f25fd09f7566ba97b)
(k 8 11 0x560891fa0ff6ac55c1abf5c407f47fa4c9ff455b0b3c3f23d87fa2b4c93eccfe9652f5cee91d2cf571269a248d69b88ae310ae317144b3fc5f603f22a189759c310fcac860c15c9ae38a0c53484891edaa4c95d8d94542c5fe449c43fe9ac24653887fd358487e40041fa421844fb07e85cc815d36c98416ae1ecc2032118b5616026ad74ae147f0adec19f33b8a10c97c667898d567c86c2ff91ff025fd15082ae011fc030642ca33b1410988980b2b34d5c0b4d356a78c57158c631a957eb88d52a4ae962a670556e7b2189b5))
(k 7 10 0x96ae2e80c2409f69a0606c869b0a1612e040bfc8a8fd75a044cd72f49eb52fe81226066225825f1d4899a53b9529606120cc0f96760cd74422e9cc090cf5c0e94c5ac9113d9c134b15c362b8252c23ff52094b030b0e91136d5e9404d2819885ab1897aa2a0986613112055e940b038447157673b47)))
(br 100
(br 72
(k 7 10 0x1e3622589f37e1bfc13563f9d2a3110bd7f3127d59e9b210d886ff32bf8086bcc9881e1dbb32807d52152cbbab0908555d8909bfc8c3f04d62621fcc53436a30dfe18d28e72313e4e97f216b7317e96436a80232aac8fd7f2104c9f4a4c89f7e7f1fc7fa1ab6789)
(k 7 11 0x10a17f849ac1099dfc7a05fdbb7f2321404766401f2470a1bfc0087faae86ff6b13c7ac09190a023b6208e17f849563d5d35fa8d66ff07a99f5046ec2ff2ac7a99851d6112a1637f84ab3c486c7feac614a3428bfc24339dc8457e8afdeb01242859ff41f2dfb0621ed3fe1883e7d4ffa07abf6057437f9d6b50885d3181a502277e3044efd603e845d1381216b73))
(br 116
(k 7 9 0x1bfc5d8cf51bfd841931986ec7ab186408c6437f987eac27fd091621937f8b86ff6b99046897f0dc1c4793ec4785824ffa268c4210b1df4b195603b38210727a58210737f97eb1026ac4f990b6103)
(br 72
(k 8 11 0x3feba48c7b89001994b174ec0152809012117646897b311903f225cc875844aa58ee54a584866073b066437b1ec134a04b5c84c5cc28c84076b2301e246b0fe996b0fc8d762e6448151d213a44187e49f63606cedd20742c764fb4d630094d07e58c47f83f3321957f126bb11620fcb3f47bcdab61020b1aad142107c309f637254038ff6ac8c5d93ec1527cb1bf8210fc552c1510a180813e58e944222326ff)
(k 6 9 0xc21923cae39864ffa1207fac20ff4ff209f6c60db08645fe2e15c1502d0617d8d8bb18492100454011b611d0f617608d8fe01190edcc2681c7fa73496b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch15 : ClosedState 0 238 (0x200000040080c000200000000000000000000000, 0x1df210002000000000000000000000000) :=
(br 132
(br 91
(k 6 10 0x2fec540aadf6428889ed18ee39a1c2c234a0887a861b7b2dc37ee390e2b86d441a0d83ec2c1f81f62a7b06edc742247fc87075440fb0b77c3)
(br 85
(br 139
(k 7 11 0x1a03ec89991fee390e0d365320fb1ed442c17f6c36fd85c54f60de08e8d7cb0ba3f8dafed158203fca357d9be8319636d7ed0718e0fb128ffc4f83ec17c87858cb03d3e0ff6fafec07fe1b34fc546fb2c9f27f7b03)
(k 7 10 0x18666608d86f8a99982708a8d83fc3d85536367237d964f91142a2870dbe1fd33070661bc3518881b28d4b644a1d59a0611cb01b4de1dbb5c20c6c0d7f68a06c743e86edc45d70a5b23ff03c1224df37e94209284123ff31d5c7e3a6b82404db99ac3ed4518cd71f5da13863181f79a3ff112bfb6180ffcd3f03154b))
(br 82
(k 7 11 0x10dae6499871322ff06c3fd8728858991f8bfcba4cb5807c3511d73223877702a165700f9a3071d0964310c2f0cc311c389ae67b3344f904b865f3df58c30fed187e0f3d91838187beb30c4fba311)
(k 7 12 0x3a1a034314407d6218468c2b918ae0715f1cdfa1984f9518d9b28961a1858db7f2dc0fbd912c0f86ee1128c1183e1a1c5297fac1c97f44fb2949f24c83dac8dfc2206324d861cde2e6821819e93e4390390c2346519ec3fc8fe08aaf654c92e63da8a247b9beb01f2191bf4332181c2c7b1d00f94d8abb8a5ab1de6c4e87a192c490fc3c4b090703232b))))
(br 144
(k 8 13 0x2a56134c56c26404be2d4068d444cd1ada0800f6e67c33da8c98ce7b2b0fe7b31126f63fd1cc8fe10eec3f97b235b3d04c84932ae1ff8dce722a026796cc100454e4ce861ee4c7b02e2a7b60cc808dc48118ab349b1e8070923c3519ecac11c39fc5f5183886f6b62581a25c481b9a06e18a9134644bd886025af2a0fec7e2a962590536378202061fa649a4383fd0bfd76aeb64c99c11a304db711c315cc63d5f513142141f0c0211a33380f90087e25c3152b15699ed09a0f90081c236e252961)
(br 156
(k 8 14 0x73294a52eb5a88a24cac6ec5188ced09f5ec84f91de8cf41fead625ccac411e9b27b19ceeff7675a4c3050c9f29304f955b39dd6b467a728c14377c87fab58914b027594b476a4a859dd05cd6c3fad85193a5023467a2b846014b24e947300a1c4948c314bd6fe0962b3203122d88d267a1a0237f0d1edac641ac8ca5eb13e5fc09f589f26aaac8346e66a98227ca1bdad9460270c32afedfcc36685d7723fc4f95fdb9827d89f306f64612dcc227beb2b1af2a0e5d7540a9c9ed0c09659146bcae08c32b154b0103)
(br 162
(k 8 13 0x126cf4a1b06c3f752b0cf4a018d885991483f03429584836754d07d808a4daacf4a10e7e172dfa82e522681ba82e14bd4245b3082e4ca1406129fb630b78e209845c6124e2426dc1e3616c2901b0f58120f234b471b6094716c0fb024b68fea048125607dc2899611aa2e5127fc9f60ba1ca207dc298ca449d286ab8c525818a50d930a4064480c34644285fe128703ec119ea243467258195847292243460a8c5f23f0262f94731832130d035b95)
(br 114
(k 6 8 0x18e3d95c026fd28d2601b50ac44952b81e2fab8be6fddf0570115007060422966c85d733d95e242b9196d267a174ac57476167)
(br 96
(k 7 11 0x1267aa501801891fe5d2284a1a96d8ff604a90afbf426fed801891fe5d38f6a02e0945eb3040f0483918122b1ac0dcc8be380fc855ce2f5260ca8081a58d611ae8b693411746d91ab9ebb82e81a27848910cf51411c4887214ac8c77933d5767)
(k 8 11 0xe6cb0f6063d15d87044a975ccf657890af82ee0b982ae960192a575b07aae0fb15c5c3da545f2df06d4b3ebae207eb6ae15c3fd19f6d8eb62595322068e022c2034b036c2eed62689625a38b807dc2a455ca68452c08441fe8452c41a34ac5747670aeb63656cc28e3095bb8ae7528c77233d0c7011bf52ccf120452c576715ddd84a408d185d750ce5441088d80856474ab3836750fd75dc4a8afac358d7ae0e95232a4563b665acc195014b0309)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch26 : ClosedState 0 238 (0x40080c000200000000000000000000000, 0x20000001df210002000000000000000000000000) :=
(br 133
(br 132
(br 143
(k 6 10 0x26c6e438e7ac61a8986159b1b97f44108d1827dbf844a2734d9590e7326c87861c8cc458405c39cc220ae1c992611044bfe10d149b498a8239786186c606514101)
(k 8 11 0x186410149926392b0e4e221a4c822a2be42acb330822a489c81d3f0894a16676f4602c1f9276e174a660aab807d88cfc3d10a560107dcfae8721591510e61193214411059673d205475222099a8808151d0e6443f05844cd853415196727e0a82a1fa2a1a54154e87e8b4aba1145477089cc88a59d3892641155730ccb32c2a7e1ff8082aae079344110f0c54bf299276f4a16113319))
(br 107
(k 6 9 0x321a2b8cc368e0ae5d734715c35dc2e9c88157150b60147333b0335bdf84cb2bd4045419db9322b46a25b1d)
(k 8 13 0x3647214852916fd55c26a8d6e7a8a958e8e612948740940f93917f47fe2293e2a0ff19c2b860890c117106486ab3bcb030573e51b2c8a218e49141d3b3a69eae81d2b2d83a03fd96e2024659ca423fa88e0b8255cba52214ac523ac20bfee2239d847710b01f63395848710ac08e29a3a060cf035619cae140e9c9c48167a33d7515c05d2b02660ae7d7405c98db88120d05c9523d1db87ad3b54ae7c0b7a8349308848c82e950355e059c11c815751932d92a57193ba5)))
(br 137
(br 91
(k 7 11 0x408a86ff0c5742febad5e745fda8dc22e2274c40693ce73ace861d8e2132e99c132e9fb98e20bbb28929677b1b6810ac533eba2276d6e15a548f3ece160dff3a6d9133e06c0b3aba98520d01e09814fadc2c20425ccd92906b385127c85751bf3b0f4a30c9aca3b2621b8bf30d4e7c36b70b1877e226ff33)
(br 139
(k 6 9 0xd7ae7e4f1eaba8a057ea0d5d1ee559c184a4a32295ae86719950b0346b51ad9020f36d02ce566230d14f60ff71c228cf88ba229ec3c62064f8c236166ff)
(br 151
(k 7 11 0x429cc450dffc6a2559e9585723c086ff1b0dfed6c21440629e302ad951148dd14641bfd44d65b0ab032907f2ab730963f955a895896ab208c8ce15e04d696259bfd87ac315380c5149f2c1d9016a757020ae33920c9af043f2782c3145b74b2310ec3398315100c243fb02016575119308470b1ccc56d04513081637f87a51312b11a3)
(k 7 10 0x912e8eeae175c47631ab0ee8e1dc06326ff08e1607f44f9315b41144526102ce2312b11003ed2a165767a76a93a13bd756cf021dd5cba2df64c40c465dc1dcacc606ac1935a2435849023f579d20407d8cbb8d600fd09470b0245cd731b74b4523))))
(br 153
(k 8 12 0x93331b472b85b392548d2603ec49868b85149869882e18adcaa1c48488380e81530f4e48c3d9330c23cb30d8415f489a81230a2a3315b3d01f60d1580383e4c56e250d74218c984332181803fa52c34630c997fc07d8acb623b0819230468c0f2c2140646612bc31270224edc1149c0d19e8228391857539301f618ad83a019895a1c4ba8618128864158640c0ec0add87ac0ea795c1902aae0ae756e9f12721123d0d312b806c09eae81f68a46205142ea56245d4a8c85819954f434b)
(br 125
(br 151
(k 7 10 0x1d0741d0315f2453d5d0c4091d7505193012a2022bad8ea08a205404652c1c81c96c21b8c8190720d180722b580fc3192338d6e208ac98934d8ffcb7064541fe5ba58048c81932a282026ff)
(k 7 12 0x410ec6ff4538c89151d477961eb2ce4009910378b59bfd148c209ba8c41718543b3ae59c87637fa2808411c6bfb89150761df30a71241150dffc746209bc98cb06ffcb39022162bec729b30c44dfe8a0232cdfe65b0a264c6c668c83603c37977e0c944dc1b8ca24541d4dff6e0dfe6e4286eff2c1ba880637191539014b))
(br 113
(k 7 13 0x2ba243924c6c618093897f47fe1883a2a9d07fb2c0c933d3308a03bae5fd07fb0d96061db5c8a7a86ba44a4c79a4cec6444988756c15662069a0020662321b2b7507a8a05ffcb449c9e726361ac1c1b15f65fd1ea28360d83fd862a08d7411f88d6060f96866ff)
(k 8 12 0xb112411b0bfe0fe8d689e709f037f03ff03231fdcf127296020d6964620809981d0b1ac01954b036026ff4306127ca18c34491297c646104e402d6d04cc07d8dfe874620b5413e4644cf3c480ec0f1913ce729601ff364b04f95b41330bab60d2241f6329bfd0c0454a310441011b062009bfd04cc6b1885b315d0cc615d186c2011b37fa18320ca182ed5c0837f81f60632025ae06d64c8f55712460dfe0f93180d819bfc1ff9236ed76b992248909f236060fb014b45))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x40080c000200000000000000000000000, 0x1df210000000000000000000000000000) :=
(br 97
branch0
(br 157
branch15
branch26))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch39 : ClosedState 0 238 (0x120040c004000000000000000000000000, 0x1dfa10000000000000000000000000000) :=
(br 72
(br 162
(k 8 13 0xef9669c44f0cb092e08d46ef925f34df2f30c23fd334fe7e9747e8e8073309d039fe4759948cdeffd07ea5d0e94071c80e052e9be4152ef9807e9f9751efa07e727d18a19d43c2ea1d28de5d29d3c2a070280b4a6606614231fe9e647e88653bf699fa5c779c23c3fbc5052743ec50622f9331b11e07ea5e740f531d06c0a0780b1e3f2914d5e9e4e94c75d42aae83117c8d8220a47eabc9b9d21b9ff47ff91e7fda31181d5307fd798f0751e42c26c80f92bf6848f0fc8223529af47)
(br 158
(k 8 13 0xd61f97ff87f60c8747facf03e43580fd1feb083fd19b1185da2918474025ad846b37d8a4751c8e9fed9f618832d60d6c3621f9486202b58c8390fd8d6123f1d3fdf283a0d8d72c430d98e6a0fcdf23a720cc1c14149a9ecfeeb0a114741a9fb1cc713a7e4fd1d3914a661b0cd8e6b96074fdda2e8fe7c140d0d4fc5d37f5adf44f8c98da83a044d72c109a86c07ea1be83f350d82a9fec4fd07e8e9c81ff8f4df894331314073305a1)
(br 152
(k 7 13 0x198c7072461f22b163ed4334f1fd867db950a464f10a564ec78eac42f9bc7f93f028ce987e0624787c8beec4218e46b17daffcc78fb57d0473fd93c32cfb15e9eb10cc285ffa3ecc3f19b59f06cf2056040e9f8388f1d55210bff3f65807a33127c4fd3847f60a662dc0e66a523c74614743a1)
(br 156
(k 7 13 0x8f2ec8e338fe88ebb1487e333e0c80e4f5d89e6647d33e89e278fec67c78674c297d67f9fec25c5f20935a3f4c35d8be80a1b34cea4f9d07e6b2763f4cfaafb0d68fd33eef9fef943582f9297d0660a1b9fb52a47525de4dc0714e2f91fa7998868eb317d833350d9e42ccfc1c6f1b43a1)
(k 7 10 0x5f7db660ef233033a67d0503dc7ce9fec1c82a9c059d198489d0513ccea5d402ba82a06a148f02b583e982b071e60aea334fe0fa62a4cd3cfc358393c1f82ba86623de4660fa6120367266212a41be4fcac67a7fc450fd81907e9f9c89ff12e8a1fb1fcfe3c1c1e5543e722111f6a90320e0fd3305a11d)))))
(br 79
(k 8 13 0xafd1589c57ed783bfe147fa5483f83b29ee3e643d9e8f7b2428221fbdecbbfca4741fd2eca7b07c3761194077b891fecc90b5e134323fd01f9e348d21f336a4ed62f9848f0acd63fd1ac10e95963ed49c1fd84eca34875ecb322d1e4e0ea940bb21253de13ecc3852cc078760c3ffc4e1e218583f49f6ef2f6147f3d89daed4335781d65195984e89431fea88623a8d23fdc70a2bd37e87fb0266af479b314a4e876a5e88807891d0d)
(br 100
(k 7 8 0x31349b805370dc5fe7e2942cea123d8f68fb1f87133014366ea50b5101fed8abe6c059ee14dc2cc320fd0cd667f6aa2ba07fb628517762cf9b03fd1fe780f0b12448f4a461c19a68301fa164fb2247fa85511d)
(br 142
(k 6 9 0x76241aa6fcad6c23593817f9f90aef09c5fe12214141ed75e1f9de3fe84874a414d186625af0d)
(br 149
(k 7 11 0x4feb74972fd92e0e30c7b5e1913c2207612f44210b08225f9bd7867accc0cebd9f366186ec24f90ab55109ba6fade4138c827370882ebc2bc45743ac38a14ba432dd8dd8419ee93c58c21bcc9ba4e0de33ba37511f)
(k 8 11 0x33314f10599ee80b79065166736177c412ae85a1886793cccc44218780b436901bafc51150d745d79063909a86c3c06c7962d6d2286bd76f5f463ae822d237c1cba860587e6b0f351b6a20d2e8d832cf0f5843e3a0fcd61e35b48324f5d2641f511dbd0aa1beb06caaf2448f50c07f4dc3d9bc5174511b8bbf39032523c90ebc12048861b3cc7f78ef6123c9c5eabf43fc8afd611bdd83f917fd7ae814b7e8ed5020cebc29a3110d2246e348c22ffaf1384daf0d6b31))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch49 : ClosedState 0 238 (0x320040c000000000000000000000000000, 0x1dfa10004000000000000000000000000) :=
(br 149
(br 99
(k 7 12 0x2211fdf38ffc0b07ade9c2a13fa4210d383df45905fb37009087c5e96774152e81efa027a721d8125dbb1643e6ff3054bac2660077434908129a268fff641f39cdc1d984bfa593da7084f62a3d8e70147f8213707d586e1f9ed380217f4f495f54c0ffcdc3e3e8083e30b78f26e01591b)
(br 171
(k 7 10 0x1b03e6f0b4704f366f1647cdb3080db82747de81a1f590ac3e421b83c3a37a38081e23858c8fec7389a0fdd05564df23787fc190f81ede8ff09c971fab5301e022b0439ae0e5cdc9c4b9ba9c139d934168e0f1f7d)
(br 163
(k 6 9 0x24f8ed2e1a164dc5f9b858615901190aa6e12eaff02cd22f937dd00d94cb9bac81a0dcfc830b199b2725c164bf385347fb745d013d1f)
(br 179
(k 7 11 0xca3d251bc55109292e271fab02c2e712bfc0973554ffe27c8e60493a5c1fd85c2ccc07fe423dcd09cbfa138fa9ee81a138c80acc24b3fd47c82517ed54ffe3989ccf366c0c86e170e1287dcd2e184524af6264326e1f05f6df0fd1e170b252759)
(k 7 11 0x6fda8021f030052e3a349bc3e19370170b333884e3d82c5c389b88e163fb5517a511ff83a711fd82b377b530126607fe127d11cfa2e1a4dc3a1ea61bfa061f978420ff983e198ffd4cddc41297819128bc24dc3aaa5fbdd152e37105cf21fd883370e97ec0d974943a8f955032161c4fccb2732d6e168f90124e5fb339b)))))
(br 143
(br 100
(k 6 8 0x1b86e1297f41fe348c6255dcb1ecc6349772c013783fc171c42c7fe5ff0e2160c8045cf319aeaa8c6011f)
(br 86
(k 7 10 0x475985c7b888d268e474cc5986807e9c8e8791a509a6a1b127e93a19bc8250cdf9347f6162fc9ba665c68668d0bb302225af7d5d05f685308d38f1023fc8ffd7e2fbb30ff21cdf9d42c55409d51e2be4f27306044de97cac84aaa1f7d17)
(k 7 12 0x3e2700232112d40daf05c0d0f83bd390aa0bac92805ae8c88f871844eba4a26ed45e1b960b2021a164ab3602d54dc2ff9640464e6fc154dc5faa808c82ff9c40434225a8f817c878190b4facd772c065c42cb3172cd763c270fbe818d2016e24bb493c781e06008a48327170030a970d75)))
(br 152
(k 8 13 0x2b9b084946f12832153d896cc15cd894df4e0ae6ca76f351bc4ad6e21be9c2a024174e152b0543ba7cb330b25fb03fcc62708e760ed98693607fd1e4de5df8c8fa0e8ed8c9405cd8d43a056cc4a0c999d95aa82111004191581e3f23bf044f4541106bd81ea2808fab3636f0c24f93e584e5602c5442716325430aae11f8085f808c8440d03a3bbf19557f07c1a06844540d553d0761a578b255bf1908cd8220d7b39)
(k 7 12 0xaa37b8bc8cc26c64de251d14e1b92ba858c1acc5c7439697b1506b7d022d672d22a8f615390e4ccd408b08860caa9182ccd8c87ce4741f023324a04a11831757808858eac40d8c00929483e30929383a0a8831d7f850d750f))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch59 : ClosedState 0 238 (0x120040c200000000000000000000000000, 0x21dfa10004000000000000000000000000) :=
(br 96
(k 8 13 0x2e4d0140efa0b9360cbf3a9a8b21cc28077d02e1d098617f8a4c417d92ed22f5f4ea1e964e4dfb8e2cc5d7dcb1662e5da10fb7a14cbb48792e918e49f053956607debe8660f75df0e4ea2e94a0e3323c7b50fbba5989afa2fb2f4c61980ef2462c8281eea6fd1f443c1dea5c01b377c80a3c814ba4607badac080e7b1fc056614cb8e82e029d43c5d079ce5923c2cf9422843ed42288e6cc62d43c874701e57d0765c9b1747f0e7f1a82a1b01b303)
(br 94
(k 7 11 0x7f1880a02028c5845982c758c0ff474d64604a1c056b0dfaf105ad576bcb540863870b39566611d291d666009fc6f3f838f1070ff91876616317c1f2cbf9c976b12ed84760b05511fc46012f98d7a1fc3c05669ff9cb20b83d3e0ba585142ba8d2143dda9fb117f7631d880f7f59610be6a10d7d7405aed29320f002ba17631bb303)
(br 89
(k 7 11 0x10e0e9ac85ef3c43fd42c3b08750100fc8759ff660143fa8eb1610307fa033bd0f2e10eb15d1fe88e06c35e0e7aca52179e2ccf0b80866014cd1f20fb7b6a1fe8bec4301685ba009cd491a88c22193e4e7eb0161d1fc8b30fe818080781d988503e78b29)
(k 7 12 0x6a1abd94e43a5072a2008d40c6c6680646c22c40c2351010875e43918058dbc0101e0781a65fc7ac25d80bec1c7f30e5582e1d07990cd071fc80753ab036301aa99be211a9cbf838fb4a1b00415447c0eabc053c4175e1641667343c87c161d848709f20ed180e3f3274a26bd8c43a189e7b592925))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch63 : ClosedState 0 238 (0x120040c000001000000000000000000000, 0x21dfa10204000000000000000000000000) :=
(br 106
(k 8 12 0xdd4abe1bac4ef0e8b202394efd0727f917fac9b83a0389bf0dff7d294390515fe0fce0b87e3a9e10cbfa0ea28dc54f4ac0079c690286d66746600a462f4a07fdb5170b37e6317f81b02acc38738593edca037022e3106c2ed40cdc9c0169d640845c13060f442b26d51d3d88531c828032ff8d9b816109f81b59308f45c12660a82a3613cf41cbb17eb3e661051d1114a2680559310befda94a598100ab222016fc02f4af839e73d1d0d)
(br 130
(k 7 10 0x1cc0683a1805958121705c830931110707f031906812221e6a23c1a08894241de40181a460cb18bba90495838e81a1102e72659283a1a1988df91a42c482e0f1900f07e97fcf6220608816171939c6b16c60e31e1d0b2b1b)
(br 82
(k 6 8 0xbe09cbfe01bf80ea3808bb0fe9bdf8c8090e9e8171fc80ec47b02a3f9119eac8066e223bc043f914c4205c05e4660a05fdf13d01bef0fe9dfe202ea5b8242c8045fbc1bf42c6f0e1dbf25)
(br 74
(k 6 10 0x5907f2bf01075a3e928c027a0b99e17f8fe4c602f9e7fd0c43a02848fe2e2ffbf5903febe9b4040c443134824ef172887e0ac6bb40fc549e7f928c18e8014500297fcaa1fd0137032b)
(br 66
(k 7 10 0x77a48700818161d01c482e87014630b1d03c0f9f08a0f011fcdc2c0c642cb18020a00ba928ea1a878dfa029d60408dfd0e7b0e4060c74340ec69d4d23480a071d8302e0a1b9f04a0e0aa9c1405cdf39a711b21ce67ba50b2b)
(br 162
(k 8 13 0x3d8024e5f3bc02aca1dde7e3a9e4240d9b91c5c636c8e8883f31e780a77ba809297ee909f67a33d167fb2560484e13ccba45ce96c8e86e3651c05446407f3a9401f38dd7c08f9c4fb1d08c8d03319b805832fcfc8327dbbc0363590051c4417f459e732e781b31029d4049447f78a5090fd80a0286c1b0e414df39a6d06c17057d18e945f204a9e31f3f49f9583bfc7764bf873547f5f9f89f65f9fcc4bf630319e5)
(k 7 9 0x3d4a4e02f6a3ac08dc0494b50eab302278f4dc17468b23731032b20c6a1e4862fb310f243310f417078c5677ed4152980a7597d80f0177c836793a9bf604340b8d82ef21083dd40f0347eea03dd4f22f9605c3cd407ba9062523bc8480291f6c473f876911)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch70 : ClosedState 0 238 (0x120040c000000020000000000000000000, 0x21dfa10204001000000000000000000000) :=
(br 175
(br 97
(k 7 11 0x9e37c42ea35d502b17108e842d25384f4fd9599d286f95d29a4b1599a91e28958e4741ce76e97f227b9dd42f088bf9e13546f914edfb6af1f397a20dbf74fe213fb53e1abeeb8b807c93ffae4253b74761ff4cfbd2ceb85e37d53905)
(k 8 13 0x8d8c233a808593739ca2460e8061f8e8383a334f89165621d012b043076d21d64e55d91817faa41e1d0551ef4071f414242a81ce546e7210111066062c9b833232f16ab2528cc8c032e19866da3a91c6646278422a055911270020a30887b5277533402a3bf0da6e2c93804ac94a7329ec3327c8c6b2449468c3e9087d21110ff2e7db50146ad18ea72427bcd011948551230d))
(br 161
(k 8 14 0x23f34022e0ec699aea07634ea9fd0440e9ffc4f9010eb02d529406d98e8391856da8a0ffe02068ac9f2005e1174b9d4bf6d5074eb02b2022074e3fe785ae15cdb69092e6684eb22291804ac590233b47598740434070857eb26683a42da1a8143a0e83aaf9bd0492e6d3a9080889c85fd5181a09cd0242506845643688de93f403d2c6816071140f4a1db31b5c29b26c2207a321331bc2313846020187624ac5d0e80ef6039b4024222084ac9445108ba1d039c86a45539443a8081c868c597b0d43)
(br 168
(k 8 11 0x50462e0ba355fe0e1c62e1ac683b68158e83a287d351f5d4269f5d4bf6088011147c84a0088ac8eadaaa21cfa0a7500b06751d8100a02abfd1f20f93e4088acd43ada0e422e8152e0741cba1380414ac07164020a22038a77534e0cba419d8280baa3e720ea1e598746abb4e1d43c3b5d550c4b104684d48758a84ec2b1d070944e1da5c088fecaf07bb09f357fe09d6403de9647cdf213f44223f1b0828decb0943e0a2ba533)
(br 189
(br 157
(k 7 10 0xe33e79d4602b54e47c052507d67dba86fd0e8ea039cda8fe4cd43b181f0713e4b53f80ed5cd01030d06d351b5d43daa12ae84a010500a6631a1838883e9d8741cbb6d872fa0a43ac43b4a0ff23ff3aebc1d895d2b)
(k 7 12 0x174683808ceecd4a1d074502e1d076d01f1d0704e0d5912fce470108f94ffd669c3e98405440088817836a8fde829c81d0f13f02391bc1106bda2ae8fa5d5385627bd056c62706bd81aa20e860151c9e10fc472ba5f00736cfe4e41fe70b22febac3f422c8be7c4cd037ae6e9c851d9841f15d9a888758958c217c1db4440ee7805039fe41d83a11fbd33))
(k 7 10 0x1a8745d1a0e05d1a0eda2e94a598e83a28310043e0e6a1063f7a0f89c1ab2275df2cd3e80829c82500289452b5d0444a2701ff85c7912ba418e9583a199e05b189ae65990c4fe81564cf0fa5f369ca50aecc2b43295640d13e697fc4359a88071f09f341d2edd94e5507c468ffcac1db42ba5bd33)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch77 : ClosedState 0 238 (0x120040c000000000000000000000000000, 0x21dfa10204001020000000000000000000) :=
(br 161
(br 49
(br 85
(k 7 15 0x6c5cebaa088b33b0d8741c75d54506a61955d7554c03625966a1d17aa6eada0881d598186864b307e5809191ec34bf115503a062b076061d0d893904aca0e895ecf134c8eca158599ca8efcf61a6f03195e206844de063ff2ffb0c1b194972c2b068566f038943001d98687232fe10e8c940340d0dec6d1b41c75399b0d4ea7b0bf73639d521)
(k 7 12 0x59356310c946d9b0396d219ac4839052302225212185611237b0940d0c8f64b3a0da1a2295c4844d413e42b07890886337e8bfa4a434604e256d9d0cc149b1c909b85bcd9c9360390d18a50701baaa639230340d8908f0ee7a5d8c950d9452838220753002cdd3ac998c689436f))
(br 70
(k 7 12 0x21188e025e2c89c6e9b19624ac651ded92ffafc17fd1d661d870b33a0297fe1e1d59da80805bf03b7e7f73808bfb73afd948c1c87f41d6d1ffa0e9fe48e86be1a146ca8628cbfae732908361d028b5270ec35d4049433108d42c93f51e4317d46426fd28c59f30dd4643ce0e83c1d154155f23a849ce9b210111)
(k 8 11 0x6e11b7846591104359a8918681c88564dc02df9e7ce1d54c074365232728c9436c7acc08d19082117f6bd463791a1af859ac40cd52c9b958b2436f0daea211950c940bec1b3ac0da8ea5e4e91d665087818da3a1a10c2ff9cabe412708e48444042fa186f335902fece9bb6821938667439050755301d0c9c0319650cc8ade46095946b461384e6f900c4efe03dd4b3450ace407437d0942227e41fd196106c22029d7542b03fa3211390c40ce3add750fcc1a8746409256d01f1)))
(br 168
(br 63
(br 149
(k 7 12 0x3e9d60435938bf6b1904b9e2327cfa2e5fba80a9853234f8a6ea0895453a76a8bc5936004ac333fb0be02aa720960412c0ac812e788c1c7fe204eb1183a3a772c170dc1fa0079433c220c8d3e75d912aabc832253cc44273718c5d239623b51196f06516be6602ea74e14dd46670895e604172988ef22f99838475f391f)
(k 7 11 0x2ed281caa83c2708ea98974d42cc72bb6e097cc6a1f41fe59cfaeaa8817d2a8fa63aaf22951472318ac1f391d0174683fcb3531f004a51f6d0be021f393503a256507cd40c87d1c0bfd8c564a026f790704aba0f18eba3a87d38350f1e46abaaa1a86f96f071bc6fcba533))
(br 56
(k 8 12 0xbaa1d7541bd8829580e29828b2f2de00a2c6e118046f86016fcf6220b9d43cac918cdbd8c010020613c0ebc444797eafa100a0f611d038b5f00386591cc8ec24a4280a5e0dcbee617c3fa3fa980aea379ff55843e97c5c0552b563d8c0c02974dc5d632b01cab0280a3ff0fe94a31838160c070769407f6a0cfa0aa602c14f3aaa23e3086b0b82a7e47934c3582c3f2fa0b1e12e06129bef8bc3e828d4f23b11a13961c75355e41711de41f39054f27)
(k 7 11 0xa2225440e82a940d7c2f30db35e1866c4f30af92ec606222adce31af81833a510ec60e3cea85955f0aa43f905511f2bc9473c383a1f91b23a7e02c7544ac031f55fa0769703df00a7fd111e4be842fc9d05793a9ff4116b4d0720a12bca7806bb8727)))
(br 175
(br 63
(k 7 12 0x529eca5129eca53df3ce8f23c83e0e3ff079230c897554b3aca00763a51f351ec1cb488e9d1f4c5e75407dfd1c3a1ac3f20eb18ac941c04118c8a5333cb180e02de164cc3712bc8bf3293c58de191ec2bf5adde51bf27230322577c80ed5cd08e4ac20897ade3a85c95f404390b9f4471fd8df7a038e59417a71f05)
(k 7 10 0x2fc25372247f1f11346558fcfe4d40d2fc44a3250147cbfa005237b0f93825bf5184aa31f6300a02ea8f9bf38892b22c070bc148c9c5fdb9d7e529ee2434d70179c1a83816ac7c891b87d7510efaf2238eb192b281a39c341c110b21a0fe47c23ce0a0ffc110f8281afe08df8d90d0ff3ea81af600ec61f7540e62f21093c1eea08b9dc27b052501))
(br 85
(k 6 10 0x11c05257303f328701e1d11036303a068906c0a3ea243825a112e2e4b8edad347fa2f12fce470781938ea6a84a0ef202efa0ba3dc59422135c425598bc38d825f33c8b2720a1d0d)
(k 7 13 0xd138f24a1392ec632814947c231c60e1b1f368e425798f03c0dc18b93c1fb101c9e3a1f8749fa05df417978fbd0111b034220a7208895e41a8220a27edf99879d500c97631b0dc7d0db9d8ca20a3eb20ca4ac60b83c3a1b66224ac5f1101d63e703ac6ca4a862f8ac1983c0abea221fa6a02e361dd71a814dfa0fa8cc3434bf3b181c82ce83c0533278b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch89 : ClosedState 0 238 (0x8100042c000000000000000000000000000, 0x3dfa10000000000000000000000000000) :=
(br 144
(k 8 13 0x85e96300431ef346235f49044dec60604763262140c048104484de1b632b06fcbc3a4cf4be4ba140421e160c2fe785b18685a0d1581ff3b857070a16d88cab5034570a1624caecc5901a4a884a2d01c2a0f2b0b427d9585a13ecae0ec42103da4364d05642692686f942505f2570a162348415908d817c958a8424d07b30ef46269ded24692109343626c68421b26858233d699729)
(br 95
(k 8 13 0x1397e63af0e76a5600e164269292d5621093ed252578b275b09489e3fbc3a97f57e09ac2525a3ea34ac5701e340ab089d34d31e1022a7179134144d072b852d27f0e3a5cc4e4083f2bf25cacc54bba58ebd743b93e0ac227dd225f5b0d79e211276b0c103f292d95f2ac9ebc97134179ec5730429751feca87d91950eb2025194274a6a1f3d8ccf06dd2109d637ca16014ee39e949126ebe91cac50b5985290d)
(br 137
(k 8 12 0x285741f8bed8ed231dac11f8b1da5f421e8574c740b490806e384702d25d710b4168ff71c2e919265702068b42d5d37c1fc40732c97a15d038d20478ef8a38e11c08924b0d8187fc2897493020a11852144d743e2b5df0371c931448e0411d0ad56229037d0f00b260a1510593144b6ac6f16b288f5d1e4bb0209fbca2d24601da6349e45f21086c0e3c21349f892127bcc68517c8fd442d0d290b)
(br 130
(k 7 9 0x61e00e54c424846564082dbc55e46f001038f71004be378ad44d61e2885f17c819ac846c231bc031b26c785137db90e3ba8a69c6eb01909f92618a4b58382249062a6b188926bc495121c638f2b5d)
(br 158
(k 7 12 0x34060680c9f9ed24c4f6a124341ea4a8a684951069484e217bca4bd4284e92a27684f6a1398e847d0ae1485492903e7284276b0c3420624892ca4281fd07e5848d4453762880ad7046a26b06f687e411044461f91453f342069453427b510a1a48d27bc0600ac5234951214921a52b2148492bef125ac15b3f421184c6de7e6b030b4de12d84b2922b51b1)
(br 74
(k 7 11 0x6c29208f057c990d27fde6b0d27dc115a8c99de87288de21032d1d25218d783969114c40ad14c4ffbc2d2163c7f0e49abdac1081da4494d51021757d469d21b185bc496b3103831cc523a89f4531115a4fc4957b58774d204eed2a20de62756118ede0215fac7012b03a9)
(k 7 12 0x184630335826e0c9857349196925440d06901944a5246b2893918310306846c6de1824205ab25dde5125c161a532612d34de690a484b41882ca48514c795ed61243f216a7822492903046292b005232949510a29f90b43f24d5581b631133d0a4906ccf050b290da959)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch96 : ClosedState 0 238 (0x8100040c200000000000000000000000000, 0x3dfa30000000000000000000000000000) :=
(br 96
(k 7 12 0x4fb0eacc0391a3807f6bd7ca36314928c60a8af1a24839da0503ff0216474a0769ea243948076427d83766118051c02e04d6474a0609f66606c2d2e3a0dd9956bf3797d1c5f4997eab23a502d210d80b21a36325c30152300b798af1168285137afd56474ab25284611f0afe4870965c027217c8c03e210f2eb24b81f287232d004538bfe2a0787a33d)
(br 80
(br 85
(k 5 8 0xa0280b63522179c05b19d214b2e703fdc74085a07621e379e2035f4705b62611d)
(k 8 12 0x1ac0b35f687e56a1d124c2320284102c9d897c05208c8930500b27621901fd6be3fd350821e150283e878a88a154e8d8fb4a20964155c892484611d59685add13a8346208174a46325f070fe85a2f8b72c577d01ddc572e8362ca967c2c153c00aa53d232d00541230e70585ab931e20fea382f73fce4f9d62be34a343522878c705999d8079feeed856233860c80b0e9fe5ce30a151d62be4e80e053302e94611d2d87))
(br 72
(k 8 11 0x6d4a00887a3636f17ec210b18015de167c42525a2161c021ce0f942acf3c85016307fcc5bc46b0fea38f11b37a26c5857c118310eb58843fa0e1499e8b5f351743f0b18a78522d06d4b132e9200a021e009069e62169854a1601fd07008d43dac070cc0f1a029174a160156562b3310420e2cac41ffc1fdf316f39a879f92a05838c24905878e93e1a93d245283e7c2c8701fd5f01b35d19)
(br 84
(k 7 10 0x23482c5957c81ff2e04ac2490fe80421295a65cb51d4c7024bbb8bfcfc5f1286fd5a84aefb63942c12c084aa50b37e84b6a12bb9fc39660fd5d24072f8d42c41013956612b0c394a1b971d)
(k 8 12 0x2ff2144b0ec635875762157fbc72a157c0febc4961d844997e78c392b0817fa1cfc72c1acc163ac608ccac2924381fe91816c63a0098407236b19992ed6a1356a618052f6203cd4ae20838c8bfcfc190f161252fc78b542af88261318c9fc3807c8c8c6bb77c92689328321db1dd80b058537e83261c9f88b325c9534258731de3623fd0943b106cc66d57403fa4b0e5f2488a44987ac053b904cc0723196baf)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch102 : ClosedState 0 238 (0x8100040c020000000000000000000000000, 0x3dfa30200000000000000000000000000) :=
(br 98
(k 7 13 0x3fb4a1ff02918d6089fc0c01e5605e916a1682ca0ff40d4464076141a174629e1113c0f99f35819183a03512d074b2a8818f4b28f35606560a20e1fd264060f90f2a5034f23890a2471fe83ab2d78bfc110edd8cd2ac0f9a3350fc2cd198a797ea57f1e459a311036101a0b08d78afeb1fe2c1103aea0f9a314a9e7f23035f)
(br 133
(k 8 11 0x1bac62685d0ff9083c04710781e1612d341f6f7e1083610ae83f9438ae83fbc950fa42ba0fb7a300199318d88e0a0f47e0e82d8ecc01475d0641163104b1030470c04512d0f4508429b887d2138c39f85d7146b985d6316a282d870b48c51190ba50215fcb0c040e8e32fd17f8221e2e8ba2fb3ee39f86fd2be4191ffa3a814828fd01c316a28004bf7862d2130c5aa201ebaa6c757c858190f3515)
(br 77
(k 7 11 0x3c9a0b0506605879d0868c26828033a109d7ae6bafe517864e80e9521a3b70045fb0dff3ae31c58110100d8e8c5133403ef9090f1623518196a288b89174a2c60e916a3118196d287fcb0c0691afe75c369d404c7460188723512d15)
(br 140
(k 6 10 0xe6bd1cd9aef18e0d3f0a13c17f9fac800abe4ca2a21c3448e51903b110ec601c627e5d73b3)
(k 8 11 0x578758f0b4fe1ca316ae85188f8c2bd36311d84746318e8c01318d8c2632d030b43b18c0e8c342f8a2462f80a632367c97f401308fa9f67c8da7597e8bfc05f6a64590512802d648e5f61197f58c3fe3b47e0f94c814650bff4623634505923a11d47435014ea7f621fde4e94a05450340577a88a8f2318aa946f9e70baf21297ec62a5f914f203c044a6315ef0dac33c8548a03cbae00a262c053c81fd2c88d9a2aa52d4b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch107 : ClosedState 0 238 (0x8100040c000000000000000000000000000, 0x3dfa30220000000000000000000000000) :=
(br 133
(br 73
(k 7 10 0x681e2265856771772f5c5db7250418ea28783f24c331a8aba8212a7e0b3316e3a7d08a3a3577034b7408eba8798e0b09f6c3118becb34f84a171e04b3f8f96ba2a128630d15894cb1901104446c2eb98ba7f0fa9f5d34c39f80f1d01a469316b480d0c91a4c3f2d5d4501a659f9987e0d6905f68f1d09f649e18d26d235d0ba5)
(br 77
(k 8 11 0x2c1534270f0e46fd015946a07ce811034229a088782e1db80853a7ed32a06787ae5f92ae8d20581ffc3210167785037a4a29a0b9603a821e1248c2228a0ae84093ec3c10934d27e5db11251c151406829743b82974158e81a0b021dc14935d9f85175b43303c160a0744d0b2343aea881a809484a2d87095941bf45f29f4c8ca5ffcd0222f90445b3e08ccafe43688e1908a89234868b5979303a14a1c2da449212d0ac212d25a5)
(br 85
(k 7 11 0x2e8ba0f412746cdf0503c73908d80fd741c317eba11d750421095742a43fee37e1080db371c31b02f473349534160b9601ff21033877e068443681afd86325ff1b014475d064bf61a887a0a2807fe5ff2ccc83b86361fc4a411d0828a1ff8d8781e25334c32fdb2c6c840cd983c07a886504cb2dc74194703fe1f7e1067c957403cbf6079155f7420b40819104fd1c2f25cb0515)
(k 7 12 0x65df8282f2730c5dbf19410c6272b09d240ec09b4d21a3f89c0532da42c66948c19029965ba28d819410d8a888c3410542337ed06fc2e835cc0d2e9397f2f4b265b8144125adc1b029772efc014a42c9f3f1504e5202b984ec74a4a08a1e5d4117f9658a2829862517f62ce1bf819c300a5202a8cfdf8a8a22282c642887ec2165e559fc4a420e90e162f69a52d))))
(br 137
(br 93
(br 108
(k 5 8 0x59074bb47620b6324c0f07556870bcf512acabcf0a92cc39361)
(k 8 13 0x84a4053ea881a67a4c7fb8e21ca41a03fa871911faebc70331a35b6c3f7d47c427a88f252198c83c9f948195d274f20aa33e2480d3847e4942a89483f487065754da410e7a71949fef83f79198a90859121053f6116fcf205a98d221070ff93faa2109a4321a0841c3485bf8c21085c38421fb4cb948e8ba4b19852cf793ac27c998c896950142c3f0f2c50e788caecf91a1e83fd490f6b074165881e522ae2c336793e4f77c038e8b227c858a8669f952103))
(br 77
(k 7 13 0x2ef880db4d646894980a0304ed613a88d6064692498f1512740ed6016760407ca14e95a81f292d2461a789aecb02df9296a25a75977e78842bf0b0506b2748ada51f12744919e210858758c2e9aca218757be424e3ea3e246d0380b3abe071630e8c289489e2967f858c602e1ca4298937e82ea7c48192e4b8be4874bef913863493ad781231d2b)
(k 8 12 0x124c3018685101a48a4648c148699e292b0820e4f3f81f293124a856523fa4c5856109958c944eb7e420a7a7c46e66f807e7f310e1c98062503b9e318162c032098c34858283f4a40781fcd3a058280f08c1fcd3a45bc4141fa4e8e70b0537cc980625079e2810342c5d03054911e16570e8823e904ff27e3e878946b84a43864e918579d10995e58c54d710849038f02be60aeba772c4fcea08429d05955f)))
(br 93
(br 145
(k 7 10 0x4d3f070445e1881ea8624d0505455ac904142befc43103179ca192080651e70bd59d054952080f931a557c4bfd860ff44886ac1ecc4a8a8833f0d67e4dd30427e1602a427e148558d2b420e3a3989c0573d8c023bb986805b1e7ac4bc32884342177c86d65f1089dc071d2925)
(br 149
(k 7 10 0x9d9f4b22d267a358656403d48cc4a0190a165897e68169d02d5fe0585f3b2ffbfcb104213d1049f269e8823d0f27d98641334f57f76335875655dfd8a28ee037a5343bed8833ea22093e45bf1924c2501187ce465e3e9dc8454334e81fd11d880dcf255f)
(k 8 13 0x41330bf4eba1b6fc8a0ca4ccf49a2a09a6be1e30eadc6cb197a6be0e01f7fc6cbd51661d2cd62bfb104ff27e189758c9f0ef62116d3d277540ced807f9145f25e1eb6852199f0f15354d5c301ff97f61f78cf41f7d2b4607d2e9c67e0f3ddf074501c47fa9c0f2abe13e4634a83dfc1152e5fb37e9dc036d17c9f207e661d37ef7c1cf407809b40faa05856870fc16dfb07c87e8706f181a5d3b251521)))
(br 89
(br 149
(k 7 12 0x59be59a2682c659fca8636e07f305416ae4993e0bd306454921e0640c2fee58325ff22c927a49a0ce832148bc440349b11a428be85e1137cc9827cb1084e23fc44f52417d83ccb9f13fe2cf9064221787f4010c53c9f35f137c819311e23ff9de32842ffc09c8a9b645927cd9b2a8e77a1c5e2adcc411ec292649f48f596bc1ff790a6187290399307e9e21b150d25)
(br 141
(k 7 12 0x13e1e2dc3cab1e838326f9930faba27c634e1de7c01fa06779d2298db87831b710862d60e9208db73f330748eba0c8efae2be48a82618eb3e4e98db878313cb593a8db707d304fa48643f9ccf07d982219b1044322273f34190fe85e190127c4f97fc343211a34715)
(k 7 10 0x1c49e1b0943a0e0946cb70704a360972c256507d32909d37cd58ba073f0dfacb0748ecb6e276fcee4a9219418a38741f36e39f0c77650325ff4490674fc2e8eacc114763084cf6525151670e4f80c9d3f8d03fb303312bc8e65d9ae872411d95)))
(br 85
(br 145
(k 6 11 0xd55f904444f8d833aa415885619e79d032fe411041c068aa546ecc2f054521a788c8050d856fc82228e1c9fc2b070650474bf2082907f87f5d642cb81fe8bfe65bf3185ff41cf25)
(k 8 12 0x3c5d35c8a1e820ea7ac3b72cc8f960e0c6dc18a3a2ea847270ec2f10819581d598187a32dfa38685e6d0f68c44f11041fd9f16f7e3ff5fc828a6d191509657c9953454a59c93e1e0640c5f3a1344222252551c4fa68c6a4750467c3f0c112c6a4d70d9292a8e02e14e71297e681117a684a1627c36060b17cedfe59a6530643e86e0c1e2362499aea68e8a178649f25144325ff885e1928f39be44d2c6a47d0f102bf92be43e8fff7c6a8e0bf34655fc929c81e95094a2fa2063c819f9d1b1505))
(k 6 10 0xa138443cd51b41e8cd7104fa0cc1e340fd7c303c9d4683d1db8da49e18076b36e681107a3cb1261e22c221fae07887546da8926d60a8a39d471232ac64ccd24e8c216d1115))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch124 : ClosedState 0 238 (0x2000300040c000000000000000000000000000, 0x803dfa10000000000000000000000000000) :=
(br 94
(br 162
(k 8 12 0x71076070c0f906c723330c0f911c049fa2ff00fd0247f66608ec30e07c88e33c3a7c8470ffa678607c93f6ac2d08fcc2d157cc9f6a50b4028e8a2947153a051d949c23ec0fd454f90603f7cc5d9f691747e1fcf902331c83f6dce72c8948e3fb0f067361101306723cd1f638a963e047983f50647a04fda43cc1fa3a137cc242691fce3ddc631448587471fd8a72395473e6319982f98332c5297edc4aa4f91f74e2be47ff393f1737)
(br 99
(k 6 9 0x1d1940200afec542d3284a02f22685c612489a228ac18e8cc69004543f0c39e648cc6611ceab03b11f15f3e054ad5e4fa0c0ec42555b08125d3b2bce7034937)
(br 92
(k 6 8 0x78539b9f83f6905ff061ec207e1eca0b83c451fb49ba4869371777ec2328d26e0f99f04a9a7880c22a99e43fb37093b)
(k 8 12 0x5e84d3da03fb1d2685e84d3060252feb0b3e49b0ff88571409a4de7c37fd7e6e7616a6c55a6f64dc025dc5db29be043c6134d42921193337063a378b51c9314dbc5b4a03fa66a9cd8ef26348549a0f81364d2966f868a0781e1780e848f6902f426907f6d885fa3d09da5f94cff61ec21f894851f87962610bd030a8f3e3b047bd1337a8577fed807a9a088a9610af5623b39cd11d3600ec504b41b2644d8747618301))))
(br 99
(br 81
(k 8 14 0x43b3c35f39199e1f4983e27ca99ff41f498c68335b085a2fe84f903159ff47589f2561f498252f20c6cd79eaff2114c538fd064234c78179ad4c7d21838fcabf41fa7f43fb13f4750ec785e6f55a983e4272fe817359a4a73e90f3b6492498df1de837ebd8f4deab591dec61bf44c80d8cbf9c4a06e6461036f0102f17f9f817b7fdf42f156c848fa47f89a8f05e6f2fe9f827648f1b870845e6f0d8187d1b24b58228554e9c7926d4ccc21d85b25fd255daf)
(k 8 13 0x17a07a996202328b27a17808ca5eabce9593d0366fd179bc057f22a2c8b25a2cb283a33cd6bf92501790fc1223df4124243a686510a98b8b21584501ef358b2211ac040ec6a4e9375acde549a51429a06a4d36e0d9bc543c63309bc5ec994cf4532d1c40317b0808e8c224eede6613d1699e18a658874530fbd2ed627592d78eb9b39c81eb14d0387ba42148c75e13918c3dd9330d56439bf4dec2b2f60c60157f8d84ed630842c7d20cc3a7ab12f042c661ab1f))
(br 74
(br 106
(k 6 10 0x3f0e2d21ba6b58091a474b41a45fe7e42848aa3b2652af01bcfae802d63e17484093e975acb40c14ea66eba00616045d1b0741bcfae812ea422e9423f1d692b)
(br 113
(k 6 10 0x485c1b1d291654412c0c05bc03f242690746ca49425b18c606511f1570221075a47d0ab782e3605c3ae2a50fdf544ac01b08a46e9349)
(k 7 12 0x4a31821dd612acdc7c14c435659a71c904b43088cb46f26d24410852cb70d14358f8632b49a284f8b93eba692b498d6499b8f9fb980f39d866e561c905ba3e1b9293661a0968125d1f4122ff2042ff0ff8a22fcf0943ed7c205f9a7d2b334fa00f7585bc412d4504d0af0b7d04510497ec3ea085a179adf4bf6aa074bf6e23895f617d86b831d0b44a5e72379840f7d813f01)))
(br 84
(k 8 12 0xacd2128d8f627ab1c6b249908b56c9bf42d51011d29a2060c7ed22c8fa37e808d88327da644193ec2599e324c56afd21e50b037e9084fd39fb48ef170e8d92b0816c184b3e7e128b42c135de7c12b2877e32d0b730346103f2b24af6158342c9c92c824a030a1448c2c9b834f7945648ded2406c341086c2c0d69a75905a166624c2e9455938d2873f39c243f092421b0b0337134423489a164fb3c8421b551d97)
(br 79
(k 8 13 0xd870edccf61b81f25a85e6987269d9249cc3399ec2f271ccf6358bc9d4cc33d9cc47278fcd04fe2349ac1f206827c9461c9c2f0b5ac7b6f551bcd60f95321cf6730bcd24f1e3d9bc0b93978270f38b4f1de83e0d035cc1f248342c497b1de0d69288cff0824907cf0b64b543b4b593ac8de491ccf726058680f95e9249ebc0d2d5da4d1456451e70f39cde6e20e14710b1d1bdba391be0427414701)
(br 69
(br 85
(k 6 8 0x1654ac83e933701b9a4bb88969b20969847403e5ea681414706d266694d04590bc7c82724283fe6b4b25)
(k 8 13 0x9ed5421d0361e07c6c5c9371037364125e6f1849939ba6c25731042bfd1f23ff89f34e208ac3e739a0a85c1f711cdec78168944eaff1ac5f9b9e0dd36aff0bf34ac6696b08ab27134d32e7b1f530944e24b0956dd1f4e2eb3a7366cac334366c273714e4bcd25970e496738bfeab811f2041606cb96a4d7305c4fcad7b440abf63c9a4f26421240c1f5102cf6334e3372e1a05b7d867927590f4176ac9cdc0f3560f92725102710b3989ab52793af))
(k 5 8 0xb1c2c187e508ea7fda08e9a021d51cfe0d842b143361b2e0051401cf184c62b370b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch138 : ClosedState 0 238 (0x2002100040c000000000000000000000000000, 0x823dfa10000000000000000000000000000) :=
(br 157
(k 8 13 0x7088f919f587cb10c87a155ecdc332d295903e7a653048b53ab3049f950e316a7ba05b0471951ec3f71530059e94c59ec534196efacd382ff09982507f47bdd09012763dcfcaf587bdd18212950fe8f80f87f7844fcaeb9ed66041bebe664f9032de5f04f919ef96f59be024a7c2ca1e5beca5a3e0a7742a897abdf293d15f2e101fdeb1f412a1abdf5f8b071a4161eef83e2d45a981fd71680f622909d509f09811dc0baf83ef83eef83f18075f8b0f432295896902370746e7118f7c9f81297b93)
(br 151
(br 94
(k 7 11 0x1e170bf66ed386e1f810b4be0e1210212769f9502c6129c2cdca405ae86e0b170273737ee9044ff83845370fc084a488153ac82e094082f74821183e0805f38cd6fcf881717821bf2ebf14584fce6e2d93)
(k 8 13 0x2e558a42c0b052167e05ae8ba0b0904947cac9bea61c5bf4f162e49817b20a5655e0a4df317ba2e88bdf170522aedcee9f16174ea33e1e28b37cee8f145ee85ab34e2f8b504458b90eb1095b86fd08248d9f20ede058a1094a9c68b935f14d5f625e01c3c0f7104817a7a101f96710483fb0bd0af8e3170a69fb50b4c241f62d604809d707f40b0a4249fab22f9d7c204eb81e091ce0fe9be4ebe10b87c81e5d0a4249fb5e07982079b9be43d0ff0a980f5080937cb874c1ca12857c9e3fb5781))
(br 145
(k 8 12 0x3c41955eb93e2a8b968a6711f049609ffc2c0b4fe754c6b0b4fdc50411eb817e22f8e75f27c8a63e0c8336a831ece9c1af1c33aa6475602c12ebf59b8ae02c9f35ebe14caeca3e4e91e53bd5787d9d05ab9187f44e9186e60892f66f2307e84a6f35de26f3e3c674163eb302348922fd8b807fd024692169485ea83e1462c19eb2d0b4de1258429f0a88fb28aff13e46b04f9af2bc087f46b37eae2d7c05c0c3a22b2dc2cf96f024097d6b1f4165eabcf11909285a67d57812307)
(br 160
(k 8 12 0x392c834f84e2d6b0afbf10e8dda49f190c7e27b114b5bd4c2fd9960e4b1ec2f0725f982fe3788e217f18b734b7ed14b4377b539312c284df20e4bf306aa734d068a96358cb6e0e1a9be0fd02fb0317926161ff71e3069ed3ea7d0fd6fe832c61e2de2fed2746b064e8d67cdf2a63e6a9960f0a67d2c5517ee34ed525867cb78bcd6b707e33540e1a82fb834b450dfc149805abe596b237dd553052c1e9fe5ce0fe6278276b3485a636f2309d3eed190b47a3729538b)
(k 8 13 0x17524131e248c801dba92f62d524dc9c07138c8b54c03c7b8c2d1938c323dd883737c8b4df40bd91a9c980e03892328a27dc4cd0c83f18f8075f2743e83f985a2753238b27404b5812d381071e2376f0921e2ebeb583e8383fcc3b4581530bc3d83f52f02678d679c091a5d4c16978a6076b13a03aff89ee05164c37c241c1f6042c69b047ddf8107f31ac074ec0a289d4ffb6c3b3ec0a98f8a62a832a7261f6769daa114bc536b078b57)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch144 : ClosedState 0 238 (0x2020100040c000000000000000000000000000, 0xa23dfa10000000000000000000000000000) :=
(br 151
(k 8 12 0x45dd4d8a666e59868a0199fdacf18239606566defcb46b165e6eb26f35876e1befc2fcdcb0442d27ca4cb78b453d2c459165443652498822d2fe4d64670406c739a208f516bc32335e627ed78456b0dab8664c30ab82208a4d788233d616e0e934d97fc6b5b9ec5af84f979e9cca2065446b4fcfec7f22ad7e5f193781e090bb58166b8b8df68b555a797c01d27dee9654524645912464a763c2971f)
(br 163
(k 7 14 0xc107a8ebe048230605ce9820b088bc3c411e8ec98161786b7d0d60611178481903178445e0ec429057dc1a7c5c543c090a8e50cafaa85e7a60855051c3d19a2d83411d010b47a06c32022a35892074a64c0a6fd5f22236f63582e3382b20173ea2092a2820565fe67cdf97c641d1ff63b4fe877c20ecbb583a0eac53fa6a8ef843b6a8a978fa9f29dbf20ecb93ea1151b1f)
(br 169
(k 7 11 0x744b470ef6217d546b3d1d93032291b1c6e10d8b8208b8d8785f3b620ae823634c5d54741120b551c04190443223ecbaed0ccedd8171b1d0bcd62586c5d1c3bb58961f5dbb6a612d94a2931b17b11f)
(k 8 13 0x70e787b58d62f750ffe7381157f83fb621e1d11f23ff9821fd472fd82b22e0b86b0317ce8ea088ba3982151d5303d2e7512c070d878aa3a2e0b86b59a74e82ac11d539300e121883e7c6b4fba8b23b8eab832038e8aff1ffc1527ca387fd25dc2aff374ffe06c04c24f949d88d71b275c5645c0eab8120383df5ac4b164e1b10f06c7471a3e47ff2ca38bf985e0eab80a9460ec42f28a38deab1d17531f38c258478e7c0ff325d4c0f4eab93a03a778c0f8a6754dd4f34e93ab23d80e3e3a2f8a6e31f47178b))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch148 : ClosedState 0 238 (0x2000100040c000000000000000000000000000, 0x2a23dfa10000000000000000000000000000) :=
(br 143
(br 97
(br 105
(k 4 5 0x32b0932033715c4f2b97f5444101)
(br 161
(k 7 10 0x67967896674bf1cca2b25f0b2a7dde9444b2101c3059510ec383ff1aa93bd4f1bf26f00a2d88645973889b82225b845cae479c22e57f315c0ef092c5d142bef54964223d642223eabc879a1259b68f813965)
(k 8 13 0x2c8b202288069fa18ca2ca0ed8c44beb1a915c024a972f479f1ac95c13a2fc77a2ff8d64ae0fd1c79a05f8ef4e3592755cdf3262f84765097b1dd3540fd1be5940d8437caac322789d9497b13720c5d8dc64bfa105978d45241363e1ca92a63c0c391d0849f395d1db425097ec9771067da9f41ce8bca826d4f180131f313bc6f3751429f53883a14fcef18128fec2343e62e1ae746b1f41faf338c03062e8a2fe4199d094dc2fc06a44aca7202386020447f641a29b801128fec834565214b)))
(br 85
(br 169
(k 7 11 0x7d1106e822a81157db2cbfe32a083f4a4b1204dcf30dd3b026f9155029d6583f64c3087fc390339a7d418304737ca5f2c3038205ff83390199965412c43a499051f84612bc08a8170304584837d05c6b2845ea430c0ce8d6378bc19b817831d4b)
(br 157
(k 7 12 0xf272116a86e1d5ad06fa2f9ec5c47c8e6de4c931ce08313b3ce7e547d65b8439cdeb2afb708c3938fc88805bea855f7aa0777ce41645e84970bbe97ec5425e85536e03ff3351f36e07feb7370af9d08b87b250e9523b45e853e6e3fb1bef6128526e3fb7d4b)
(br 163
(k 8 13 0x12ae220e0497a93367f641285d2f4237f367c9c5f9b895841baa5c469a542a6f024a99ba73a3c853a69520c555f65ff0546fd609423db4d821583373042a5fb0dc5fddf5538c08864bfebf5b857d97fd7fc66e37cdb07e94a55e42949bd813fce8506afb15e0479df1559275be14bc8171477c5107e949e72a5bb8e4cdc37f347fe5715067050479b08ec9d8327cca9d11f20ffa0f7edc6bc1897a10bf9825cf02f324f1ae7d5fe6693fe62f9b7376082e3b15184ba717b4b)
(k 7 13 0x5c2a92c5f8c4bbe89a2dcc52daca91f40da91536cd60d4d07ba8252fd9c41b97ece2328dc1fa20ef94a547138cf7bf266ab7c2becaab3c22fd8a85ff5483ff5ad093f7e06f92becbf264bfe8f93704a8f9c3a10ddf6dc2a962fe6089aa410a4444122cb223c66e0fecf6619659494750b819d5208467d1c554d857d97ff54514119e2a9505c0fd29599d79))))
(br 89
(k 7 11 0x12844df493ce54cd2b984256bfccae61eb3306e8f91c86e821284a11290066e25493ce57ac4127cbc8421d12a43ce0bfe224394407366f1610267ce2509f619ba2862c333cb0abaf2502be514dfaebbf14466ecd78f3bf272fe9baa8572928abd0409ef4772fe9b9b2c3252193)
(br 105
(k 5 8 0x6e4d89f2f20dc662c4b9c89e661855cf69721156a2618c861209b94ac4c3654593)
(k 8 13 0x144a13e9099a42ede984e2c8883f4a419094339a0c84564544b939165911950071e18935ac67ea559a2e4e8cd75241495817f55f2eb294906fdbf25f3ba222e8172957c92849129b8520dfa524a6e8944564841c6df593900fd4facc092bc86314ac8921852e495929dd0a4de2c28da85762228590d16474e442749844d25e0cf3bf591729039afbf0ea17f32288774464dec25a542fd8aac936374a80597ed6454cc1baca54374da4bc819498b6f)))))
(br 135
(br 145
(br 105
(k 5 8 0x84744d339b26c9b068643e2559812bc321f41)
(k 8 13 0x1101a3b3616604940df246aa21084aa2210ea855110164d332fd93faab27596504b421074c3339b09f28b113ac4f9415f0c438cfc3ad2510b0624d21432510b29d30659e3ea7c9fdb06734a54c01c78d22b9374c18dba981fa7e34cc49ad6086849a478fda637c81fa163a92288164bb4f18409fb491e1ffd027e173e2a5599b3661887541914c844416d587ffd50649336b267b34b282126e0c67c2f105aaa21220f889a531343a2a179aa415109cf165aa41491f))
(br 151
(br 97
(k 6 8 0x4d0361430c1978645f20925ac71f38ae19f125d53162096b7ec5f2681b0a4f978e7235897dac235897d451f6036143226822270f6b18249498ff44921cf69c8bdd51ed)
(k 7 11 0x169d064d621166ff8c410bf64222cf4b37e078329a0bc3b707fe26c7ff864d909569b08a4cf4828a498322159151276225d0f0a512902d599b0b4f48c931290467040f25e7c234987b166f930ce6874b85ff619063f615f35ee30ca2cdf39a24f84bf9067c53603a4c3d47e8de2d84a74d844825a0fc3c8135812df21a11274c11f7a702210b575f))
(br 157
(k 7 9 0x13e970233e24cb9b870cf84ad59759153accd61987563d9345025975926e4f044b934e74dd7848119f951be1ff08f57020783c589f0bf607e3e711c6f164bcdc9af85a0462c112d3d1288b03cb5c6ca01cb6c79ce75f1f)
(k 7 11 0xbe609263cc119304272741e92f6a617c192d45933ac125ed4c7bf3234b85a5f9f8b275529f2749d9f2740f53c6188129be600f9b1e248ca28f8d69d0d6927d0f1acc1bb02c7407b59ba29e62f8bb6b2d459301d810b4e83c0f5302fcc1ffb2c813d458b01e5e1f4c53a0f6b0c41607b4d147d53811f57))))
(br 131
(br 97
(k 8 14 0x3b48cca8706ea29e2bf2afd11c1f235f1d881bd8c28bc2ba7a88062f0b441a9b7ce4df34548517802d6358c25e5387faa21255a14231b978a92feb8d454c1b994e451e7168ae780605327471297ad45337650dc63471110aea6bb1116de1c97a79e84f093cce3456b0025380e9ff532d0dc8f161b88e23c62e1b86471a281ec4299e8890a596a2c48e46061455c4e0c8a917514f3749)
(br 85
(k 7 10 0x905d2c255312c8425a98e4f1064d60611e3bf0326f0d6fa236204a3a28812c4bf639210ca210d0e4424b0a158521c9186a889f17191501109ef678a44158852f1599d3c59e29250221242944322a0c8120b85294779214de511865953f10973c85289e2322a288830a5205c6be3531c63ff2119bc60fe8dfe28b454b37)
(k 7 13 0x1912b3d4c7893894242712817cd19150644e17fc42225223822278305c2a209c82243c62053c4f3a921379b963c78cdc3d19b62374b4526cb2422c9157e0c9bc5882318942492f2de064dccb1b86eb24206b0317e68ae2a15f8cdd4c8c0729996e3bf274e353378b124212912e062f4e9e24a08596c28e679be688e378b30c8c03085290c9c94cdcf10b59792d)))
(k 7 10 0x38e40c0317d82107df0e4aa5311024d24d8127dbe57d8379185aaa6cdf059c83e4f86f99127948c3eb3033a3c4160e059c855eb0afb531cac88842010f89fd3a41fa9f0facc09282211f237ccd845544d1083809e147a840b3f1a49a2183393b52e7995ce21623e5320a97f960c2349811d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch168 : ClosedState 0 238 (0x500040c000000000000000000000000000, 0x200803dfa10000000000000000000000000000) :=
(br 145
(br 137
(br 93
(k 5 7 0x199c4ab025c4333883fd640b999c5046f178524923426dc1c1d2b82aba0c9bc5d9f8d4b)
(br 101
(k 5 8 0x16e3f1edf48103c781807fcdf3563c583027e7b2309496492b224be1941)
(br 69
(k 6 12 0x251c6acda2e85c24ae8922e2c8aeb80c9ba24be06770b26e57be1b8f64611c79f4ef3b02094544695aea58062b1184625f303e062bdf07)
(k 8 13 0x264dd9a07cdeac369b9ec8c3f5f1dc82ab0826e3e9dc828fd07c4137abdf06eda1dcdd2d14049dfb4813f28d82aa462aaad7c209b80fe9b86d209ba3f77cc1ab07e6e461dd027ebfcfae3041fa17ec5fcb126074c2ec08492c4b2e82c04c08beb8095d0cc2c6599883022e2f813460fbfd6209031e05be85f157707cbe788da591b371b47781a32fe877ab2afb441368bf027e7be70362e5deb9d))))
(br 144
(k 7 11 0x2a904494ffb6c640b2f104412ac1cb416839057edc698fdc4660483b784a038f8ca9d5f04b6e0a66c4184afaa88aa104838959b25457caadf8124a2a5a28985bdb4552b96e0fe6cbfae661685afe16cd81f3f0b5557c4a2aee00d245633c93121a0e6247715c08ee394d2901527ed882c5713fa6f5949517b)
(br 151
(k 7 12 0xaf5e6c2b250f86fb2f5d3a72755f0adbc129492c5d0bca817bd288a968373799af3410d7df372f9c8b8d84f9fc68555107ec513f0b0ac552d20ae8be0bec56cb6f065045cd405a5fb73f0b0cb60eb854fe34b7094344e8a84fdd73f4d77)
(br 116
(k 7 11 0x480a61df76c953f2bc0fd097101a9a419f476120e1f93ee18f0fcec8f1df6e346d83494db0685aa3aa6a9dcfd3403f53fc61907fb778d3bc071e122a024a48f01fa120e0be43a9dcdc16ea9dc9fa7e1dc1fa1235436ca0917d821b554b5de3c542c1c4126edf1d60614b1309cc096f8dd030b3e05413aa2045452dafa779a620c2812c252c10b17)
(br 165
(k 8 12 0x9012fa249fab87b09036dfd370247fbe4a8fa125ee22b8aa4b23754b4572687fc9f0333e9a0ffe9625ed8fe35dc27e887db8d05f2aefa13e1a9a1026f3e06eb30fc67e2bc7d4fa0e1f8c25d407f803fe8c461fd1ed66042981feca01fe5a44954dc8f542fbb825b63c544b2a896da1cbdae857a134d42cfd334d30e68404ae8d9725c7500c3fe0d9bc2f682b5946864d5cb34c32723d902ca098f9f037820def88d1bd30b17)
(br 95
(k 8 14 0x17cde04872817b011750e0d2d07fd438491a25a682c34ba6a9b5822eca02d022a214a44e32804df5e39c0139af17f8484e679580b409fa34a45c106051ae23e9dc54071dcca2b1e788dc5e0abb8481ffdbf9a5f328a9f8c1f10db8641371787194de2d19eca12ed5e2f6021bc602c541cd7827578a9ff42442948b974171ecee009659454345f20241c0b05fe1205a7ff6fe697c854bb2c3897650d1583)
(k 7 13 0x1b5aa120e07751db47c683f514d33c7b6aa283296122a1027e6a8492ce41606e1c55097126c111d5646c008885a47aa25b9c1c4ab7ed5c32d37b68a86f8117e5aaa082afb17ec721c84456846f46883e6e20e4b2062c958b28302360a8aa12cb04611d737c0ea8b846de9444b2a848ea031b132ca2d7704446e706594190137c22232dd5158337)))))))
(br 141
(br 151
(br 160
(k 6 10 0x71a34325286c839a20d59ffcc1378de411f1651645a3f5561c90734f77c5bb78834ae22f527460d8f8893e6389c642d8b5f)
(br 152
(k 5 8 0x2f8f42acfadefc256372c1917d9694a4ab78169f58844f4ac8d57865046f368760bb731)
(k 8 12 0x16aa83f42d2faaccb0f5dc1fb1a25c765bc19883da729edc2cb75117c8978d13fb20da7e8c13f56427dc687ec072ac2b169edb8a6aa0fd0b1655e5b86e5c765b8598868191fec23ed2563063b31294274df24fd3ff9c6057162fb7183f43ba9e8c9fb6e2956e29d393f43bd28ef6f173e160a577859f22c2c42cf96e9f0b67f83b8ff70b3e1c84fd9f0b3fc8229fee7c4fdb18d3f1da27ece8e419551541b39a1104a76bbb8be731a104ffe1c8d8a627ea34e375b70b1d)))
(br 160
(k 7 10 0xa6e15d02cc43ec980327cad4d741b06c7c2b8b37db41e940836e160e3682cc51cd350885d350c7f4284a4071203b683fb468f742372e2498438968aaea4185ed039d734c32aa7ff23da636499b403f4a493a345b70b1d)
(k 7 11 0x91d710b78f4702fb531d3e8388e0583407126f0173ada620da120e038c46d5d0c4535d174963e2eb6acd38368aa583e6d0702d7497019dc8f0b319d02a9606813161f23db41cf1018a616bb4a299269515905c476340d9886259a70129623c6cda633a0da120e4b06cda628e0587b27e82cfc1f071d39)))
(br 137
(br 151
(br 160
(k 6 10 0x18e0b24c0e2fb0a78e8107fe0cf9859020bdf0778e0d85a7f4230ffe1611c0817be37b88becac376382cc705abe4d77139cded7810a527be8234c5f51eff59bc410ff225592d01d026d3dcb)
(k 7 11 0x5f225f1c342d32c54fc499555762611dc77834b8698e5be58da9f773f8d11b8e2a83f4b71e8abb729cabb73d5117c84fd4691a0da3ef1c771683f4341dcbf6b72dd3fcfe614c9fd6f9589ff3773d105bc0caaedcb4fc2c24b885416128fd6e9fd234164682d3f61242b3e45858becac2505f64fedba087e2505417fe7c2cb78d3dcb5d))
(k 8 11 0x8f070a65216c98e8121d1dc77931dc4a37c8f83ada2a07c34ed09074b096819d25c160e27c165649a093f96a6ba1977de66f24dc4284ec1c9371116040b1da7d4d740363fa2fb00742368bee5c49308038f1690617b420a3e342bf306cda1ff1051f02163a2e1252f3a4e807ffb6754c190f5b5547d1b12656024a74603f4a72e47022e0f9945a6f1f5be3ee39de3433e5bc5e498df981ea2918eb328f7ce4cdb020e1b41fbd7d1b43e562d0a63ffc4864de4bb68a64581231557))
(br 113
(k 7 10 0xe415752a439375707d169601d8507d44e52c0930a7302aeee1c634ae479c80193003c6f31f1be1f6506fd251b87404e4544b1640baac987fcc891284b0d0134d02179334d2a4b1f399d0966e1593a01391d451b)
(k 8 13 0x75072595cd71040e7a660741cab4c8b8de66360b4dc2b1f12f544b0ce546c87d8ffe24eac570087d27328a189d4cf06747f1299a113d0f52a256f0c4ea026352ca70bcda6e2557d505f73eb8b47a660c5d43a3cd3a2d0e4f6352c73ce8b4532749fdf8d3d331f770028a330e26e5f0a3cfae17f4712ff3ce8b2932281fe12b5ce408a4e652ad512f9b281d076bf77a1ca65aaa22c8b3e645164254b07f83a4b659cb2808f85675128da33956f1b15)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch188 : ClosedState 0 238 (0x102100040c000000000000000000000000000, 0x200843dfa10000000000000000000000000000) :=
(br 162
(br 135
(k 5 7 0x6b8451b368539d79c0ab8826bc09b5e45f4b881652f8f9268a6d21)
(br 107
(k 6 9 0x692308d5c55918ba98812b8531b461bd3b0246168d64d144b87c46a637b5e05e45bb18a4d7228d88a0f81c5)
(br 100
(k 7 10 0x30ff3c07e73d8ccf429254412614dcc6511919ec651144ba7b0e01f83e6754e9c24c2945a4da1763c5d3f944929fb812304283f74d44cf1fe4a20fca7ec36aa8daa60b8869c10bdc08be410d38f221153f29)
(k 8 12 0x308ab615f06d8b5f21524a4554c98a7e3206f938d381da40d6d0a44567868459919810da7ff0352614e74de6f9691c6a61bd5c328a0675c496f79810ff9183621c32b25fb1c4aa5393042a74e459e4420e0de8b0279c98451b8b0b302f24b893ed17210ff81b084bf7ba4cc98c5b73146c0bed4c869c533c9da719f90838796282a43061bde5e6216287f4cf14c48dea7031ec61155414c7e46f95316e4222aa8464bc987a63314460f9590d457108bec210ffd5a9d381f29cbe9fd21072d))))
(br 106
(k 7 11 0x58834ef1543f69513fe2e118ae07ebc9f94846039da17c8b8c60396908191e2055c1c2a4588c8b3c9de47da2ca2c5f22e24d8ca703968be49772129a110b620d01f9ed27ec213f11f42119fed740c2df7c46550fc8df3cd8a14e3018421797e87e7b4287b45cd29fb23c2f2a22484c1693f298d)
(br 98
(k 7 11 0x8f00dac14532460f523cae80ffc190a0f901c5ec197a19854567e8b8d642c08548517570076b1082aae01facfd41a2e38072b87ec7b2b81d3ff5201bdaae14bd8bb48422084233f45f0d141710bd82e6a03e4cfd0b5e42d3b908390a1186abd090615d4c234515c53454fda09264120cac038b8d68a1be55c8c3fe0340fd57770f)
(br 186
(br 82
(k 6 9 0x7b19dc644b2d07734909fc38422303d8c0f90bbbf83f774685c00fd518d770f3500fdbc91e04bb90d0842770f07)
(br 74
(k 7 10 0x1598a4b190841f8a85c3f21458703c4211fae9213f154c607fcee1e8afe08aef1a2a8b8ee0f1dc1e958d213511a1e408365155170ac85ec498c86315e6a3c0f5309fd0bef4c1e322e0b91f42f21588a8f24dde84770f2107)
(k 7 11 0x11864791a4841f8a89fd1710a2c388d0f29cbe421e45447eba484fc0c8a809d317374da42208468b0ff9dc3d15fc8d1545c43b18ac84d4468785242f60c84ff8490fa60f1702542f21de84770f210702d2330c213543afa88be230d0ac7f1f06a2e215f03e0d812310a2e2187630d40b87e2a0f4503e1807d31fc38aa05f4d8c213f03fe770f7f19bd)))
(br 82
(k 7 12 0xde190ff83f17d83c1083d080ed25a084fcd28d15d1a1eee0b414c5f642ee7e1e4543f0d4538f6329cb43f772115c63224fc841e841aae82d3ba88a43169cdafe067f1a15c0e5a2295c8c631f87eae14d4635dc3cff6214aeee15d9f61f8d4ae2fb266163444912530ffb18ae072d15c0f87f447532177a10424cc6bb887292d69ed)
(k 7 12 0xbe0382aae461a4997c538701a2b8117c82de46c607f48b15bf8bf2b7b2d4a70e5217a640b5140f5601e84fc7f0f0b5ed442d2903ca9691a43d9b8a7942947e57e53858d2b0f7262145c1e8d00ea68d10d0b183f6907853858d2bedb1))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch199 : ClosedState 0 238 (0x180100040c000000000000000000000000000, 0x200a43dfa10000000000000000000000000000) :=
(br 133
(br 86
(k 8 12 0x421fb2ea341e2ea34450fbf04417d9529d06a42ee07fc5e86c4353d84d650185ed00629a197067fc69fec4d05c9ba61287cdf1b0a0aa45d317056a51a2fbb3156117f07f6e223ecff2085670e559146422334df240bf9851f62ac8a32118fc87f455914641f65bf1dc3fb4d0b234cd55844cc22859d226c3a3e3443bbd098213fe22075242429843907e87277e90f1ec194507c474c9346734190fd5847c93ec07fd170c390e6a54e0ca2cc9da6fd95f3beca0c2062fc33797a6199111783)
(k 8 13 0x254653603455196d065c4041124948d930e08529300bd83ff132320d8324de860808dc644c9b8887c3749032c41f652642549aa9482a80a29420f3529c8a16337e7250a3415264e47682e6635a4088c850a0d8586328a022c3071a1e0a86d1908a4d142dd1f3369308d192782308f8d70b06514226e42ee0bb99199b01c9163f6339a0251004a5046f9bcab6212566288583f49f600acc3402f6406140a45f255a1972b))
(br 141
(k 8 14 0x8a0ad0908160be52b4206e98b85dc10aa563422808c11722c58308599942420aa5634c7571db8214243da2a59ca81f22d548b660fe54617a62e2fb02c1f8d13326698547c9569c58b8958d12fbe15a121175a68b1ec635c2c453d87cdf420aa5634ac0ba34d707f8f8631f01f9a712b80a28be1f33410305160e343c6b982d3450b57054b524af8934524e870485dc31e56340fd855c1d70f62f90bf821fba70b17d829717c11626643355c122deca43def82f325515a13046d81fb4e05d094883c7150f39)
(br 113
(k 7 10 0x3781fe32f98f8656f809c8ee2342fc71624c3fe00a4c3f1e77f3004bf12e531249591247ce6742fe86edfeb22516318fb29bc6324c9656028a14982bd0920ff4b87c0ce41bf4a5824b126be11156310fd1ff82b6a492b21)
(br 105
(k 7 11 0x15c391ff8fb280ff07fe57390111f163301eae4487c2d2e1947fe8901399d184508a8a90b8325e348d02e0e3c548087fd8c3283fd2e2503ecaa73af7dfcbe722855cd70b4bbb908c237c81e005fc0c6ff59940f9dbf391afd607b2817cdb954070f2177106321447c29a349410ca01004ff6251aa5860c01458ff6698bec4d83b305487a321cfe5216976345)
(k 7 12 0xee2b20c562ba5ce4ee960452f1b2a2cd2e0b631a60b042071ec6413b88f633b906bfb86008952a0f17c8e24504202222588a0e01d8e3c8d2b81fe00a2a0842ee3965991508a1ff4784b63124ac842107c8a3308a021ff07e3d8c652b0028a3341156f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch205 : ClosedState 0 238 (0x100100040c000000000000000000000000000, 0x208a43dfa10000000000000000000000000000) :=
(br 133
(br 158
(br 162
(k 6 10 0x14c4229a0815208c80ae0d1f66683f4554c0be48fb1521771021fb2dd4f06129f84a3fb1a441128c83f4e4150423fb01f2a74e068aedc031116402748ad4c8c151fe9c01552975)
(k 8 12 0x42c62666c82321048c291fd8d42b7b0ac7b0d0ac010d23015457f1a932023206456fe0ad0404f653070a044a47b5107f9632b00c013da884fb29029d08ff50a0fd214fcac9fa19af3176302a320612844a4bb1762a413fc8ffa0ca140cae0ec46f0644a0e46515fc14ba8322539010727f2666c64de6a0ee41ba8acc8de0622c21dc84c7390840555f682321de8cd24d904570d1499149460622065540ca2885dc1539352f41ac9fa72b2217b49))
(br 152
(k 8 12 0x328885d35095814d1cb42129b1d080feafca65a398d02fb348de25a12d1c93f5840d0320fd15a3f4c47d87e568fa1490426d030aa479085ada07421376256d32e07fc711c87271bf2154c190e546d4fc289fec5123c34715f88aa6570a049145f7a621c3417da154636cc1040c998bee9f3563096e061c95646195127e863871794405465b40c851b40cacdc46854aa822cd1aaa2fb0ab6f1e39450b)
(br 140
(k 7 11 0xaca42f15842231be1c151095856530b0646a84d210a6e57da022664390b1842152b83b10f26929970cc851726452d2920853f991040c64830640d8c12808326a113d9483f330327ee241aa4833f212bb3)
(k 7 12 0x127e8873f1c407b41c9dc860c772089fa750b234610bfd8e129bf68eb0611893622866c823203433070e8a1d5843f70f687e0ca142db11bd85160c0420c84fc389f85f4c11f633643426a194464fd0ea7fd03f51e03f6ea8f873701947fcd905142c6f0eb4e421a43fe8f1a5d5c4110ac79009187fc1c4fcac3cc1b190a471f0240936d2ee288844969397b15))))
(br 141
(br 158
(k 7 11 0x558d0b884554507c00aaa2a086d5705f558b368b8b755459b5141b4241ced01fe458355210ff8c70496e8ae2109e6219d0708a028b3b467ec190aaba80ff125ae555707cdb1a1270649e11b4a40cc99b45417ec554e0caad1a2841a2aa83f7503fc3e0e2848a5fb368a90bb8c1b10c92a0f9ecbe93c23d849890ced8be7b21369498e3093f4214907e3fd85f2eec7032cfd17831539)
(br 155
(br 162
(k 6 9 0x22d9e43e5b4368b80253750322fb7199827e8bfc1ff5585a449f85a1fbcf79b708f23ed4dc616a3c27b4a733e843f60bec7487ec2fb7508fd0fd82bc617dc782ae3184322fb1c856124fd3f21)
(br 174
(k 7 9 0x2160c923c8e6cc336f0f25a396d007fc99b45c2cc5f62e55332ac2b224aa5b9ef36e07f1e2a4782aee1fb044be27ecac4ffc78aa45efbb84803069692e5601fb03976317d88f4ff8978b6787ec41abe44fd3f3921)
(k 7 11 0xa629c18511498c3f61590e1fb830d62fb06b037ffa1e0fb424024845f610da96a89017da884a98fec37c842b79090845407faa85f7939833f021e1ed02fbed5309d4927e817d908553bda298e46d2c4c2422b067eea11e5505f6e2f23338caa9d75359f84147bc82d6b33091ae098505f6922986317deb8c613660ca51875313fa87098317d3)))
(k 7 11 0x30c1909f8369fbc85f4c3b8e4868436bc81fb210b13611790f312720456526285e4e485ec1c9983fb710e456420c6e23fb0564306121560c5c2a824cc2158ecc558317d30e424acd54cc5b998e45e840ae0e1429c8467061593f6c42b056426d29b30f25529978d950116dd4c9755210ac8267424794c410ffeb717d99858c2018ae5c29848aa2fb0b8d5d)))
(br 135
(br 113
(k 6 8 0x4672458e6740b07d25143c35c5881358fce8bd834b8d64db305a46928a0e07a468a3487c69233928c2969056461f517915)
(k 8 11 0x1548305db9ae089068aaa1e4bca822931147a61afb68a8aa22b354675a8d16bfbe0a97cb32482a4b03f7e0d170c1c144c6fe3d2f8387e2282d4510bf8443c45064cc723f8f4be420e2a3e05846d1aa878c20cac47f61830b47a92970702d2a0595c3c4cb29363d4507e830f336877c8b5f072121d2e0785807e87a28325190838ae088345089d2870b17c5a16a2844371b57c6d2d0b1579))
(br 145
(br 113
(k 7 12 0x234e4a4212b0922b81234e574379199e459b0880ff08b8815c8c3fa11ac87fc05a0d8c56126648e3e042d34cacea9615924a146cbacc2bec8926ef91ab31ffb289a5a4493404112f90c19c8a8493f02fbed1445706122689a27ed89124db318cb32d15c186b5f448ac5a07fd1e4693a61447c81378be4206318b4992389a10ac5a4d0e2470216908588a134422a493f7507)
(k 6 8 0x163a914223a8aa5a162a2587e46b0a5c2d0b155d08311b14bca83904252eabe159d5bc2f60f4c0a9f9be4fe848588fb268294aafc48be5183a12d07))
(k 4 6 0x114227a2a0380e2a3e108ea2d156f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch220 : ClosedState 0 238 (0x100040c008000000000000000000000000, 0x210843dfa10000000000000000000000000000) :=
(br 133
(br 143
(br 164
(k 5 8 0xf60682fb5ab5ba8c2b347834216b772087d599062ff438b966ba0d63)
(br 159
(k 6 9 0x78181a562cc1e0647974b3176325c16b32b1ff8069229cef01d4c79ac22a7c3d66bb5e3e8d63e8b9b8fa0f9ec5e9c35808d7c631834d71f520f75)
(k 8 12 0x2ddce6f0b2af903c2521cba300b2fe8ffc962581643c61c8bfe37ac84a0b2125c3ec250945f23580e64df966e196b27246a59d6418d77485ecb73b933ba3e02117a9001631783b12646b0bf69ec5d0bb19b84b171ecc6bb66059a400c08ffc42518050469009dcdb961e8a348d220da63e1c0a532c67f920cc70e318a457de2e04ac641af2bcad741843e640faf6b18c3405f242330b107623c9bacc662e19ae9ba772ccc27d010f03a1)))
(br 152
(k 7 11 0x792593e793905497420a92c791c92d345f21bcf615710f1e4468e5e4968a3db8d982a3c99641b732c822b4220a69987a7b05494370f9ec2a0f9ed1f28ff053a39b1288d217bdf0f69b031689bb526c873d530f6bcaca30fa0cf882369e9ec8c3da8c4b370306e06411ec8c1563af6fa7)
(k 7 11 0x753c871c39b895a40de8454e229dd484710e42a718f095060a8e2390ac7837153fa787690540a9682a12174d041a30f83d9b129baffc9b12904b69c6f71339529c151042b4220a686a65b580906d18c2d6ef4e661427fde0d034211cd38ee39451bdc5ada40ff8e4412045514359c80d6d151062e0d205ac869c0d1bdadc5d417f82977d08f74e2e508f652060d4b0f)))
(br 141
(br 179
(k 8 13 0xe33d6d105366f0d66603909b40f4524c476d153dcd1b4de498ba718ab69edf80dd792a43d6935f0523625a546e819bbd6b2421dbac0d1b3b43f96b937b0662fe83fc07a28de679603d141d69fabe66aa1d45bd22985584152981908f6b20ae2ada1dcda1e8a039aaa6421b4246d5b996ee1e4c8ea31e31dc636e058272c1c3165ae999ed185e939e98cc227d8ba070d9980a939e862997306d8d64272f816c68e0c41c3766359dadf91ff52ea3234032115b11f)
(br 174
(k 8 12 0xb8ac17b55d87fd05fbca422aacc44506c0f560565f6962e6b030347207e2a3e8481834844caf5f4921cac852ef004632103b11728dac3c1717f5caa2f9043c9735cab46ba154f4326d17c8416d1b78382120af87c6ccc330da19033101bda1988aab460694878aa190242e426d378380ded518f65237666597c3e07c1d3fa06ccc43da5f97ca4369c8021f21150c4292d0f5dc08466bee60857d24e52903a347)
(k 7 10 0xa808028b5f03f90ab18f82e092dd74cc2f07dacda468d6fa1b4737e49171b11ad317084322f3684cad98292c452cff3fd806949fef9419024a42c5d358fed43c311082e36106dcaa2e8d9986c80a58a6cc210d8011eec87b46ba0f47cbf084f4190db28083e3d26c868c551c090c292931ed184fcad7b4325a82f018bc1d88a83b86caa42be354aa426d3d290f45)))
(br 145
(br 164
(k 8 14 0x1ff43f17f9ad0e1f754970563cd62082a2963171b1620ab0ea8d605fec62e37066e0a65a01d501b426f9c8d896495d2542d10407546517fd66e6f0552a02363a85b9e30f5bdf185f904dfac3765185bc292d021154a8d80abec368385a01d5034d60858c822e37064a2f85f8d9b97facde2d3309295af024a6cc09c5413e20325b623b4b17c039e21c2d62b3290be2d774947)
(br 174
(k 8 14 0x1bc0e0de06621f425c62faa0a92452361885e542080317490467e2baa4f82a950563e1c25cc45f2066b1242a95171b042311f45c3f15d511f0e23cc40cd669a54208e47fe2a2e37066e01b4137eb0dd94de1646c04072eb54b4759bc5a2080ea82a9519fdf1e0d358b241108b8df18310a81a6b2112c5f5407e834d62c904422e3636ae8be4070dc03aa43834d62087fe21171b83250366e5f0d71b37037bebfd62e81cb45d0a99636de664a892951bb3)
(k 7 11 0x2faa0b8d88d6b1f91a01171b4241c170045417004ca2a366e2e9d66f1b331acba248dd986f150b5dc3780454521ba48d80c42a3ff6502f5cdc310580eaa380e3305a2a8e59bd8de1c964048d3e8216d0c50eeb1e6b255a62e6e07fe213737816028e255949501b31b71)))
(br 113
(k 7 11 0x1c42a258547d160386eae4b451ac4d5db9c3c9b1687d47620dfb16a337210969a2b92dac1c9ebcc39d70a915a5dc8b1c85424c5a4c1f15f334c4bdf329bd14eb0191a46b89365449d182fdd0ac8a837edb81c4a9653805ca564dfa5fb04e5feb3ac2e6fdb70382beb25df211b)
(br 157
(k 8 12 0x1ff153d134944d0a81c7cde0781c2f8543c4b0ff7c5709074502a664b4aa683d2f838fbb837011252b460f4fe6e1bf586e022b9d4a795a32d22c29dd4ae7aa609146ea57150ed2e18c5b4f632a07ac48e18e2c158480f5c5a6e963faa6f8026d151b4cb2280a58ea4d9531dc20358d3467863df629f3551ff4202ec7ce5bd586d3711fe06f3b1bfa5896cb2a51ae24d951f1b)
(k 6 9 0x8f7a8a7a1152ca3750326eafaa3494e4d75072a33d1699bb8bd1dd27e7ce0e47fe18ea48e0ff3650228b9ffc725965011b1aeaf91142433114af96d1b6f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch234 : ClosedState 0 238 (0x100040c000400000000000000000000000, 0x210843dfa10008000000000000000000000000) :=
(br 169
(br 137
(br 133
(k 6 8 0x5ccb208781bb68bbc8ed174b0d6169045fb4370585641810f14ce220c09fb485a16db8dd7123c82a67e389ba41530f05441a3635d)
(k 8 13 0x1aa6d19504650a25d6301f246de03fc0e412d03fad5208d436b1905bc5a2a01de4ed1fab96e0f1f816b3635d1bc5a6613e23c48cf1209dc7c18d74ac8bcb3b9b86e233185d6355f88aa8ff2d4b22482364c30e32bf8c24e6e15766fe0392c3fa5a522a8aa0f0706f0ff918acee3ba58aa3b878387f428918acee4c8ee1e07ba03e417991e246288f8a3461e820b95f55243b87aac516330c3accb7e364e6e1043fa55e1d183fd0a2ae18cab7eab350fe8bf51c32d93))
(br 143
(k 8 12 0x996312c728ff6a90594542906fd62adaa6eca92f2258770184fbdd51490556225d991c0449d8af9a80610547c44131a58822b01a4b78328d4e6fc1cee82f32ab003ba005fce43c0c370846a1eee00366b1cd2cd5c2928dda091e59869623709fb03107dad399b31728d758f045d234d29d05e0ec410a69062e5d18cee410b4723c9a3b58c822e79aed98edab2fc2e9c818ac0b77551742ec66e148ac3483fc07fcd869bf93175b72c2beda4e4df05e0416034100fd0be5441a41a8c61ed6b770fc5)
(k 8 13 0x2eb780e1985a8e2af20aa5a5f10e5a2af22b9a43ec10715c3e104cc5157c10f7708223c2e6c5496208d6ee1e0764b557f03c35d1aa8d9bf364dd474e159b0ab366d5392dbc59bc92d0577144b058c49f1da745b955bce1413318a168eba1c84eaa41066823906682dfd0316a6241104cc03fe6d264155054e77c1c8aa4cbcb70636e4fb0251c0a86826cc2c9b3143e8223afbb879a8154b378492588765008a9ba741885c166e01477903c0560c5c1f624735d5)))
(br 159
(br 133
(k 8 12 0x13e9af20b81759790b5a6943b59ca93e3b5d2ccaba504aba1ba70ec5314e9e9440d2b48554752bc9fbf89a0f06ef32a378942aba1780c4d234d77e3fb03c5d0bd98ffc6c041198d84529187c5a879a4dd243f0dc66ba32cfe94ec9c6f0d8ba2a6a055e41e21cdc66b3054d57415848a67e09e9c5cf24788fed439fb489fdd49aed281e5d0e45c0ae388e4e1598c6303378f1b0b)
(br 141
(k 7 14 0x4facc8f15904598bec0d3fd8ecc4720e47e1e07cfdaef82fb5d834411cc2820c9af87c57151fe96649b5c71e43c968f20203f90ab18f81e039a00f2a59da199d87e0f9b424258097c5ece545245a8c6b03d3eb3311f49031b4f2054043e9605ecc173b9517cb301932f1b4f2598721ea5930667e174901e021f8a53f032d290b)
(k 7 10 0xde092ae2a0da6ea32d12d2a3e43aa2585449254842ade3602c540e9502e6f490762f2a36f225484f200e541d867672b0e7e084dc3e3c88c3eca4e0f85a931247c1fe378b3df1796a98810b47c243b1779070213721cb4a43311c5d242d930ba5)))
(br 164
(k 8 12 0x8d8678212f54038fbb86602c3c58c5c1d947c336f1b1501daa2543e05e0b18d80e03e08363eee424d9044fea8fec5f0637e231247f63b8ffcdc9c4182f9d9fd53f0ec3b57d91c663c45e4a788bec60c81b307136412d05a52da01c8382151b0873729d50b79174205e52b0e7e104b33918c827ffcd12c63208def863250a86c1b25a0b28f24b23010d2ed4f83706c21ba48ec9c331dd023308266baf21dc34ba0c70e0d7f8f1b0bc5)
(br 141
(br 189
(k 8 12 0x5d045f392148567f81a3fd0b23c560fb14f233411ac1a620383c010f8a9c9bf42901a6b0b879c8c46f2b01ea2836a2e8173911d62b331159ff44102e8e33638707c63590d3a4c637958be724151f121c1487a89addc1f0ba3e038560ec403d180e955f33156be0b8d818df80956bf2b662e88b071723c845f5199d280717096d503e59084fd8b8422f93907c75f0af94e07a3330f03)
(k 8 12 0x1772aec1feb961c2b9759f64fc8ae171fea89661a24863676a189748db1124171b0ec92ba31962bf2a6610a349f18fb45e943580e7e2e17e54c6cc0c0d81c7c21298e4545d02a721f0fb3845d078f81f820db568cffe3145546208e70499378fd380e2103ce449a09c27266bf8e4380f0903041a3ec84ae6dcf87a8862609db8a1ed6ee0d98aba15436ba0396e1b5de79d16e7e0be46c5ba7f546ba660b95c3f212acce940d0be47f662e8549200948171b2ad77151c109f8213f513940f932c730a1a5d0f0b))
(br 137
(br 148
(k 6 11 0x196770f11fea8bb584551085c127607f990d3c5448c5a413bd98295134c5cba0786858af5149)
(br 155
(k 7 11 0x28c795f6328d044a8187d464665904ee22f05464606d7c7919d1eff58238d9d17c2ec7b1812ee4237e340fa8c8dbea607c471a2088c5fcc77210dac62379650bf1e3c54504f1631160607c817531987f48dbc172346fa7fc5d4c0f559984685c0d3fe5582fbf6e2f79194beab212d)
(k 7 10 0x3c0d35b4815530da0574812e9aa0bc0bc82e692e8dd36e58d682670e7e1240cdd78892063e12c93ae3cce82e31895747f61d9f82e6a9ae96f2211ff9b93820454fc8117790060d17c996413f22c6e271733054a61706f14817904e822d335d0b)))
(k 8 12 0x23c0bcb1b0cc57009ce084bd501c0b038fbb80bb68cdbc5f10407f31cb28f8d8a80e02cae1e0fa3c120eee0a95c1b9680e3e97aa00d2415258f8c677004377f03c11b21096128cc1c33956d11e13b840e2e2a2e85d240fe4e48207c11742f2a360080227004bd2493c19b865872505c16119382e23019dd5790672a5d02e3623ae8f27efe4a84b9f1dae9be0b975c2ca1747f65e8847ff9a3602066f2ba2e8678e1763467560acc70e03370721a5d0f1b0bc5))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch248 : ClosedState 0 238 (0x100040c000000000000000000000000000, 0x210843dfa10008400000000000000000000000) :=
(br 89
(br 164
(k 8 13 0x1088f9e239486eb1952c46f95f60e812559bd8150d61e472175055a46080e5a42664d83110efb4c13908488a10904fc551de5dc7928c3e8b498028bc19d1164932c4326f618e2c1a0b9281a92f22045c1a51114cb61a2482f23f852c2435f83be01fcc00e0a2875f322867826f9d1be9daf01b5e9212e78811bf982f3a52f3a63c906423c8863c25de4a44e2f2a095671e3187b7929138b8c137b1a8821250d151b)
(br 169
(br 137
(k 8 14 0xef0da41ef15248123b8834238a04d31e2a01c5d41090ee2d071bc5a822a36904a45d1f55e4cff27e124ff2dd1bdb40def884773593550d24608d1fedd369863511c9e585f8dc99b40efa23fdba06b6986359377126a22714a0878a951a5e851e4786157f7f6848731bf58eecb261f40c7892f461a8b7722cb41ac9a094d581e172b9e20f9bfbc24230f16f070fe8de8237b68a8a30d1b62ca437e4d4cb26c63ba05ba9307c5d1dcce2db411f88495510e1a47460efbe42698b0d316232d073d)
(k 8 12 0xa51c1c16a38a85d1ac1ecdec0b5e51c23b481f8270c57df21330708421751826eae35f04273045b8642661eee4d8f2721068410a34cec420998921555475d0a4ee3b906dced034a36a069be775105f2b507e40e84891094d9837dda89f95af68720b22dde849f1094a3877511dca4062fb10f352d403ed32c7241a11481a05c0c1a5226cda1a2a05f2172e81a4801afc1b322c497935c49abf4f33a21c1379b82a6f4981f03493ac0293c1b11b))
(k 8 11 0x16054528e0e0fccc8f2a03a74950b41ecdec1671e3e2a211ce01f3127e66f9cce80107fc63be42f63280441369b87ddf178da6f3a2b82ecde46c45b1c5eb19d01fef31c873621e4988247eb1d6e1e5a96e210317ca9986b1afcc6b790715c162fe4c922e3607c1fe07c0fcc72330f03e8b0317cad995e27c81a6f0135c723e5b92b36391d5e679078b47350d4b346837c63e13a0ffab498173583fc1e2c094aa4c846f16b2c2541330a52a810c6236f0bcb41c2d4179a5)))
(br 84
(br 159
(br 81
(k 7 9 0xb8dbd865109442cb28863c138078ced25f4e745c6de4790a83c4909e5e5415c382b871240e3c2b171bc50b70b0482197173304e97172042de462c788246958b8d8878f204fc0bec1fea11769a5)
(br 72
(k 7 9 0x49a5a300f353c958083c86c04ac923c86d4b16f63c9d44abc8f27e7fb0ea790913f4a2f0a3a83ca5255e4ff6258674a4abcc2b7f43d8f62e9623bc8b74f8845e945f6209d4a513ecaa07cf9a841a5790b2d)
(k 8 12 0x378aa50954ab37b1de7e512cc34ff64b81292b312487ca7e3c7e7fb3154a7b17db3ec0de2a94f628c34ff7ca0da95463c808f2a52d0e5ee144de2804a559bd9360bd286a59bc8084d9f1122efa1f8343def7ed41081a5995e2d1804e7008036a364acdfaf7020d836a537e820c9924230d0123f47ea0463558b95d2d18172fc346c1b0351c0d0f3511de404a52944fb2a81f3e6a10695e4791a694dfa5a0d8f24a3c86ecc22c5c6cd279a57b0b)))
(br 145
(k 7 13 0xf610e6f2e4e0485fe514902caf1ec027fd090045cb3429861c947718d9ad90b0631e6a81c1642f88dc47773fe848f6194f67fd0bffc46e2e0b8ffae95101daa413546fd0b017aa7bf10cd0bd53709f4785a3bbc3969aa3dac8cc0042f940b85249280b59470d)
(k 7 10 0x97aa438cc9695770668a21085fc25871fc0297005450e0d1bc10d2ee459dd2c459254405908689d10b18b8dbd8253f0a86e43bb82d1c17f8344101138784e0485c2d879533255a41c9ddec27474b077211a63c94495107bdf1b929245c750b8ead2770d1bc5)))
(br 133
(k 7 10 0x296790bd4e9336859a77f1517465490b3555d1d43c366c7907e5579150ce54554a815733318e9d74010f6f1e4baf61ad740d6906f969931bcd6358f73eba09cdc7d24e391a3f0b69a732c3b51edfbdd09c1aa6d20f9640d0547c3faf3021a49c6b454ba5)
(k 8 11 0x1b85a2a0a65a01752a41eae4a88a96de0e654871bc0dd437577bd50de8e07c922db37b790a63e12d1433a3114663e6fd1ce3e0fa8f7c35aee38d65d025e449b585ca73da4dbfad26f3a27407e31f125264b275a514599ad741b8ffdaed2a601c0fec0efbcb29126b12425b5ef9bf4690b10ed26b370973e248aad54b6b032d00b790ccf213de1dca88a4583a582e3c858f2fe7b496fa5))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch259 : ClosedState 0 238 (0x10000020040c000000020000000000000000000, 0x11dfa10000000000000000000000000000) :=
(br 139
(br 100
(k 7 12 0xc622d88d243e3802891d852c5420bf635630d56d123a690237b6301f2b6273bbb08fb6bb3a4b662e61948c4e659cc5b350104c07c80476240c9113542760ee1c3b1ddf05fd07514ef1401f38eb673130d)
(k 8 12 0x184ac124d7b58ebe957ae4188fe4461fcf66206920c403c7e957827c8198c7b23bb6f12ad87b5b07f2633340c7518d190e113f91f486304f9b70c41d8e06b61fd1422518391dd825b9124c7b967d8623f9023737e2d8188ebc345f21cfe921180434b930827cb1c0c46b60bfe43d39c80b789400b7847ae488763fb1511470c4d25d9761e33238884923008683b5d95f720d752527))
(br 163
(br 144
(k 6 10 0x1fbb3047f0f8c383d23f892f776b6334ffd23d87cb323bb0d1fd0e11034051c010047c6111069781a088220197d87fc31dd8340185c721c226e479b60201a15760db3452b)
(br 136
(k 7 10 0x27183c227d48c524d786e393acb1cd960ddf69978494facdbf24facc7f224ec93eb3a9311821f6fc87f22280ddf07d90044e11a90140be715540e316bc475880d3f09d8b5c10235e2ee1c22affcbb8fb527c569)
(k 7 11 0xac4e274bd3c6918972226e4c4b569271597227e8920993ee6bc9d212bc0434189f44fd4d0cc4cb94f2f75004221f15e66b30d0b35257999382a27d4952228ad98ccac01598034e4389c5153809be40d378ac4f9a2d5cc4f766d03117c8f9bc872686bfad85923c045900d3fe9cc5028b201152ff89a120aefcce08d7de80ae39b7843fb21473b)))
(br 151
(br 130
(k 5 8 0x2bc369da3e588efa37dacc40957fe5dd89762676049120d37c83fb698138f763aa52b)
(br 157
(k 6 9 0x623b08e15e384ebff3b8705e369f52fd2b3bb102f09754d1f42b5aa243ef7826bcee843ae381cbff1d584e16d1d)
(k 8 12 0x1f51c3b2707feb53a97847138285e5d8349dd4238764e0a27dacb53b310ecacbb159724e3d868224f2f7547cac80b0518818d09fec9262beb582690227738e4f98825d4156289e7fb02ccb1507e881b70389806c3b3ec4a1276188620b05002dcd09fed3ed62f4f7722f1ecc4215367c2612ea00e277a09bd8df0704f1c3fb093b47c8fa306849e5b9d828b90d17826761784ba93f6bc0b016569e02adc2f028c5842b6d1d8d)))
(br 155
(k 7 11 0x5ec780435cea9634bb35cce57661ad241ac6958011335acc1a959ae341fe0ec3a2652c69ad3fada03fc8d59d3ec8d59eb91ab3670b6066311a0ff13e4ae8c358740c1d63015b33b0e95808c60f9240c8d2b6d274a30adee943a1d8495b2ecac74a30db323450bc6b1d84e2f7d0ec3b1e0616cec3ac652966a53b01fe6d1d2b21)
(br 171
(k 7 10 0x4b38091503eca0ec4cbf604c5fb47ce58268d09056d34c12088c1b323074ea619184404da2a4ed2a2869b040dac658377c67d30982bb109849d88e630281a6204958e825113384e518881a033604d8209c7e17521)
(br 167
(br 115
(k 5 8 0x1ad1f223e66c1d075e12fd899c212421d43b460bdd42b1d9b15176cb0495887bb25c5)
(br 133
(k 7 10 0x560d00ffce86d1805cd250c70107f73a1a2c928cd2bfcffe59dd37c8aff24447158e9ffc035c8348c006d425cd3ffee825471384a272f1721dcd0d592fd825dd276accd097743f955cff43997e1b9a12ee801b502c3a0086e68fe4ffe0bf60a05f3aea0547c84a3a8690acd39ba5901a02dd1d5661c06bada97e2ec6a3f3b560ff)
(k 7 9 0x8d2359c03ff7c14e0ff9b08d19a81d2303ff1a83fc5f9d41fe02183be1ffc891cd8aa289b2fd94615a70ea121347c936dd608ce3e05ff0ff87f336026090f3607706ac2380826099d1288d183fc6ba6c14110fb1815099d874ac538468cf69b755921)))
(k 7 10 0x57ae0ae3415c6a29a856490571a6a4d82f7525c59d23417b583b1ba613e3424139284e238a0a18874e1468c46ba60751a912fd8779615b48d7148449014ea4a18cbc5927112c50e112b15)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch273 : ClosedState 0 238 (0x10000020040c000000000000000000000000000, 0x11dfa10000000020000000000000000000) :=
(br 133
(br 92
(k 7 11 0x2c85ff2c808aa6d154e46307a19181e0340471399baabf831978e6172207b48d81a774dc069a4e4079c1fab1646d1c918b2037e0a2c80f19a1918326e6e88bd827818581554958bb33193b03c3db59c81e3617f765fda8c8ae9da411f7f7a5923578b247010d9b1ba59cd3747c025d9a4e66e165c447fa7d0d944317fc5797f41fe0050cdb9619b5e19dd36aa81a7359bf25)
(br 97
(k 7 11 0x16eb34e608044779166dce43909f4e11ab051b2aa0ffc0a7100555640ff0e2055901557bb4e2784d59733f96e07f43f9550341404e5bcdd0ac1fe178ae9c943503fc2fd80626b19d69d64050fec6a1585ee8e42b111b)
(br 72
(k 8 13 0x172d6244756c6b078686f5b26c346b04613d54f747361b778e24972d61fc02de495b1ec3f91f4946232d80a63bd83c043f21b521d8de495b0b301bf3f88a24b5942b50f9b0daf00b9b490fe43df808634507cd8685b9dad8aa0f0e41405bd1c5f9fc043f9b83605011906c445b014c602de5e0f6463237ad8053d8c9b8bf551667e917b0ab7e6f03a86f68a02a5ff0feb74226e0201f27e5180f901552f40f97b01d39389f9ec068e97e38808a83b52335ca1b46aa8a15735466e03fcaa21ab9b2b)
(k 6 10 0x56096bc021a178921a3b5b094b92f1724ab64d8c748daad98cafb90d5917f72095c472d2124de3aa25caed6c1910e32255d8e850be81495cca10edca38fe110141d636f2f61))))
(br 105
(br 116
(k 6 9 0x10c8c1bc8fa4b9af0de46b71212474b38502dcd72c20288c1fcaad8c7c05aa90c0ba502c6c22db88a3355910a7fdcd0b5892b90c65fd078de9b45611d03)
(br 96
(k 6 10 0x210b5f36012dae56443a504d637f1f24572492d5721090d67d38e3d83bd20764572b30fcd4843108b68b2207e6e5662da4989725c925acabb3af03)
(k 8 12 0x5c934051cf486111c78e40a63bb0ecb9c718ed23b2fca523b9af0649e1537610a9ebee6840fc973424f2cc64c40dac6b4883fd018f63a5c922635c82c0f1fa46318c3f20f9847fa9a509cd72639d831c78e41c6a48bd8edd843a51d447120642d72075e2c873251f074b1b98901f9731eeed8459a8427fe463c3f2016f7b2e72cc92be323ad88862ccc2be1fd3a936ab8936437c8ff4abbb491d03315b)))
(br 98
(br 72
(br 144
(k 7 10 0x891a837c8cf947fa0d03fd07e922038d4f662b61dfab61b7610c1fa3fe8729b30c38da7580fecda29b68c891f17a1a893291c7a3804bd918126e234246ab610807cb297ecc30fe1c248b359b17a351fe8bfb5587f40f9892b)
(k 7 13 0x6b50833271591c23694ad3c2c9157819912707b19912b23848f627c489f363d93cdc27f3aec19372716ab1b3470918fb55880b91195b01fdc3fc4e3216e7b17dd9a79cae92e47fb62d66237847eb5f08727f590edabf5e30c7e1bf554350f9b09e62470ff35ebf46079b352a74dfa2781f9c272781fac0abe4db290e4f6f230d))
(k 7 10 0x3aad837653fb749cc444a38ac0fe56c56088326e4f7606a57121f0f2321fec84234327b5692ec0fe6ed6c1f3083561bb43a38371f2ecc303e61624ac746d11c7d1206f7a1a62efebc714490ed2464f722d8474a2ee8c47121ceda73f5af88fbd219cea5af23270d))
(br 154
(br 42
(k 7 11 0x6f158c65e09faab2b1786ac88e2f0dcac2bd911c562f59a516c1d5c86804b98588a5b318e95c4801e021f974d4868438468c021a8e0883fab5066fc08b181bec3c0435d4bc7791c1b6a26c05d432cdaae249b156e607cc480a22aa80df958181a00426443910ca58b11c06dc01073b27)
(br 49
(k 8 12 0x7f031d494892bc0dbcc7549347c319d86c9d98c7c0c3907ceee51ca15a83e892bed4ec3b0442459c4a942dcc5985ac4431cb78cb2a8080f989bf01d073f06c0107b702802ab3606564d8b55b31ae5654a1c8f801f35f8f6a318e976afb9892ac5f9be43fa03f394b465f9bce418c556e07404deaa8a0f9b030d0dcaf3186643a5591d4b71f98e440d548cd4a76063f9bc4a3e5e295576e551281406cf78f72ea1b65e4584b9c88aa331c86639c70ea8a3306a2a8615f20947199cdb94a33073b27)
(k 8 11 0x342b2e4bc1ab20e83407369421d05a1e18663d82d0d66942e63f21fd11c5e2bb50bdd47c2edd3521a471d4a99101d6e765e1b807cdf8095818aa051b65e09913a916011d68652c58b2036e00839d938562f0deb6470d4b25f4a5c8c6755b0094d732b2c4e65e3e1523e6f5b07d1c5d99415229a9d9795e01f2037e560608b91097301f2bd2f5c86a036039635c703873df027cc331c828863335b73b27f1)))
(br 161
(br 49
(k 8 12 0xa5190e5bc4a1ec017f0318cea4a01ccc3b391ed0dbd6c5918e94110ec640c1118dbd84bc1288e94b34880e9c90c04bfa598787b0130c2380aa8866d140c6f32842651ad1847035780c4868b2318864b4a2d81d7b0e486de10cfc0a55bf010dcc3108390155450aa031736060b303bf2ce6cfc9b5530ce6c63690c9624ac0cced64e7232746a0e48c16fc10ac9b4dc1d9c84625436501c756d0ece425430127)
(k 8 12 0xb6b2318969412a38be1102ff1d192f610646f5b238222fafc64bc177b2f6465b4d8efd012b0303b3923368bebf8b0462565430ec3b390ecd2ea0972d0c049c15835642503fb038950cdb861583cc62559a50221d8c97822bd918766e3796b7e7b012b0da431c808b3010ff83c3d80a286818b9378951d841287221375917e2c33274bfa0c9bf40297f47bf3e70e4074365231d4259116c8e253b0127ef))
(k 7 12 0x158189c64278b3b27c3a57805bf273b3903a167d4f807faa81e45e452cf856068ac0caf273b211e47623859192ba50ed9803fc8a790145c89f4df40874edd400dbc07e576af031900fc8181f973310ed67763eb60c976032d8fa383a19c895e61752f10eb1591bc3cb9928f81efcc7404ab22cd8f632065603e0a7621c3276660e6aad22ac8bc8063b7527f1))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch289 : ClosedState 0 238 (0x41020040c000000000000000000000000000, 0x1000011dfa10000000000000000000000000000) :=
(br 98
(k 7 10 0x10835349ed789ee421c9f5e13c5f64e1202805a90d4891a87ec3e64741fec2fb2a97a1fed4f4d3c1d5887988180154a46aff5316c0191a9a3f3427bd0c49a421391e0283cdf61f94393c0f4daf0d)
(br 105
(k 5 8 0x5c89126ec94a1fb2fad80287e6a40f310020a9a1a06ae433a517d524d05af)
(br 133
(k 7 12 0xe209c259c0259c425e4e99c4d210d91027830d0480d4d12eb61fb1d0f1b42213b8953021781a049349c7ffb206abc1103a1aaf0761a1f901a9044bc438d36bce0fc93d383b2717be952b90e834392f4f05)
(br 168
(k 7 10 0x3578036f0047d6c3eb48ecbd30978bd914b8ec0c9c2d836ec43b09784a1106d781a5e8180548c39349f764e7a07cbd5e1785e4a3f9644217808fad83b4d0d01b063b27cf0bd5e5d8bd6c4f03f24f0310e4f912f27ef)
(k 8 11 0x1f2f05e4a178ec7d6c2f60cbc764e4284d053b0d09c061d1d82201906312797b904e13e58fe44193dd8aa39352f0cc0283c04ee7b3903cc77d14efe7d4d210d076b62703e0788b089e4e5e014ec996cb965d0a1ba67a164bb1a9780ee42537ad84f311d80ad2658d4ca5e4e178442f250bc9c8309cfb7a8515306c79109a0a761b9e2e402de06b5f7222579725e4a1d853dca7988b20fe48c025e4e224115fa328d9a4621c5f23fc90b5e273540a7b1084de59199010d3d53)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch294 : ClosedState 0 238 (0x40020040c000000000000000000000000000, 0x1000111dfa10000000000000000000000000000) :=
(br 144
(br 137
(k 7 11 0x27de97bb25c09b07a4ff1c1f0fd0ea423e56e6084fa44999c70cefe7b164a72f521a2d97635b922d8c3d0d2f1b486394544c0ab194e4f89cf0860ff7da6434e218a93cf43690e2524ac3a54c53cd0344ab2da40964e16d51908fe299ac587e054fc16457f18e1e3f974329)
(br 149
(br 100
(k 6 10 0x62826043b04a98aa00c094c13f50762974ffec9ce1b8047ccf14ac803b21f82f94cf380b9902c5f2369fa3fcf69c9705a780fce4040c013d043c2391341276b22a2690a693f49)
(k 7 12 0x25c0202d8c1fe9fa5d340f1f92e01a90ed2e9a1a17fc09551165ff34d5584cd04ada39013d2044ba3fc1f9a7094222a14c5c16094f591da3f9704ab25345a785547d8737ed301a91544209eaa0fd17e0c5f9761046a621022aff06809e80dd90352e11a70941a9eb29fb182161283404222c8be493d974d2902200869e9723e02e1411630045f1183612f))
(br 158
(br 84
(k 7 10 0x4010043fe4a1284ba19e86b125cb7c857e9c3d07e442cba492e3080af80222e282fdb1c3fe07ed8f0207ee0c8406aca2cd5fd541123c534787f6dfb07f68f47d988a6434580d7f4b97e3d11591545f031fc4ab2890725ff04872c5a73d0107e842890444ab20084417973d22c921ecb86a22061fb15)
(k 7 10 0x24a0cc64098c25832e65eec9712f77078e2e4fd341f6984a6f531bc545f0ae0853cd2ed128692625c92485126644b9eb1427d38e5ca5c92623a6e52e494d0d1db0a0344d6c1308653150b044f58c5d8021a353db90de1115612f))
(k 7 11 0x26ec43a908a8662449653400d488a622ca68681c8081801433d1dfabb0e4879ab2561880644e7a5c92b12b3b52e4913463721a0335925b70024b4e024d4773110612ce5399aa804aaa041739011543f29d56fcbe251dcca7aa68b15294f))))
(br 108
(br 168
(br 134
(k 5 6 0x5f21c940188894a41321db3222ee0ef49c20f3c4d22418250191850d)
(k 8 12 0x9f310169a05be9081f4167b0e293317fe02df63c7d292103f67d13a50b6251ff80ffd9fe7fb0bec37fd7a3ff832717d4e4282f9833ef089f8537d90603795f47fe224184da617c866fa6a1de036341be8582814f2be807e40c27e58fbe3c9a22afca42c01fb3fdb1f2a0c4c3cef06a45e30084a055303f64e97b064ebff09fa19f60b27e309404df70e2ed841a6cad8e35902d4c612d80c3a68b603e57a5ec19380fd9fed06c62609d4c1113ac82585013bc27038b2991))
(br 160
(k 8 11 0x4a0d2944a0a86f0c7107d941afe8a03f5225285323962941fa91710a413c30421fb48c3c1858c5a70a58aaa53a04540a3087cc504acb9e29591b32c1a48e38df667a14c3061e02059290dd87960c0aac8972c3950a1fce2640494b21a220a85529c8ad87241aa878dad5a53510fba1ff50fe221ee52252629225233f7401295fcb88297118c6214c8e59e229831fc81ea5350260286c2d8c098d988290b5ac896acf0a58417fdec1b2825c52d4f43bcf0d27)
(k 8 12 0x1483f722f60c9c0cb91e511291229e2f90e2134ffc7818137f027de9101122264eb60089c2727e63c4880a91533d01714270fec8a13c78ada9de5eb3c9c4c340fdb4c0b1b06b729e0a42c711adc87811292785f2058364f5909eca6e0546a161f1e062454c1b14c3c27158f1484d6c0ac793c4f130d312e50a36496bca724674915792ed8e55d986ca8a488f43e022472ce216318266291275b04ca94e96c4b8a42801252d9de780a098796a85910273a334f3d0d4d)))
(br 100
(br 156
(k 7 12 0x2d89ac40a60ec4b1739622a76269067e0fd8427b151324ea83d67868418be41a09bb01fbe5031307a2a6a8579c920b25bd51280ec94c881fb0b72ad4898be412e7b13e3592185202b6053c6b28b0a4045c7b4b868d9de3bd645c13578b11b4726f9a59e30a46f8953394263bf6447b2c8de5d6202064b86625130d4f)
(br 160
(k 7 10 0x8776922b10990e1327858182609d8a15a42c71c160609f9aa6739090ab1013d10b227783f21206e5da405123ca9e1b0b592902604c044d2115d5164351ea9a2c1521a5165160122c546cec7d2789e2de6a9852420f71cc75b10a7a4a0205222b567c8278ecf590d)
(k 7 11 0xa5a472929d8290bfda4fc4b85862856d65da45db1a5ced6c9703192c396eeca717f9d87fd0f61e146c80a5c5390bce493d247661ca424199e8044e8cc24e5048ee049742e39bf413348278f6a3dbb814cf79cb33a1e998013d25110d)))
(br 96
(br 156
(k 8 12 0x43a3009642d4f6e453a69d85b3f05b3f4ffbf83f9f1c8a8984a5b49d519e227b4b9821314808d8a62104d6a29010a643a9bb054360d856a4cf1e87f0129a75933d462d66452024a4785f63659ff060052e1f91dd34971f898670129e50a4295310c8a2a1fa5c4ed56e44975c83e4bae405761ca452eb9599d12e024a04d643f532e4935e669e2e704e55ca480657ec78a62463c56d49724ae534cf00794e5490673de597290f)
(k 8 13 0x261f92444f133f1de305df0bda130fcd490e488ef3c60c287e42104c76b3d29a24476a60e4044241e994e0069cfbce7f27a99e81ea933d34542171e443d16b7ab959831de2cc82100da91e5325c845aad90aef4c93ec04f44ca0c2fbb5085014b87c0897991104fcdac881f9852665f1d64a45ec19729720e44c74187f38299e8f802b3a050ffcdf3cea6474a19c4baf60c13c7b501250133bcf03fe2e3c88418094cbda8b5cfbd0038a3db95927))
(k 7 11 0x34dc84a520fdd8526a83c5fe7e0dcc2cf07cf4ffa67bbca420eee3d5e2ff0902b7225d646e2758494a45c25c929a218849109354362f913124d51f8fbb5b2e4924892e2b6a079729ff053913d25c56d40b07fb67fc8a5c33ecff62d85a4abf63cb924a5ca42ada95224ceea9e6011b132e492974f03)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch310 : ClosedState 0 238 (0x2020040c000000000000000000000000000, 0x1004011dfa10000000000000000000000000000) :=
(br 144
(br 100
(k 8 12 0x1a4299247e9c6781014356933b68da112464b8fa9913179e1ee2ca4e3229b42325c9e3ea3533d170978d67107520e24b4807893485a186e0ca3ec62c9b8cb139e1b9485512c4a490e25164da6e30d2e8670b6c49e90845552986a0865c6ab25fb06c61a29ec6bba1ed55641fe0a8b7490d51c2aa6229c21697556d25cf63485a18d32a53fe1f927ec41d4907a6a211a251c5111c2bc213fea247e33f0713)
(br 135
(k 6 9 0x147e9c2287c08d20f25c15b44511407229eef8aa45f30f60ff25db40f3a264b82655a28532e0ff1643e0943e124b86d1c081ff2fe3fc28b6d07c490bc94831fa30721)
(br 149
(k 6 11 0x6d1b6a5e601f025483918bedaa61ba6f971a2cdaaa36838da48a7a5c418f83a98b8a68b409524714b6c690e14e5cf607a901cbc074721)
(br 86
(k 7 11 0x458b2aa22cd4b2dd530471f53071701c1eb07a4538e2f2102b420ac685e168611a2c12838522f8b2104c2fd30580c6f6101bd229239ea187fc3082e0fd990cf8903f42c4bc5819480bac85916c25e0c8a74081dfc13871f478f)
(k 8 11 0x89309567b512d8b60f9254407e56c4b8fa8d4848a4908a203a5d6c4c3f7762481949510688d495b9900b6149146be67c4868925ea891a21611f470426d21a48871aafa262ca401a896c555586821b7ad8030fdaa436ec0ca88861924ad89e070d9901626066141a2e4e9bc1d1c810380f21cf4f69286520799c530708aa607f93a556d0328a530713156a603e74aada0799e06343381de624ebf58d71906b280d0330b78de1eca5241a7a861ff23)))))
(br 136
(br 149
(k 7 11 0x24b04249380f27126a60c3419885a67a09c5c351392e7b720d5320706840847c1f69b69e8da8b532f2a46f922c1fac104f162e4ce0e465cbc47adaa6d23b5220624546ec39d4d78490c29e3e0673470ce1a5083e8b4f731f4368fa2e44e527c9e2fb490327032eb3336a2c71e686516211f2f09)
(k 8 13 0xa772d263ae4cc2cc241c0f1b47181fe0e3e12ce0dace710991087222845c1e1a9bc7a1267960600e126609c24078695e27098f6709c710cf2c718f032a44914c249c364407e93e4e81ea48a6f901f04670907b7213b3a98d9af0f49d1e826ec9e3c4909c07ed4c7fa13dd8531fe8245f7e260807b549c73047b7396d24605307fa9c0c07c240c1cd417825c644c734c03e307d08552f2c417d8c85f420612665c88e1bc8c67c4c7090199193daae524b9c1697d))
(br 116
(br 150
(k 7 12 0x1483e2b510ad6cd91386817c8983f825b845430ff84e73053b8ad6c13f08268a098386d481f0ac870d3d14a986615908a8c73308d0f0406da944378348f2c0d13be83e6d0515899f807c73382c299187cdb1a07caca17721016fa2b3b998484513918265602c4e3e6d0517)
(br 146
(k 7 10 0x9c7313c19b65e23c84ec608a544108be51e0660856c1735b0b035df08e076c052f14d82290b17033a7125b40c213b09cbc49293643527818e110f5c8c9c371c0b03fd02157ba468a00aa74e02d4c8b022783fc7c538587a4e660f856abed05c276e4eaa8922b3d04ebe1f056d09)
(k 8 12 0x38c66a158df351f032125233b1cc7030d17898560261452320cf1e13031f0b19c3682c686d05170055300ab25fb035720ff0141c7c0482b68981605a881603d7d1347da88371c31e9c2cfc0d63852162e669e1080da91f998ce2105f2c703e7ac13f330b00b63018ac0a423c47313f687e4df3bd08561fb1330905ea25b03e9e270309c34510ad6d1f8e378461a31871038f028f9f801d6c7c8f0d15819b227034d523d4c7c0f7c23c7c56078e11e3e2b030b09133b)))
(br 160
(br 100
(k 7 9 0x688d731485829c717828a28181903270929c4f67a990239d38494e81290b9114fce512441612150a36a3382dcc4c4bd482ca5a4e7328d49109c07de1229885162a7681a9e2783f7ca0d857342c89cdc07de261999a19acf1a3c671a88f9133eb8b29fd533b4538f213d3b)
(k 7 10 0x9109e584fdf48c7b3d331c0e64e9290c769206448c3b7d02d48da14d1e63029e80a8f131f17a59e30db231e35d947a028ecd2206d40723cea6464e0f867961f835f415026071e0fc4f2c034f54c2afa7607e45245e581aa9f88bd873d36c4c8b297d07d166d05912f))
(k 7 10 0x1c3c0fa881fef068fc0c4c0fc0c07eac6c0aa2269e13c16660bf6b23f89c9fba27b6899d84f13d4cf42a2880cb6522796a4e0176c6fb7313910cc330f1dcfa0fd7c3f7d03130051f0a60ada269e1c54c714503e0ff11447caa89d1a818154db44c03f7787df3d378fa5305339109)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch323 : ClosedState 0 238 (0x1000000000020040c002000000000000000000000000, 0x1004211dfa10000000000000000000000000000) :=
(br 144
(k 8 13 0x176aa21031bc4a5638d541329d4d9cc43f8227aaaee0accd3c1326406722d834c41362bb92e4c88804ac6c4caed445e06a44ab6b1ae645ac89a6d776061bd544960cc97a033d3934c5e2480b48cc818a6010fcad8d33d6086988099d17c7a42ee1444c89cf05dd581c4a48027a560e358b78117c6b4907c300ea207f7023903a7fc33b16046b071ff8ce8d0a68fd19f4fb42b06a3ee9cc51b0106e560d1dfa74f998576a32e184bc0d9b958344409178ca561259412c1514f05)
(br 136
(k 8 13 0x9188793c0e666a8c4d5771ae72d53041c8da4198190907cb012ce0483c78d5671983315ff8f4509072327582022cfbe7ac5779107f239ca24f7613804340fe4ffa17809644f53e6b99c6210fa760d5905f060d010df617c18622f732ecfa1a7ba67792e6a9bec3fb27a3f413818bf4c1ff83c9ff279894e07e47fe47c881f94ff9069ee612038e704812dcfa7243f4a134da802cf4f8a138c4d2b94905)
(br 108
(k 7 11 0x13ecaa06260a2263623c13de0584c0c1351054f0a202a9e78d309d4c14f405c50a29e298286c4cec0702806affed4774d0cd3c069396bda05a6806514f533d00e054f0901427017b6d4231ccad34054fc503db5510ff609ef47fbe51b7961886da819d2ef0315bef6ff93f2778fe07ca17c448307bd731391)
(k 8 12 0x130d804dd2e62e098182a782d89b981fef956a731303910244fcf1e89e26761d80e03b540cfa05911a4361f414367604b046abe86c4e44c4347303676b61d8694e1b278097304c36449104f5436762e017c898d9d87281836e6272224426e6194e66e24c481a79895809b48d809988180b184240c7160dc82a783fdad48f3153c2c130c20e9e12060386c27c50d91072808296a56b667ae4b35edaa8817d9f3c04bd270f444340089c9f9e198a609053d0720b8a08754b71b0244f530513033b47))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch327 : ClosedState 0 238 (0x20040c002000000000000000000000000, 0x100001004211dfa10000000000000000000000000000) :=
(br 162
(br 144
(k 7 13 0x152460a8c0c6c633b87ec0d81ddc21054d04d0fc8bfc060fe403e182ff7fe58312625826783cd4c40de2b04923786cb3071a4141fa07a4fd2cc1faee19884153544070f20e42b1879550382636071e0781c631b3911e17990931e066220f158261a1d24151c3100f060923017d362c18c2120a5e2cacc1c8286c050dbbff6c390e76c531c9be7346292417cc3d6d2b)
(br 116
(k 7 11 0x1848381307350260636184a30a0288ee41b23cc407c945727e0163c240d3c0908c570a01fa2f93163c8f3107947e9163c240e4417f4144609a14ada402a68266228835030e56f1c033117c8514ddb18e066cad4244d71c0d6c1a9eb05463c1ca1fe8189abe4630156d943d0170544fc5101f98f278a6d51303093b)
(k 7 10 0x300e440ffc36b6760cc367607e437dc3c8807c818b23712b9a7809adb99221ea7819885b5a81b6317f9d9664394646141f8bfc04c889f070e51014361b426456dcd34ac350d805094f01fa3f16c6a62760b82e269ea981917c51f4332305d1a0a2b09912f)))
(br 167
(br 144
(br 149
(k 7 14 0x11c5e0a70609349b9588d37ccf83533d284c13f2693f7a476848fc7994d7fe47dc1a3c498d0fc5ff91f7068f7fd9e63f049349fbb22acac093b6851a8e50a34c40cc13490669608081fa39e889829e299aed8a246a44bce1107220e350253d1d84490c25e03a6f6843c2234bc620881d37642f25d3)
(br 100
(k 5 8 0x7589d62d58d84b93f94dc024a0d99a0ede00892e96c8220722289241c0d4f3d)
(k 8 13 0x703535320b8760e8e4c83fce99851c670bcd947072301c1e1ac3c3f60b83c0707e9823d01d271e649104884261fe9c221e559fc1d1c0e3c31bf8353d2f847db04fa44717b08bb0fdb1ce147037f0f17c670b9ea79d20fe5bc490077dae41909d26afe5d8a3322f3d0704d8e17182a247691b390341ea88970f0f41c3f776315fc108393cf6647f1e8fe075b1d2bb3d0d4d27442c501c9e7a5eee03d24831a97802489a9220eb617cfe3da31849461d94700ca3d30ed2213d90d31)))
(br 136
(k 7 11 0x6a330cc7221050bc670d910bc053e9d805e32c8ce02213102131330bc2f18c199c9a0a7ba672b64c2179cc9cab2f8190a13b9862472452e4e0600db2e6272fef2ec3b312386691029785e73271bc1a8143fa23b3af81f8802338bc223f90e40521770cc8c1ffb5447c8b3819e849ca58a386a6201fb6ad201dca481e29dfc46779101fcee9e9bb562505c5)
(br 116
(k 8 11 0x6310f350d85e090c46c6a5084c2e0905c26620a9e23c3f247a7870b3fcff62df2898c5c709db23944c0c2434028b823eef5f40a125e0d54c42170998c88099f825e4131b072a60935690c5037d34863db0e522215b084342cf6fa5b227514d122215b021533d6084c34c40c73c34a89ea980e39c100a9b8a2d872af9315444cfc3716fc41ff89e07536a8184e1981e384e078119e1a05fe033d2b11093b)
(k 8 11 0x1701826179105cd95b3b05c1b13691a603992cc1fb015358fd21fc7ab24e278be1b06c9e667604d64135b912443da3b3310d1221248868120d89b4836513b036d206f6c33030949cec5c0db48ec0189c881a034f312b0d4350f0d8f22cf3c053d09988f2129e027b68f83014fc1a09c1c362e1f47d53699e84cc4ec19884a67a6d8980b8a099884d1354cf42632e9f145c2fbc8cc4fbc8cfbc17199e81719c0805aba7c5027eb9f289c67db94b373031309912f))))
(br 157
(br 149
(k 7 10 0x2389a6917813d531911bfa3709e0422144ac8e9a0fec8b1ff989d8627fc8ee110e5a60962978fe4311787e40934d8a092f00e128e6a8cd4e6206d61c9b470c08e4042b970f435e9cf54c470929f14442f23872e14d071d)
(k 8 11 0x14e4a0e4741d053391da75f1dc943c238743f31530c61f98a98189eef8c63153a75f01fe812043fe318ae9c96440b9a9a5220533d03138b81380d8c251cec34bb81eef877a78e1c8ccf21206d62389a23c7b19766d2b01fe3fefb8c089ef0bb80797ec13e97f0e983df14e64f4e4741c4908f7a2b353b89a3504769536988e127a1348f0747133b02656170b6a62d8998c88923499e4979096bd5))
(br 136
(k 7 11 0x244d3049243d7c0cd3c1e72de2cf5c02351de1fe49be21203e5257c0ff28903090620692de16c0d1e010ceccf41c04b4892f3aa38c1c71838448153acf38789fe49a12495f07753a3e7c481c50060d00d5fe0fc6333d024923dd505)
(br 116
(k 7 11 0x620e0c41cd4361ae7ad5310bc12f2188d8124684cc4153c332cc1c04c0c240386c7a078e1a099340517049785e0d04c0cc6440154c12133504c6da41300a36914727107133f0e5a678a9b04050d8998863870465e1a2045ecab60154c7ac1628b226a29a0380ed5030060f8e19814f10781093b)
(k 8 11 0x1221a06d6c1325599d8119d1dd6c77256904fdf4b4cc7039934c5b01567a53403f39649c0183644d56901daa76562e5a8364fdb6980248ad8180ad53c86c2519a7826095d2e603179102e4a00fe23ff2f86d6cec9c09daae4cf244f4444f0ccec175984e440c34c4351e43135070d809bca687a1b0298a780a2d8982707170b79e199e84cc4ec2d89827134d01c0a0390e4d533d09f14298184a4e262e0384f3d3fc93425029660ea6d509912f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch341 : ClosedState 0 238 (0x20040c000100000000000000000000000, 0x1004211dfa10002000000000000000000000000) :=
(br 172
(br 136
(br 133
(k 6 8 0x13ccc8f6911e062a9188fbd0cd65de4448a0c345e122e69e121f4bb8fb5690df63ef688e7d4d3b05)
(k 8 13 0xf679f380eca3396ad2024885f2f6113ddb721f48cec142f0022105310420a762f97e5f2fe8bfce0148d9439ed43473829780a9e78666593aef221ce44bb61064ec1408c0e5c73394e6060c97c880a77de03ba1d30efb49e0a91cf091424f31134ec0ef42310f27998f133034e4316d0516a5e269dc8ef8e317f59ada199760d05590e70d1797f402afe40757cb57348ccd0348c0db501530ed1e03ffd37682d093c24f4310ca0a33122324f09030d2477200e0523e70d49))
(br 138
(k 7 9 0x5dad8b25a922e677a5d2206562e16ddf061f414fccf0d16a19152d71644bc530a8126fb024cd247bc5464198ba783d8be47b3f150022f91b02467e8ba789988062d928cf0317a46cf512d56cbc5b13c2609da819597a5e8080aa10eeeff3ea697a5313cf0d47)
(br 146
(k 7 11 0x29f4345c36c2cc5097318a12060b98a12522d412c741e797a0218aaffb76e98bce461a8e00ce69e1b13a6a82a9805163bb689867ef282649dd2116c4f9fa3c190376a93b6066788c021a86622186dda8098a43bf0862a076a91e5823c57d13c172906c4cc40919b542300e2828a66d4587a6632a183d23c5772f)
(k 7 10 0x3331030bd4400a2cc45c6c0480c2c470128e36824a306265e01906123331012b914a382622dccff25cf783206622e0a07e248383cc4490fc4d1d0c0484cc409477708692458620226c51b69))))
(br 157
(br 136
(k 7 12 0x38142d4061a2f0109a1a2f1889a77a675897030109cf03388bbf581a023dac8065e87f2b2a6188774d3bd300cd502ac8111fcaf49703eb093d0c40f1881ae41a920bc0722179b64d3b11c557d092e49fb6905c5)
(k 7 11 0x5643025e4ee8e2487e2629826ee0a239dc54c43183425288249731ad95a68c60cc54ac5c268155b13d5134260a6204d6c2d899882f5b0c79e1a9a28494222684cac251cec47818ac2d9798c569a1d8a4369e8a54c470ac337d3b1505ec634828af145c8f1368f269e82e53be17f3c8f269e8478f0b94a98593b0950c543f0024a470d23db63f5b133191))
(br 167
(br 136
(k 8 12 0x590bc042f828d42f012fcbf2f828d42f01f2c6a5cb480f8a9837bb17a6e5e4588dd6e603f3161d8ca5c0c0bd66fcbeeb034062f01cf17e5fd1a8192345828bfd625c0c5e03e2120282f593300a720c78ccf7c718286a23829c9d6cd1b78ccc241cb68d2972300c4a12868bc054cf4db18867db94240c69b906a48250f03c0f48c1869225e0649a0a2685e44ec67199967d3bc881a2f0509c5)
(br 138
(k 7 10 0x4b0e18c056c371294451092d95a688339245f425cb066b20092868b6253148906f9404dcac5c06d6d7fe004dc195b128b80200ad8944c091e80a2666623cb14be0141302ac9c99a660a89714f409135b63f049c839029f8244c25c50147)
(k 8 11 0x20c144c790144d1c24288346c5106825e53422cda0a2633310c41882d38dc18829285387f6526266058c252b906a38b8263f048ee04bca3809390b66a3307e84cc41311c12530a9a82a189060a26362ed20a816a6369078a26029f5e466025cc0480bb62600e297a691e037171c26c04533dc51980201afbc84a38055300a2c676bb698852025ccac0654c04da8b310024a470a611e2df8f403f6d4f6a02b21a06a03e27596a02523d04afa05c52f1791)))
(k 8 12 0x3f6d81984c8b98093712922b67606da4070d94e33913b1702e16d34fcec791f91f603de466121e90e19c5106fa2c8972c0a522f225e6da3c053c848e60c948b91e0e6f23307e803798f090c559731e5960511948bc8809ada6813793f056af730906c0a2ed204c5f2db071c55b4d3142517899f839d7888ac24ed1c23ec398f031960a199a8b8b62d83e3c490071e52f201c0dbcef9494c5e4477898260613d4c262e02a3d434d2442a320fe2f965135b3b31))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch352 : ClosedState 0 238 (0x20040c000000000000000000000000000, 0x1004211dfa10002100000000000000000000000) :=
(br 157
(br 77
(br 144
(br 149
(k 6 9 0x2b0b4b972238a0ac1d2e1c88f582915cb845642f6682b6960ed822c20203f879b2b0a4572e1c84929c5116d)
(k 8 12 0x1163155aeee6b954ac14b19820139182b6625d82fd9bf44f900ed9598a392ffc11bb02346088097657b612b08222b6d471507b11d54bf6920d0358c25088b6925498c061a622a8a74e548871fbbb09536da57222998e860454c8631d0c3fec60685fb4925cb6c6bd092b697033902545c31244afe0aa15a345629b445dc3c07eeec972901bbe0a7ad545b995e80fddda645206725d8a45ec6037ac0d088529346ee08369dbe5353376336245d994070ec39b6d2b07))
(br 136
(k 7 11 0x1f9f8dae08a5ce58a3480db5088bc1c11178280a623f90a1b9af09492b947094bef4129fc221ed50441406f58863e8249a67460eee2e423b980888629203c0b420798f236a870d03)
(br 146
(k 7 10 0x7f26304c0cc45b0c22e2200cc7462d40c0434bc29caa3f93116c1ac505124c7188681a382ae3a38d529099882a531710ca69a0ed3463760980b0198949520b4d7d05c3127e63d0e130bc533b4d6d2b)
(k 7 10 0x18a3a181718a3839470f0ac2e0e6a1dcc43bea8142e562f4058a959a8d55328424a32c9b455dd1da40540a262da69882a02ac426620facfaa058382a7d054d2b02e0e088c40d4d052f03409a28d4ac6780bac4431348220dcd026ec629a81266fa2a3980422310da22120a0374d8a02d8cbb3695899c20b054d473b))))
(br 82
(k 7 11 0xc59112479250c6451c250c6be2515154c60a467ec1aa894c644292385e1796c3fec64d8b6be7212ebeaa3f97f5c4715770f11c07af9c886eb20c2547a37733d82c60e0be6c472511c5e0084434cff29fb2385fd0fe5361ca57c14742ad48c48ecf136321112e285f3d878ee0e818384a5f05c100a992388e123103496b)
(k 7 11 0x290cf14da826072262189a424819a4d40681c880625609da38862ac8852471501b7629238388e3a68c2cbd8bec7b4bc794b189b25d7c5b7b0f002f62a368daeb00bf839c8591c91c54069c6d70beca554255391311d0472471c6206921881c8e8381e0b581d0064494911d812d1dd9b4741c3548837133bd52b)))
(br 162
(br 87
(br 144
(k 8 12 0x933206039343da4cc9196a4c918491fe87b87f807ca48ff43f601f293320633dbcb9c133486921f931046390fc9344999510cc493947097a34906c0e320dc580e0387fc8c3f8c86b16c60049429e6a341b434906c1ff0551447d9e43c647b2746e2cc42d88d24071146c1e3227806631b8b39291d73a350879ede3d13c360a46ddffb60e46c0da18e4433c83c7ec3901d0cdf39af300f92acd8ca4a01d948501f2079a293d6d2b)
(k 7 9 0x48ad8098d9d81b6506c674e9e21c881891048bfc3d13d6652a21d86c29915b4d0cc1d898d81ab89f4a6443d05159731640f3c27d9bfee5294f170337e2b064576605ce439b31b064032b1442b031b4f09e06170acce4416c4c7ade0ccf4ac5bc13b47))
(br 144
(k 8 13 0x5ca68b3321bd344ca48198372b6314124a4c88f09ef1911a8f49033bc6a11e0dca38de3146462b7864e12be4447f2378156311e58307a62051bc22c66a07fc7267b18aa3d05092f2fc461e80297bf0510e92ca35cd78fcb7cc4721e554147f2118e4628f794caee22d7d7e2ff9647a1e42fca0b8fe55414241b0f48c5f0cbaddc8d629e44907e42f939056907a723fafc555f1e988720a6a5f9fc7a2507f2435fc129)
(k 7 10 0x3510c1c360121719590522e0a40c24dcb722052326a09535e4148c8d8032885ee401dcb780985024a464028b8e70e4a9e3bd0e2da1dcc011df14a49414a3c0d2404c29de8729199147)))
(br 144
(k 8 12 0x3a4348e290da008a67a03faa6de0e461ff22c150f4bb6f07230540e46aa4130fddd81503a4cc91c19248f6018b29038f06d916726cda2a3c9b41c511b6443fe1980177c9b54412669b6445f60d6443d4f0046c279e83a7ecac0707a53072303f93cd669cc129838085f3d94c5802008a81db46f8f4de0d9aa7ec1ea7d380ef6666201d7a60a8eb8294f03ef82b4bb68f646d73d0460e1448dedbc3cf5a2c14dfb0564d400c35fccf064a6fc0d159e81fc9185651b50b63f9cd6f0139)
(k 7 10 0x1d2a9b55c932064899e3d3b13d236a1ddc8334f04ced220662348ec4f0264476ce37007221bb486e09819d8b82cc0cd53c093b2a4148b84c0e44c4ac00b481c8198972d26a0083331354f19c6f609c81504b79980233b7899d837da8dc8c06b69146607228e1cc09036f062ce1a08dbc4a0088c34f416a63465991868123103496b))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch365 : ClosedState 0 238 (0x100200040c800000000000000000000000000, 0x13dfa10000000000000000000000000000) :=
(br 84
(br 105
(k 6 9 0x4901514450b0550ff8c82c0c87a2bf855eead92a154bfacddd19499a83607e91530cc171a9346234ff641a35257291058ca7807816c4b43f9bf6e4915c9b2ef611901)
(br 69
(k 7 12 0x14c4bd708c1b019d03c01991193edc0593e74424b93ede8c2fe83fa5be683293008339a0d83e8c9f621401611924cc9220f02918394b036162e06734153d141aa5f6c02a283c2c4b805146a204a65a16ffb0163293990322b0b231512213450585f8c91bf840c993ee5c174fa5)
(br 73
(k 7 12 0x12e0a81e15993c888112125c3eec0301527d9e4445c0b308c84f4b8911533884460433762685cbf08b03ba08a99e4bfa08926467913122561949aaf2c183203d4ca5817919d3c930caa8483fe8881b11170044893ed32791181184990b1969)
(br 85
(k 7 10 0xadf81917b39e4150bfc1942878ce964297e7f2f01efe328bcb061559c4b793345561065ff94cd1688547e81e8afe2441e5fa6aab0afe4244893514454ff84c1919e071da407a28bf193a884542fc643d0c668a9146c0799a8a9f95535)
(k 7 11 0x1592f6e13e435bf0a70669043060934afe44f2a9ae6a285fcbf802acdccb99a224c955726a2a09e570e5b04584971593e408ae584b95b154af347f0891b397e79108bc5f9e5fc6474a685397210cdd8422f0c92e4fbb032fe0a902f2b2bf9091727997690b71087dc9e49e10859bf1955352d)))))
(br 108
(br 141
(k 6 8 0xc65bb10b54415644555d2d26455ab1f61064220ab287e5517f9ac2ea1861b71b2aa280872553d)
(br 69
(k 7 10 0x10b9a7f99010fed94c919de05c3ac40b990119005012d510223f28c2c4d34cfd9f22ff55802110ff8ef094df62997ec2c11334cde5010362e2982e1c1a2b190e2302b32025f8064c23fc04b4011f18c5fd87c2a8ff1181f05991161)
(k 7 15 0x13c0230888670abf82ff012e53c611121cfe0cc28c648b08886b2280dcf2c1861112781127d48911127a689e3088c69bec2349b0e8a0f58c05611127c1dd896392a8974eb91625b863f987c443d59ac8bba0c88c9e3a9861e1421f75e2c228987625aafd003622440ac30e111fc8b97f21d87942461d146309fa9102b08893eec241905962230cbf85db101132bb611169)))
(br 100
(k 8 13 0x19cd52b28871b20233ba26404996328b28bfc348d77402f366c0111ec80127dccac4a2cb6a1948c32d181fcd188cd812355b1223224464916f08410c18fe41b6506caa6b1fbcd06477eb35063f9328b34b8fec228d97fc226bb6328326afe020626594a252c98e5831fc246a174eb9acac601b0285596640608bcb06691a83fe51795b2cb1fbcd1cb06691a9321ff257ecce6b2ed99a3d7f0185132ca93023a4594651491119b2d86f046229a7a55a145d196563bb)
(br 116
(k 8 15 0x3e931770e5a06b0e5a328ca35871f01ff4df21fda7f4abe10aa8c7c3532968186a2851a5a9f76c2328a3872d498024b5588c3500b2842530213f17fb3e4970e3ec600584b0a7d5804a7855ab15734d47c213f8b406c47690f048ee4010c201855c80187e5830c30a30dc94424dd0c30a28dcb747c4cdc932ef8501055f7c2b0ac405daa8969a8cd9943bbc2561d33364c91816a36a02cefd668b4045feca1070e03e0f0d148d26a7891090bac3425c82a43610f35bb19)
(br 88
(k 7 11 0xff6260818036a608830303ee42db53554f481680a5ec4b98721cfe97e90b587c11fea680283d4bbb6a1a8190e77fbbc876bb999055819a8c88c16b745feb55c83f17f86b56070f2a0c8cf562306419c31745d0fd922834d87450ba0fda561c24ca8c9a82d8797bb)
(k 7 12 0xb90420f0fddd82e518784f170787ec3385d3f1e6402a44174f615cd48320d4640c438d4b40d4b4ff22336a184d52f722c4c1230b492ca1f9a9085012d0b572fe42b080cbfdaae7a400b28012d34963836a32c28ff5341f02c64876111fafe43d2cc922639557401ba46423123d26b0bb720fd19c3122ba50a35238e48a6c3a2822ae83c3f6469748d0f156471cd41f97bb51))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch377 : ClosedState 0 238 (0x100200040c002000000000000000000000000, 0x13dfa10800000000000000000000000000) :=
(br 100
(br 85
(k 6 11 0x2ff0787f71118fecb020fe6f62231fd940f0bfc653747f90a17f83c7f272378f4b132bfee87a220d81b221fe144f6f834b)
(br 130
(k 4 8 0x5b288dfc6a11bd89106a8a78f61b11)
(k 8 11 0x5d2aea4512d93f41e21ce5262aa06ac226e1c6ac5bdd08836960d837dd156ae9c1b110bcde731f9a31811a9372883d9331944972781b992e889bc78089ec989e11372893f6f432b1822558449f255c39b96c558c65165971453c169e88abfc08c281271ab08da442ac4dcbc3925b7e68279fcbcd26e6321d56a37aa6375ecbb971a83d12cb83f96e87b56feca2ac67eecfe467eee6ad896ab631fc963fee87acd72d59bc384c9ec987f150bb560a246646cdc02a5dbb17c9e9d2857f631121)))
(br 108
(k 7 12 0x2e8a8feaa4396e537f12afe4789e114fe9e8a8fe4fa52d0aa1bbf06c47e8a6b723557f08dbc5f88f5c5d1509e0123553d06494e4150446ddc01214f4b638da69f722ea9585d40caa884374dc970e1619e3f9a74086e4d1d8e1652ff9c92c044c918dc5351026e44b0d4f029a3fc46993d611105)
(br 116
(k 8 12 0x5fb03fc13155d69c0aba8ea0b023a974aa720a6ab4e3ac08aa7238a9c552d1763cea2a9cf0bf836118962fd8c82859230b471069c8cbf8c62158d2c19319bc385871590331e0ff0fe2d094debf715919e6b87014647f34e3a8aa0b020694451b11441b0e2a9741632720206cab8f63169d4b11fc64e4d45504b7f1eaaa7f4118ce06ab1e235c41b3586554175b8591a960a0286b3d19dfd541b0b3900b8561754f)
(br 96
(k 7 12 0x89e822c61758dec7b08c227a1e8aaee2a826ba73d38e7485105df00447f975fc8c2ecf6e446a4d9153223d9d82f3c850d60263870fc832a88f47f23391eddc3d288290e1163e9044210cbda5eed3431c64ca11030feaaa523054f61b77046aa0781fa163d88c2352725293dd46b07816963da684611a90599)
(br 80
(k 8 14 0x722eaaa5c6a03ce407818c6bb1ef62441e0b030541e0b771221672079c54a0b02ddc0d69c46aa2a86c2ce44f13d2c60a7aa87134f1982aa160a0fd990aaa5030d4f6ee2a9c8fe35155dc1b06c84c1550fd2eba73d22e8365d23522aa6a970e5eeef1c14dc414c1015c6d46087e47bbbb104fb8504f3f9ee14248135b8b043f21eee7a47bbb232156ae92d6647bbb65a912f76096ba258bedfc2a5a02dfc25b2bdbb885014b8e29e30aa4635d7f2e5ece40b02c2fb07e6d497b90ca3fd1c43f30abb054d)
(k 7 10 0x1e5de380f192842e0f0fd8394f48e3cc84fb909f1a2100b0d486a51bd804bb264559aca81bf87e1fc0c5a020b2abe5037b0072a6b62094045d8cba475ab7f1347524819336a24ddbdb280fc974353d87eeec3ada80b73321c9dcea1c92c153402e982ff5cae8219158ae43f490395875b))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch385 : ClosedState 0 238 (0x102200040c000000000000000000000000000, 0x13dfa10802000000000000000000000000) :=
(br 100
(k 8 12 0x524a10ca4b5260b45286428123fcdd8c91829289685a2de68fe7b4339d5632bf886f63246369026d53108f65dbf9570e326e063f806a28c98f7421aad44b4cd12c64653da1918ab63016e50912dbae22edd9a464dc03545ba33278612595c624807fd5b75262485306daaa338cf7b031e20c5236c3aa861c9b2aae04840a45b4f560ba5c9e6685a599bba2447e975b14b6a989d0a8cefe7e0be65cf603574851260c3c07c0b4a2881652043481690b433d)
(br 142
(k 7 12 0xb912f76358fc01d89944087eeee5f1c8f298f68752b610e7a1eba532478e1fc8ea43405a48c6230d47016ca229720d0b87279780fd8581a7e548242cc090c2c4345034fdfc3885d653c21957025a939729)
(br 149
(k 7 10 0x8c328e179c28e178e119470bc30a62390c08e22146d385e248641a8e8a13f6522f1241a1b8ca385c38a234d4a540cec8498159297b126532e0c83408ee45a9351a911b026d05c1707e8c94847a35464cde0d2342e5f858ca3926192f4f)
(br 93
(br 184
(k 6 9 0x25c8a553892e5525dc56461aac99563881926533d09531bfa5dc5669c17fcfe06274f64c51238a67a438bf64bb6081d587e4f0a65c290b598108a97bb4a90e522f43)
(k 8 11 0x4ae210954d371ab27410ce88b6eab263048443c6b88873fa5eac8721c2d2eb2a74e11aba69b8a28322f0b4b18e955b1fd0e52053ab610b2f430aa3f710842133aa82f3f71ab02e9e1fb8c98ab0b4b92670acaa803ab1bc42691fc9e5eb2e34e0bb1a9e41a342d2c439fa5c16869fd24c53431c44ea9d385321811c50c5fd87134c0d58d2868b0e1e60486165c54e29886042138a19f90229a1a2bf84714c686147148bc641721c5ee2b29e14c10e3aa6d56c55c09a442532e1ff))
(k 7 12 0xfeb6de10e52326e1eee47b6f28c6d21a293c297b491fc9e1a1b44336a285381219b4fdfc294f0a5ec642440dbc4c80d6c7f3d94a488e291768e29d911f0c9514818c8fe4c8188f86219e86c79184a1d88e163217b792611cfe1c3c9b83582257f01b52297b4b87fc05e293719129bc1ab20bb372f19378370c6f038f63)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch391 : ClosedState 0 238 (0x100200040c000000000000000000000000000, 0x213dfa10802000000000000000000000000) :=
(br 142
(br 149
(br 67
(k 7 11 0x7b4b8813f4ba6ad80091846a423088e94287fc496b25c3a68681e8b455b43f6939c29cfc2f640b1fa493d3f634d480bd90452e2a4ba4a6948920d1bc3b0d010e42e9e0e4fc0d810b47)
(k 8 11 0x12b026a5b2808699a531085602b6668da36a7e5628501292ac00d4b580d016d334a6266a45647016f0fd0f923908184bcd04f93732af437aa89e979aa6178168e42055852fdb494a4058408a4f4ba5e6f18bd818f08157c9b83f392a85fb11db604548145211022a12f34811537e99a1b57f22aaf9154348aade070c170fe4120d34b380822258226fc612f0edc0ff8fc47831360514109960417e18226d5fc97ec54a936c5bb7ec1167cc1d3af41f93dbf65d0967533d))
(br 161
(k 8 14 0x97bb548f69a07aa41ec3fecf5910b761d82fa4f5343410c034702044927ada0113da3812e4aa420d4f5b43f636aa4591ea6a7948ba7b1b4de3d8fd0f921030ca32abfc13e7ff4e7732e6a990a024c97485349f8ba08994fe1f24d21016830f2ea19e958225ca7979262d0d4564c84507d181964366c5888c85652b0d52400c2869e82a948093c3d30c3928030124806c20d6f47)
(br 152
(k 7 10 0x428a33897f31fdb8b6611e5647a1ff2508ae21f9c812215314c736e1a5142153085c4211e964e43fe1c4dd6e108127ace1081a353d45a76f13421f98fd6c432b7b0849a4388c34010fc84ac24c788a35c71bc427e8e2f55)
(k 7 11 0x428a0e30bda3b01084e21609fa9a3cd06aa41d38585e379fb387b4d094f74e3378c04bcb8d644d5480aab883dac8a6671c9ed39da0b55174f04a520a494de8e6387e974d134340d52efeaa60929484a6f475928c49239fd54f621b78181a4bac499852b0f74fce25d0a56297f10a562a94a48aa6f473d0f))))
(br 147
(br 77
(br 113
(k 4 5 0x5d8a4e4ee10886014d2b)
(br 169
(k 7 11 0x9418e40b7700d0b2b2cce53c550875c17034ca176e2ecb43960d34b75384958bec26adc2ddcd704fa9b321db9cc88c75bc8967e610d1b766517d805826de4443f3395d02f9269591c2f0ac8fca15afe42426a9847832109a3fb1354e36ece311c9b1a30d1c9a422e9a69aa6ca09a3fb8d334842e8fed06d3530d05)
(k 7 11 0x10ec30080a9e14d670e010ac0a129ca785603fec67725c164f2bd70d90b2791aa802079354c54cb82c84170edc158475c09f2a65677a7234420a07fe9e2ec7ff2e32bf82695c185612230fb00f2795eb89eaa1085c115305e3370143f868ffc0094c14442982cb84d2b16eaa7214c24538d054f67)))
(br 72
(k 7 13 0x646e0c968522b012dcba4f078c65fb06dcba4f07eb8015135aacd80b55318452b15411b7399110c3cb74f6f1dc124a43d22721443cba1fc0644adec010885f6770991480a29ec00cde095232b04a4dce49b122f602372b1b36405eca5cac8e0048d04822198337e50fe42b24b281fda7ec1907ee09494e3d8474c17116dc91418fed3fe5d11a837102edcc1534fa905)
(k 8 11 0x2d0040680dbdf80b0f005749ef25d92f361b3797e77298eeaf9002970894f1829b89e2d02d2e727700f90b2a4a69e2682dab299705c10a40d1487fc5d868652506d8c19bf293903252148786ddca914e2e278feca415ec1791c1ff6304f292513c22c893c5f60ffb79682794928a22f13d1dbc451bb046ce412c883cc11b7725c4ba6aa5444f17e9e1b07e8921b4d2921c165082d1a9e8e2282c71112f0561)))
(br 152
(br 72
(br 100
(k 7 11 0x57d97fd863d054849b03cefd66809b6cd26db59447c8dd97ec1bd4d6c37a983f53212d08404429fa4464246d1ec6f3717f46dc31ff8f61b07f9360cb6aa8670ff8267e42e20088ab69e9696c4308808450102c1ff5303c97a1212452f1f366a2a8f47b0847e553d8f6df78e06c43365fd25c3c5f886fe021bc6446a23d2f41b01598cd53219b450d)
(k 7 11 0x70bf9ec641fa48ad85fd2283c342d93ec8f0656e44288663c3428834b45b069cf4e38de491242358b7ad822369bc8c36a443fc64190ed3fe4fb1263419639501b514061c461a045879b16d198446921182d61147366149876f47))
(k 8 12 0x2e5521f97480a26cb61c37969a8aa054fbb0169ab90d6ed6c05ba50e320c88dd37202a1c37969adda38c605014445f829682d31d888c63116f2f0922ff5c8464b96da8de5a96f48df7608c9376a26380a6302d2e5a9a21d6d46278a626add0d148eec346f21d24870d47154110ff822c6298c323552d13c023088828fe010353c37b0889c979623197801f30f22b61dacd8eec6f21d5459b18048e14111770a46044861ff01f285c70869a2186fcd9b5345870d2b3d))
(br 157
(br 82
(k 7 11 0x1bc6cbc489780f0060c644a8e1ff10e1ff09417db7c886a1e0a67a5e290227a254fe86d0d54cf44a1ff152d35c364886e1f61be459c3787816351bc1194089e9bd7f24388f1b9a239b8a9c84a128a8523f8951c3c1108f066e1fe5064d11d2422ca4de08dbb849376081129a90db0e0a94986c1514d0227a05445bcbc24d170c419f82e1c25014705)
(br 149
(k 6 10 0x44665305310f062fdd3b6e682b4923e1a2836c3e68b22c88afe443b68da23862a0ae1c295dcb8152b1137)
(br 161
(k 7 10 0x1b4972d0db9a1a8566e708d4b69c11cadb5140d438712e5a2b12e5affb4c86dcd0b46b4e36a2aa80297b92925c873f8572e2f90ae6493c3652ec5e519462f95ca64a440c194c2d4d0168fb0b5b66d831220bcd5302d345f2419340153992b11)
(k 7 13 0xc61da0ddd14160a48ec6168530fda6449292381c78e4b703f647457715f20447fe33d3c087fb34a143fe4c9bcfc6d889fc3da3fcff4e472c4529306561e2483472378358c53b783587552d07f55290ffbd901a7e066ba9c2e1c0de669c44d7652b910b4552b35cab5390c236f46539fd2e29cac44dc08b78123555671b67f2b7b95))))
(k 7 10 0x47122de5507a5e4715033a70d556442f1151c545f65a1bd1c6b954dc4301fe328b22094a43c01668dd8208a6ec129bf1b3902a2ac888d992a8d9484a3a50f0a291947770522f0a45f9a1b4a45efff8d0225e29010aa522f06eaa5faaf0d1c64513bd0a03472acc1064db7f2f90dfac2ff295905)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch409 : ClosedState 0 238 (0x1200040c000000000000000000000000000, 0x10013dfa10000000000000000000000000000) :=
(br 134
(br 147
(k 8 13 0xc720ea4a95d26825475782511270fa5512e4e475482b8897276711cb7a93903092a40fdaa6349a0fae2398d1d534bb8e07ed8e02d480601ddabd745da8a6d0807ec0eec6101aa6bca9005bb17d873da0cbeb087dab1181a384611439384dc91a0b4729b060f4b29b421d534b9270914a3f91685da519e58662539135d71c3442ac67c50ae8db2e9fee34277684dc8093914a12e2fa048093719069260173912f)
(k 8 13 0xcb58aa87b532ace820d0aa99ae82f050122f792fc6e0aaa02e09b917828360b82e581f6340c6c50dc8bc16a47c048fc16c0bebc86ca10b8b217c983753a714e0424169406e38bc2d2572c07fc3fba905a15d1520aaba078e5784dc8124d0d2bc59b92f757117413d281f471b3229727030909c9a156349a0e24fd0beebd771ca508225af5da1294ea41a5ca5ed2709b9094c7a50d07f2211f6c23aa8f88e831a5e819551f2084aea03fce28129d2849623892a940d9d5d2f67))
(br 99
(br 92
(k 7 11 0x269e80a4d1f175220f03c4b91830d244bd23c3322062a644918f1f535cc269e80a3f72120de9c1b710946e0a5e07ba905593540a6e0c929d81b89574410f452dc673d0c2823e37354baf74e23ea407e433760f6463dbb57da878f64a3e90eba49370569)
(br 72
(k 7 10 0x910d83ba95d0243c07ae80487ba92f543ece85f523ec183c6dc495254bb8e4883cba1a008966e5e12e452a121ed74ee9c95068e2672f29c1f92a79c8212549d828e7050d80a1ba9014771b2129d52330d43d047d0d9520a960b80ae20ec5ce2660f4e8a6208159c6f02b8842713ba95da1)
(k 7 9 0x37dcba84b3a84a055db93d0bb762eb98ea5db96101961bb004c330c0fcd673db941096078143b4d750475eba7a14e0a1b991f0d04257ba974f4051f0250119410a7415d0dc53b4d8ea942711b0dc5dd084306085f4825d69b105612f)))
(br 94
(br 169
(k 7 11 0x348712f34ec82e827652c5d25d28185fd784b833bd77428f720fe6e965f9fd74029b8b694bd841759c962e9adc891671a9785d2f694106fb11f2248852f2af4ddf41fb76d2017dbea580ad26e5e01402ecc18bb55a73707d37bb253b27)
(k 8 11 0x48ec89c2509e9d74ec5da3882e5db0bf4c25ac87c11cd6e42f3b415d05f067d05d9535b9066ba7606018d2010ba8e6b723480452b49f97b0d082f691d83e17a089a7617b489a2f4b010edec911783910be883bb4d00c4dbb093b0173eedda8bc174dc7fe3e825eeeda49c140c2fa5f4a06c7cba3e8b34ed5a52942f5d3f7f006ba0185e3ff4b06c052106c0aaa4b0bc8eba3e021092c7d5d350a5e57d1f47dbb6901541fe6f7a01fe6fcafa5e12b545d053b2771))
(br 149
(br 74
(k 7 11 0x871010a23e12dbc2ed48f81b9d08e225a29cc46a872d064b38809794a11c0c5e3e2e45e029707dcd9c178fbb88eb9018ed452f4b0901f6a48e0602de250f26701411cc992e51c5e023e765d8090df63fda94aad85ca080d794a45398c25d012f69)
(br 79
(k 8 12 0x5e94c478d1241b5e178b60d46af55e8b0e1648a965c9bc1b4a1f733d8e277174a54915293061a1c7348f1beef4bc1f1055ebd67155dc4d2e7b52c240f7ba7747cacabcd92a4df6048f753da4d533b04fbcd5785e5dc78df61f90390ba3e5649f124df6a6af14ae23921febd5787c7da80facd39774b0ed24e1b96c06ba89cb91f71172b6962081a4e1787e8f50d490e07da93e5b4952371d4ba4113ad81fa93a9c49a5d473b01)
(k 7 11 0x349a50847fa3e5be23e1849080f8184849271765c340107cfc9f3e9397b889f09c0c2448a7c24b526c192f421a9616c8f0da94aabc4386aec37d88a37dc3f4972ff88a768ff5b60dcb25eeed49c0fb98b6613f0344a8a48af4c24e5ed209cb620c1a9c0f904052e7693d49c8549f72c9ca91f711f4122f0251c3989c7f6e104f328b5242068973d0fad8b5df11e046e77274d3b)))
(k 6 9 0x790069c96182bbae559b03c53bf92a55730ec0575bc7503e4e454bd501afe06965495c869383caaa7fd2a349f93eba29d027ed57d73a5)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch420 : ClosedState 0 238 (0x10200040c000000000000000000000000000, 0x10113dfa10000000000000000000000000000) :=
(br 150
(br 152
(k 7 10 0x2354c158b93d20d7876b927a7110c707e8fc6432dec9c271f14e948dc40aa991e7223d3e5b3917c91a71a52851eb1a913e561fa5d6ce11fd789f47da91a9f871773e324f4e0a295c4a7079821ff3916c4e2f8d43)
(br 88
(k 6 10 0x638267e42a50053d210d42997411ed2f4a4fd17252430287b2325c16943e25ca506a4c34c90c41192948c9c2a50627de70d78fc0531d72bb430093db9299775)
(br 64
(k 7 10 0x2b05e46110c9380a5ff7b20dcac1589814a76cf402cf82416949f8975eae4940501f2226f1e4e420527fb20b47a24ec94ed853918984686248293d295e20c444d97291735e708445caccb948b907e9730614cb93c7824274292e49293f75)
(k 7 12 0x134413ad3888520c8a49c14294a41414a0a4ecab109c02939d67c2799293f17f882a10aca520948eb5e27050a4af0ac9d4104e94a76c098154a4129a902652ea0290c32291c4231513273f05a43204441505290f83927e811d92536e741fa5ca6a5042b579b23f399ed2e534a06e025ccb94ba886110148611b525ca43229e04a7711c8e1a79d084eaa51513278fef))))
(br 138
(br 92
(k 7 10 0x4f2bc4c5b2a6ad34438fec5d20f084a3882471049bf4dc44842e9c4151323084449e5e176bb3e03fb715d10e5be51940c4cfc5dada683fd21cc65e38818b9de1fd89f63bb1c4bf05030919)
(k 7 11 0xd400d882809af1fc2a4380c2f4e56220ae9cbf5789802972bc441437d7a784f2b0e2464f6f0acb3af1105fb89b998fe7ba719035d02d3f1189897213882b733dd886f733d9182803370558f131c4fdfc17426bdec669400cba325e17414153faa4ba222ea795863019f8143f9a87f033f195b1f00215b2828569e094ac440317802355b1941))
(br 159
(br 108
(k 7 10 0x6e5f898428482226064182226b959750263f7f39d289e054dc03722aa958e4e8954bb65286c3f1583132728439c2f686a2ea7dc8094f11887738508ee4d3b1830644766154ba9e52afcb1833f131f)
(k 7 11 0x4296c7c04e1c9c5b750f633425204f5e2609818ea3a81c78eab60f827b7d78189d7409c4c1303db16c061f043564f1e5287c4e2f0611dbc01bdd289e5b1fa1b90852b1f13827cbaca944e520212975590f82126d593dc8426f0c83236886c49fa03f635613dd43f0a6d1d5bc295890c187b1906574191fb30309))
(br 141
(k 6 11 0x528219d0401e38bc842f5d006825da1110425d027871056c0be6e40c84a71c14a0976841110974318899652825e260bc0997e58f8ce1c8982e66820be9c2f335d4f)
(br 153
(br 168
(k 7 12 0x365044e1387f423209466821770ab941a11d43e0079c4abb41a71125c2737d86da704f3eaa0067cda2f0c9c8a901811ff84e03148fec2e9d4e4a63994a533e7e0a1aa5d27d06aa5e3e14ba97610f0a5e4a47410bd7297274f)
(br 108
(k 7 12 0x1544c9a5d174b34fa443f13db294bb420893c3f1304d238e5297685ff6155a682a52e9bedcc5d0df3f135504c5c274d0158f294fc4c09ace1d349f098bed80a9f89827872da6e38471f8f8170ffb3d040acfaed0e58158410af08bd554f87db09f3a278a8274f558f082a515046b1015eaa9f898412b1b68227871a682275b4d14e26051044275111783)
(k 7 10 0x3783d5209f6c274d8710226db2a41f1e06099356c05088b823898180f4309ad8154327ae9d236d044e09bac3813269e8264d415b0838206538e008449e1cb0633c1f4796278070504a44296c7c09d1822de77a1e1443ab4173a1)))
(k 7 9 0x4380c0525c4d6c056450c48c38eab69a06dd4c139a089e380894826e6834213484412a8841409e3c275be107c252da09f8997875910c8421082da741331107c154107f1a0887c97419f210509))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch433 : ClosedState 0 238 (0x10000200040c000000000000000000000000000, 0x11113dfa10000000000000000000000000000) :=
(br 108
(br 134
(k 7 13 0x724317c8a6b114cea434892d3855919d0160953a50dfdef27c170a0d0dc25069ed78b1026167cef06abc4c3fe128a6af3d331542d20928a60b1a2a8f44b229605b4a7e55294ea4a27d4c15c4b70a8823db10a6553d9d104ccd41e894cb0aac8671fd94cde9c911fd48aa150d5978e0ffd5f6e196aa153d533302c2a71a53b)
(br 138
(k 7 11 0x27008e11fbf87e023502d88b73869ce42a33055a77f71082539f80829182fc8c9c140081b7846014109c950c050634101138c6ff4e3309c9431bf829b19b93d28c871349b82a3758d487a41331044e3d2511)
(k 7 10 0x110557f230144a22e2350a71ced4df6130a93d12a5a68884d22b388e5b3510c1b5ba29342c66442ac0f9b705b4a7e32ac4950c375887e3da907e823d9d2bc4e4a225294b6e30d3f4a7e1390494648d1e68d17c9295e5b04e326e13e7e0246abc46c69c6111a477207fd1a4f9fd8d48160ff832b13fa50569)))
(br 96
(br 99
(k 6 10 0xf62992cf4663487f383e4e8d49607a75a4f6ec3dce805690f28c3d1f3dd380569054f67752b21bcf6cc336bc04b23a8acf4af2725)
(br 94
(k 6 8 0x1efc57202858561588ebc11d791d65b34a11aec19f4aed348e3e14a765ce3ddabc3f9187fb3012b03)
(k 8 11 0x2685b48060b3b12c7627f1da42507acc69a50b0ea4b590bf4701378189c74a68ce42a313e17c92b48b3676f3d874302bdb12edd44254d28c9325a7c2bdb510adbc254db5056b7a309534a559895be1d3ca5028b33d02e950c37a1805513787f2529bd0d3d2c335294b665cb6d8eeae23680b4b590dff27e83fe4b1f1fd366f0313d4627a889ede12edc0b534d3d139d83d1c48a0ba54305f6675c82cbf5483c8fa527056923)))
(br 92
(br 150
(k 7 14 0x3f3d857e9b80fd57a5c533fb5134bb8714d5e057fd3ed87fa47ddf783f4a7299fda9182837d87e45b12a689f61b28a551297bc495b23b52944b0e863d8bb57ec78bb57ea688f1befbed415fa6e9d12daae5770e221bb9403f7bc1c57ff0e1bf79fabca553c8da8014dc1fbde14e0a6f1a3d82b372591bb19)
(k 7 11 0x514f13c32730975125db53ee424193985117c8e51936819cd3c2c5b0caa68e5780a71531cce287560f7568619894448409918b6334325d3d44650dce2350f625a752b2da86d824dfbcc7ca1ca6f4e1b998cb4a0613f2bd9113ea67d63bb193b))
(br 100
(br 138
(k 7 10 0x13c0482d2c141ba5a4dc46518cab462584b8e0282319ec2602d95620a4f2c4c6223e026c44302db157e88c28db30cdf8e864f0e99f8711730afb63f88864f671bdd9e80a9b2dc433d2a842431154c14b4051bd0d6c3da196637a3a292c053701244a53d918043faa97e0a7b371903)
(k 7 11 0x46cc2cc461d621312d22320612066cc09d984d914f730642acf6e2336606e33cab3126bcc71b9fa453c0c2c4bd8abcb100b62dfd1fe80521ad88233b6218671c4303fd3f5781ff0ff4132e0ae605c44864f89f5ffa847fa0ce1127ed88494bb60a0e26f864119850328fec28823daf0448608828641fa91bb69))
(k 8 13 0x7fa09690503fd63b4a18d23b0ff4060981d8ff4fd22169d65d0c0319c7e924412318bfc735c9238e348ec5ffd21a6e44173104ec7fa9a30434b1c9ae6de460d4ecb92e634c791694311a91691d8cdd87620dc83b05650ed7362609241db9b79187620dc87606335e0483888b230a32160df6fbec707d8c35b90deb6b91bdc48c12b983e29a69b400b9b79186f7300d882801ad87a1ed5dcb78417325433b47)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch444 : ClosedState 0 238 (0x200050c000000000000000000000000000, 0x1011113dfa10000000000000000000000000000) :=
(br 134
(br 147
(k 8 11 0x469d42c87578ac0bdb03086af134682b0bdb2347d1347da891a0c9444c393a8ac2c34390998216235c4233087c5617b64684c73608588d330ec4d1f61647db30bdb51a90ec750b057aa178ed1f6168af6d440fea8942b6582f9393a9e86a69c6195989ff8d032ce1319c267fd47d86c9fe5441bec2fbc1917f84e6107f2d91485c3fcd90642cc2eff07e83225095bebc291780b2f5983ea7de1687cde0624f04de59968062f1f51a909)
(br 153
(k 8 12 0x3a82c105ce44353885ed9462f0f5bc13c3ed84eb98f03122aa06a3f1e164c8f40fbe8b457574aa202d223e05a3694ea1a1549c65a88aa1a3e0592243db414d087512f1d85e3b550265e3b410fa2650c6d29d40669c9fa028a74e29b89b95e469d61f1c0507dc4190643ea74f56167e3a80da53ae3829dc83696843087d4a326aa9f6cd51f8154f3e29f1c4eabb70b172bc0517138ab0b003ab8f551f06455dbb54aaf247c88aa0a8229926e21054e9c1781a509)
(br 159
(k 7 10 0x6f790d81737050242e05c16a43c9680a17049baa938557905c6c0b048850b17051db7d2985ea4147c31c162e0f8b4fccc1fac82f02f21b0a6a2469f8a640c6848dbb927c2c5c16940a42c5c170d75)
(k 7 10 0x7547a98a68f090b910827e662ac2c41035d447818ea1a178e0e42c244c06ee504ea0f8cd3ff883bf8e32938a616aad59aa550da2858b8120f8134a0e6a406d2c785c881fa92a4e451068ab8f0915627b7a90b05016a202c8fb51a90a2af0b3f3300955790b482165447c0927b703e27030723ea551c7133b))))
(br 138
(br 139
(k 6 8 0x261548813753f12c0175005040a84d949ea415835140d4b16c1aea0e6b7c2339fa08e910544052f65274d)
(br 149
(k 7 12 0x210fec042109939147685f2a20be56c1a40c78580210a28424e478da261612295c48113164d50109ebc2cfc751d4fc3d4503f025ba5859be9f619e49d3452905cc1f20808135127082e6011388fd55785849da28d485327e101a4e8a09c82b60d0b4d0340da5208a23e03534a200af4bc9cfc8c3988a03523980424a50deb6ea1f3fb1)
(k 7 10 0x1027f4a26c554af226a584d1f194e2022d82514153505b4a0ab565a8200566b6511f3f16e16451f80bc70de062097834fc54b708a0bb7513781adb4a0e4978e154ea724bb70ea7e0b20412aa4b794d2313)))
(br 142
(k 7 10 0x4a25a694a4b1a8984a43a4b887123214a4389190a520a5c45c7f0612ce227e49226524286a261ac8a1e38680089dc48c13d49350c1c404947f008d4b4308b93949784d0bb889a1321c2e4785cbc8f0315485ed0793435c48c0d8b8fc1725828b636868b60dc70bb8860eda3e1c24c3ad84ed90d4d290b)
(k 8 11 0x963225a95c40c868a43c17a5825610b6c29a520d8d4961f94a208d8b94a52b893426140bb09494a1f0d190b18e3f22d299c962092cd407c3464a5290b130829a451144eee05d152c193509a9612c144b4ddb09c261912d0f1c341044e9a196706fb2731d152c130b9a9789609a13454b230046a014bc9ca4d9308832927190910ec23b9386fb0bfd040d0d45c6140adc2465214241a9a322a48f4d7711a125b8334e2e2691a4629a94b050b91))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch453 : ClosedState 0 238 (0x200040c000000000000000000000000000, 0x1011113dfb10000000000000000000000000000) :=
(br 108
(br 160
(k 8 11 0x114b0963213a503ee236036e24d2906ee21bea888a64b0447d2771057512c323392c4418c9c6694ec1d69c440f97e4f4e3f712a4ea9a1042c11751b162260fc2c4e334a09a0cea2947e8ded0413f77f962dff83610bd8317c8267e25a97b49c83468a78306c37a78d17c837a73f0b05690163089f2da41f4b21c4ab3096061bb08a5652719451a41ccd28a520972c452d34228452c4c5385aa4a729d28a59f5b88a11cb06e3ff229b6ed0ba74b0591)
(br 168
(br 134
(k 7 12 0x2a82e4426295e4a50504c7d0575710144a10f226eaa2cf540512acc2c052ce45547c4880b0e4a822a82755370350e4aea0eb572603fdc50207e9d024153a5673540a16f7e6a8fac87502a99bd3882d59d04cb72ab542ecc03f42c0ffa444e94290b44e062dc4c1691ef17e1f2351a903242949ff4d3059d5b22787254b)
(br 146
(k 7 11 0x2a4d502fb43f2290ce82752342c674b87104640fc8a4259b895670e05ad34a31895046514d90ea412d1289e1c03e46fb10457027fd14d670e22155fc4a214170e82329a22882a53f105dc37d8828a96209a8987207fc4f6e294fc8aa6209c6a70b54a95a4550524f52ee0dc023ff29d1416114b05)
(k 7 11 0x2583213a510e1114b887f13b8d280b08be9522908a58a60582787837d71057502c4ea68974e2202bda3f450cc4e943aea8a296258fa70858be56cd92084fc6139d4e10b17c9280ffc8b1a9627fdd41f9b85d38116c49fa134ffd488a2701fa3f0ba50569)))
(br 164
(br 96
(k 6 10 0x2449e0443312a7a59e8163b064232219a78f87643c885a4e8cc8d3c9c4f015272308822b3526ace96c652780227112575)
(k 8 13 0x122139d827cb0645216d220877a620c7c8216272e50a12d7ba89605b88964189414ec20b3813cb235c52d3c4b04ece4b370b4bb270cce852732591106cf6c48b08a7912714f221da78f821c1a782567911da09fc38053b04e0bd52a415a413a184e5322077961fb88f91a23ee449d3d4438ba8ce4b21c021f98c9c14ec250ebc23f0fd5e17aa2580227a93a82c15a4258960b7fdb984e7321d6a73db12c5f6229d82f2c2094864ee3b8332c27a91152c07e88a659f41faa917c8328fb0b69915b))
(br 134
(k 6 9 0x2d1381648a345f2960b4a4ef46938fdc40c1332ccb220d814028f9fb891a0b02d967347d803f5236a260b01fa8d71db4b51)
(k 8 12 0x6c4b52898089496c1a0446e3dc41b1306fb1f60d9ced3eb882c15d4115284e0a88a3f1307eca176e530231e32846d401b17d053b0fa3f7104f4e139fa183f38948b60d0b4fd0e942d9480286111b044134506e4513c1944ef13adbe8275b09d441a2f909c52b106882d95b2d452b1513f05691942332a181f2589c34440d22829938048c220a138853a1df68df6876a1a50c512d8294841139181a221bed2c13f0914413f771391)))))
(br 160
(br 100
(k 8 12 0x18e0640c240c8285a5883b10990a161184a221a3354c044f49f6552110a7a0252ea2943491037c653cd0dc0432169e0c80a39801850d110168f90220b059f0048ca4f41319c160a10a6f323ad8888f83208b9842190094a0820e1dbfe2649146f45e88b993b480b66d280247806c44c25875349b90ea9522690c88881c4d3aa91372702ce20589c068b4a320cd523e41122a619a54f3b)
(k 8 13 0x14a296cc02260082918061f111d4751f1d4751f0fca68a5028a525d9899189675110d34a528ebc6b3130883e32529d53f1c4b12cf4691d8fa6f4834d28d20a4607e44250149ab2ea22528163e31ecc7606320ec16b2b308e940b754f99016d20142c1b52d99d20b914b09ae51348a140b49750d352258592227c289a9949753d29016d216aa3223b1db4a2e416b2a5050b34a26d2463480a34a6c89483e08da4dfa3af49b444058d866a5514f27))
(k 8 13 0x16c162d849487e5b6904b01149296c3438ca644910446e0a7624434025f414ec0a8233baa05697509e6e279286ea208b22053b02f991295b12ed23b0ea0b530a4064424850592e0b691d9b27f28c884a9e1a967a04a456602d3dcc3feb3485016905fe10aabe33712c3944b6760048c63008893c347c915983e85c893dcc338b6163a82c2644a412ed82ff0961c24a25b3b02ff0902c6654d8a8801295b69410b609910fdca494b843917323c970910d6eeda4bb7289472c38324a125108c91435b3b27)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch464 : ClosedState 0 238 (0x80040c002000000000000000000000000, 0x33dfa10000000000000000000000000000) :=
(br 134
(br 116
(k 7 11 0x2b9d457035d4c428899b64d573b1e645038ae9fdd715cb52c2f059ae2d097904c36e5988a9cf711ad2c141af94e209d30b49504854047aaa098f42c028aa54dd129ee599689068f3ab5884a5b3816313c83b31059c862ea018161ab913112510d033a60bb91735)
(k 8 14 0x13fa5365a5831750c55c574b1515c2706988282f04c34c52a6a0ac5e2a1382d48338960533aa47b8331036b1ccac6b12e344ae58ce1555835497d88014c40dac872880c8a988196a027be1ee4e64e00a448a819882a83549d9583d1c424960a15dc4753106fde33ca58a84adb9c804db9c9e60c46dbf1b3979b8732b019159bae405738719dacbc946718944019895831030310315190ddcc05e78f4094b512f07ace3533c7a15cb0c42c34d9c2aae314b0db3))
(br 99
(br 116
(k 7 13 0x21033d010f2d8b48e5db049d8623b0337008361ec286834969b81a3cf7918c976870ec0c2d0b5e46b678291816131d85e69bd3d2710f0a3b12a55ba4ec8409a563c6c0c4b0217f4b0c5439e3d5706d0aea215343633dfc7a42761ac62c44696085ca072a1fc03621a4d77402b491f78d20517a0ff6e8059c0985da4d453213db9)
(k 8 12 0x17631090c54e3759809612c5cea52c50b981f732a1ac30b5d4dd842778f6ac321d9cd5c153c876432a308edacdc9c214067a73318958501b118ecc01848bbab51988108bb89cc42a8c8424ec42f782ea701443c70ed26e56042b3b13d12a060af78c89c19cf5ac6ba91aec4791a92c7b66c26e92a4b790a609cf0d34e13e5c6547f73a58e7533d210f40ba9a5828d223fcbf64adb8653b533c8a9b97809abb180175358051e918aec776264045763e70f0625763b30d))
(br 94
(br 140
(k 6 11 0x16c09d6eeda409eed6cecef34d6ee403f5b21353114a6a76122b64884e9cb90f0d44366620baa4edc41d93d08185713d082aa51087f5b35712f)
(k 8 13 0x6a2385da409cdcbcec43978355c171882ed238abf785d80fd6f94ec0cc49c0eea43f2e916c395fc0eccc4e508ca905a8f7ab8680b18ab8a902c5fbc5be56947130349a135a51c59ad83f81d98698807e5320605966068ff77b94342d23fc3be52f1705e2e77a88590088ff2ef958dfcdb0597e5932a3fd444733a942a461aae19c42ae0620762f610b88f21890a680e0a44994650d0c7bc1d8c4ff6b5cd0bc7631e5456b4b0052148d1da4010dac8eeaddd81643f36ab63d8055b276b033149))
(br 149
(br 74
(k 6 9 0x12d342ed214514627609aea109d55226762e4d402d28e021ef090a92da4bc699e88e17e780331238bfbc2431490a2e697085c60e0be344201454b6b)
(k 8 12 0x348a99134988775dd483d4aae1a1a4c45137ab958570f3bcdcbc6f9e8023d0824e2fe81f3de120c40d2452f99152dac17ba9accf1e9d8bb4393b4a38b569013a90b0b25b73c88ecc434731d81fe9dd77523b87809a8bbd286ab818ef9e86e13bb84e06124904fe60fec0e42454b6b0ec850ec7fa161d9b84e5b1a476a36a012421faa44cec0d1c752b85121dcc27bc210d5d423b0ab8a2779e1a5cc488ed44134ed4d1c9c771d8a60969873d2f65))
(k 8 10 0x9512417798e6559c01cb45c6f951ae968a1685a5634a38072aa74a256cc17c78242d0086ba82b3da981e47f321ca27386f1ab8a8ee17f8a977730b6e41f9d8180bb4daaec1bc04c40c269522ed218c5c627695732b045084d40cc4109adc85bb55cb48b55cad9443f0841c47d8fc128a3686cd30a909a819da382ee1da4a24e2eda47643b984509114c40cac3b172d34a34bca38a93b3a8ae0f0a2af66ce2bacc6947791d3522b138d28e19dbc7d3cdbf2a96957a50d2313)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch473 : ClosedState 0 238 (0x2080040c000000000000000000000000000, 0x33dfa10002000000000000000000000000) :=
(br 139
(k 7 11 0x358232d508db13b9244be5424a35ac06858d30b0ae381c28948161afaae04c0f0994e38e6290f6527303a117cab38071f88b3f3d4701c294380b295106a49020b2043c7d075301c54beb389ab85a32c1c3f70ce9e8870d09ed57292d6388cf3a0a44f0f1e1c43fe2713bb67513c389ddb3a8824e2ff3f04e461396b58e62b209d407e9b30e2f2d5b9569)
(br 94
(k 7 11 0x52169b22737133f69470bc0b9112c26763d81a16014466e4ed22e118149222a5b58522a4ec510685821eb0ddb4510691b4898da069181a264922cf2961f9d66d87288347912c8c5ca6842268cd414b2a246a0d0b09ced155ce10db0e11adb48d221711ac0601c59b41779a195)
(br 149
(k 6 9 0x17692f1165a8e1b9165ad609c572b8b22c4e3bab9b8f21795e2cb4a42d0a6772d591a5e4daca348ac3b01612171167a7ed28e338095322a58924b85a4ea6d2d63699c0d3b5723)
(br 154
(k 8 13 0x1a47622cec2d69470b66d459d86d5b6995079692b0b40b751048b2d694701fc380ceb2e68d6c84db8e36d09c623d185bd66d21e2da654891d65a75c5b485951f1877a10342f4c1a968df2d77eb211d67adaae52548a44e14d16764b8ce7ed2561b4ec2bece27e072e41a16d28e508da76116521daec9e1c63a9adb4ca816948124ed20925227698702416b9025127614d3fa3ceb973e6d2a209fd693d16816676f0d5723)
(k 6 8 0xd204ba809cf952d0562e16cad1908272d244d2561a4b51c16c09a4df2a0368cc717f4b5ac6b4523)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch478 : ClosedState 0 238 (0x80040c000000000000000000000000000, 0x233dfa10002000000000000000000000000) :=
(br 113
(br 92
(k 7 10 0x110c8a44311831110d62316358d6ea473a4585a8607686d64753764b8ae313bd0e5123130a512010a4064632058161e189a6a50d6419034ebf597669211959052031901274cb71064541939224d68a466e4a97673130c50c04637490331195b)
(k 8 13 0x92194583cac9480129190d358f20a404322e1a8242e59c48190f0d570b0494a8c922318b55c2d9880c5b2a53124a81895ca934a42d834c418efb58622db4caa19668b0ae8c0d4a4afac44f484065669c1965388573a45035a540c6404489585729130175735d08520d4d1959212241acd2b29a45190884c4acea7bc8c695045ac2902e52b2032b8b4b1ac5c8990d6c2c40cc45b691cf6259019d958010056674221655c5b31430d75))
(br 101
(br 147
(k 7 10 0x9b453396427e586e0a53aa4f14dce80e179ae759d148c017cc436e08c2205f36701e88928684656019cc1ad68a02014052327864ac04a79784f056b8b15d2a6b15d348a358834220a6888ae260393404d9aba54076b4f79)
(k 8 14 0x2bb3899180aece09bc918687a5f12161252a860639e496b6125437588286b4ab3a1802a3113d2112a860968c6e225c811170d254bc4aa1845a44303444125ac0c912b178353cc674f26587d3d09824ec2b17b4828279895c3400cc6c4ac3d04979aba80bfcfd0e27848125c9881867435b9500200dcb38b60dd62224f0331045a476d625404120048c32d219ce486213b003620040c4ab9ad91864c4ac108424496d0f3f4c43029a4e2a60893c2443952f41))
(br 93
(br 157
(br 139
(k 6 10 0x54bc6199cf3be3ae980579338980db31531125ac0b6538e2f6728c3f676907f61d4a5de0319efe275b3f3195)
(br 99
(k 6 8 0x2a6199cb702bc8dfac6c948d60602339e4b10791f0c6121d9e7a6f16079ab29411669529364fe562f27c2e75473da3)
(k 8 15 0x1958ea69039726c8540cd51c25d491c59164db9b961dd64022a348c5e41da38bc370c5e5aec4142dc89d405ba95ddc75c894e41956702c05e6ba815079512fc64ffaba589609cb72213ba82c0ac3ec7ff539a988356923c313f754706b8e0196c757780c0139ad9f988b67199cfda65412b3966f2a31a46d093757131d40b8c4546e7969050e747cac99c1395d6420bf96404dc29c885918a0ca8feeb46e2521fc0450935e45737593ac57a316c050407c804eb51bfc482e2ba38965e6b6119)))
(br 145
(br 147
(k 7 12 0xae6b03c5c574a9ac440b11d5c0b0040d04a992fc6ea4bca81eae522b9a4752b8485cd6229a08ed29a449a45c1a5354d02d731032239186ab8985e51164352a06ab89ad63ccffe1ffeacf13b80d946b178886b9d0becc6b4723094f)
(k 8 12 0x264fab118096905ba6b4918993c3723889384a3489b665e01217294f470c41443ca55c292f8910c9a04d1da423c251d3c17c83c8eae4e1610e8cdf0290d6421b38c4d39a134691327d581fd2988aa8b2df164321327d582fa31115c1fda44c50c1fe014674f0915cd663a61a49e5e27a3852ae16821781623b482fb0342cc4a423b4820a6a987e71dbc080d77328a9889812354f16596410575))
(br 153
(k 7 10 0x1789e8e2784cda6688ce4290c93c5717a185c48da23c58ae860dc8c478b36aa80211026da029c9186dbb1296d0ea49c57015ac952b826062ba88ae13092cc5c0527b5c5a582dabfc113887f45707f8717f052e37e72024a8574ae7979ac955b4341)
(br 149
(k 7 10 0x1b4591678efc6e0bd3c762a2fe2c694313db72c1ca395c47007cc156d1c8571543270b02a020aa1a0861a99185647358081559618570b17e5b68476d024bcd4b708f2c6e178a9d8328254f2c53370bc3f471569752a40bf185f9b963706e1a45cd76ea60211c5e120ffef3cb0a84713b4f18b97e376b8b4b)
(k 7 12 0x13c337e02e537108a58eb46238972a53b7019cd39150104c0b9d51d3e2c190268e9e0622ab2238985e474f756d1d40bd940d2dd3858da2f75152cc195b208a76985675d72c058a80b150f5743)))))
(br 85
(br 145
(k 8 12 0x19c8a11fece461193832652545b314307f26b0651d84190c4a49c849525684570984e9e28c1fe221204424d42540c6491290d65ff04e982d818c844172d9490988260b89aaa26844474307f94b4a0823948121511ca414471369134095948a5223088998ba84e24434c414abec51068781b66ae027bc4ff1098d230a15d4a51c2c1705cd646208885719451a41a068885606ba8832a07ab94a6869311441aae260255d2a6b4f4b)
(br 149
(k 8 12 0xdcb76a76244c409299d81986472c88e461a2bec7a34ac9480ca7a386d310da194f1da382eae4e161896e533b19da4570edaf4c114a55c671c8194f45470b410471e9da28471895cec54088ad042927372133c15c84dca46d1501ada6a0da26428aa381a3d1354c4d096b3b059b7bf024a66e0b8e3459fa38ab4ba876691a4692b1701a324f085a4c41115271a98870edc10dbb8cdcce088226e0c8356c0d25456b4b)
(k 8 13 0x4f1489c1d6c5149d7116206225607632b61491227551152c14ed89c117acb766064214ba958710797ea3a7590ea52195b12c890bb30d311c7460c8a80d190884115738431559290f011bf1594d9ab832271c422420aa584271278b6321141950324e09c5f94c48c8442c34a1864224200ec4292702e694a948c817218859c8a22821581527b290a0b290d084d208434063da3117547)))
(br 81
(k 8 12 0x1d4ce09fcf0226a281e3126e5a583598a589625a293c7feca026d23b826d3d64e13d1d122795c9c2c4f088d246e70922213eb411ac2235a28ae2d9ac64229a1895c4c4d3582723094f4bd71044e1149c6412482450591938984167024d6969e12a6b4b030965ec203fbd607f48c9c13f5a088ce8d6571a4d75735888962b89ca425ebadc04ba8a88a68123482227313f11c2c11104a55c4c84571a4ae4e189a42b988b61769272115cd62b9acc41105b4a082f277505)
(k 7 10 0x561a62cda459162a6709f6b918d190948278b0509d89a31128f161382747756d4f19c0ee8f72099166c07115dca4868c11e1da43aa297829a3218b110d2ea0fa766921115d71c2709fbc369381882b60d310161e475743))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch495 : ClosedState 0 238 (0x2400040c000000000000000000000000000, 0x3bdfa10000000000000000000000000000) :=
(br 144
(br 145
(k 7 13 0x1fb3200e5a7702a8ab8059b88c64428092dbd831d82d44059691a0b1f5d81f091de5a1fed1c48f03f4242e158404f7813e216a5b06e51c026e6c44b1d424326e12cb544bc2242f3c0b4b1446e46c4a4958811505f6e2768817103c18485707a12042a40b8c69a60e3a6cfd492365c6d40f68b881369030fd6fe93a05204b4bfe2f8b4df2236040e41a30b29)
(br 169
(k 8 12 0x17c782f1f4982b5da3531bc5f16548a91929b880cc1d483b58a951238ac9336e6844e69591e3c930f87bc614f8927ae104a40b472f4ae8d4c6de992476910ac8e0694858c88e29224ae2c5c830596e0b6ddc4091729034bb06958a6b70a82db77134cc269858b9483f420436cfd17105c71c17104932d711c41a5b8485a3c68120af1c54069120d67ea481b2e3b17194c750c4875c750869a63b090757)
(br 115
(k 6 8 0x11816a41c0b2e8530b2242983a9077501c09155723cee0595847148482c68ca8f1248e4594ba8a9510251c459e9482829651a80629892b17)
(br 103
(k 6 10 0x1c2a378bdd431cb40a02855dd4477290a4ae340db0824cffeaa5a6d82a88ea05290a453892b1710ac22f0e2072d18407a905516b)
(br 97
(k 7 12 0x71a901dd4038aab8a97109fb71c7126e36e778d059306ae9c82238ae4dc42cd3a4d54a907170b20dc78645c3bcc8828e2b8d01c2aae0ff00a06e3cac5c4715c68ee2b570d60eebe611c571a1068c711a9be45c11a0712560df20a2b0ac5c055751db11cf3488b88e2b8db72e4b9752f53)
(k 8 11 0x12cf40d6f112562912c2e5751db1e60ff8b805ab8db70560d6f0df22fe81b473a0523cee3381dd48d05f381064490cae544b9248640c570d6b00f1e75056e3bd38d64322e1245c2d710348e2915b3c681503ef82fae17d6fd2fe903d61d43413473aae3b81456159dc0aae028ac5c2bc08bdd7cc07fa5c2b0687aa2460576c9d02c0ab81ff208db51050f46df2d1958b9122f06b6e4ec08be8dd44105c2f67750d7c1a9068328e2f056b5393))))))
(br 108
(br 168
(k 8 13 0x1377105c43b899d420d193f2559973c40d199dd54c2b84ddc5a578a5d41fe04ddc5a8b261685a35a7e67c33bb92fac0589c4f3c25968271377450a5d62c33b59d467571c49641838982a8144ddcab02a5f98676b19d5c4b1f5c45f771307f8757104c0eee5fa252d142449ff6db3ab8771cc1fcaa544153f20d414ee6f9104ef462621ee41aeaa63e0147c054b0055f144063e26eeda164da411301fe03964b40a7528d05c4209b9bcab2d4b79)
(br 152
(k 6 10 0x9ce866161501726218ab381f150a61615332bc2a15815968a26761d45a36fbc0fda7f36dc4a6389fd35d054cfc4c13b5f468232ba8b40b26e21686e2db71286e0a02ac405ab3d4b)
(k 8 12 0x4fc3c88ea161463c259e8689816998588a3eb38ece203e42c4cfc1d8980b33488763eb8899f92225858ef48ed8767e26060a82b2205b5666160f71c1648ed9c49d2471c1fa46d76c02edc1bb8cb47a39b7065a9077a7e7626a35201ce2fa33926e322d614e740d070aa9ddb07e8a9dc713034d635838fa2a134b2241a028b4fc3f2a898fa8f1f4341c32cfa7aa20d0b4fc54ec14cfc540b41fe339336cd68f1fc59121fe4347d5417c341fe43224c750868fce9163cca61a3e337d6757)))
(br 136
(br 96
(k 7 10 0x382ea1330fa6608c241cc75d4b05a4c8187ec930f8925a4e1224b032e918b4af75c7710248d5083e124e0a6471a14d549759ced08272309570b449e6abdd41f3acdecb3af495e99032edd2993d23c767)
(br 90
(k 7 10 0x9d8e2e662371c27090731d74db11c02ceabd08533d49b04af49c71260ff04e46a612ce6385a8eaf2a58e924c91f0424c1fe5367046a60a05ac2c14713bc84b880fa3ed83f60fd480e672b9771c671b6c7672a416345701abc251e8149d76845daa476f7b0a3abc11a38183e870b47a052327094b)
(k 7 11 0x31ccc5cba4980782e2046a6c10164e3453598b966aece32c9d058d2ea587883a5902029bb888e27670da0b3452d2309c7c1d2c75028de2596a8d1405238924e3e0cabc2d4713bcb883d2700ff471f670309)))
(br 116
(br 168
(k 8 16 0x28c73828461aa2258c8cea31b61aa21907f89605bd59683f90551b9014461a46827a91303e31b61a15f6c13b7b913e26060ff1f23426398a45c7725f984bf1339dc1ff160373c2e678522e02cfc58ae3b8298222d44f4de96462dc57dbb92ddb61a4689f8f13031f530cb3b13102389be6ac7a3bdbc895cab089232d3d04edd2c4b0664c4b1f1de2c1514812056e0e2097e5a2041fa0ae22042c2aee205540b09dba5bc8be1dcdc64b96f0148f031f6d)
(br 138
(k 6 9 0xb08fb51045858be546a40688b9f13f5442cfccc054f54463add46a40d0db962d1541544fc4c409f8face131031e0e3e9b6813f1557)
(br 162
(k 7 11 0x36c1f1587b5edb19c271e0627cf4261eb6d1f1aa2235e6531f24c968a2ccb36e1b330d025d58967a0517cb6d441987d2c0fa5eda3c0ea4388986d1527dc5e42d03fd4fd94421f3c78f4e6a24e8cda811e67ddccc4fc984c49a9ba8932088229d5d3db99b39f8a6015b48266608a41c31d84e6b906e0816a8868cae72624d17823ca2cb4a5c403c58cc0d936717)
(k 7 13 0x2716818a2ae4998e6a01e2d26ce2e0148b3522d9c5c2d24f041a8b8852d518bc72904d8e097b7061303ece5580d6f51f6fa7a278e575119cae38b1c4cfc531a8db93670cc613507d9f1c5ee48d098ce1f59e855c27102b97133ed8b819c0ecd731a598b88a3308a33738d0bc889d3d768fcde1b28cb951b713c70d))))
(br 148
(k 8 12 0x14853420da2652122e6342da12042465918b4567dc70d2e409a88db51a11b40e3689849488107eb9156d5444f6c35dc40dc90e6ea1d4425d476e84db00ff81934584949421907c3d19f23e46de0ac5b266980aa61393a533dc70491c084b3d0ee194083fc05204f54e4c4b798ee0ff1ffa3fc927cea63e638a71a0a814973f9d43db0d671442e2eebce6ba48a24bb191742e09812706433e41dbc3caa867230cea20aa60aaa226efb6499dc562d01cf25323810d3b)
(br 152
(k 7 12 0x48924490b225cc090f4a1234250246ed82a8a24db720c85c3d02999d8930fedfe3fd638268ddb2cc8907c83289e5235240c27dc41696931e829819ea4c5c01f7a5c44e3d7899d958464987a46086479633baf4e385ba3cf48c6f02c1fa0a75af040adc8cf411ed9576e0aa21ec49384bb301fb03132cc5ab889e38e107ec4c673d0436751931b7ae0fda585866173b2b0d)
(k 7 11 0x32cea02c1fa019d71e644985a6723890cc2d71592911a595116624364e4599c6a0992e3389ed8680f97291a921ea4c1bee7c4d228d730f451930d1bfe491651619e5290b1de0d6f81a0fd9316516191504e0c81f7a5c1a261bbcc7989b28d417f83489033d533b2b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch514 : ClosedState 0 238 (0x20400040c000000000000000000000000000, 0x23bdfa10000000000000000000000000000) :=
(br 144
(br 142
(k 7 11 0xac83fd4e070a457260562aa61587a527ff0b2012900434576f12006c28e01b3c92b12b6f016031f26cac590080454c5fe1fc58a9e94b683fc725cd3493112e621a476b214428685396c2948582931058168309b92f)
(br 152
(k 5 7 0xb2b045b74aaa856a71a2888db905978920b2b33)
(br 162
(k 7 12 0x5f8c87ada1b291bcef428a4651c19158021991464a45e8205a621a4717807791985c5b8b87fc9300a0803fc1fa53a3eccc22ebc69a60dd08a7b62e6203f62e1ffc360fd3929064cfb50f4a4ae242ca888acf2b1e4369e8ba38cf011e8b3cf512f1f)
(k 7 11 0xff2280ef2332d0f4ac0b91b260ff0fe02a649a29b24181893a661333100467229e8f2f65f390b1397f08e2b51db11c6433188571a01b4c5c6c01406128e34c0cc5acd336cb127eb4cfc121ec6978f82e49a28be088087ce457caf41fa7499980b84f945290101701291904501291b164311f182c219476b234125e0ff0678e31184328e2f1e4193329d341))))
(br 116
(br 142
(k 6 9 0xb85ac88070bc8c2e386813c72f11e066ca1434305840c850d214a4fc29170b05c03e5625623c2d840ce529c4ccf910d31)
(br 162
(k 8 11 0x26db069de1c9140e3c09c783daf6d807c89c78183d4789a8872332ad325536d3e7a3e1b8e0da52720187c82f26080fd1dc9fa1dcf9e9986d03172061ea88f86682267e0ff73e228053901f22620bccfd7807130b4ee417918e533ff80b3e720fd04c55790aaf3b63c916dc13155e67e3c24511dec20ca8dc82ad87bc2582519ec298233fc3f9519eb98325f8b6241916b08322fc64368901412917)
(br 147
(k 5 8 0xf5441a2615b6c1f0d3105af216c580882854f4deda03f4b96b1f09)
(k 8 11 0x90566409b7854fc09036025113052e654088a82e0a1b415ae661ff5c6d153904c6637862da734e7a1885c172905e540ffe727e171307e0087e9c0e72120b8c4172905c1b3798e082f2a05fe7e170c47d8f1f818982d2fbc8f217038e40413dc8bc063e120ff07e26310e4f2123bee4592243602522fa6820622f164502e6266008f4be7217b16be1ac2f167a0329f09393585c049c0b998bef2188f2339c849722e02824885c2f905e469c79c85c1dacf1eb3036b0906c392f311f55))))
(br 130
(k 7 11 0x587c05816550389310161a264491e9fc4819583e09a09a6d9022022d0f81a585a0340e24558f40c7c821607d540481a0815808b43e06960685ff1043eca0616625e1885e3105e0601988faa82481988bd042f0bc242f2647ab72a8198a5b58d607212322b0306b310070901cc5af2c0c310be3201b9e5978f8732f411ac369adb60662004da1f03094b95)
(br 151
(br 152
(k 7 11 0x1d8da1ddb9882fb0950357dcd087fb1252e0662d609f6be00b73420b1d8b56d285acc4f49c0185816625aac43276565d84ec7031682fb1567dd43593828de192b0ffe0f68edc494bb5988680289a55bc9549af80bd9708ea31a33d2f)
(k 7 12 0xa4f4f6561b4f49c1245312190307c03412f3f02747daa83d819f45b121637a585e6982eddd43425c688d413f950344e13a081386e381a27315519e1f224364e1a5a84432292b0b1705e306e71df42e458647d65807a682019043e3e9b297832755285a629c7bd72a81c18aa7b1ec5f63debbea5845a710fb9dd320c1fb5575316b))
(br 165
(br 67
(k 7 11 0x1fb0b4eb8e1d434530b2b07a4e00c2c0b31c4c34ad74757785cba1d45426062defc3d150f939120fb787236190d31054757112cea2609c2c825b8de3d15751540d3d1f311b4ea054f56e262abcae978b92712cba1fb0729606aee384b712e979a607be63eaa3692ea6ba3d955d4c5ac2f03e62173caa872098f9e504028e4252c35f983ea6795d95)
(k 7 12 0x1a369381b27171e52a09c25ad2c3c9781b5f1ca4cf32a820285c2f6b1b403a9cf47e38db8082f0343317501c173aa987107f80a7553933c96e178a9e5b57407c0cc40f81ca8520640cc4ac04a590431358f88d27e91aaf135d2fb112c8275002c984a5812ead63cca82e43624da49b5ba9887b25955e451b04f60ff22c982f3d6d5dbb))
(k 8 13 0x1c92c5bdfa8c3e2609ca85e052562f3f17f84e430bce42f75ef0bc552092c6f3dba9123e560f938181383fc2c434b0167205898f87b89179bdd434c4f33680b2b5315453097501f3153055b634311ec2c1d958bc550d74259d5c45300b431a0faaae83d00dfa8d8201bd9723e62d6032065d3103e06098483e0f8990d74bc2585ebb1a0f9cca8ea5d0bb7342092e44b8092e7d1f03311723e5ed607c09412f12e5412a07722f8d0bc242f0967501194197b07f607091f03316b83b1))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch528 : ClosedState 0 238 (0x400040c000000000000000000000000000, 0x223bdfa10000000000000000000000000000) :=
(br 135
(br 97
(k 8 11 0x280b061355c242695d2c00ecc722b52ca01d144d548a8ae0b82049723b5703206624e06e51651d0a2329b8e8185751732b0598cede8c36193101be79d19acd5c15a88164b19016a2362a9d4169a3a1a2584a2604bbfd62d1cee60d09426744119ac455b321c94f59c230a973e79d2a5945a1981f219aa4ecb1598182575258cc0d1dd33d151cc0ec6a584a468eaa825092be58a6250e8a31a019444c7333a9052f)
(br 113
(k 5 9 0x1e564252a2b07a2d188669d57590d09d0675ce453eb9984d2928bcac8ea584d0d75)
(br 105
(k 7 11 0x114f2963a83d33ba81282ae0c86c3302914f2967502a96d1a29e50474a402ac81d233d075d4340299936f2559343607a465a93514b03a524286ba8615f07314a2d196ae41d934147)
(k 8 12 0x8202cfc0a8952c1141094700a1204a59055c194544a96411d023c9aa93823d188e5e7a15c8e1b3aea13a3d47a3013df268222c4a8e11d549c17ceba804f5cea0bc88b4709336a3aa80608cbd448b3684d4938570ebc90c17f78764d04157c08edaaa3685ea3524e0bd1486334101b427cc546de308e2f09458d0c50d2c23e0eec5173083463911c5f263ac584893119e9d44e1ace08eae1200fd094713858591507412aaea02409068eaa80d851792a5842a8c32128e2f41792d))))
(br 139
(br 147
(k 8 13 0x5d35928d659254ba6bb10d67235b3928283599a753fa144f4548235834940a92bc8ba178c5ac2ed08c65414b414434f44a239ad04953582e085e2e51d2a062395d44310660600895ccac331297ae82d030ce06621e4cf5e1881dc9725ed6114f2152d1e4251539054f3ae0b7cfab89166467ace1ade0e6ba064c4ba06560555cba3104d572e8c4f4cc59250d001033106266250d6b7b)
(br 153
(k 8 12 0x16e6215c954d87db234631e134cc4a8be1c944380c051cfcd6028f582519694e43928a7cf4701cb0ac5e2be51c312c4ffbc952385f1e09654252f0a51cfe1c3f276544e8fecdba7310335e98821f834ac0fccd660614f6625890d310b01b8e17ca81286e38bd5c16f12527e3041f8fed4f133a5b8fccc8e062383f5389928698ba85a6f60856271781fd9e86856271787a1a2f909c5e0da72511aaf15989122042b8e313d0db35d)
(k 8 12 0x178fd045d151ac8e2e8a88e759dc115d2a01fe5e7e6b2cc2de4f6138ae23bca086f1507a56f6055642725548cb15059982ae9d81a17c8a06822245e474a8187a1aea08e950309435d49512ae8a8ba29238ea1a068a80d750b90347419dc101a04632560d0cc24d9a2b581ae81aeaf6196be066b0330306938585e179f8362f032a5ad042299aa40599aa784059983fba93b5d0531)))
(br 143
(br 97
(br 144
(k 7 10 0xacc91d2a12d3af6258cb522a724e9728e2f2641f912c0c34c40a9b81c9b896022aca0d0ca2b12564e88d7167410a769a0e352c46ca9da24e98baa869ce9836f1a03f45c2c12c92a2cac101535e0c7f69d5171a905)
(k 8 12 0x2e41504e54950324d44bc0b1712ac1b911b2a5ed6166756601544156080a3868474a8189a575100b722f6b0596b2bceacc2ba8a386a58d6144068e161051ee4598b93417470d0569a6b04e54bd9c034ad341300aa3524d4704c475481ca80b54958b9d883099782a4ff2e65615fe2cf4b9938b85ed623dcc9d0cab225d8808f319829c62a6e560cc149cb74a815b60144e3d1c670b34ea91982982959d6b03015599d02a028e330d31))
(br 147
(k 6 12 0x25417c68c5ac549c8da458d1d0052fd89454050c52ace02a54547212a28080b16254546b0e82b6b783a105164d17820d61d014505f206b5845011c40cdf02a756474e41d8b7b)
(k 8 12 0x1282809bc4982e0a398260f58be799d0d61c86bd815acb8bc8088e2b1bcf61a3d8e85c48760b0fae20b8583713f68e5ff129963b05dc6a4068b8582808ce19662662a9b82af938522f2540c23858b85ed62c8599d24c94c13ca380868d6058bb3982459e602ce15835ecc5d4930740414c98177105cc46b0bb380bb89b9c914041433ca8664a8082b7800474a4148764d1d142933c1003b650ca85cd61495d2a1735b8817953b7941)))
(br 145
(k 8 14 0x2f044ed97823a7f40a4e125aaa0bd3a0dcbf8c25d41126e154de0c24bc184a45c7e0f84a3858474a8f9d8bf2f9685a12544147c06f8fef09470aa4684969485b12178ac7c2c12624ad741524802954b5643f8b291165212ea3a3f894197c5ce4e9c929b83a0243aaa95bf0e605424a56494b423f681d18406128f6e254ab7a58563585a3b120ac01fa7253123a160eae92a710ac75d4358b21a4a16434ba06aba540d6b9d254ba6b33144592909aa220624a42903393a841accd8041f512b1d4b7b)
(k 8 12 0x12a16aa802fe0092873cd024e6227a0567a0366a288e2b370f804db9727a0e92a3a5455bcb91282f2cd4a7435f18e4945ff182abf391d0101fdb8c6812723a84c750984a737f6e12847cb8cf44b9a2391b537f960bc242a427cc090ef1c683d0184a4e12722a58894094720c6101848ea29685e54ac92a2b17d885e4a0e503275c9e98438996a412a28e013727a01308650bc26345539511d1f05)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch541 : ClosedState 0 238 (0x2000040c000000000000000000000000000, 0x7bdfa10000000000000000000000000000) :=
(br 139
(k 6 9 0xba2ea282c01ca80363ca948a96b37c2dc75d0d0ca2d2b0b25449a0af807952d2f712540f607432a5203dacba1a079782b5d0b67)
(br 154
(br 108
(k 7 10 0x128071237882031f5b0e55b470d47480d6cecfcb42c4b56c2d1de3f7f0337190dc2b3d37cf227d969480bb4d537afa5599c6a1b62f2c0b9b62c0b038d47e3c0c5a37cf2e2499aa08a21223f736df280e351f8184823ff7caae6c3a9775f)
(k 8 11 0x10a3836afa385856e603fe4607e87eafc7033962841c6a0bfd8e033f5b950b603951143229914531531c126646ba562ad44729680d6c03631b45b6f230da06be8e7601c2dc0c244581e39a88f8b0c85a38733db383681e39aca8ef8f0c616a20fa6a3687fc5f29109572918fa63688c0c7fa90a90ffa3c5f21587ec7e160fc8c1187fc23cb02c3f35218c2d1c522e6392c117c77c03f5147e067612c2995ed9b4a3b7230b5d0160f9b59c778fbbaf8ee63192747a258fff121912ccede6d23570d))
(br 159
(k 8 12 0x57b5823c25ac0e549344a7c1f39b592641214725427dcd064cbc2b0cc3e0b5e41fd85f642b72a0cc065625a38584b4995a54ec1f49868877d21c1f7f03158934ad1a0879952d2f190fc1619914dfa3d9cee60d9d095e31f12c091d82b1ffb5c2d754c24ae9ae968a35a55e5942a57434a96b124ac55e0a4c928e3d8a60e01f96b0350b98ee54b48c0d43c45910918435030481aa913f67d090b4705a5e16964c28e2e63953b6299e63ca117066218923f6411bd866213503099529)
(k 7 10 0x52058243f172f0d45b8b8fc2d1c356b0ec3db382099849a81ca8872f03330bb88fbca40599c96461aae238092f06ab86605ab8420ff07f741f413506d570d0665d6d0541d1c2b9e979d891090a41a05884255c17849ac1b170a55cd4350ac241741c3fa2a7604a742555f59940d0c2825e3e06b78790f8524756632d4b1945))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch546 : ClosedState 0 238 (0x40c000000000000000000000000000, 0x27bdfa10000000000000000000000000000) :=
(br 141
(br 107
(k 8 13 0x3e3c8fe41f152f19e951f0be4c003821f034703e2a5e8a01f21034724ca25b579789af815471882843cc5ac13508021f1bfb42132a0616e54ec5f07f2150112aef011f05fb08f80592c3fb9a022a8a43ac55e2f81e950103132f1900c4a81b58d9012b10a0d81b1802e68e1697c258f5847c6d8240c5fb88fe404bc443d3781e5e07b1c5b314703dad0c2f0e55418d3b1c2b3f21017fdb884ac33e45fe0ff9acbc1c49afb040a9c82a420ac551404993182aaa3e360043e5615606325f5b951d)
(br 147
(k 7 14 0xf1fc9780e1b0ac0bc2454b40de382f05c4a47f01bb76b88a2afe9b02e36228adf8087f1c48b7e2a025e41cb41b1bf2d70bc55fc1505c6efc7c0c52a2a1f30d0915bc646c809bca72292295bf3d006b1bf8f41cbf1b1f1100d311543)
(br 97
(k 8 13 0x8e039788e2f2106c2b070572a1b34c1d543b8ac1c771b06c2d94741c43aaa060841d550308e95030bc4c3a3f9a716c77188688e9503dd0621a2f930bc16196065e26188e83af8957b1b454771b2541c572386b03952281a2f9789e589503006631d388ab1d3883fd643123a5774bf2fd642f254747f2318c6ae9c188e80395710755036150d054bc130aa3858c873950210d81b1a38358dfbef2452a06bee63f97c7ac25e008421b632b1540e1b0d11)
(br 157
(k 8 11 0x2f1bc952d0b4deca3a055bd0c2b6081d072d3d9484a81bfb040e83968524a81bd8c807f58c5a1a75818eb03192f4c67581d78923186d1af82e6b10c328e16926be6f2f0e417d85e29833103f2d2f07304ee631b1d610aa1ac3c31910a4632b4e1481e8444a70c6440c69ce65431150389815c73580d1531430315b431c8532d114ac45539540fd99d4cc418d39827e73220de5ab61995ca82d2f0b45f39125dc3f605f67e092b071d3d)
(k 7 11 0xbf010ab038b22d157cbf1585f950322c07fbcb8914642f1ec641b1e87a49df808328b7b29029038b5f1d02e3602452328e0463c118701e5a52168c978da07a5e292db70d8e86d4715c15ca5157c15054f652320bc1a2a861e08e52130908e262e27d0cc46d0cf2f14968aedc741c1441a52ae22ca40fd9c852c62b1d1b890b)))))
(br 139
(br 107
(k 7 10 0x75444a98ad83f0707a54bc25e681d2fdd192abe16cc465448ece8472e9d8ba5b3120cca891d156f10ec3190897603e4ff120bcc416e6de0c43a2a188744c9603206621d950105d0a81cc52ab60941c310f4a9796bc8d604a8c81808bae662108547e0b0bba34c8da28ead82e9d8ee03317347c1)
(br 147
(k 6 9 0xd255fc5d2502b5d4ab38d7792504a731fd914162a5a05a42893d114164b824a974952e92a0a99d747fe023c99c4433ae858310c476441d4482b1d3d5d456f)
(br 152
(k 8 12 0x57043d3051202a3fb873dc76715e1a2b0b11cc10f5bd6c56224113d6f0b53d5b7bbb0f4343d3c87f1e96b045401e55e4534ab38ce210848b6f8258864557c0fc8576a119ac72af9256d2a32f60662498b7820adec0c2d455bc2d835141171c16b62b821596c5b06af82ade02d6f059c18e1cadecf4ec7b1bcf7524d0b5760622ff5ae082d450b5eeecf42d89254920fe540bedecc7040d6c0c57d82063045bd237dd9e868497b03196eedecbf619dbc34f46f892b1d)
(k 7 11 0xde1e41c74793786f16a69780d1519c297907310f20e3b12188be6f2f0c5acc1025832d070d8e82a158d8958203afe2a054741cb4313359c0e8a96b057c09854ec154a988072d158eb7c4895670d69a760261b221ac7fb2db054f6072a626085637d14b5827b910ac836181fbdf2d0b4332a514adbc1c3d8fd6c5b2b951d3d21))))
(br 135
(k 8 12 0xc10f29abe19470e832110643b824d8524a5a01c3657450a45e9a1d5f0441e0cd34112b8780e844ce8c1cb5827a4201c2a5a0ee0a582d8e8bc1c4d4711f04089b832112d0bc4d475f79410075b2f0bc8c135cca2036b02157130d0e6b65113a2173131b4821083a297af8570d0310306a2b587f452b8420e5e32548c4090195875aa8f59c048386c84bc5f0781c361a2204b7f2b844846c328c36508c1834e1168ffc612420e1082a515e6216507c30b41083b2bf865517b151d1f)
(br 143
(br 144
(k 7 11 0x1125d2ec15994a8f8026f304de42448bb5130465150d1f8f04b651f02215608f86810bdc4948bed8c614480214b085313820425312f67204b01710884cd4a3c4b4fe8a8ff9132ff94fd87f8d4fe90b28f95801fe0332ca265945571210662aa28a81f2fd8a25b83216f016455bc141)
(k 8 11 0xbd84008f69a52008c81fcd381d7e240bc0c640d2fc13032f5f12a5e11c4c34447cc11047c06e085e0d1f451154221115bc4417109bd82269611c7c328f8382b1f453d8ba17a544c17a0a6af82f174a841952e898421f00505341f05e2e5d0345191042f0635d732b18c347c44ec17b0a240b09529011ad7e24358b72a0282f216c1abe1914e0895897b08e762f0ae1a3c97af80d63208ba6b02a025e9503190ac792f04c96930d111f71))
(k 7 10 0x227a0e9280e25670261d0701d9c3f8c8a8f82601cb4a20d1d6f0741481c76240a80385b02522b123a1605b31953599e16ad8ec48563e420442ad6c0c649a62092c1310328809032b1d5d79)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x40c000000000000000000000000000, 0x1dfa10000000000000000000000000000) :=
(br 132
(br 129
(br 98
branch39
(br 133
branch49
(br 105
branch59
(br 84
branch63
(br 77
branch70
branch77)))))
(br 139
(br 113
branch89
(br 105
branch96
(br 101
branch102
branch107)))
(br 149
(br 133
branch124
(br 137
branch138
(br 141
branch144
branch148)))
(br 134
branch168
(br 144
(br 137
branch188
(br 143
branch199
branch205))
(br 99
branch220
(br 94
branch234
branch248)))))))
(br 129
(br 152
(br 77
branch259
branch273)
(br 142
(br 136
branch289
branch294)
(br 137
branch310
(br 97
(br 172
branch323
branch327)
(br 92
branch341
branch352)))))
(br 133
(br 144
(br 107
branch365
(br 97
branch377
(br 137
branch385
branch391)))
(br 136
branch409
(br 140
branch420
(br 152
branch433
(br 116
branch444
branch453)))))
(br 131
(br 97
branch464
(br 137
branch473
branch478))
(br 134
(br 137
branch495
(br 141
branch514
branch528))
(br 137
branch541
branch546))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x31040804010000000000000000000000000, 0x491118400000000000000000000000000) :=
(k 8 12 0x90e189856e8780211311f4f53107407e4df607dcf82f95ebe87b983573274f535dd17b5e7331984462c10a033e7db501466698f1a7b5ea5e01ee66a07f6e635650d5a25f00ee802443c34618a147dcc42d1938b5310c5c46182f092c040f0b9ac4a489f1705cd31a0d5843c07b0f680520ccc24626ba7cbd10f0b4c78bfd2341f0a0fb00a1204402a227c3fb4ffb998fa86e83fc961085d0f5c76908483f8312dc2fa725e84e0a9fb09ae01850f1d2d)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch560 : ClosedState 0 238 (0x30040004018000000000000000000000000, 0x1491118400000000000000000000000000) :=
(br 160
(k 8 11 0x36c1f645b147427ed81f201f77a5a81f70bd257a2c0f95e93c5fb3e6d8c4c5e50125a42c58e28bc51d7d0aa1fb4683c8d45a255f3e22d475a2d83154e2812071472168e2698b9f4f0e4550934c3c0f831d6120d3e0f086612d459bec12f1c63320fb5fe8997497fa0bfcad09612fc80090e676c2fd0029907e887cec25e1c5c77a1c6640461afc52f4bd51066b243cf2647fe97307fe83612d0bfd99579cae67794f32af618b13)
(br 76
(k 8 13 0x478781f23e9a7d473678aa2082de81b451c8bec99d22c36aa0f91318a34c7a0ef42f39b17d423da447cf98de9fe74c014671e4f9f0240fc9443e14a3016f44c5fa2d5ccc54581b64b98983e407f207cd19f46d8a62c5c2938728b06c13fc3faf22650a020780f9131893f34672648f43d0fec5cf8132fc8d20f03f6265e098da293e45b480fda28e4aa260f0022663f9946aa1266049565e733bc1baba31f2758e1153a1fb2771c4c130f3d4c31309c561)
(br 125
(k 7 11 0x62be916388dc68ed0e838bfd1bed02e27690848e90bf6f40d76c6fb0ef4c2899478daff440f693b1e03e48d41c08eb08784e7d0b5161b9f23d7fa458738f34c746d84c49d22954722f544c2568c5ccdf61d2e699db2ff4732727462c20f9114721f48b32551d15473961c954241b31e313)
(k 8 13 0x72c5062c227c058a2307c8620e87c08d87217d18bd2c99906bf39108e7a25a4f9a3d31606d46efb68b2aa8633097e43fb09799e04a342f0790b08370b4609a148561204ad8d2ce7968058d098c485090d8261e19e890b5ae63e1791a469f53a265f9116cf0fc68cbb74e8820fde389916fa72469f47d468aa26efb1b0fb322d13a2661730e138f1815f503a218514fa821e86214bfd8d1884c5f902a51391989fe1e0983d1a5193fc6c738b04c1f8a0fb))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch564 : ClosedState 0 238 (0x30040004810000000000000000000000000, 0x1491118408000000000000000000000000) :=
(br 154
(k 7 11 0x3735c731244bf82fd01938711717ccc04310bf401dd04712376e84f3125b7596646c25b283967ddc515fba30818ab07d78eb2399047320f03890475e6f162b49712309b9cad930ee97e40bf59472b2cc8c3bd03e42fdaf05fb9e328e227f81b6738b280956658915e65bd0c4960f95f032b4be3fb755a3165612f)
(br 98
(k 7 10 0x1842193fc07e490ed400b38994280a181d33cc83f248c432b40a4f9f10c6701230963143450a285018e93c5d96240fd68ef615796a1d2781918250519c7413d84c5c41d4b28c3e23ad6537)
(br 82
(k 7 11 0x9f20c8b03cf8ba340501c0a679f0905f0a17eb743c3fcf8fc37d886450fd878652f83988ad670910c05218781fb1bee34ad090fcf688633d1a2c7f03cd4be3c0248d9d8a0bc586f323a0c51a173702e5f92342e3199894f)
(k 8 13 0xf28ad4091f83e3c8d4f31474179898a2fcb4819e482fd0198a8b27671fd848cf17e80c8b270f2645f945c6c28cf57ba427ccec89e246e28ca3656328f3c5fa0ce1e2b59c26d49e0622c9c2715f867f315164e9f9ed00a6a6709dc42f09e2cc467693243e02ab59c26d4313487cd156b3c7c295e33abed400b3c782e9f7b3e006644e13c295a10c1f0cfe3513a7e4409c4048b2722cd63c32cc803891bdea7916c51d7d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch568 : ClosedState 0 238 (0x30040004010000000000000000000000000, 0x1491118c08000000000000000000000000) :=
(br 103
(br 160
(br 134
(k 6 10 0xddbd6c86e248936a0c5f4db13e5899917b124f8bf6bc16ab67c710e8c5f456b6f9435cb55ac727e95bb7b226e6398dcad8910c0e392d02ffabdd61)
(k 7 12 0x2b48607d8717d1d1afca07ec0c4cad219c47307d906258e5f47403168dc258e765cc11ccaac0fb8913026664e99d0c130ea593e29c0c4cfae23fb0120c8337d81f619c6101a582fd0e48606e2021692cd90e40eb5cc4cfc27cfb6aa789218a78907d85a39a252c4cdd03cfb123a34403ba891bb88384f9f5c7455a27f8734280df4744c9c89fe365cf442581af898260fb35))
(br 72
(k 7 11 0x227455a09c0e27b21ff44355f0ffa2ad27c9ea09c6a1fb768fc4f659c20c241e7db529c89071d2b4232d01e244f242fda9a203af8984a9aafa24336280fa9ea1323af113d27a83f7f135b01fae551c49647f0be9987e0f4683fb7d2b4c301132343)
(br 61
(k 7 13 0x1a2ad12c6a27fab43105ae6897d4f0b5ba89009d10cc8cb45b13d6b989ec85fe9b84e6342ee813e51386201c725a9d1a89ecb983ec3506c35330d41e27245693c661b0ab5ad12fdeea4c1b0dd5409dda70d9734e89a352c53e891a9e1d7a83827ad39671cc2fd0bfd63364044fba0bf4dc374ce9c727a93c55134b06a33d10789af)
(br 182
(k 8 12 0x21875ea3d59cfc34a181f60cd0c96258e59fd443258e808150c25aaad20e52ccf1a3e8935e5eb64fa499923467392655584c53c33ee93285309680fb3702a98824cf32afd189072144303ecc439218cf846e13fc9e1d64866071c83ec19f0b2d0cb407d90e74468c53c0fb7a90cdd5390cdd07d167274fa157d49e07d989ea07dc6886671d4b14e431cb3886d2188cf1a394b072620933ad73)
(br 50
(k 6 10 0x851845fa00e4349b392f0c1189a34135ae603cad2589cf95a4b6383c126601c731a5692c4c1e092389314ce5688ebc0fb37)
(k 8 14 0x6c813d92704d8c5fe8262fdaf09cf50124604ad89ecb98d22ff43d1b0a08607dc48ce8d5e1ffa48d3e85a27b216ab49dcc27f9b217ee8bd46c8983ef742d12c5aad7329c96072d8ce242de886a2700d6eecbff8c448de64c68509c13d97330ce627274e20703fc3fa689988d8a3983eebc2d0460f12568d4273373c93a40f3e9988d0ce9126e24b038e67c0f6b8e4d1093312d4e071c918138ace8fd))))))
(br 119
(br 93
(br 139
(k 6 10 0xc42609f0821693e8456902c68024f1732c96e14e89eb82640a74fa623612c0b1a7d0b996e131d2d3a2609b4cc4e48105fb6924e053a8a1f474d29d3f2f4427fe10f)
(br 163
(k 6 10 0x744b133ac0fb6487f849324ef5ee8a11aac72cc83ec13c9074d930898b809c24b4eb242efe328240fb0936e04a983afaaac92712d3ac90fa3aaa174f)
(k 8 13 0xda789c02557adcc9d10bf842661a49fa07db24f7550745c47aa85ccc170fb44a61fc7c2e4229884cc7f201fe453114c8a1e348745c550b908420b8099d5c0932310786a45008d82127c835d119deaa8f73527d3c3313c3b02022fba0e67f1f8d7b819eb8f85c052c5ea881d03ec9f7b327297fb9e1a80614131987c4f28a6492aae60cc62692744d14099f53e2e4f82554d4134fd993)))
(br 108
(k 6 9 0x8b2ad002b243650f4c2034b367757c4eb28e29ddd9332486218421781c310c178138ee8430fedccf50860626023ebd4268a218e53cc4eb2f8f4af014b89)
(br 98
(k 6 12 0x72cadd0100fe4c53a4b65568f8043a67595bb263292b9862024ed31c90c50e6443250e43e430506a123acca1f6918eb9d6653955042b99fc7c7f00a1f09928a350f0966a4f1789)
(k 8 13 0x39150d7267c2700c27858f7d113c21a9c7749300ce8983e0fb2625841cc05df63f93d262517faf5274e24b13016504ceb364f4ca0b9f47d13014b04cc624164055a350303f5ae60e6746200d6b28260998c48271ab2ee8480103398d43165448e138a744cc3ba1eb6009d5b980bbec4eb997c4eb9c98624b068629d25b980b28af2181f603ba098861e1f5c432938d4021f0a0244c810f38ee839c700634fa9613e7da327278bd5b27c07c89cc8083e4fe480fb017331891b))))
(br 91
(k 7 13 0x6e8732d0b45521862376a9e12c1721b886f7417375f0a3628bb88264e8b53d541d4b0e25f9204e21e449c4714ebf9ca184b07c8870236ca258b6e21b06cb41f7ee06d943398c4836333709e230708ccc0718b2c23f5fe743119c0a196e48671d388677112c6626af230ce962284ccd7c3909c5a09b9878d7538467e26ce86efb)
(br 95
(br 109
(k 7 11 0x39a248f67004b60403eef55fba38d46d70fd9e04339a9fcd973dd7115bae6ba04b41883f1ae6408a6b78d4f0b44f0ab99fb3a18dd7335d240985dcf1431468628d0bb991a173180b3a582e39878e61f6b5c31213cfbd25feee97e492c503c153f2a8319f0bc083fb3d42a4f24b2c683af509673640199364bfdcf0061421898187d09f28d4e9dd732d07)
(k 7 11 0x96dd0d407d97e041aaf9ba3707d8387a0e6777431376740f3d4c4d3025a8627844ad9247fd421eeaf81f6e3ee409ba38c08d846f503eccc1316802360fa2e3a00abc4f141d08c3f0113674b073d9579180f1c634bd137307d802075ea2c89a5a15bae6ca72efb1c246eb91ace3e19c048a339247dc40e3380959008f9983297c2a7eced743ad))
(br 87
(br 143
(k 6 9 0x31086e2811f07426078c502865a4c827654304c194b554c53c0b555fc0faab9fa89e1084c1e6abfee01f0a04c1e87bae646a7cfa1686209dd132701f66a07426461884c1f602efb)
(br 147
(k 6 8 0xce167741703ec04e449398f9ea2f899ea920997e4f50e84cb42d04c3aca468fcfbea73ee398b64685c17137367d1)
(br 151
(k 7 12 0x1cf74020269d02078c50c114c4120e4308abe07dc096e480210d9e8c03ec87bab6048e407dbd61407d80fb1189bd775ccab2ad648621bf8864e03ec86025aefb0042ff45c5fe848bfd7d38409dd132fc80e09ad9cc3c810c42e9e35027ba0203c2e09c356a1413dd18b9b3807dde80fb01003567f2ac080fb072acaa071541e997f432dd1)
(k 7 11 0x3107390059c3e7086213078f80e70a043c262043cc4b7241cb5dc4f5e10810f1d1021ed2154e4e10f312df7156e60b9a426fe2045c1fb85c44cbf2154fa6918f08e6e200c08780e730f826b602aa7075fe8a63f131767d101e55809fcb4131f4260219f75fd6c1304ce41304f750a1e39d4e46cee6efb))))
(k 8 10 0x6600b793a00b886c38bf86c7c6bb88e236be0c46c4ca9bf96fb82d0cc0433730b5ff5c1ff860473710f1c401399983f132ff492fecfa21fc7f015b005cc731cdeafe5a1bdcc0236efb1cee60ca7267736f03139275c21e5b921ccb43f96813011fad826e6ce0056ce6069ccb43ddf60868fd7083a131fc9686e4b1ccb5bade0865a4e07467132196b980fb0e85a32b7664e62602efb1b23))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed3 : ClosedState 0 238 (0x30040004010000000000000000000000000, 0x1491118400000000000000000000000000) :=
(br 99
branch560
(br 107
branch564
branch568))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch589 : ClosedState 0 238 (0x10044004010000000000000000000000000, 0x21491318400000000000000000000000000) :=
(br 99
(br 125
(k 7 10 0x1d83c26861d84c1e6a3840d430f1c21e5a0bf404bb9c4dc1f8a6885fa679443ced1c454bde1373b0509a0e550762a039543b7137a726c0218a883b152a876e2c7a206336e21e4f8bfb17ede2264d16aa210c5ff9f1f3aae07cbebf9d142123133c4c5fa0f87f25f87f845f0fa1878e399142a79967f9e64e83d4d8a28714847f242b3c07d81e21a199e1371b)
(k 8 12 0x364328c5aee05d87cd8fbb81b1f27f9083e19a18650f0bf451b281e86be218a2363eda4d87c1f079693fc142b8bf23b430b4339b27f81296a18363eda6a1943e08f268bfc3f3cbd156d40f27da8841bf104666ea3999b3506b364d9d8029b9902a760a97e516c611a0a0bfc4cbf21987d5d450f44bd0163d1620ab82626a586c0b4201c4a9622c5fe665e804145c1b6197c6e32d068e6c0fb0ee1b688420133411fc5))
(br 114
(br 109
(k 5 7 0x15c0f1615e2f146a0d59c071ae28bd5b17ebd5db405c05c31603f71a2d8bb395e5b5743)
(br 121
(k 7 10 0x2266c898b05a8b591dc2d27fa2f9e74338d5b4677724d160e37e5c2a3137c34e366e136ce1b030339e8395c55352dcf22c363acdb7a3f804259c6787e34679f57612501d16038d47e7203f617c9a8d8153f06c3f6ce004142425bf8043769ef59e0e2e1f8244edfa2415678d26ce7679f575b)
(k 7 10 0x16c6e0e2dabc5e298a3c83e6f6712f15fc6f1cf865a0e628b5369917c6f5e4c8ce05cf5eadab89b16a69362d14c86b62616c4ace26cce6e1f1b8d133365b57356d08b4b7915d7c5b1f0144a02ad968135b17c6c4daf8b65aae6a4ff)))
(br 93
(br 109
(k 6 9 0x4b01c04d55455db457008d7011955d2c9fe2b8514c8b96c0420454cf12fe8626d2c89155fc034c80f55cf9b16c950c9b12b6842070aaa25b570439e33e6c86061e4ff35)
(br 119
(k 7 9 0x395d0c50908d9ca990509f621e1a7c07d90e64d410a1827150526cc34ca19a8211b05414f73687de141a19a93ec3c27c122657079a928072840fb4bf70124e03ed42fe2180908ae13ec9cd9010503c431310c1307de827b3420d84c1e0fb355b)
(br 104
(k 6 8 0x1178a4ea0d960796d9426ddc361e0f4431ff9573c94d7dc370d40213ed459e1e0d86a0e2f6248935435bc9)
(k 8 11 0x77c91120e03e24ee1b35224aa1b576d027676d05fa3392e2b2407e48ae0bf49db4148c7b86b92367ba5832fbb249cf735771dc9667a155c85276d5f00f0533867c3070ce9d655732d124e26f5c0ff8281c076b929ab6857d72a8ce0f1b09b3a0e03c9cae079aaf81b17e857ed50ad82a550d93a0e1ecbee329640b81684891a89ad89a038b84c5fa20543125a868072bcea0401a1651dc07fa0624aa5f350fc943))))
(br 87
(br 109
(br 141
(k 7 10 0x388626ccab9ce6778a8c7d508829a07dcc9d8674101e4dcf431f49a09332fc93e093c52b1a0f0677fbd6cd097a33ec898760f07dad96aed0481c0f2ec069a8fb1542fd258edbfe07d8719504df41ffa683c6d07fea60a2b83cafb15fb43309550679601fe82ce0e8fd9b)
(k 7 11 0x12cec0e3c25f90a70f0af09dbc833c902a7e86cefe1992c1e4cfc33233998d903ef41f65e89ada1808ce4b13fc8b33809ed03ec9a77920781726e59d837d81f62e17f60ff4d674307063da8f258e24bf7204f24b27f80e199da4d07e11da4d07394a729f398db466ce61a1409269d932633171c91fd02151985acdd78f9da135b4357))
(k 8 13 0x1bc4509f20feaf9aa1a0803cf75c0e6a2d87c14463cdaece2b9468af22b82afb689b35258ae821395c5b0bf41e6a360bf471338796c0ec9f61da86ec3c2fd17b42b6ca8601f364e0fab8f151b884c1b3c9dc3cd57fdc3b2843e1e57057f74101c67079a94eaeda04d42b640a845b51a6cd43d0d943b0ec37078cd5e6546078ce2c5730c3f21350ad9181bf11b68c218ccd66d16be16c7c2d8089e2c1f7920d66c26cd55c94353dc01051a8d80a3c9acd879b2792840fb1b34207d809a87c006f5b343eeb64ff))
(br 81
(k 7 11 0x37ef263ba088bc50e38ada19c4c4171c9230cec56d1e4f762a58da8afe12ce3ee33b68db92ae4d936da4e136ee095c42637ee4dbdd04d57c45e2b247706a0e4b1c413079a8dc9807350d92a2fdc1f61a80e03e2c5801670ae0167c90bf201fee223f554bf339b354117cc31658c1c71186ab8a4b186cecb26dc7255cc532de4630fb3bf8b61f1c441e19b356dd1)
(br 96
(k 7 11 0x1bc1c021bc820e20936da6a01093f716dbc1c36cd96cd40286ca325fc2db7838048cf70dafe19db70d144da4f24932741f3625f7006af0f26ccd04d57c010bd5a879acd85f351b22602b64ff)
(k 7 10 0x6492601f701bf79306b36da00a088bc924fdd0d94209c48b13c5230ee2be298a10f3e6cd5047709e2f240dee821eeabb89e28b4b3b886772086cd7dd7c8b0af8a2ba1857439ddd26c7f31a6d942ba1eeb8807c9315049b6d09a0e26aba1b3802962f9b4821040efe710241e4d3316bba65559b35d1)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch604 : ClosedState 0 238 (0x8010040004010000000000000000000000000, 0x21495318400000000000000000000000000) :=
(br 119
(br 109
(k 6 8 0x1f6fa130f9ca855e8180fcfb9a48d700e7dce2c7081f285d91cd242ab6f94072693a4555d91357)
(br 88
(k 7 12 0x22c8945d68eb1e84e0aabb2c4fb865250bd156506c1f62495a27b31202184bc1f8544a07eabe068fe01890aec23ffa80a26e63e04f3d0e766342e13f64073e015ee7a0e81bede8b52710c0cad1f4840bb226055947b8fe47d433d0ffa82a9a87f40e84d949c8d09b98260855b02eb8d4f612d)
(br 95
(k 6 9 0x22c490548a6a17a2c92f20222cd57c7300ae6923e6b87a012f0062eb4450a97e152f914d48bad2d)
(k 8 11 0x179eaae27d5c04248bd7cd48bad0bc07f536ae4d8dc48cb17ee04dcc36491f3dc2f5f15c7c0122c9221b64bd7c04d5dcc27935cd247d66748b568bf47e9e55a020c2231603f6060d5552ac25ebe248f8aa153e9061acfa6969985a08d731f4907c86331248410c19f49f65bae3dc020a2fae63f360088d3e8fdcc7d240bc19f43f07d3cfa7f92d390425a1f7cd4207dfb8923181f63e82b98f8d84d124547cd350bc9ea13f7571d))))
(br 109
(br 134
(k 7 11 0x26c9b8935c4d96f5d3f5a1ce6c152acf9ac589a5ecf8039bf535c2555298980fc6fa8a69d1343673d40f89a1ab9ba2d1b8251f7304f99b219b44d0963486ce2a934358d9f034913eae693e9b2034d05527edeabcae8b13c5)
(k 8 13 0x116670d4ae4583e50b3e04f8a8081c595fd401faa4878cd894d439a4eb89201063a64d1fb9b3807dbe88a21888d534ec1e87dcc238a0a2d86773250935b36628ecc51dabfc1fa208946bd6cd98a0b9f4ec1fa46817d33e8e8fa0fb02fa67df518afa56bdc3f626cfde509b7ae91345fa7d05fa8b05fb8a266289aee76c635d148d26b38cf5a45fb89a2f89e2ee8039b129361bedea1326cfc589bad1b97f1407ec5cfa4d3b3507))
(br 121
(k 8 14 0xbe15c5f9550a8d9f503ec1cf1050bebf92243fa24fd40fb2257c6c03edeb866517d5b13367ac5d3ac83b0da080e051161c828bf26a2719c1d06b4d301f24d9a9fc0c7f6113af9ca4d9383ecdc432fab45f20d0cbffb5224051f5950d5a30afd097a0fb1268b3d4d91a7d1b26d268905f55b24c82194150c4fa684eb40ec5ed402cf986842fca0c4297e67c433b4d0aa0e1b135f17e8e644b39067dc51d883670703fea3184e0a0c686dd940fb1b1d)
(br 115
(br 134
(k 7 13 0x1cbade6056b8d7594583b1a1ef196d691657c507b5a5f184262cfa968be5ecf97afa617ad0ec80d8e85fa5a5f06cbe6f01e2d6c3739928833edebd40bf4b41fcadb0d084571968be6b96bc85bd71cd68724d0995f1555940bf44a7a0bc957c6289fa315367d84debc02968b6de861cdf42dc69ae86571304ae604fb8d035bf5086b62fcb08b2af2b8b6258d491f)
(br 149
(k 7 11 0x2f8152d0f47c2d5f590fa2303e18ca6a499bdcc4eb6314f43e0ab64b45fa4684e11a10d44e112b4cae69a0b48c2239b297c4c1c9e9846f73f5250fa0fc6b983e362a85f14765e807d31fa986f738d671d)
(k 8 11 0x1545c173eda8af426c8bd5f56e98bb3fd8233e83614d19c57c5568991a56cf93f6a2b67c1117cb45e5697d6d8684830bec23312cf925341e9842d3787dcc97d654155342baa89e28d45f670e6571afa8447c6c62af84b5a3d49d130eb2f991657075e4f50dd345f13c535c252d62d6aa95a09c19eab62b58a9a130bfd494ad17e8745c20d36b425f50fce505aa657b7d31d6707)))
(br 129
(br 103
(k 6 9 0xa8153e8b883610bf534d45f110a161371256c2fd12473f5259516ca79f01f6664116dbc2ab0abd7c7330abc946cad84ee6af14e4201328de642505fa5b95619b4f)
(br 99
(k 6 10 0x51c20a198acd830c685e7cfa05fa0a4f132f04c254d03a724d3844a2e0a5781f60d4945c1f1442cf829e98199a8bcfa0d3584bd09fbcafa198c24a265f9)
(k 7 12 0x1e912be7a9242c8d554bf2093c26e271a8e22301051bf23d06efa8d0511a218938eb8b2af0746f1aaa9f3613524493cd9d8a0a0b8e69a132fc803012c8cf1a03e4c249af4f251125f926cd322794c3066e0088c13538721713e34072789c1c4ad84300cd8ce1ca4c48e85e08c059c615393c09b9be97e58a4ade3149413cd8ce4613d245f91f370bc5f909e278a2fd41)))
(k 7 11 0x151286cb403b3af809ce83b788b0f8cd7c178f8740517cd4940113c0a355f17ea1a084611ad86ccda783e363a1181f64a0453c17af8be224a05c447430a79423a170ca0a0727898bf5045f03ec22284fae22f8dd341d5f97c6e263603edea13e8361374d17c61019b89838a1210fd42e202fd19cfab96e26aa1b2b6af01f6e67a277d3644e2a99cf5a1614d4f8bc5))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch618 : ClosedState 0 238 (0x2000010040004010000000000000000000000000, 0x8021495318400000000000000000000000000) :=
(br 107
(br 102
(k 8 15 0x314245f909c3e8c278b004be5e078350fa1022359b4d27c182ba6e983b1a1a86a3a1e11f69a0fc749b7a2f13d5c0103f9c5111a87d08430f01257d300422350f1d02f050d888d4ae008d451e28887d082fc8ba793f40f03e844d87a6c187e4d00211c50906b16008468c353ad7623361e2f93cbf21180f355f13f20fc8897f6b08c90902257050446a1f1e0be40607f627dcda88e81113e7a69d80fd09f5a1de4f5811a306a1e17c8c4ad559bcf3242a9f97a283bad2301f42c9338652755c513)
(br 81
(k 7 10 0x3b0300e138d8e8550d9aaf86ba20e4d4360f85d9d3fdc13af83e221159c3fa2ee3b87401d10aee213b38c227e123066ce71127853c2f1cbb661571424d1cbd60a1de13b11c90763a039368b55353944903125853c13393ca762226c3e233b3ac3e234927ad)
(br 99
(k 7 11 0x1e2f6285f0a314cc850f7d1d2270f18ac9991d3a4afa22609f736cf31805d102f323a192ad991d27ef283315b323bcba604fb9bcf02a022b4741fce8cdcc86613ec75441f63e90749cec64978360549b438a663255c3627b24378a3a008cbc9037438b9a42af90a2f2ee6c7c3b8f8bba1c5a30f61)
(k 7 10 0x1aab42fbb88527f9a8784fdd331f41a8795a3ad11315c5f689a9d869ee230d57c356493fc457099c50b297cd50c19c8f24428ed0d7ccc1aa18ce17f7027da4988930a3ac2eca33919de48399b458c9eb4909ceeb4748b22e14198d4bf2fa17e42fce795a46451302617071a8c91a81fa5fc99013bd189))))
(br 119
(br 82
(br 93
(k 7 12 0x1c9a0d934df2219f84399950aa438f2682e0dd080e4505c8a6a87ce1e1350c4f170141f4207824861707f3428fd024571a43c12aa07a189e2e4fb331cc920f23e40f17d90a4f90222e4399066278b87c7f20f85cabd68fd07c170f8fe4009cf7cb74f2a8e61199eb3fc80383f41107fb295a0499aa89e111f134d73f07c3d0c038486a1e2e4fb1d03f9218ff414c7f2ca4e0f9b2aa43735b)
(k 7 10 0x13add194d55a15cb6ca0d47f2c316d94bd7c1c21e9d7756b98f9920d9aab41fd9f742dd56ad81b2bd0992618ff08735a3a649cfb639c2b741f64f08e17f0095c9b35a10f893ac2e26d7d5ac90fce9160fab83e363a07d5c36660540405ff469b355f177361fc5fe85731f23c8101c90f11))
(br 92
(k 7 10 0xdb981266024b56c01f666e6508781d2ded8501247abce81f090b55c16a7f42d326b41fe0ffd063ee63a36c3ae6bb03e43c568f86c84d6c483f92196a9f90622f941f296ad89856f39647c0f192ad231d19262ad5b890cc1f1fe44fb1d2d49)
(br 87
(k 8 12 0x18b9a646c1f57324bc3149026e621de8240f89abe895a006641373026e609bd6675c030d40fb2125a0b43fea3de644c6c07fb3c461f5732443649185c6cc280c7d2474391b23a120046b4201f60235e57d3741dad4915a9e730148603ea2f4e7d226407949903132fe35cb55ae637fc31e501d9135b1322649698fa1327e4fd1bf20fddc0f33b62649e902fb4cde9244985030f)
(k 8 11 0x2d0c9937301e7f926f9444cf00ccc4f5b2d830b48b17cbc0f110cc435b2dbd0b49d392849a13cafa06992e60eb44b627ef282d391f5921fd22d9cc5bb21697ab606261aab49b458b6748b06bb25a3a008aae61a85a869eb7ea0199456ad8687959086373a7a93a0f1377027ce8766ce6b5cc0d83dcc7489bd66c445b024cc03344b7b22df28986c8eb996fd4d1851a21d5101fced173492d1f))))
(br 125
(br 99
(br 82
(k 6 9 0xa12f1342672c50991da13b6349a1b85fa26361420ad32878cdc38809a6a12fd8e9d73aae508744d0e83e2f9e5949937a12fd81b1d013843a17a6e84439d8f0f)
(k 7 12 0xbd2f4ff3a63e9b6261bb443a77ca6283cd1078aa711d3be90e6cf3b0ef4c570dc6cd105407ad1d1c4090b93784dcef940fa4d99d134c9fb268e9d986852044fdf0933b6761fd3121787f51578e9dbcf9b1d2266db4c4de93b731f21456cc95ae6262c8dc3a6659ebf913f474ec9c1e66f3d0a26c3c5e265e936a24784c9b5e027b41e0254f369b9e762fd))
(br 87
(k 8 11 0x8abe3601f65f0754e463670a1b78ae30924cc732f81f6360fdc2fe2d9c3ce020741e46098ec1f6e670a7a18f857012264d073b01f0617e5f4cce11b6265f90d73eb98fec196fe3bae4de13844d0be5839da1e8836308ec740f184763a0fd05fa5693fa0383f477ac27bc82fd430049e071d1714e07d101fe0fe69c86071d2300e261d6881f638a786579386fd8686ad5b0bead492b5f45f61338b)
(k 7 10 0x398f9ee1f5f04c17e9de89a2218573921bb8f9195a1b0be03dcc8c7dde6c01347e8f91b985fa0749c2fd651bc98ca01caecac2345dc2db08b64eca072464f5ae65684e3f038c29eca2fd8b)))
(br 121
(k 8 13 0x1aaa85537270bf467076dd5f350c23a5a16cdcdd1f0bf64c2f8bf407cc5429e1b96fd4355fa706abe1e0d66c3e2ad9c07fcd87c7f6509c2359b03c8acea63b123616e0c5f9d6886c03ecc55f83688382627e89a4789aa81b272b8d68455d104c1f61eee3389e1b03b281f644cd892f53442fd4489d3f244a6ef40e83d95841fa0d81c5503ec1fa56bd4be07d83ffac0f0e89c0f0eb08be2fdc509e1b67204766713d54bd13d8685941d0c3129ef59b3d44e0fb5b11217ea784d3527aa86a1d07178b)
(br 109
(k 8 13 0x660ee241c3e8ec1c0f8762fd9b11154330b838aa2dcd97c5fb166a142fe0ff40857d75f375bc4917c921e2497e554590af8673dd08828264d3d426aa04c77120fb0777136e603bc3b70aab4cee7ba1d8885f903e0c2783d6c4c0acd97c26839ae1efe762fd1cc6e9a9ce6c3b1101e2fc899241a879dbf8f865a79960e39885997f2dd70f5d74f6717d0a409b603357d0aaee2f83898791a56a850ae57d143b21f81fbd2679f4ee07db132fc87fd735c35a70f0d454010882817d701f6fa3a41fe174d073b8943)
(br 129
(k 7 11 0x4144d97e50c4d89c15dc1d1981553ca8a1330b673ae1b9d6724c81f6674e0ccb71217e82fd37554f9b0d4554f5f8b0f269394a80766ce53d541d198a8833b0bf413e0c69a7370bf44db089a763a721f4240b97609a1613ee280fef4c24277d3b33050c33602fd1330cd9c87a5e0b81f78a198740ea18fa0fb3d134124e0485c9a2fd3b0711)
(k 7 12 0x2a7a6a08c5407d8d96873232db784e230d44eb61a81ccd7c2d83ddc088781d5519a785f5517c6e0fb071945a112709eca33a6c8c26a842e9e1b83fa86e2d5f28407171161026461107426be308aa269e2fd8bc5)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch635 : ClosedState 0 238 (0x800000010040004010100000000000000000000000, 0x2008021495318400000000000000000000000000) :=
(br 93
(br 66
(k 6 10 0x13da9f3e83c8915d446993f445e9f6848e9927bab5928f913e5641672444dc0907a7c5fa7b8fa15ad03f60d40b12fa30887122a4ff25)
(k 8 13 0xda01f64f9923dcc8f092504ff055081f6b604ff56c78499807ecb63fdcf00c3fdd90122fd2dda81f95a866592d89765cc6c8bf56a2184ff648e8f71fc9295a7f5b1bb9a7e443024e64a048bf4733715adac90149feb7ca2601eb407a1fb8435b1b8222fdc93b0592191e4bdc332c8991fc89f63ada3ac4fb1d27fa484d0ecc81d1fcec807a7eca213fc247f274b28ff427f83104f693ec6e2515a2b93fe84c914d060927f89adf280ff53f60915a3aca3f93a5b3d6377361))
(br 81
(k 7 12 0x4a110223e3ac8b46329187602a48fd6a082c91bba4c0ec8e6423a319472ad43b32198740c8d25041c9d86c1b0ece5cc4724890929e07d97e4c215cc1f64a2b5240c907c87f41436cb4656cda0fb82b9184724eb62b268c615b19222ad7300f9ad9b6d)
(br 99
(k 6 8 0x6b469b45af802b9b69364ff1f1d7161e814eeb49f10ab2678bf4ec2b86c76641d8373ab209fa763ae6098159d59024ae3b1d0775e2fd8bc9)
(br 87
(k 7 9 0x2b689febe05fb462493fc57d1bac7ada32c5d686a050855727f92814d05968c5fa0d57c3527f878ed5a93d2476b7ee0da2c3398ab4cc571d84ff4904c92851dc58e89f1dc58bf432c58924ff5bc9)
(k 7 10 0x1968e4c4bee6d3141dafcd8bead19d5acb4682568ad9f8510c3aad3b0d965c564ab44e2c04ffc332fbc9865c530ccbee788ce35c316d972416d949fe2c8b347935b1603b658bc528c7a13e4ff27c5b2d6807de18fa13adf7250ee0fb32847926d10c05710ca922741f8626ee4ff03a339b0665b392493fc0fc98bb24f25ad1f73)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch641 : ClosedState 0 238 (0x800000010040004050000000000000000000000000, 0x2008021495318400100000000000000000000000) :=
(br 154
(k 8 13 0x3b8ee0a3690724c528c6e5fc97b8a24d26c4a1fb6497c2f1da0d689a68a89a212d687ecbe7bab58a824583b1393860e368da32a0e2882433be89a25ff757344328b50fdc10d7ddf22183f4339f8ee4bf807a1e88762d0bc760b5a17843512d02ec2af8bc91126c5e2fde84eb7f46fb9f24d129b0fd93662c99eec989bdaf23d442b43f63fd901fb1feca7e4d12b5b6f56cad33996710c93167ede87ec67f86fbbd9f15b1632b6ad89df757614f)
(br 138
(k 7 11 0x15a0e56848431fd988862082ab89f050155a120d50c3c71024ae0a189922e648d43d0ed4df601c6a86028662083d68480a03a198f6841051885f4517cd43c28a0abc786482a2992ad071eebead350155d3456b241cae3a5a95a0ee4de95ac9cf09b5a0ca865b92a256889e1c9af11)
(br 82
(k 7 12 0x32457f706a822080eda3a3dc1cae209aa1b282d6d231924107082ca6b5a03c218781e090fcf69069f4d0e838c54101f424df75702d89c9097dc430d93656ac97ee2c07f4bc658b10e6d04d57c7bab8f757a10a1f75727e8c931ed0cc7bb7f59c1c62de4411962cd45c20fbabcfa780296b6866134125a0e178bf20b5a3c4bf247a84bc164bfef13d2d0f4175f8bc911)
(br 178
(k 8 14 0x325c4220795f44092b8280a38814241ae88443cd1570fc80a088d4241e68abc782f90229ff0906ba2110f03f6af423dd7c35ad15c6ba215b375e56b188a68f23506c069a3debd5d3c0500905569bec3dc155a56e184f69341c64afb45fc6d1197c77d157116be4590744d41b3b9a26aad1e40a1bc91185011370bd47125f119a203d6cde78253713e6c8b5f0300f5a648886fb1706ba23c8d4443c7baf81f9d1570d4369ac60f9)
(k 6 9 0x6a360d988371a469791a5f904408998fec241a9bec07088d63445344860e689a85a239e1e0446a1e0787e40f8f0cc0a17d14d1350887d08ad344d66c5f031a3375e9a4f83)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch646 : ClosedState 0 238 (0x800000010040004010008000000000000000000000, 0x2008021495318440100000000000000000000000) :=
(br 82
(br 129
(k 7 12 0x4a27fb242d3781593c2e6378de649bd6c6fc613fcde37928de0c661241254d1fa13da38c274c741c2201e7c69a700a070bf22e16cdf6d21f926c18cc2fc27b474d42d09fe2f9b8978cc91a8ce3905a70e4ce64c59984145b38a127e8c799ed391d4f)
(br 125
(k 7 11 0xd4223284433235703e861043eae462795d7c4f10ccfb576503e1e371131046b60d49fe11204465df0a1878466607811eb04414e1d3571b59c770c089b8cced063da5d80cff69aa10f01f27e9db42d3571324fd0f1d850ae354317d6407fab2be6615d324fb1d1de4606a86de278749f6caab5b2d)
(k 7 9 0xde770be0a328ca6e50af8330ea796bcb681296829460741e865a6a4ff10c5f7a995fc27f83605f5733ac6e7a85a4ff2509fef55b10aee27f85a3c9dd950c3d5c0509449208793fc1e6843d7cd41a9e4ce5a17c143c929686918adb2f1835384151fac3a74ff7)))
(br 72
(br 134
(k 7 10 0x2d56cbb5ab98361697932568b5cc5e27ca2b5cc5e68a855b3e0f93dda268eeab7d46d19f2431f7107445b1059eb4332d8721b7d1ee4a3368cf9ee0393fc33029e5b60cb6f421964cc6e5b0cbca07c8cb7a4a15bca07cc69926dbd1d49)
(br 141
(k 7 11 0x4ff2519b4424337d214761e6883c0f07caf43443e1483199a21f7aafda103cd12fc19a213fcbed1bd03e67c3307a0d245f3b4d20c56849330a13f5b613fc0fd10e6b53f77afa13fc8dad491d0135a07c932733f813f5b69fb1d7d1fe0ef47d4f80f90f850b24ff076b524433dc82bead3bb5)
(k 7 10 0x79114f267d11342613fc77241b4df8da214c24cc09848fb7a34ef524763b5a37b44132483a7792074ec1d49ad07c86506d7debee3297abf92067a1bd5b04399bd2dd17f1eec927f8430f33e884d3443f6266209ff7a4917a2feed5bfe68f289968c9233b2547d01276bffb50ed341b82fa9a203998991a3b0989fb00e724fd7d1dad73)))
(br 62
(br 109
(k 7 10 0x278a2bd3b8397a2b41cb424199e53c0e358b1a4ad07198cfb0ff4071a83e50b3e348cc0efa385cc4356a7833ad07132fc80ec6cc89ea1268760c3be44de1bd00fb26b9c2cf89a0950fa88a64a789b383987fbc211fbc20f91cc4d50ccc2cf93ea1f51439223f50c45771357)
(k 7 11 0x1f3790bee42e49175a0e60fb27de8c3e507e4c3b54909fe024b54231c913c6f73ad135b02d796d1c2f23527f84f1c55c6a4ff2f8673d19cb7d7dc348c5cc9f4901c240767ad250beda428c5420999d02352dc90ce2d45a79166b5a6605af2da3c8d49fe2655d067d0c45a2609f68d8539a4e485b09fb7d733904d9c350cca60e120380927e84ff8d7349ad1d))
(br 52
(br 202
(k 7 12 0x2ec9f6b5007d9a93cf47bb8bfde81d2df287f63adb443b7aa23d49f67a926d45b688763bca2b5ee4a618d4f77f27ad8433389e883bc9036b476f66404cbf3a25e822761ec66881d3dc303c3a6a075a332220eb45fe146f0f89ef52b59226b63d7dc0997e4cf5a4a09fe6fb0463cf76489879ea27b483c029ca865f92f43cce27a268b255a3fc8fcc956cc8c9e116ab4ad3b511d73)
(br 192
(k 7 9 0x7b9bc13c93dc13c910a864fb0f33ce613fc851de48775b323a3686d21cc9ceb44f09fef573f72505f95eb181e0d43c265f9cf00f162fc8f2071a8793e1367990d33e0ebebd42197e4ce26e7a213edca0d4fe4f27d89f6b3219f61fe9eb944de1843d17bbfccde8fe3fc8fe1f9735b)
(k 8 11 0x7f72de93e0e9db19ea09f677ca5ab9524c9209a25b0ef2dea889fa35e8fe930a3f9bc771f5ea87a230c0f90708892bd4fad1eafe4ff79909fe7a93fdc188dece4a330ec76b4f51a67f447d1d92725cc1f338da27fbc84ff350146a708b5e43567d1086688770f840f0ec28665e8e9681e10c1c223a7792708d17af0b984ff689a86719f870d3fdc64964cc27924bf2672519c9f0997e7445ecf97b1a135b07267992d8fae6106860e763b5a9fb)))
(br 42
(br 202
(br 78
(k 6 10 0x34d69ee428ef2407e533b604e0c26b4dcf70b87cad6d252d83497e412fa3aef53227a20a3c3a211fa85e12641717cb4cef241f9c2df6dbe9c9a6649fb38ec3fe80a070fc8daa29909ad1d)
(k 7 12 0xd10ae263bef0c9113712b46f43b15a2227761b8942bd1e881fe8ea4c281f571ee1fd0f9b4dc2fc95f4436de8ea88f23acde3ad1ad09436d68e8cfa386075a21fd573443a344740fbeb0b9a8f7369b9d64a19eb4742fc95ccfa29e6883b1d6882fc95c761fd0d9be48bd0997e4173bad11990a35a146b41dc9c3344f5f70ef255cbd7780fb99355b))
(br 182
(k 7 12 0x1b41592648395cbd0c911bd3b63124b60aeb6caf1b517eda0fe97e59c308dea8876673443e9243fa07cd6838433b570775a2210f45ee05f97d014ce3383bdad4f990ec3b075241c3b3244ff68f6ab9ea7d324ec46141d134ad1d8fe81d8d03aa20fc82e0fbbd8313c7917e4720fb324121b1d7d08c22024621d4fcd69920fb3b73)
(k 8 13 0xd1131e2a313ef074c30889822fb7a1d926143e84c7fa26cdc3ad126de2a35e9287e73c251f7441d098267d07d9ff4c93799241d69b8131bdf6b47dc91d3dc0bc184cfb5a4a0bf2fa13d10fcb98dec92b5ee7be49ee02d684f7d09e4f19ee13e6cca07dd68ce13c983371b486f7250366704d5c573bc91f516672480e775a3a7a8122fcbe88617e4ae67ab13d1991b59264993860e06fd4c913265255c3b01f6fa6a1f4ad13ab735b)))
(br 182
(k 8 12 0xb509f9bb5ab98b54cb9fa932734909a579f0eebc3b30c76ad47c986311d83f5a6ee60f9345ee70b2f2427ad992e75a346bcc913eb56c9f21e5b47327fb823920458ce75a6e2783af527e195a23337a00f9af01f3325d89fac62b6ec569cdab99d96a0deb25b1bb46d5cfd40dcb76aa22c8ddcc37da996652427c9046e37b4664d17b90c3b4fc83a253490c3fa8a3c83a860ed68b95ac93315fa2c92095e7327c9926e13c3acad1996d1eec9cb01eb41d03ec9f326489f5a6eb77afff)
(k 7 12 0x16a3c55a7a3444fad3d27c8def40d1134fd183e6d441022ca6f7ac60ec9f65183e42092883a21a9bded780f90823fdbd0236a76f5cf1876a5a844eccff5248ca2b95a261d7ae19a2ad1109f25a99f6ca9f7b323d6d4c907c9a2c94a8c9c31df896a07caf6b51f27b80f9c901f2bdad370f15689a7e492f59973)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch663 : ClosedState 0 238 (0x800000010040004010000000000000000000000000, 0x2008021495318440108000000000000000000000) :=
(br 107
(br 81
(k 8 12 0x15a369db2de8bd0fe84664088d6f40fc95a260f9af00f9088bfc3b350277a099d86e78ad1dd5b0636a64eef468d7a4e98ef135e8230a13cd108898bfc130fce78eead1ab0c8d0983e4d111993dd9212745dc4f03d6e98573b0444c115115a0e356186aad4f08cc81f118527ef2824d695a1fd0741f20e64bf82f07caf4c91a6b5253c1db2916be24e89a81832a7fb8d42308e481d07c8728b350ca929e11ad61)
(k 7 10 0x15a35192e277338be6a1e1a99861d691885af0d49e06be4a01eb46a74b6407cd8183e45f56b44357d41de8c367385dc77094bdd1c5dd03a0e4fad1301d652f8d31dad0734d5c1340d7cd4ec34632f477a63466c1f68b1f285e97e476a2632b40fd19be90141f356485f9ad6111))
(br 99
(k 7 10 0xd15b8debcbf5b8ddcc5ab9bd4af07c8733b036e7eafffd302657cf0bf17f89b983b730ad2fcbe8ed474c0bf3a2a20f57eb22be8b993f794730363ad1cd076340ee485f9d1431444299276e6c6b3d210d5ef2198280a4ff0bc5f9ad2ec7337c961)
(br 78
(k 8 13 0x18a0281f7ee2352466cd964149e33ad250479212fb8d84ac901ed7ddd1025132fcb26b50c573d7dc23c906f36098cf2a248292d68fe03dfd0c16bf895647fddd17701d1bcd89427cddad695a1bca86e2d1b0b417d44dee8dc5a12b26b47f77d11ae86ad2541e4e9c53de47f12b38bf5b12828b22ffafcfe38928db2b68ae792180ae204862721e7843c4f84f64c2aeee2483a3339ad10c02a3f474d95fad937a25a4ff)
(k 8 13 0x9fe6ea4ddc3b87f477a3339c2772d6d0bc5a861a5dc863682df764b45dd147ab45dc3638a1f0bf807cd7b3c7ffe9837851274c09a886f0a4fde512409feb65a2626f3c3368d7faec9eec90b65a4ff61570dd3fcba7d4099279544249bd781fe7d49be5dbcf0a2fa2d8b44c32a4cb55febb22d87d9b17f285e0f916a77e8ce4fb19c3f7362f1dfab50867e4fb5bf515bea72968dd240c1b47443332d1bb0a78f7932b5a24a12ab40fd164a18be07dbd4ddd17735))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch668 : ClosedState 0 238 (0x10040004810000000000000000000000000, 0x802008021495318400000000000000000000000000) :=
(br 182
(br 153
(br 134
(k 5 8 0x8d18a0619b1456c4cc98a07077a0de643703492b4ad3707f01653dd93122fd61)
(k 8 13 0xd9dc1b07ddcdc0054def121b17e893c5250012b8bf7148c12477139203b148139cc60f921b651d04aca097dc230eb7c4844b2fb8bf50c03e04662982fd452683e28dac52690a614577194851dc491222b28bf50d7c953dcda23134944d17e88a1d9254c741c1d8bf41c8da2353cd7b9b93d693e491dc8642925145e869921da1c4f0bf833c9218084d4c9d9255c07d18ad89991360c0bf5340f942cf92431079e69f4d3b07d1))
(br 129
(k 5 7 0x55a43b0dc2fd390e53cc51105314720fdb241d170fa2241fe9a762f4307)
(br 135
(k 6 10 0x88f8070611b19d08788e283343c90454d15c8a1e66228df621f68923b4d07d112468e481e3b430709a764917c37656157194be4e27ef50a0f81e4dc561024bd4d3b1105)
(k 7 11 0x1b6505f702fd0527b443b8a13fdd926e09fe005a396860a0772c0e894c41e36096841de8f082fb8708923bcb1d0710c9b05fad1a38108c3bd1e1051a3c2679312688661f037e60d8a9c2cb331da182815178ec1c2f1d82e48533495c573254c745425349c80f8a8e8a1530f1b15c5709348ec1c9b02fdbd17746c35e1f33c511))))
(br 177
(br 102
(br 154
(k 7 11 0x1ab181ab187ec549a3f0d47e1f88fd0fd9e98603f65e3b4fe87e22cd43f7b6c60e0098b5632b18d83f5fd8bdaf15d86ac613d4f314c5090ee7eae138ce9a763bfb4233f2f0506aca110c50113b28477c4fdb6c08d79840108de9bee7c63678c77b86230f)
(k 7 11 0xa1d6709066124d0bcc6842f8d05feaf2be349f90f0be062683ebe0c030f41e05af15c37d879358c079a86cc51782c298a3301c1e6a278d8a10b99e8c2701cd8283e67c7f0cb9203d6c480ee490d8aca0209ece86f75685e9b05e2cd57cad6482e508743f144584769880a121711e0ad10f00c27d87f6a23a30c1cae319a804cf274d3b))
(br 81
(k 6 9 0xcf44d407007654f68b39da5f2543a9e37ee2bd36675f1cbb60f81e8bb811b455c3a0e089a9a21d91b38d177389a2235305c9)
(br 99
(k 6 10 0x28a6474c5d1193c2ad4297a5ea898d0a4fde90d19b994281ec613f2c607c9a37a7f9074c5d1e5db192ad9b04d0b8a4e1c86a0087f245dd0e2878ae1b06c1507a9e28e86ac53361)
(k 8 13 0x568266a32594ce2fbb88527f9a8786a6603e419b467d077a0d70c35a1568350f68ed898071af480e35033b0d1b4467b8d57c350d7249fe0d57ccc05284d4670dfb9421d8b90eb43adb465f79b10a61650548e2c30c8f84ed3156a48ca00919de48e8db0183e41997e426f0a859c1e17e5f461942cfbd901cfde9324cf281e4c97e7a4e150ab7649b01f31606263ba7cd92fca2e1413f79409fb439931838d7a4648080f0b83e41c0735033bd189))))
(br 99
(k 7 9 0xfbb8ae3b430509b5f4306f37a278a6c7cd40501c0a5e10c1cbf210c1c0a775a18c37993b224c25f901e1f611b97805d121805cf1f9bc909a81050bf6c915136258f1a6bce429cd8c217ed7839361f33c5)
(br 81
(k 7 11 0x765057101c070568b3fb80a09c8d9c053451fae3921388b675f0ed26b383e8bb8508efddc436772842fd1d0e3eebe1ddcbb64588fd9b0317b362fdd13508b3903e0ae26a33b244ca7c46720a4e1a8653b170bf61ca3f724335b5a312719b0cada02997dc89d103aa6af236707ad)
(br 87
(k 8 12 0x2186142a1b382d41d9d0dbc10c671d0bf594f48b5f350928a05fa0bf5ffacace339170c3288f9c66428ec7433b28bf68f2427f86a862f89fe43bb12946432f93c5fa325360a45a6cd40d49ec23b65671df706765a309ece0505fdb38ee8c1c5fa1ee0a4e4f0e4d436de8cea61da1838ed686a0d49e3fcfde86a261ce6317ebf90ff4197b3e0e5ea7d1b3833e48380e6b163393c67056b41c85352fc8c96709ace21d68381e07353bd1)
(k 8 14 0x15a1c66cbe6a003fbb258595c4c97704307652fb3861652f9a8786a662fb143283d69286a0183e40395cad2fb44d67c0e9abede8e56c93f4a12f7755a060d43c4ad1db13394071af4823071a819d8682727e280bc760acbeec97117ddcdd344c55ff10a363d12fe1807f57d0c8bc90140e4fc524fdd959c31a6f4430dc437368b652144fcaf44c45b2b0af9a84f670986a0a118cebe389a247360f5a2fd))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch682 : ClosedState 0 238 (0x10040004010000000000000000000000000, 0x802008021495318c00000000000000000000000000) :=
(br 102
(br 177
(br 154
(k 7 12 0xde28070bc1446b422c9f9b073501ddc3187ec9e2b82a1e882a45838be2193eac6fdc21a6d3c3d078a89b3526eb4ab1bfe7a860e2783cc662d58d83e144b43f566c9943f7e0b87c867a30c9f0fb1189e6c15b444b7e46d01c36bed121bf8866296e2c0445b297c9cd101e2cad6d0ec039db5c3f687864f9164318c6c3f6036c3ce1d0f110142f434fc9)
(br 138
(k 6 9 0x9a863e93c903644a4d350fdc26af874c94356c5835c90d82d4309b375a0e2b8896535056d3242a199dc8a011a878da43051fc1d26818879e4dd784f9beed43a4d6307d1)
(br 82
(k 7 11 0x861fd0c7f245f03527af8dc4fb8c91d2180e9341f257d5a03e4c93d31593569f163f8bd2d4f01c45e4814366a01d0dfc0bada7d3d949b1691b687f03e2a053d6d0544f8b8383e9b05ad0142e02a681b9f3106d7a3a029c2f23c7b46c22fa42ffed1d0fc911)
(k 8 12 0x446c5e6217e5341113839c927d802b686c679f421982236071fd8488b0d848bc5f98d09cd136992239e7b9b5931a1e0280aa11706da1d108878436702a6c18f75f0140f5a3b8fedba206cc9e1af3258c440ccf40a2e9e0eebe1e0dba21a88878a8f39203f6c668ab4df63443fb4459aa6838c95f01f9222364999222618444eda0b0a1dc3c0f27eb8ad331506ba2f756838da0a7b8d8050b8c40db35b6221ec619a23379f920f99f))))
(br 138
(k 7 10 0xe6883a366880e15430ee49a236b2a2414c415b361f330500b923601411569bec4fcf6877241c2414c126fbb527e41121a3c631dbd0f06702da8c6338183e67c7b9b544c902d793ec3390d8c110144307d1afbd4d)
(br 82
(k 7 10 0xc50b403af8ce9f17922250c8b6510ceebfee0381d076501c8c0c5956d3db41980889334f0ca096d07ad0f2da2b874138a054cc9b070123e9b05ad0a10f1b0834487d08c5e40db2a24140bf6ca890f1dc911)
(k 7 11 0x27e456a6dd8c911688135b6ac63bab40cd132414090fc80a0458f263c1b05d920a5680fa2ce9a0ba781e0be11790f04416840533abd349f077a178bf222c9c44b3876343c1986c7cad01fdcdace2b5b5163c86c47242462b2444649986fb7683e8ab40db286312324cc3619fb51eda120a569dcc91b4d9f85))))
(br 119
(k 7 10 0x6480a26851fd8427ce874113322461110f9b0c23bab44dcc13897aad88518b989d737704f9d73651cc18b98e862b60f890022a07e4814734dce888d8349f879770f26cb2854982b98055b01474852280bc21f129207413d7430263a22878d99a0483c111b8d0090c14f53090cab01332d)
(br 115
(k 8 13 0x56ce89e6a56e88ce3459e9d7cf5078f2099a8cd3c21f89fce2333d2257f5c38bc8d40f776f02d11689a83ffbfa24e24e8b4cd0c11771502d11350e41ef21a21ff70f88c712861c85ff55f88f2579b71c901e4fd64a9cd14309f2e5218bff12b587374f120787f627278442757710b247f8bff46f13d66ddc5597dea11591eb46f109e6ebc0beba19a6ae660a0dd3cbe16ddc0ecd984b7e22d1fd566fea01e054573395b2ae1ba753c130785ff05356500a26f54289aaf61111b)
(k 8 11 0x3ce482bcd80a5e2be2e4b880084416b4cc372240fb01e5a893b5c26e464284c1d3843d8447247a97d642fc48ab1d2d13cde6d27ee362766c2ac6c0624d717e6b43c5cc7f2d08cda2744ad03a465a2b84c36d10e88809d5ad877a21855c763b1392862b8ae6717c3c0f1bf702cb9cd866220b5a0441744088789a08878469b08c68280f236884787b088ab86e1db0e24119dab5cc7f39f3d76591113c977))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed4 : ClosedState 0 238 (0x10040004010000000000000000000000000, 0x21491318400000000000000000000000000) :=
(br 122
branch589
(br 147
branch604
(br 157
branch618
(br 167
(br 92
branch635
(br 102
branch641
(br 87
branch646
branch663)))
(br 107
branch668
branch682)))))

set_option maxHeartbeats 2000000 in
private theorem freeCell : ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,true),(130,true),(93,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,false),(118,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,true),(119,true),(137,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,false),(137,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,false),(137,false),(117,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False := by
  intro c hr hb b0 b1 b2 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, true), (93, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, false), (118, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, true), (119, true), (137, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, false), (137, true)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, false), (137, false), (117, false)]) closed4 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  exact freeCell c hr hb b0 b1 b2 b4 hc

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := OMA.Board238.result

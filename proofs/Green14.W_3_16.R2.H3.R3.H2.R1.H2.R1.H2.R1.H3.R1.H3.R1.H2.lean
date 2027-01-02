import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
A stronger result. We leave cell 112 unassigned on every input board.
Even then, no extension avoids both progressions. The final theorem
specializes this stronger claim to the stated hypothesis.

Use a search tree whose left edge assigns red and right edge assigns blue.
At a stored leaf the checker alternates forcing from red pairs and from
sixteen-term windows. It also looks ahead at up to 10 more binary choices. After each pass
the checker retains only the unresolved boards. This adapts the compaction
argument of @bigdegenenergy for the 279-cell case to 238 cells.
Source https://github.com/lefttosolve2/open-math-agents/blob/f52030a916d7656d2509e415742eed565a74b1ee/proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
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
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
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
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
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
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e2e1e0dfde8883807f7e7d797875706f6e6d2119171413110f0e0d0c0b0a09080706050403020100da1fddd91512db1dd7dcd110d5161ed61bd31a23cfc9d427291cd81820d28c2fcbcdc7252d22ce8426d065bf74372433c12b283163ccca2cc82ac3c2c632bb2ec430353db141c57c3fc086b7394b36343ab838bcb669bdbe873e43b9764a3c826873678b7a56b5aaae3b4690b4506b72af91ba89b2a6928e51774994b05a8a444f648198424561626697a5ad4c474e96859c53a0a4529e9f7b57606c715c59b36a938da7489b40a954555d955f5ba39dab589a4d5e998faca1a8a2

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
    trail [3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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
private theorem branch0 : ClosedState 0 238 (0x12000200c000000000000000000000000000, 0x101e1200000000000000000000000000000) :=
(br 144
(br 88
(br 87
(k 7 10 0x14354901c0453029244a8571c37cafc2a0e032606d6699951e40701370d41e83808a8b805330d4632a1d8d4032f809b86a1761d1a87ff3d32022a9e03b0c5b2d1d8b7762482abe6a37d2a15030dd5e155f011d4ddbb7b8b)
(br 175
(k 7 12 0x1bc72ae2e054589205014aefab65295c492bbd8075a561f85c4f7900eb4ec4f1ee2cc4794592402ceb4c928b03ab9a817c80b42409afa82fa09141fe22e680ff034f055662f914062f8dabc58aa5f05caa5f4117d5c1b35a282f903070426b931be492fa08c4410317c701)
(k 8 11 0x372f8726b0513c0e40d7b08b36de28dc5c0713d16dd22ca4047a6d9d8d66a2a2f98552308574cb3006b401159301415010714a565282984be3c8f1cf17ce404553c5f86acc5f5708a0301158b08b2f83e41f9c51247d038095857ad1a85f24a080e03f25b8e0602038ec6af22a2e3fb02a020d403521ae9d7892a502b8e032669b34017d2f8921aab98e022a2e2ce9431cdc5f3901154f02ef20bc480bf70a3b1545010d45f015707d9)))
(br 100
(k 8 13 0x449e46b05770edb5766e8c4d786209b4762f8543315942352a93c5644158b95c2b2a421e063020f6d1424f2aeeed83780775823b1b079a5aeac00847cc113f01c9e8b2849e3511bd2244f0103252541dd18a8ac6103e4661a88a772a1d8046a2a2b6f0065622e49ad6c2535cc89e8b0b817792ab58791708cb8568a2ce2c9100a7819bc28df2ffaacc9e13ddc05a1dd2c44276350226e6200cdc378101442089f9e77c8a13c2e6eaf5f5b43)
(br 106
(k 6 10 0x212a8f69202abe42b102b0aaa21855242781d0c4f15793b0f2ea0f252421e055e4930282589542f90957cc6083c84f643bd25)
(br 94
(k 7 12 0x4f186737600776ac0130c0253b60ad6c6f2dee82f870a0545c0175eec05a1110053d0c394e437760a43fb398106229391d7ba37b6228850222a04c47a863c77456ea822ec041f80e1803012db514b5a4581c9f123e8ac15ba9549f7a16d0cfc443b85207160727809280700d3e242917c37034f03808031b5dc062c4f69a487e491105c2202a782e4f07793b)
(k 8 14 0x9f5655da8b42b410d30a0f2c4aa79753b354f258954f27679928be0510584fc1140656228847e13fe040504b11f928155522966ad03245127e0285c0515793b4f2907995010fc6b005be432a1fbe8295a1b8b801373f5f1247ec25a8864a03681371c80a0800844fc0679372d815c715828e4ed3c012c4943d02a0602820aacc866d3b8ba10564213d6cdb42a04a5ecad3d80a0bbead8f466a2c062e4f31284ea4f2b25bd)))))
(br 149
(br 89
(br 183
(k 6 8 0x570541557170acbc1715cac0c2bdea4c571f8881a57076131c35930bc454c1fd05d45933ac574b1338fc34b13531c7f2915c1c45931301)
(br 173
(k 6 10 0x9bc81b2f0a82a792b94be82a0b845e417bea99d815532b9a85e0e8abf8c92286cbc350980881ecf24c2bfb370271a09c59fc54040fc6e54633731)
(br 123
(k 7 10 0x13ccc2bc581c1fe81f98d35809587fd234fa1f901ccc0fc95b0876018523b01b3284075d4300226278046cfc01188a42bfc76cec34dc2a4227e57b10440e08804a6cc36009fc627f92f10e8b0380800899d62c0e560061c2b174520d09808383716763c8ba750dc68ba13017f15)
(k 8 12 0x8d2343f2560c634fe0fc6d7a07033c9b8159f99e343b01f98d0395819fc1a8bbc8a9163f8c40c8b01d4803319512a06188d4571a7f610ec6a01959fc541f958661fa34ad843130ca97a7906cfcbcbd0d5e4fe2a3fb3fe83300958a6298ac0c130359c87089f809b8072a3a9ac591e4b47e3fb2f1fe818c68fcac3315b08620195ca8565e0022606795e9fc57942bec03c90c46cbc0239276355300881c4fb59c9b301309b8950306c95034f3312a62612bb1))))
(br 107
(k 7 10 0x74dd1b2187600774523c9d868976c61146823bef0061a432b8ce7f19d7433131d8aeeba9564aed8ce411d8793b0d75394550112ab27e72954546c9519f7c7345436b0543c9d8d4fe7fd0552bca2bef86e154585)
(br 98
(k 8 13 0xf61304c25c1758e8016b09fd6b591aeec6c3ac34b44a0d7ac13ddbb3ac7ad6861ed746f149284a7b1308a334fe8030df12d3740aee85cafe25995c4543eb4175034ea25798a6334f0ecba256f14d8200a289e6614c34acb45713850632adf14c062ab7c06022a0c655be15bf1be028b0185c3318ca8df1737c04549fe22abc8b31c04557c0380de4662c8d54c620b88a863f04ecc04dc1b198368a3f806ccbc038047fae515ec475456f84a75032b0f)
(br 152
(k 7 10 0x42bed9202be14d7d8cbd01ac48b613322cc2035e52e64c681ca8662362d4c0d1fb08f2970340dc90344a7f1a065884c3d5884d0c113f00c3458ae8d4e61306c6809b8f2115ce3446a29e4ecfe3c8e625614ea1a4b8344a3b1a7a299e4d425c4afe42c9c687a458b0115)
(br 179
(br 53
(k 7 12 0x7a3bdb066536b6902f3a13c0c3592965b6c27e18bd8c245a98a8c23103774456b011b0112d3da980ddd3581bbe0200826a61fc0e82f22a106b4453c80c34cc0d6175002f26d8e613a30da98138d03be9034f330fc2916b744f3b0d4585)
(k 7 11 0x1b635a19d50aee6ea16ec128d9d40d850fc4a7343eb07e135f2a91425b10f1160177214360440fbe7943bb176862c8d614ffe2186c0d85a31d50a1887a3f011b07a827343eb0ff886dd359a45522c28454304e14ffe0d9ba6b753746fd35a196a3f0020327d853461b0a7a5997ab10d2c50c3f809ff58620980b7caa20a284a43b10fc3))
(br 62
(br 197
(k 7 13 0x2e359d413852b030afb358cea4032b00d8535a2806072bdf010577e2988a5633a900e562c3eab88a561525fb550f20fbe0d9cc0d3996ad4271a5a905fc04458b0271a8b5310f52568050f8e5a8022b0d39c688709954041c3feb947a5522c5818a806d321c45938d0868a0e055142b038b0571a157f61)
(k 7 11 0x14c28682921acb98b2290da1a06ba069cc73f30343a524a04585219d4f43422a1b99681a068d5ec011bb50f2450022aaa3643410f6ae79166452f1588a2a22ef8098e8b37c85158d5313))
(k 7 12 0xcc2e2b0cc56c230ca86bc10022b5d2c81ab5dbdd36c4a762a36055ac2b1fc5585a4331a4762a0a8b5ac330af7cb51150457740d617525436451fc3b03229583b032562ccc398036bba399692adb0d49f675114f236760b8ffa55691585)))))))
(br 139
(br 156
(k 7 12 0x3b43d1507e56036340684e34fc140ee346ce62a0287a2b92d63b4042b8b1da1a0a19dd4591b1508d0145958450d1f82876351e8ab5d48c6249588a0a1e8b26fb39147b522a1e158c62b372343f46a7a2fb43f0fc1b1a0a1d2dfd27d87464c6c98a908011da28871ad4a2cb58d69a48563984d6c4f08ac836113b3f61)
(br 162
(br 173
(k 6 9 0x1b8e3d0d826736f036248d1f888b520bf8417f5d01e86e6449bc365c57da243604c3fc93fe2c138d1557)
(k 8 12 0x779ac4235886541c8260fd452a4429264836431a325528a1fcff61fee3484dccc1ff48923d6fd488ded6f909586b1fe816d98271a1e06b5a281f9037b554ad1f8921a16834271a420a06c9f61d0fc7a4bbf88213491fcde8ad60f4cc87490dcce6b014ce1e0e90bf89e22c5a35bf241244cfaaeaa3f8415719e78dc671ca49bea4547f248fe498106efe40c6924842099a26aeaa2488621971bef99e6f9ffd123985a1ad62343f2151fe46c0abf844118d374561))
(k 8 13 0xecde7fa54f12efe922d924fa036249e493b0f6864b8a8867efec2488d60f10d28455ed28450f06a0d1fec9f693218d0500d250f4b4834a02cec594a6488654e9108a8416b0d43ea524071f6343f4f3c442354911a9d4952bfb099837cac1ce954ca97c20839bc5524295a90417dbbc4c1a31842573a0aed42b2f89bd9d220d49bc749eb7efc6f5f158b1cd6a410e44c295a97225798990461baabf794410992efaf6234acfa7e1f4adcf7f33dbe03beac8fad335156157)))
(br 154
(br 155
(k 7 15 0x25c7eed48846b7c5c1d173a0b2427fb54d287e1f87f5217cf01b5217034847fbe228b5df1ac3f352170956a2d218d0105c420e6c3cf028e5324a0baebe83f0545e983ac5e18142c879cda8fe82ae2953c1fe780ff5f5c66e398d011ee2cc41b1ec8a8d3737c7b208695c7e34cb56b1a721045c97208696a41577561)
(br 179
(k 8 12 0x3243fed0b81a3f050ec6a7f0fdf4c91fec2fbe5e37c420a1097e2822be82fbe0a0ede48a109639258acc5f7cbc0befafa983fd2286b45a964966be553148481229020ff6c4b345c9116a4952b57e3f1f634ff6421f84a3b20d9aa9791a5f3c91a79c90b13396ad48367be169056a1f9170105a7b2356602be623f81bbe2c47fbe2093cf54c2c99c7fbe5f105fce32792e59b58d010041a2d3d8fc1096c6988414311a021a1adde862d3f4561)
(br 167
(k 7 12 0x1056a2d483879e1fcbe79c95b05d6a0b929ac146b67082f20ff7c3f33afa987eae3277c796faa6c40945b623f3933af95406cc6781472fa2155dfc533b084aa02360e42d5bdf07eb6397d185fc671c8721686e386cb56b0145)
(k 7 13 0x1f92cc790fc82984836d87205b3186641caf9c62d0720dc7035ac041443068fc1f9c9d400868fdacb585177c1097c0422bb4450f15c7e456ba92f884140f64499df790befa4cefab9321f99d7c0fcc6882f2022e036de671c8085cc43d0fc3f2008695f46988da646b07e8d2d31234047a8ac32a028ae5914cec6f1c98ed9be6f878c4c914ce57ecc319963))))
(br 114
(br 100
(k 7 11 0xaa0562e0260a8c569515210f07440808da619be8c5485640a9082115c10aa8d010a8791a5a4a1bf645b05d64b46f1d91a4937bf8a8930b9ff241507f8fe6e02861a4490096b3cb74619c5c56d60b85a5b14dbe8c5b185bdaf4c16b396c469a454c6df92158de2e0ba987d17013785)
(br 94
(k 7 11 0x7a26f0fa89c329124fa43857861b809bac3d10300ca574d3045c38535b440c3d6f08a7985293b126630b8ac0c8d6f0ac6246b4ced242ce4c2f8e0ba4e3481870108a763085cf437529585637338f48a020e5a63a1c3d0741)
(k 8 11 0x6ab49d400615a4ea5219ca5424a3add47b8150da82b86e153afdc05d4a401a1411ec811fdd47fa11d4a5045895807b1011d542817f0ea816729251aa296904fb49ea87a5522fb8170129753b87000a1d89287f498a5d40a8dc046302836e208494134807620090215698dc0d9e1c430a5a429670b28139b5126ea499ca048682fe3499c0b95c02d2672910cb11eb54b2d24085d9cb461c28b2736a30c79f13b08a79f133ba8793b11502fe7230dfc633d4341075d)))
(br 104
(br 179
(k 7 13 0x8d617f02b1656028af14019087a2a0d1fc1b4f3f3329463030b62cc444a78063d870b31a35027020d7b8b5319e0300c261a228d4262a09d9c5a1c2b198387e06d027f9e5f0cc0d3c309587a4510998730da053d4e341b1fe431b3014c31a1991455fc5f0e6b31a311701)
(br 174
(k 7 12 0x254cc75610cca62a6b8f60e3d9680e8b0106292530cc933f8a80f8e79166312a4231308d622c85d7a4ac8b530b2138b14e348d0abf80e183b3f842a92b8d0be9e8b04c1b1a02de638260d3b22c458d01084d63a87958298e1096e30886370ca90f2b22c9e0b41f6598d01188151fa787e261f869d9663f2b8f601157f39)
(k 7 11 0x890057c210d9fe43fc8363300454210d9fe7c73c468f716ae4687b16a60d88b46a99fc5466038611aa60f9234cc53008a8361087a7f00ba86c54ff2de458627e0c5b40589030ec3f2cdd8b26a2f8be254c1cc08563614d1786234adbc0b76069fdb5121840b82029580a39153557d3)))
(br 119
(br 147
(k 6 9 0x1ca3d3947a76857a5ac6210794153d0f02a3f06f881bcb521c8d206baf88ea3934f290a7ac22789f627a2ca445e196c43377315c860d0721)
(br 171
(k 6 11 0x379224101fe062e00e822f0778e9203fda60d0363790e53219e4a3f170d452c3a669819bc7f1fc7a555283a0ab9522fb18b28b0f53d84008ec0642009f873db3d1753)
(k 8 12 0x69f115c1353c32d8319514cae315f0b985bc630ab9e5e611050a0b985a4c3378e83e7044f00c62532b8b9be9507e47f1894cae0f96100cae531027262c7b600a2cc203e5022101f2be2e0b984018b98ca8a6010047f00e1e78be81392f1b15c5f818043961174a82e316399004538b22c1feaa5fc9e10a99781fa7a2d4d84ed1780c621097d4d8c44a3585166f8c27a5f5317c8d31011737)))
(k 8 12 0xae530149e451995c27a28bc66b6fa0a946c62bb08426b01d84ccf4530947e4984a6626d624c4d0c4f13d743f2989a288a6f298077901f3c9266820233af47e453b48a572084f8d24915aea46ca544c03e1929048420c5b095849630266f2520962815e96c58bd40968953cc4493080e0204f1c15d3530de4a1894cb62c29af8c58c5314c0c2ff7a18be61450cca63c80e02c930a2b58bd2d314f3b))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch37 : ClosedState 0 238 (0x10000200c800000000000000000000000000, 0x301e1200000000000000000000000000000) :=
(br 71
(br 139
(k 6 9 0x71bc5a922b8460f0b1d0165755130571902aacf83f4f0ff442abd8fca4552d0aeab3e0e25a59f115c8646498a7bc59811361)
(br 129
(br 163
(k 6 11 0x1de7e5d512193e45253d835252eb39a45c914019f0d2e8d4ec5fa186bb68106761f10bc280e5769056d23d8b45225670f13)
(k 8 14 0x22aa658b814160fc5c166e2495c639f5025527f8aa6e03b7caa81e91700c49610bbbe4c54984cd0395407613fe803a90b90e116127f80101d485cc26fe2022024ff01cdc3c2c6ea05543b6b0782ca8de1103b756b078958907476de0e88aa8292a163aea4c4791f9550251058b8f2008182e4cbc670398e810ea260e2282cff61e310671fba888bfb3a83b087e338ff7d020fecf17551172b))
(br 124
(k 7 11 0x35ac611dba8c20c92a2f3e014c32a195755004199f93032b2035244f8b8ca88e64f8025a1a8a11617032d12964ae648c899984d0b95dcc4d0b9d84ab9169133e1a1295a2183404b41759130b)
(br 134
(k 6 9 0x8a7c955727cae321b8de572f01aa6218895c64c4188cc9857a93081a625609a324ff134bc2fa31860c61750b9eb00c0261f10d0940d2d8d1744a39968ea2a9841f3d60f4d370b)
(k 8 13 0x49934330664d14344982c4e0c930bcf90611431132d0cc627e1a198c21718b9926171889cfdb87f0b9880f91d4bc529b8c8595c059487e253d898190b2d00429168ea2616570bdbe94340502cbc119ecb41d22928c88809ca858f60b2bb082630858c2ae33060e6c217df014c217371ac1db58282e570b01c6b73619509ff3a57f92115b57213fe46132d3d9b868bf74a7fcbfc901a8a310372cdc9506068ee453b6b199f55)))))
(br 148
(k 8 17 0x3b235bc5bae8ef44525b89821ab79ccce10b0306f8d044542ead0b198c4892b79dc2063784d12149bc44cf4a4a0ce7411198a88121f088a221682086ba0be17b0114520c22c2aab73f0133f0744d132555046dc01ae807a22910c4c1325e7011ce321589fec20504aaa30f0be80eac8364bce01d77840c253ab8504568079c4d5c4502e82104df05899788214a4c36262a3eea1d8022f0c854414d13830ec5ca85344ce4a12c8ec6341e179)
(br 60
(br 134
(k 7 10 0x1b5913fae0d40f9c7b1a8386a7b33949280d50fa800e05bedd1601c394a094201de4349f0a40e066a7603a9407570b441875311ab72d0ce7b0b8715c1c0c178641d0681c68a76e0d8aea285676f5d)
(br 92
(k 6 10 0x1a24e24191e475a5938d2243ac9c68682e0a61465124935017791307017225301c3b880d51094790ddb052e23da242cf2ea1a81c358b9f55)
(br 141
(k 6 10 0x2d0d0bc0a44d45be2e5085293138b0921a3535d862d56898cb88191306e0d3e459bc94318676ca21b0d551042639145b65d10c19392d0d03217139fb7)
(br 106
(k 7 13 0xe5148784fbc9cc080779750efdb42803613bcf2438a8bc085215c080e16190f711e40d534fdb87114a8c3db68155130923305a08e20643add4c039574c1a4d575d02c1201c3d0ace0595d3edb55250b2069fe7)
(k 8 14 0x5baa9141342f3e038927edc198182eb4f62621c959c8b19c1b6e7e268346fb715a0d268983bc828916493f1286892369ecce0eba1483207610640e3e2047f601948b89b881353034fc7152a08a503a0cfdb95609ab803c489cf80fb1492f39596e250ef0fd295dc4aa38dbae8f2550f8292d568198d4580b1dc715b784905c491206573c9ec1dc40f2ad78986f24914078d998d2174a72a145a1b46ccc56b485818891b57e759)))))
(br 181
(br 123
(br 124
(k 6 7 0x991a1325a516e5a1cc8c8d3b6d0304d5c1d84c1a5a08cb4e608c0cedb41d1d902a3135901)
(k 8 12 0x3c954296b204ea230a45ad6250c4e53402fc4d6b2298aa6b24dd41a9276054c32613fc6e16021c98b89168700c0d4f00c4c043b06eea6b015524c0e3984c65e47c2cb98b27b5d1284f0378cfa7e520cfc67e3e81e74a679154ea7d0e41a9e025a0a44b020f284e40115baa08881a00d3dec0894cb4532b8ae22fa3d99c0c298aa79284f16c28d6462792b98560b2981653031ecf20680a79d8a228d74e41e0547c56ea00422161b8a11bf4ffe72752b8141e1))
(br 130
(k 7 11 0x550720d137909e031bd4c02ba384e2de297314c0251f39c44d64331640d330e41a620619a4c38898c924aa0239835e438b9834710689a9968622b24ca62c998ae0c1b302266a3136565c4a10355444388c827850400866461ad44c4343acc5450a59713f)
(br 88
(k 7 13 0xe42d0d0c76a82a07262b80cb21619f10f201c713d17aa370d4150103305ca1aed804647c3704a4181351d8025251bc5645c0917a4c288e4bd3c2e1931710f23880b794a03935e436c0dc4047ca50183eaf1b808fc032cb88029a150b006e2af3aabaa95a119295ab25701b0c954060fb118a49405b780cb47d45986059568d74a1d15901e7)
(br 81
(k 7 11 0x574987540a8c54034d2b858030b0b54cae13c20483981929061f3aa8d642c5957e70ecde3c94802094d47900b987ec0c862e9cd5c3cca8ce3e1d84b58788580612195d1adcc1d295971)
(k 8 13 0xc988ea01964826e1637c627e103b651370b71036b3ce2c8c482384fa3532c82026e163ab797e27fabaa8f26f034317141155ce5a1045a1aaf3a8ba188d504db0822d9505c555eea76e2003e6b20096f3f8a497a190ae1e51aca042c0b2995c570587c0c25ce24902162c87c6212e24080d7b129642c0f311644aaeaa3a0c425575507d0229a4d342a0900ebaafc2165a41904eda04492aba876735171c1)))))
(br 192
(br 16
(br 92
(k 7 10 0x10a771254408d0834fcce5e84f854f81c24850be102c13ce209b63a009e463823d90524311b46a48eab5cfaa8de00c69cf2606b9c64e70722444cfb68aa31793d81f3894b9c6d0d014f45)
(k 8 13 0x1a5a2a8148680b68ce5a2a915ed7450bc8779fd901ae701204236ebbcfb68f25319cee358fecc42970c28e76d0a77b6e06bc918e167512d73034dd2b1cc450d232840d2d310b736a8b6c3451673d949f8456b13c014693c22aa621179c0ec49e6a1015523006a2771f99c513bf386708be822624ea840554890c44514a4553517a224381d1a4f6d3d8aa0b019a85a4f14b3f09280d550f88ab7291248ab72b2340152a788a22b7311e451555b9a867615b9027545e141))
(br 49
(k 8 13 0x388b87c058780aaa6f8dc7c0f0f95ee816058183e0b2f27c8a0a2a87c649f058cc5c1fdb914ac6580dc5ce0eaa82e55b71ed1404a46b1ce161e38b9c5c7b12aa9a85e2b056209b8bc3c2c0380cdc03950748a072f1fe1024330486592d613c320190c1e143a0fd3c333e0dc5e9e070ca28f87e6728b9c5c05a48ea8a03544eb3eaa760bae292528dc333e04a86e65d36c3514411ccb42d5db731)
(br 27
(br 123
(k 7 10 0x40d186d0f919280c8fc283c2687db47e4620c09483c4dca11f2d2308e04340d106047b36ae87641a1391ec760509bda05309981e230b09e11039b8c3be438760e20888a8f89e14e3a04610718444ac1d8ac7c3b239375)
(k 8 12 0xb067258171036b3ce2b89febf0b21601189baa82d0d3a8822d2e8edc52407de412208942f8481710a54616869d60f1192aab9c743853c6a4a278d4ec14ed9b44a2d7301b810b0b4eeaa09e79f012a7858a125398f81727c23982e52095cc0c86577105c3a8a546b2160b84f3c286d20d65cc73acae8d20d338520d51b9968310d2c9f8aa0a5c4222e158bc39193141b7))
(br 64
(k 7 10 0x1296400aaa08fc0c8226e623981de704311648216058825955013c8e81f06a4a590be11ac7303022e6b2e30a2c8e60d2d1f8e2e141b70943f3c895cc045d4959c79009d80fa7a1c0eea82208b44a1a8a11462e60d494344f01c951ba7bca94e71a808f23f113b9f)
(br 96
(k 5 8 0x28a043555708357149094744381dd4010d4520c1ae1b7)
(k 8 12 0x7602da1d9cdceb21d41abaf60fe49a1152834fce11d863821d4281a893699c767b45251b4ee1a9b4f1a1251ed74069f8a3a128db4947f21cc6a4ae7f31c45da5128343be1d10301fcacb98da76003ce11595d21c220c8aa1937c14291495bc1ad02770d251dc4a6d7313dce111141cee7c10dd4ed6e07f2777a03f9113ba114d5612926bd089da7b5c229d838681a3be708c3d88ac97a7395444ec0d0898ae87114f85cfb23ad02866894c8c3429f0d1862e125732d))))))
(br 203
(br 49
(k 7 11 0x662f384640919b5895214bcdf070cb8807371780fbe8a389e4d48b0dc0c03070ae0e32228e257852fe11f27c510b13e4bc22ba7c26ed9442cd4490887e160640bb6510440eeaf245814320483cf9daa87275a881aad03e76c4d0b0cfb431a680cdb2887c67166e07e59612f5a4cbcdb2e8eb65a89770c5d09ab93e13251931)
(br 27
(br 141
(k 5 7 0x681a291f10db7467884e0c2f1d6a276ed8cb886e27a4cbc131939)
(k 8 12 0xcabc7963198851c8c90a2b261c5449f708d4b30205817464a9da32e3b64f877ee6e89baaa867254f9ec7e2b79c5557efac8197127d54ec5304d5d3e38819a80601a98deae03cff0b082cb0f88039aed876eb3e1c9baef754539cb239974522d378bc5707e10a46d3d8940c86572c9ac28f8a501928fc663a8e5c2a61744ade13570a40d3a8e4b449c189bc81a251b861631982d26ea499c83b1ff90cea6f8762a4fb1f4523))
(br 141
(k 6 10 0x386354a0f919b08e26b0cc0f99d0e20f9a51909ac6110ccdf161d6e20f919370451619a78d67119ed1ac254d28cd7c209c1926197106423631f2f)
(br 134
(k 6 9 0x14d5e63499acaf49803750b231e416570667d54bd0deea8a93578de5701e7d544feba48737f885b0895007222a38a348b468a9bb7803c12349e2781c2978f2570bb0a069f071f)
(k 8 12 0x9d5295ca65294cf29e4187c2d05f381853529e53c03b881a7cec6b0266771229e47c794faa8453f3c94ce74187c0c8c08abc1646579ceaf38f79af247905aa88a85098face395e33358f273819193e0583206e2e7610852f04d0a0ee2e71f1e4135701e7d54d4056480a635782c8c0b39ebd840b088ae26411e54a9e9f5505f201c389e5e18674a5019e53e7685071fdf)))))
(br 49
(br 214
(br 141
(k 7 10 0x2fc1581a2c1f203e41610ca2db0d630521b4d4580c5f7c3187e79174d0187e2d8b370eb6b51079be57db186ad413dae839df17427865a1567cc64509928c84151078d972a09ed7413229280cb89544c7126a29c239b72d2f)
(k 8 12 0x7b026e2823f0b1989a2a82dbe2e2a914145ba0914667c4112817b72d1f9ec0c01c4e7c0389bc9ec55251544d03bc89a2f1e41c2d047902d3e827b154940cd471358090477c32e21b8645e8a3e4f8063728b7c32e22e01971418376ceaf2064130682ed822eb3eaa761fa7c032b9140a22858780b0182632e21bafd147c07e5233e0fdc40cae2e567480653c927caeaa00c322f41006baf62980ef25a3e1287c2f01a34ae3a4bc0f94d0f0be1))
(br 141
(k 6 10 0x1582e02c1f29efa4d0ae94113853c49a52dc8a9bda0440431a882c8a9a6e31adc9209058a20f5518d14bcb709a7cae318e73e132519)
(br 133
(k 7 9 0x59e4050b81e7c0b3c80eae03cf9a8164fa784a320597f08750b03205db01dd5e47d36cea6b951d41e7cec1702892072fe7c160e84c0d9f05952349e112f1445094899b6513b1901)
(k 8 15 0x318cc3b1913e1227c2725ac450cabc560c999ce074f8748a6d877a42c3c05f22071b98d46342f790fcf3be2340e0a39c4cbc240e81f7c6e03a7c3b2a1601efc0103ef80200839b87f93197a28e21b914e72294808ae71229589f03b88028a764f91486412bf08c8f81a088f2df048667edc248667c19058095f9c371240137178925702124ad4420a48fcf3be178866e160dc04013b197117))))
(br 134
(k 6 11 0x654c412dd1a792d4d27e2c1596856760620c38ae5318ea69e065265a299d81978e55d00c228d00d9c949f2980cf25a08adc4100d763565bc9f2b8f2b27b00d3e792d07)
(br 141
(k 6 9 0x61458648d1b8b8c2376f027065eaa0b67edc07c89307cb08dc371706e2e15813533707c8c852931ac1eeb192f71)
(br 155
(k 6 9 0x22ce88b4a38a995c0f8e3d34a534f014162b9fec2e52b0b78ae9133c17911539c233a199bc0f9a51ac8a0f3e41a7dce06584612f378b72d1f8b85a59077103)
(br 106
(k 6 8 0xa601dc55c533cb781626ab94cf28224a2cc314a698ecf13644541489894773a099ec4a3ca083cf8161f09534259f0273f6e618ed0e1283b886f59e703)
(k 8 12 0x4f93c0507ca1c0b0f9780b2d3d9e41c133c8fc731e4a6030d2d154971c7929845a52995c4c533ca78c21922c66ad15114af2a079f1ecf20661a5b6e2dcb79c0fa4af00f9c39b9c5207f42e225a2953eb4794e96ea673818052909d2b78f20f8e168294fad2b4227907df59006538d3393e2206a8452f21c40c71a529a7c018693c0ef3d212422e2530bc0e17790f20e119fdf3b))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch79 : ClosedState 0 238 (0x10000600c000000000000000000000000000, 0x301e1200800000000000000000000000000) :=
(br 138
(br 88
(br 94
(k 7 11 0x13d26598835201905726b7d291ac067b13c3ff219ac330493cc6065a19a091817faa4b405b93b006c6171443a0ccb4e464c401029263e9982c337b152053305867265a9e006f60cc0cd5432d23126fa420ccb5ac4d1b988c86e01cf802314d175b)
(k 7 12 0x1931064cc190a8cc0148854be4c198378d03858c9260b7f083262099886912083a6e169e1185feb93fb1c180e8df4c5c6f1bcdda6322c817591ddc9041c499182e2ff0e43b09a91626e588cada7b8800c669576064e40a9b1ad301eb200b4802820e0a6c4d2fe3e065f417d32c4761ddc8faf611a083802825a43a412306712d1559d8373317c824309014f9f))
(br 76
(k 7 10 0x646f1f268193705c7418b7b186817e9b1875fc710343d4148dd80d378520c930bb88e8051e22351371ccb87a20919fe0d8d3c0be98c64981a161fe31fc930342cc6fb725202cc64f9134830be34f0691f5906b78930658c17061db88c60b970ec7a011f4107)
(k 7 10 0x52f60a5ed3cfe2987c294d09a060389afa03297f09b7a26d09821b81e1483388e949126d5580ff6380c6d16c8d0cfa7835a781e7c07eca6149f14dc87d01b1837854f8753cb434ec3703fc3182724172e0eb89343a9d833a95991812033e052669e0b8663d0cc053e7c030f72d4091c68194991a7b187a01070d41)))
(br 129
(br 88
(br 71
(k 6 10 0x50143717159f82e0512a52811641cac0c2b979da5611828492a17a889e0701cff2b101654dc349180e1e562183ebc2c3d93e861a0aded3e15abb48d617b119)
(br 181
(k 7 12 0xc8dc1ded8480978ed81219c18306e3e2784d186b1ff80fca8540cbe004dcaff193b4d213b61785e175f04d19c89e055bcae1703058e8032b8b82c359486fba02049d812193107fedd2351)
(k 8 11 0x9a1f83a4b22129ee744f0389a0727c8cf8192d1f8528203acd2852070cab8c1f107c574630547023a02c326e6f510e46f028ad7c3515b08161923064c57fa7fd03e05159f8c2288b80e3e104a4412c83878589e070307c62120ac623b511a4761e322ff0914d018ba2c01c38ae0317294ae038b2907417312c8166a0682e3a570222c9b229f02c574b260e9a5ba2915cd4760d55c06b20e3da7c23ee351659030ae94355719b9)))
(br 108
(k 5 11 0x593d8a2750536e468202d919d67d8285294f046c23aa867c44ec1115e9e112969)
(k 8 11 0x291d8b72300f1a4f5d410de4a7793d041d8b876873e1a16c343a118ad0478852b66f0d3c476279588d05442e8e85b5d1db485151dba0ac85859118e829596900cee2d0d0747701869281a69164595f1648c623aba27c3427cf93e0eee593b182460c574c123511746ab221c9e4611958228b3109fea33581410905b56004fa52f61694a5707c2e0772b22b8d47b144735202065ed6c03dca1565747b0b6b382b90e412059f3bb1)))
(br 135
(br 88
(br 144
(k 7 13 0x452de829846f00af8c23097c0c9ac626812bf158d4bd2d031457c638197c54032fab8032fe3808b94a011a4423bb58fec189c96c311d96c3e543edea68c8ae158142f221a9292201410f4525b7b07)
(br 139
(k 6 10 0x4d0546f158bee2c1a8ac942b412cce8563f0571615a6a0c8876074f4564a158cdec1d88414c21959a507a9a2a4f464192b074720f5f570c2158dea46454c681c2c215f01)
(k 8 12 0x4a98c322d8c5ec8b250160621c41912b1047edf160cc16061b8420ff0102c674a32104b33a1ee2c0f2222c941a069fe43dc5a474c5b07f81842458820e0ff01178301582c1d6694296ad16912d0acfaf60382e0b3e85b571a9159032440ec6e89744a548840b5b7b091038b0c96808d20c97c755f9c0c85e0c00c18770c0b17c62c60388400c6d4864acdc1f8b84a0e02cdc656c7b168f6410d16c3a4a0a064cc31008b8823d1d8c58c10df814be3157394d)))
(br 96
(k 7 10 0x1027a2694860a88cabc0ba8cf9a8190707a0f2e0082ebc8d4d5d01c45864dc0f7628b1a7c3463204426e058ba7baa0d544121a858015d3dcf1846e0b01c243500908309c83d74f6343a949f8a6298bcea07d5004a4a95d5911)
(br 76
(k 7 9 0x14a038080eae12888bd2515ca6f60eac94a12ab94e984a5ebd83ab217f5aa3dde9863959290741d370741408abc756cbd589cf9be831844e6c41a0f63422591d2d1b45a0741aa23d250e4e71d0134a0111596f)
(br 92
(k 7 12 0x14a5307e195e9b814bd5b16c5bc1f37d0132e3b808fca47550834b4190571617850642e3a0e61ce78b610e58c73e884a7b4b9483818320c868020c819a8289481b54ee0e0c813aa3f119f)
(k 7 11 0x21068d59f019dcb12900cb6ac77204b4048e6c4a5ec52b79e61fc819dc1dd10040ba5073620b7d18c3507032907362210e96ac84f90d593e297b18ce51687089f9420a604c13a9086f2c08abc6f08abf042b80f067c84d427c077b423a01c0c52630a45b0a7294474330ee1251179f0d25)))))
(br 130
(br 144
(k 8 12 0x2ee1a6a85a060380ddeac7e056eaa1004066a42284477a18c2ec9a1031d1d4c93a81802ee1a4a0accc1a818581d2940b18917d17d3409011f55635031712201f316a7872430d724ee32033d218ca90d22fa668bf229a6f864be020325ab97d68d2c989840b1aa43321030de395124cee263218c667205159f86f5f081099a88c3cdc0a5180eea56162f8222a27865520615d286a2b3b8387721010941)
(k 8 12 0x729cab20681a2e2b2d030dc137f0266e560200d280089801371c81928fd342d1f801091fa088809956061a5a04c840769006a5138308ac8fc1a819bc2604d34223a099bc130104e9489558186928a22880607590a26e020795c183f012c88a0858b11084c04069681a028dc8494b10e4d5640c00868010b19202321b81fe0683061c97426252084a01a086d29982d2cae80b830fc1905ac88a080600c343a412850201864cc860c2847f2069a112553))
(br 144
(br 88
(k 6 10 0x15c5715d7c05ab9ef220e2e1e886be2b85b081d83816fb2235d295c141703ac4be0233523ee48aaca50240b1922ab070300e9d5724cf74a74a545b430119)
(k 8 11 0x3080da5190424a3b01001297b1b4ec009a928320107ef98009f7cdec091086be64a58834b73c1134a5a1a044b1a5b9ab01d9a2af645a22a53bd51845f17f343d4ac8a78297b0b63d890d0dcb605a441412760e0540e1a06e1aa2320a8dcbe192100a3f6202ee06be652a11685b5110b68f72d0d1b4295cfbbd942065f4340d06484d4943b84809a92dae5442d0560ec7b9b102c193321ab03))
(br 150
(k 6 10 0x3b96434ac5840482d64f60e0cabc2f091d291744a0c86a0eb2de14853721621d8b297b03a5201ee41d2935590d4940c3f80e57725900e29b935565a4590c25faf7b1d13)
(br 162
(k 7 11 0x3d9653cfa6f2c4421e94562213703e08774f3780fd8bd964a40d2dbb07f151f03fd1b819fccc0f9980e561d834297b10852b26e170a1febc193f85a06623a0b7a2c30d02c3293038f37d2e83ba31aa1593c40a3fe18030b20c6e62b6f60583ab16f056338b032d13)
(br 153
(k 7 10 0x9e3081cf3149b80e6147d85f6fa348077d0ee59294f7b910b403bd89ce859610349e7d633542959850435b2501c07695913a5042b27b01c3281612c41ac607c1237a91a46a5281344520f0a48aac4a3ebd9a2ab591303)
(k 7 12 0x1963235840a5ecf413220c8b4273a04866940db098c164d6a4370a0ae2d56593d81955969ec344c0c4d37833920cf281a5a1684e740cac8192d13a50a48b29464b422c66754a26f64eb940e8d227cab20ac22c4ee566c60c8b8e856172058c321a5a034b4527b8321b8b137b0331)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch103 : ClosedState 0 238 (0x10000200c000100000000000000000000000, 0x301e5200800000000000000000000000000) :=
(br 134
(br 162
(br 144
(k 5 7 0xf739809790df207421ddb4353c50818120d778b)
(br 123
(k 7 10 0x12a19e71ce3454a0891a90581c38a1148194c032b37c58b30481b8c59834ac0d306347ea446bdd75420d1901aa17b969428b5973104b20bc9f91ffc7db46d3c71a7ad42eb6818e65aae834b43b4b53c0d032b07)
(k 7 11 0x234654423544dcbe055506c15864b5a59c422789e8b0cb790e29a7a2c7c04ac99c437911064aac20b4442d5a8525d031f07c10ba06413cc6d8d1740c0779510a48203154f2094f770a68b730222ff5d02c2798849568564731e4db42423a08617ce22c0cee79290b23a04566d427d4b3ae8ce17634228b59731e4a20ac32072d670d85)))
(br 172
(k 8 14 0x6d3389694f63187c5d2b972946d0b5765cf6c2488de2b08ce89f4ae21a8454a7b4be28034ba5ada973d8f8249748a34ac06b6a441140ff3396b68671f15cbae8d5c41aa5d22578a06088225a24c140c2fd8d8a5e069c41406ce8c819c53186acd7a81fa911f156f00fd1502b27c6031266304ae96a7bc87973068aa190275431a7864055ac86a20af212ae4211660929516d03359f)
(br 167
(br 123
(k 6 8 0xa522e45b4a513d4c4f03670fe4f290a6034f5d13dce5c378c98c637f0138e8d4f790064f5d7b)
(br 151
(k 5 8 0x66754a2974c821617c444fbd134d327a1acc1a32a62342ade4f79)
(k 8 13 0x4223bf0447c1f79006794f08c65c451078871419310438a2a864c427844257a188ca98950352b4ca501c68a61aa340c7fa4a89a328d089b90e11910b0a411411fc0c110cb782a2a9ba7bc8e8aa2a82c3c0d15854323e278154f7902e942b0f91a16065ea2c06e98c8441f4f531fe85faa54c24a93f832de11c5022f213d444f09531f064468f9546c2cdc6f0130ea61be1c2c791191850a2590b10954750ddc86993c7f62a089581aa21b8519c8d5e9fd444255c161)))
(br 152
(k 7 14 0x629c4143c8f8a8e232298ac03298c91a548a859268b02c5646145511a0a278d4378d488a858a632468d47f97030144f1503465e4742f86714a50341432157917c32a6c63c8834a76a554a05c682a2c15c6a2d2a062980cf2321b634732eb381b7f39cb8c6f22a8a2282cda27845c4bd2282c32860186b08d3019a803358b9f)
(k 7 11 0x6412298ad8459024165a3a058321228c2ca6570a04acd8c308b431a68227f61419d184610aa782a1750585365c458361bd48a848ce8a308542d7aa62a54cc2933141461228f8831142734488a8f8142a4df32e1a9b40f91c41b528fb4691a9503e415a991370b0387)))))
(br 129
(br 172
(br 162
(k 7 15 0x32c6d03046123925cf27b27c5d036d174e60d2df1450b5863c9480324cb9eec33c96ae801daae852b50d6d510125a0192d882ff54b0c1582c2e7bf88ba35c3e3549b80d1af1aa414068d53fed75b04a069f09770c35d2d14b38b60300fcb2d5ac873fb2598c3897ba7fc5b5fc824b44cc13a84bf1a780c972d0df76a115d0b56ae61359)
(br 138
(k 7 12 0x2482a370b0d4e60a0dc2c951793e2a0a0540a46119aea4a95f094f04996a7fa904c92f87d741fdf27cd46f059bee31f7d190145e5117c4ff028c8a91f0e4bc51051502bd205a7c2b8e658777cdc5c0277d443383fea35ac15f467df1511)
(br 174
(k 6 12 0x6975b4f610577547b01adb1a15824410b0cea91206975b40c92a2b11a4ea11354da68bd845746d44b9ac805acc4898732e96904521367)
(br 144
(k 5 9 0x11437c8dc0aee1be0b0fd82ffd92d02ee44c0611)
(k 8 13 0x671a8ce220568a190640a2b49ed089c903f5148708a259d8437a284402aa8566f45104decf1a5a8675d4137a48a8117d14ad47d6f06f92d574fa1b8161c925a12575041fa172e19f8d7214ae5ec4a0588a090242e1c593388a0c89eed514ad4de671dcce4a354b452b57b0ac97338d5240b24c38ce22833a3986e190aa4c152b0ac6e16ba25dbc9e1785e15e90d4dc2c0af481f903e42b8e0b0e00abb2e671aa48920506fd2162b8903)))))
(br 154
(k 7 12 0x54022899cb25e3556c72670fca42f04a785e152fb7c880155145e45b029bc6909591d015aa058654439029bec45b1c814196f590bc0b8bee4e42f05379f82e695c8566f8567610fc795293aa5d33d4bbc65a178e4120fcbc153c09338512f0b82a085e19578b22ade920fcacbe02aea7e4897cfaa20a244fc04610a8fa3210eac82915f6f9f)
(br 142
(br 145
(k 5 8 0x1f40407be007b4252a1f817224282c913f03152a2b3012f10a1207d14e4091d15)
(k 8 12 0x9749378920a4f268974f15054232f028162ea633a44da0e9248b2e062784c04551f99c00968fc4c3900c023e8a308d3910bc133a921265c410f85e7534208fc4b229e0591412a60581fa3533a44256d10aba7511cb818eb0301fe17ec066e9e03ef5225ccede224fd3409228fc1522824410b1842a7f229e016243f910fcce0f8460f0b456d0740928c28168b2e063b82c1267244fc04c28740c5496898373e85839a91f450129))
(br 157
(k 7 12 0x686e617301963819a8064d7309a261d1ccde342f0a4dd3de4098a4e7b6b303f1339c888d51612f17cac298993c3ca79496ae66f12628ce390283e402cad983e1d0770cce2f9c83a0a2a0267fbe4faf9583e614f8c82613d7ea4e70fcf29e522a82d622cf1c9e8d51733053e46b1c4c64dc044f0b44c1503151f737a90ce392b930721a00f38726a051949)
(br 162
(br 160
(k 7 11 0x2bc2a2b25432499793e2c89914ad6c075448a5e15114ac61196f07e799f034afa107c562f294516c0335d4899c82a5f054be17854455fc7290bc2a5f9313fc6b5730bf3e3212668161f911e78c3f0b44c131f94e38123c9678c04acda8b366e607f046a09984bea60fbe8c8193a7c413391f144291d0ba937)
(k 8 11 0x6e1605c73986f738d01d289b8582a0bd45826e3e1791a6edf522543fc7290163a2f9cd480a2b2f825cebc048266bea3796c7259099be5f0182c92a3ce27c2d14a2868d43f08ab65a5913c701a8a068e80933b988a510d1ac28b20555f52b32d9689c6c98921ca28d2439f0b44c21c28b68a52ad44e3437fa8269fc7730fa6e12545bc515884ce79c21c29253e133519))
(k 7 10 0x2b4f01292320162492308265630858ce3949930a6f219c4e94df028d5246445049521949a48935b24ce47305890a60a08ea4243993794f2f18f261fa5d3c4f498652442924e6321b85e1502cdca402f1cddcc37194f790370aa7abea42f018564c131925c1979738d6f))))))
(br 135
(br 157
(br 89
(k 6 11 0x4cd306a4c18f601e71847f06a48a20f2e1045a925894442bd63004f20e0daf58479134d032c2719e41515c8a485e0985110842626c59ce131aa480ef21f9249579119f)
(br 79
(k 6 10 0x420fd622105044bc672fac442561e01d3e13c3045be0c08b386b57f829ce974f8f249116f510f7a63d9e534493ccf81f9e644bc492b115b)
(br 119
(k 6 9 0x1084c04591093ea21374e1916133b40692009ec1c2424c8a5c48ac88b78008cb4842ef788efc1331df7e5f19515b)
(k 8 12 0xb54b82878dd0916bba0aa21bccea20653fe5b03ff27fc3cc11e4929ffdd28485441400e0bbaef51090240a3b9237bc44fa5c3c2883e7dbcce4fadaf89f772b30cb6672f05607c8e9cf2273a5d2411071a6a9032fe2c0e00afcf84d18974fbb8e749099cea109cf8b54903542e71acf84d449f2543226b60a1465dce33a698285112f0022602837be92738441c738192316079f096b))))
(br 143
(k 8 14 0x14cbc023271c0c9a14cbc9a06d240f4c530166e064da98700c9aa512e5e1552a49da31cdd7c05fc4f935e401674bc3102f6a48661897cbe949f1fcdc0464e70045f91830355f911997e052f80cfc582a0ab782a18954dc047b072921dc9ed1a44210a487435d4c29788811008b512df82c840352844f3523c8057cdceb147bc43923c89a9f0108d18aa458fe02be218305ebe72089e455016b07)
(br 94
(k 7 10 0x7dd1792e75a14dfec200bbbb6857582f8565adaa8c276af81328c2e18ea516f1d4a2135b2e4e7bc5b1c988b6390cd4443a2c22c216dd47237a8a487a3ca883dc8333d0bd46141fae544725e85a3f195b136b)
(br 115
(k 6 8 0x1baed0b0c80725d5ede1ebe3bcb60f373bcb60f0841e22ea5e2a8d2b605eeaabd6210dd5e03845d43c14588643c420081c072f5f39)
(br 108
(k 7 9 0x57de91217d8cc34a3d99d25fc6f418269a9f8b09322224a40c5cbae9839610e62ebd0602882036124882036309a6c38f17505469c882922c30e0540a61756f0b66955109242952372eac1612f11)
(br 164
(k 7 11 0x8eaf6792907f757bb509a7c10973621e1d005da332252e79e9f104512973ce1912114b9e56cb13918cc23f84404c910984cc252f67a339c672921dce361c86e840e524f20e870c2630330cce39417f5d16a2931818b4079f736d)
(k 7 11 0xf44218552662494c630395f4f88972b298f2032f9fc04ed1788e192e30808020630a48017f02602358b5f045e5bc5887885da3f8bd842f5f392bc01768bc459c015280249c7698926a085279c15809e49773a4838c62b0d5be2c01e5d24f239cdc04b522dbe95fc00bf9249703876d)))))))
(br 133
(br 162
(br 143
(k 6 9 0x110a4695d0e65a1ba786e530a499705f170ce382a2dafa78440d084a427161cc0cee13079f)
(br 161
(k 5 7 0x9a7c4f8a8b815af0567db4af4f93e227e1d67d2f6627e5c5496e7c26d6450d)
(br 152
(k 5 8 0x1144a3f27ecc288584c3a49308368945a066b199f0d)
(br 71
(k 6 10 0x4d5988a7709868622e069840d1932c6b77df863e22ea26e5787f08b08622e6e4aafdd233061fc226e044dd855e088c85d7ce71cc529a112f)
(br 98
(k 5 7 0x2bcf40d0dc5e9a3050a6e2f11510dc0f05545150a131f)
(br 62
(k 7 11 0x4f82a9b060ca0efce71fd34225e27c7417831462a0e8c83a5e3fd20b9fc7f3d0356659c49fcb3068585a41099223165acc433e2ea2184169ab302c34593facc422e3a068267e05f9c22732153e450de305c7efe1193e13ddb31f37)
(k 7 13 0x193d0e865d18a80d598e8c8f8161727c5433060653d12268342c3f234347c414b91a622e05de4b206c68527e2203524191108a1a3f27c07e30d3463f06818a8f89a3f074a21a1752026410b30a69067e09abcc22a25c545dfc1882d440d1d0ebba3f66152116128c2d34611527c227e08aa4341d28d98d6cb04917ed467cc52e2eaff37)))))))
(br 144
(k 7 12 0x19377d18e6e9e18e6e9ef22d8311d31cd4dc120a82a486d3546b238e1b0d4f633160489d2f984fbb20b22cbf226e1441e3d37028a8884a865b4d46d1666b231606bc8c9192457cc222de0e6ee131704ecc7b3684c6ab69aaf66b16028370b0541534190a8dcea2ef21107)
(br 138
(k 7 10 0x1787f370ce2a0e2e4d1340717752141f978052f0b8aba88837150bc0e9b06278059b8141ca32f1500eba734d01c82030dd3c5e5c269249e16e1444bc4d2780c5c2140c7c223ea353a03376f0d)
(k 8 12 0x3781a3f2f014028380a5e3e2a3182fc31b8f86e1f038291ade0604906018329a121ed44e316a933a323d8fc119d4d2462cdc5c830fc45bce70fcf6254d1be0c27c49265cbcc41525ecc9a0d1ec8278cb8b89aaf2d44a0d371d0064dc300f5e195b21c0e28b6c5cdc8d6f830c33703064b351b0c54b3167d22a6e26b3839bc7c0fed5ce970f28dd7866703e489bc6b79123717a4a9ae70889a0d59cbad978b51465c491526b68ea0312a5ecc970d2250e113f050b))))
(br 124
(br 144
(k 8 13 0x1aa131ec0e944ac486e3904815b428b69aa481ab300c922a0284c5803012db2316122da6a922488b78d501b682da180b66ee0680bb227123d809d5025ddb62c220e126a44210b689219578b63993064c4391f4305a5b0324986052dbb84c34df04c641b8f8ac0a0649b30101c1610af837cbb84cfa321ec0d96369efa46d3da1854f49985437df2f80e1323162f8ee1319015661b5456c3902908180809d5111d2b62d9b9bc33051c83503094917)
(br 162
(br 88
(k 5 8 0xe8b7b87ec2f82ecc1f60ce2c45d983ec0c018662c0cd983edbc1716ecc5b4359)
(k 8 14 0x7ab11082eb2108f40182efe661e806fe193137234ee5906e66060f821fc7c109e843377f332d4fe771084359834366e6f5105d66b2170a3f83137029bcf4423a0dc7205030b4da596f490078601ae8a4509f45b4fb31bd0d64f6234a10328566cc5b00f0cde8613e5c490fd869691a2900e3e00e3fe26ec336c1e0da88296ca11fd74e6d45f0561ff12d9b8e53c0ab7c7c56c32d8662b30c7cdc5d069c8140c1b23596ba736f6d45))
(br 90
(k 6 9 0x148063f86406621b858b85b1cf98b50c312142c8ada2942c073324c320708b16a5290309)
(br 114
(k 7 11 0xac3e8737c28561f24c1292872d324118e434b53ac21587c6b2f439bc544f3798392027040349151827a51046390d4504969986f8d077253a2351411092d3105c01c2e6f5916f8a48a2c64507c148385cdc070be196c170901b4a618945b1a496f850b)
(k 7 14 0xb8264413a502b3318a962c0b22b7c6323aa4587a0b189164430c0e670ac122c6b6837c69b4545ab442621accb49d024b41f71a5ab6a24cc9d2cc11092d31224039be14271a110b2446a9b614621bc0f0a130b8d03590177f89088d159045fc36b7c6d290a6d0298533350325)))))
(br 139
(br 162
(k 7 13 0x1504616548a984dc153d074b60987af8a13ada88675119af0c432cfc4dc469b886be156f338f852a110c435983ae9cc260a0fca487014be338f83ae8fe4fa1099c81bed8d90c726b014841576918722310af8480fedf882d61390599b96f8824722f8256c8c5b6b0d)
(k 7 11 0x2322cce459b8f9e216c3486d62110d661e0a2953c673dc587e9d3dc69c80b0acb92e7b9d04c9e03d750694d509cf838a56702c97154e94c132ed2c6b789a4f0592e2a1f874671c8fb09daa90592e2a615387))
(k 7 11 0x13073f829334f063075d13cc6e72e318398d190725e23455bdfc5d398296d1512eba7309a1824134d071f009130705f0907024cd3e7c0723404390e47c640f838bd8c630045e122a5ac17ad8e48ccc4d314f0d)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch153 : ClosedState 0 238 (0x10000200c000000000000000000000000000, 0x301e5200800100000000000000000000000) :=
(br 97
(br 88
(br 129
(br 155
(k 6 10 0x5c05d6cb47e0227a2c01c7291bc0217731120604b2c060244a7caf72410bd1ab202cbeb6f60e33873cadb0f7da0057416676119d7c7b175b19)
(k 8 11 0xeb0cbd9a148b9b6196f224890b0707c120b398060905d483e0905838151f0245e16468b6f2338e460587c573c838c35dacb98de570546e3e0197c5c0f2d85948230f418f272059bc2eb632fa04829c12f16cdb3919310255e049b8642c8e82e193905c0e2f01c54323f6651a0c2d3d852b23a0b864e6a4c5178312d0c41617a903a1ff969eca41707375784305c197c5e09195b01))
(br 124
(k 7 12 0x2bdd8b322d5c877602448078957b905fe3951b5473b70c576b700e2f133e01f619398a62c07d86575122186b5b78d9fb80968161982ecc0b430de078d031861e1d02d6c722da1809120157591865b570031895c0232b61a02cef195b4302e9f8b097b)
(br 130
(k 6 8 0x8560299d285b7a39164590b3c866134ac2d4c332949ae61b01830ac169e806562e0125a46054b4f4912b6f0cc51e186776e61b019f)
(k 8 13 0x1e8064b572d69a1ec02326eb62d85b078385c37012907a1e3c8056dac2b1e8d6b7773e084056b5b166521f5e0f6e41496967bc7f6b02ff0b41f727f292cf29ca6b0f4027f610b8c76c295e8120e57a7c6b1885c0e0b8c4b534656ce4b93d8b403d4848ef5b0d1ec2d2c81ab6022f0604804092ddd812d61e8268c013b62ffbb0022ad63e4f8d6bb51ab85b3f0a4d612a301af0f22d80a685b011704c18626d9182d1bd1b6c794f95c655eb61482b5215e5a7b5b19010d55))))
(br 96
(br 130
(k 6 13 0x2caacf102f85de0c6b2c90c3607062877603d5848153182c660a51a0c008a815ac27ac016462b18cba7c0be16d0432e9f088b8fce21e2ecfc3f38822e1095939)
(k 8 13 0xd63d2aceb065498463d6084dfa4b9e2529f6d1f8787e1876cf4b231985fce408c1b86bb3d01a6fbb61c180a3aaedb4755d9f819233ab6c37ac0c4de5cf1114f93e37814dfaae1fe5c3e619bebd3eda3f0f1dcdb11967acc1ab5d84aa80e553c42309770ac467e60acb8886711642417f85609a90ac84772c884deec551e976427f6110e5fd154161917f8aefe15c3c858c019fe1))
(br 76
(br 72
(k 7 13 0x16dec149ce327083bdadcf43100b14e36200df5c23100f0ebd94757c60ed48097b2bead6c0554a9148f10d193981d19110f667c8bfac36abe89a110f808f463e1077905631628311d31f08236e720a61ce1073845631117b14656e1856735c1d01caf1588adb88ef5b430f2b707b359)
(br 152
(k 6 9 0x220ab76675707a1a0c85445e6e470b38aa70b381a7a020f9c40c8398f85e5b4571c2321b08eb83a70adce5b40d8479dc286314e43a857159)
(br 64
(k 7 13 0x7f06bd964068d40c33bd964fe110cef65957245e78d1fa01a71a57b3865c01f082472675709a0fd529f47f9d1ecb3c6709fc0c05048e6e5e41d8609a4f5501c9e127f1b41a06f63f8066102855555e1c9703a39049fcdfa0d7b03aceda428e2b31d5901)
(br 160
(k 7 10 0x3d58b55ca6735d0e01f3003e6f2339e4677980b68f23c93e4e1032987a2be3003ee249e43701190d871ed4380447cc01027840743805c745eccd03a3611d7384e20e689c211f30159)
(k 7 11 0x1e4ae0b8bc443d8bc2e23ae1c88657e1cd1ecaf0e398643cdd8756e8511011e6fa29dc82204524ffae1fd5c1c7f4e8feae53870e362faf62badc020701c44973d8d40eeb888571107d359d107a866b146cec38572986b23cdc80e51b043fb72e19c2e70143b690ec35c9860103ac80d5570bde89ceb7384e770b3ef345bcbb9dc2023dea43d1b87f303)))))
(br 100
(br 72
(k 6 9 0x16ce1a32c8975b0fc79093894952212ddd9d65b6b230b62ff16dac04f0d1a18db0f01202e10841257460bfd4604b5ad855a31d85)
(br 78
(k 7 11 0xce0c857130c03ce61cb8e29e00c03cee11b4a72e7194eecb71b4745b3583ff0a2ddda3fc2b93e47e4ba154d1fade2ff4e36685b14e7852156e1279d2e060ea780f98a119f28078a1c5663a160ceec3a023f0b3f11d0e2dee10f8529)
(k 7 12 0x974f908792e4fb5918b6860bc12e21f002e27e07ee7c4f8a7c6cd0fd93e0e4f8a4065e140f218d69785a121429688d6db1b1183e2b2d8530109859708c57853fbb0046b79ab0058639c07cc9e2780f44e74b9a247f8feedbcab07e14a455e4b74070d6a35b01779f6d)))
(br 108
(k 7 12 0x2845a0b446ec5235ae429db0f40919ada18af13ec227a1b8cd5eb63884fb5e846dcadd45b056b6e20d60a1ffe88392d8ffc11052db72328c7118657010902e0bdc9adc4ad6e143438e88563300cf8c1db3ac9f5b7513f164f0bc57cd7180446ed0a52f6578d3d1378b452225b8de22297159)
(br 72
(k 7 11 0x7a4590a1edbb681806a524a2d133e1d4150c8cd0cf45b21a14736221010c40215d89521982c1c327a2101191bb0e81d3e12f605206122f92eee4b80ec4ac7703212771d31ab062759995e16120e4b63fb05b8802148182ecc0f4cceb0b07305aa320ccf43a0927d8620b114359)
(k 7 12 0x27dd50a1267eec031bc03079fab1aa0381cfbd9e6018ae03c3d102a0b8d0891ab70325c078d08d28078d576f5912e1aab00e79e1818d10303fe9e02b209f61bf37b02b3d2dba88c07ab22c1b0c80bdcfbb8da00cff726dab1dc22eefccfe77d7074ea3bdd8130a6fd16db5ec092acde2b805220b1704eb8120b7101c03665ca1401bb6d5929)))))))
(br 87
(br 134
(br 96
(k 7 12 0x27c089f05b6aecd4510d3981e18c3e044f0558cf40d45fe3e0f02db3dea2ba3a8c3813518c8a1a36416ee31bbcb5cc18c3e040182dbc5aa27730dfd749d03e8a2a5b844fe162da12f13c67a12dc2286a79cf8c7322c2257a4c169f42420205ec6008fa28c9530084926228f818c2fe17eced4a85403374f1d542fe1447c6f0f5d0b87)
(br 72
(k 7 12 0x35cb24681508e99c9f008cfae4f8041c05818190b01e70d1ecb22d8f57a61c086ae80b97044c6e327bc805c889ef34285530614505cb88b6702edd4c0b0f92ea3637901619d53ccfb788b670c43ea2058248d0be3e0edf924c120b2347f7f8c510fd988a0939c9e160482f7d6ce74693d46a12109eee799f0173)
(br 76
(k 6 9 0xa6030087f47eb5d0e2dc064f1d3980f987b47eb5c03c315cb97901838f70e589629e0301d10d9790f4941f591d399721a12964bbb9b16f)
(k 7 13 0x34564f6508cfae2982e1c023f83e0b87008181a004346a07a218fb21b98c554c04a982e1c50e08176e1d014f047ec0b382a0105d887fb1204eacfee2982cd4010586b78d75080e4f0d019f25032a65768807ea159aa69e0454288a2d6eb2a1f31dc4a05ffd60f084740fa2812370f8ea17cd653c0468928eb27c916635314d1feb2de03279a1065164f77019f73))))
(br 129
(br 162
(k 8 14 0x409456258ac81a5b7709f510d1dea239b1339285b16e04ee37a88688511ac94416e883c2ff811d144a93becce6c57404a78b2256f1146707d964b4799f14409589448be6508b5e4ee6710be6778fe4676196acf18451d418eb3100a8a196b51a91023a60a153ea24287d9b983a1b9265ea2358481e32519ba3a6ea8d48dd5119c3ecc689de6b253d8b43423078e8ef25675b13)
(br 152
(k 6 10 0xba3c874ce2607574264282c5a07426162d00ca70b8ee6b20792d5b130b3d60f732082f30a286eaf0b16c24748c459b89e9d14b1a792d2f31)
(k 8 14 0x79bec2025040905899a83e05058f64109230170212d899c058643c4c39094ba42b98b4263e04812be611ccce3fde0742c3d6405928167b5d174b40f3589ad88a028c8190f04d6c2c07c8b7821909230642992464794fd913c13197b14c92288e68a9e0dc7ca649192d312f01f2b30cebe815882cdc33878e4640c82df4051ca780c262980cb5640e544325e125443919373105fb3950cf665e2f9de0f0b409b82f8144c341367195b17)))
(br 124
(br 162
(br 88
(k 6 12 0x1ba0e8f659370ff8468fac8c41d3d01931171987a830b1ec7ea41db33fe184a2d2c8dda959886edbc0dc3262af1d069ba1d7b5b)
(k 8 13 0x2ec94b22ec3a4a593df99e6058ee1ff371cd6cf3129ca78f630d64dae61b872c3b707c74942d894396d2c8fe41df35d1b4b70e92967440cc303fe39e18f6b6ee10ac42158f98b6ee2db0c0c967c3d084c42c8e81b819e8687fc451dd621d3d2c867869ecf8189e869cd621d7181e1831b10621a420f87564e41797c1911466192fe9e9dc421a735b2d1c60316d1feb2116b2e605466193d0d2d07c030c9083e333d07ec4515d8596e1d7f2501a7a51589621d595d6f))
(br 152
(k 7 10 0x39984660b016318d0c4447f2cb683f8a82c945b2f4a16e350b250e635851251a1ccbcbb6e16b203baa6d2325cda7a312d0302416099e8c46aae0981a7a129762646089880325359f)
(br 147
(k 7 11 0x25cf602c94e60e4124b4a7b4f07a5cadd64540dd6c94b21630d6614f6062b9645b7b13084e6108248c0cd28da1c8dedcb17b03312946d0314a0e018cd89e96832049182e6114b121a7a0ca2c0649359f)
(k 7 12 0x2db08c63d8f818c61f30ab8091b81859860cad92e6e1b849620a86434091e9f56c03448061904c5844926b3e1e87a7fc31c96d5c39598720f90487a3907424648b3d8198b9f37311700cc6018f8f613571a2139d004b185edc0cb46189832b12d7b3101ff370274a46adc6a0786118480d398e66e0639968f673135b0b2f))))
(br 130
(br 144
(k 8 12 0x1a4a06898e61300c0e126a1447a6e0266e9a8b01848e4c4370d4091dcdc34940485319370d0e898351901c0612e6b63984a61899a835ad828c919028491998049196904350d40c941905824253ead80a09231842a19459e89b78390b6d6210595014545fad8e464dd1a96c21830fce40387352f202752a2210305330dc1a84cdc64c4108a8423231028353984cdc7707170901)
(br 154
(k 6 8 0x3c94cc2208587d02d6437049896862822e309e5bc279657404a792816092d02c21094101)
(br 119
(k 6 9 0x654c5104c6404648822e0212046261a005442309410b63209731041913005cc84cc2d8686c1e86875745b3f84a6a179bd64190d8089801ef1a84dcc01410b)
(k 8 13 0x5b0491826410b6325a6216c8c2d313300b26028e4cc5b104142c4127848087930cfc02260248c013d06526065666e1601d260212b65a3182ea62349d133700c240499c63032d16cfcbcc41e9b86e122d8b63f96c3c4c231a86eb6065e160bc2c0b8184c2404940082e01312d394d18ca6330fe06028253c7f6f0b04266279bc2c279085c24042d8d6168b9e86ae85e0075c140b808487f6f6373145260b048330a82c020a3240425fc0f234197))))
(k 7 11 0x2f82462189781339cf84435ae9c85f113104424041320a5c230e4c53402899ce7ccc008688237404357419039fc4c01731f07310ad8287c1f0748c615b87014be1083d641d2329422977f6f0055b0d0721a028e41342821c8b61a078eae83aeb5181250af8d60ab6e60ea8c6b5b1301af)))))
(br 77
(br 147
(br 124
(k 7 12 0x3a8bc0a1fb31bc0aae003665759b50dab20bb5c2d1284fb59b3b13904c3209da8d5eca10047a3507305422b898c84a2d27d8b63900c020a4d598726f02ab949083d00b683d3fb6bd8af623658864424d164190182c945c6090b6826855773)
(k 8 13 0x3e01cfe9a26412d4825f8143e9a0fabacebc3c83a1d1639ad8e6135917457828ddcc5b0c91607050596657a90b7062e26022a4dd160ce39494d2f67c5cac20ae8632173067a34d1f95c4cf48312fda92134ac5e0e631444d0b0fea4ddff1417145b41b3f1b47f159fd280591a09cd66046da82211514473211797104e6398ea4239b68a85b211c8bc18560ac85b40289d98035107206421a8c82c5c0082806412b3f9fb7))
(br 157
(br 129
(k 7 13 0x1a8a4b6590322681390326af62ea045b3045f37f8385505ed94566c129306044c745ba88fc265903226623a8325bdc89958056e4160e26608ae04326a820582c9b8afc4596f8538d662cf0c4bd99b814040b590bc59809b9884d2e8c95a8b98f6175244116db9c9663a85056315d38d66e60eadca54429144320a544ac5fe28a8ca329b90525b665b1367)
(br 124
(k 7 12 0x113d8e61d9703b2e7b0322c1d9724426f65b81988591d2cc32234c4dc84727b0b6391fc326e62260201c928531908427212902b23a7b3650a064ff2027b0f89ab80c9092803250dc3242e610d586210809225700ca8be7d0383a2101d9130d426f73e619bc7b3983e409978c83100cab6c7bcb370b)
(br 135
(br 144
(k 5 9 0x57bb4b99e191118605730ea5206d660bba260203e43a393106b7773099d4ac735b)
(k 8 14 0x7b0e63a105cd245d1bc72fe0f2e618e4de22e443903fc044c290043215e914c8d4381a2c131fe4070cc96f1c8e87f6f2d882729225dcc7b5d00ff011307831d4561d01e0c09c1882132b0820e1d12207013c89f4e18010ad8c94eace1d4ac14b55b0840209bf826625b0fe027929394d0fc3933808c4b3590e4ea179d73c6758c695a1415968f76a3f8ce5682921fcb36a12b99041c3fcb2506391d11))
(br 133
(br 144
(k 6 12 0x98eee608a0837210eee61d20884a4028429707e4ddcc83ba023d904f4194a836211dcf63a6e622e5ba2625209ecd4059ac626e195b)
(k 7 11 0x274026e620bd349d3d9b8310373a3a6e1631864051557b506c9122e74dc28ca8323adb0b30cb62087f1d3137010642a0c8eabc18314f00a143fae9cd247320db85e1934c541c41058e6623388421730850404de5c27516620b10404dc792b8371d0b0826e02322f04101059b8020a359d59c544404c55fc0c854d5beae0c80e2a37011f))
(k 7 11 0x9aa665904793500cac213d9f1fc061f80c3f009bda966226188221379700c2b0d4266e333e00cac7a210229f2b8103a6e2b25cbc64e4c408a5c642a0c854f411318222abe0d9d23f8d70c354fb78a8660c2cb7a5c5b33a6844bc07fe421a88202315116a02372a0ded8824fad44f2c4bbf96a970125d6a25311d370b)))))
(br 152
(br 129
(k 7 13 0xbb5b83202409740113391644a3ccaa51255d09e8b2915eb30207131d2dc0caa8440b4f4381908aa93d0f02019e5d4a406557c43c9b48e04872781cb7248c856196288a8ae831158bfc31b913410940aedc95d48704bc20e529e40222ba374ac6259ae4a4255b13671642602c5746975125c19e302ed48c0b384b2320596ab35f2b8573)
(br 108
(k 5 9 0x8d3caec4d6a9f354e6238a04e0c23008f8e73e0298c322f1155)
(br 150
(k 7 12 0x3840a3853ee6e727c4c648b13e26322fa29582fca8bf9cc42f027cf0e73a0c642c8b20e541639d16d30fc81f24fb6d6645950506bce1acf82ff35f08e6418319550e1072f017ce59aaca873e104d3e8535191f0f43e0271a021604e34354945af8be5f97d14922a39b9c46809244c493519af)
(br 115
(k 7 12 0x2cf89701bb4dc09b3884bc210982e28552293e01299082809f6884057ebc3c9b86a23bf27c147929afb18671da153fdba4142133df8a55d09afa29584a0311404353984de4a60044e7c7c0d84c2d00494dd7c5f019586e951f31)
(br 171
(k 8 13 0x2a4be2127c46d4838ea03df822be8a5614ed4425cad49f7090df88a398d67c737904ae78abec61e914082022673c522afd788273026828a3e25d3f6e109cc37c2163a85f9f3c96a5adfa2b180e9b8260abf45af25d3e4fabd149f228748d549b86f842c1fe1c9408a0ae9ccaf4f89e2c08637908306209ce5d3e0325940dba08845d1d10e8237c2162dd1687291fcea8125204376a006bc7f1f006d5751400e82feba108ac7a7f73c56d)
(k 8 12 0x673dd05d47ba09183df84959c3a277843eaf5495e0e19415d05d01b50176e70aea08d83ee74bb9800f6958a6c629d786e70b9cbc566218c9470aea084ae6739525faf13c501d2f512546c2f0ea0c64e173958e1410ea2841e1384ab6a01f38827373cb9b8ce1d20d78588a4f8c8e7010667cac5a856433ec6af1c2e72f1596ae74fb19886090929743ca1ca4e15d41085ccaf13c5bf81))))))
(br 153
(k 7 13 0x8c36821587088d04dc412bb7559960383811d4e14b9ba0c05af09e032525d5e038fa0b682615b38031092f082f1b86f85068c541284c7429670bb3384df4a46a178a20a039b91a0b896a410ac3e261520c3e061156cce5e0fb9ce20aae418443e713f)
(br 149
(k 6 13 0x105547e3da5c7e12e9a8b0891b84567f41453841aa084ccee2062a82a37710ceba131f8296d1fa0a2808950ce0e2aaa04f0c72674557)
(k 8 12 0x99260c49bf08a021100482925e9154cdc2dab801551f88952a60fc4c013703bf8b6925e2babc412bc4c3a1047e221fac54cdc89070f527140e905541328b38fc5b02a8246209aa4b88285980841e115083c37e0e4747509b39c283528a039247e46a2cb1109b9620e04cb7d2937e0382801132087f220a9bd4e2958e1bf01867bf3d849bf02a08227e03c516a2ab31f826415adfa982fe707b8a1ef3df96ae7055763))))))
(br 72
(br 147
(br 124
(k 7 14 0x368184d45013db2c510d766b604bd831170c75c5481cac070c80d99cd887a3105d6609a6809082a6c461455b75428060900d1426721cb7478828e50a3c416c445018980a42b6020c23293391084fb00464228083c29e80339310b68a0912f8e3d9b52e7a010043d0081a7ec1c5f815da033d16e069f0927d83d6d55c991868421ad6e1422869d65b6d0491946095173)
(br 130
(k 7 13 0x752b188e610838088221024e4eb1d646121ac6b2113428d64649baad80329126191323064c4e43694231cd44b558819038fed62e50d399703c80ca434e405c4ce417090101a0a390a9056b13cdc7212462ac4a42851182ea20685dd403392b9f0038491a08030928b98de6d04ce6123a8b90814899c8032b00908f220848420903230d83)
(k 7 11 0x4f39a7c3e0380923734d1d4461e8167c18a7a687c34210ed5b0d01a6e3e4636acc7e0dc0feefc6eb6463080869cd785b7505cd751b5a889f7304c172b1e86c282e459485b130c27a1a3204d5d09834f5842c96c4c5c1ce42950af43d0d215cca30a4b3063d02fa33a949c93e03865344daf5b1321c5)))
(br 142
(br 162
(br 88
(k 6 10 0x1063d029716720a88af610f9c83d1c8687a2900c8a46dd1d1c55e29672bd06a47139ec4af388e88a071488b261ab61580320e291535ce134125281af21)
(k 7 15 0x7b09270b9c3e06ba3a1141fd71c69dce349039e327a29f9260f8388ab7a9030d00e5deb8a49409272859735b2c061587d17c4450e94aeb39220335b2c8a425baec497b0fc922e8a6156e721d1ae2991019ad96436a0e1398125c4939230e5d7dc233a87a73423a96e46228fc0649390d19c9270dbae88a6705c3e063f2941))
(br 156
(k 6 11 0x2bc388988a1afa0f691a9c502106d4a6db95804cba724986dba6abcf4390e8c606c9a0edcd55dadc1d20e380a09810264c227b7123034b75da093af601fa7b5d67e1)
(br 168
(k 7 12 0x248142e268344525f140544a5ccee252fa3182417868f81d3e9b86e15738f8596a026a4096f8380945930d012068a416dc296d3ac7251974100a0bb7449b40b971d712301bce068c69b8a0587d14f419f15bc67104ce0d451f1ecce1b45530c0a880929233aa096e8d0d0be1)
(br 153
(k 6 9 0x5c4516f2cbc038bc242e0ac7a0e7d9d7b05b750d3d83a2d8691cb8563d0348cfc0f95802a6eab02a3c23d0e2e16d2d5ec028bdc6dc076aa34ee38a4cb8923f112341)
(k 8 12 0x63041e3124235221230905e463e0748c423b45e73521f2b16dc2228bc12248927e0a4622883c2658932e0447caa0467424548481525045b84434b708a09f918ab88c61f1580f844921b3af6338461b2e0dc8c563d410acfc1f9f56c412a8829222ad4827e4633f0b8b082e2b2487a769c6c2567e1e95492178149217df0ac54552480e7ac32e0cfc265959281a2eb3cb9c23d419d0fc090bbd87ae14191c5)))))
(br 94
(br 162
(k 7 11 0x2ecce338e75b1319c6709adacc3fa3a0449e10f38066b65aac288b27d49178e148d6b632266e04316115f0588b089baa88b738dc1f2ed196133c0ca571c0cc351aacb63ffaec4cf33e498644b9fe419c9084de34f220aacba0602ea4411794c645d9313b70dc2a190bf8e8daf49)
(k 7 12 0x27c2fa50825318d294b76208c463036d8d0a716490acfa0749472634a29f0b38d99d529c38a4ea94c4179f1106ee1384567d71032f44a8286461cd133346dc7039f01196c4c64e13881e39240b0adc6354edcb13396e7b2e64b745e05ad8826b154c6067680ceb41c718c3e0b7d23054f462e179))
(br 88
(br 98
(k 5 8 0x795294ab65295916620945316023c8b3c7011f092a601af)
(k 8 13 0x316948b9f0c79c38ec8943981f3839b8d283103e7d58d22c71a514bae459fc893aa51c54e36ec0ba99560be700b231ccad4c45948940dc43e8c82ebe950c7d29520aac0d9a08c7bd2958b0242b1517c7a01958bc8cfdb855b8a7871291283fb48a567e2c59c5f389fb12bc84e62cec443ce0fb0e471a90e362b62bc2484af38a7c8be7b3bb025b1399523ae22ef385601c9864133f6e022aca4827301c2e3a0ec1882730e8f8325b1048c19019f79))
(br 100
(br 81
(k 6 10 0xe1052a25b01d034642027acb64617f47e158f4b6ce369168d07dbdc0c94004b21217356ccdc4fb68521fb27dc3aa07ed668c090b8f8ce4f94c028a354a4460659711d)
(k 8 13 0x204120044506e173abe8c5b25c060c7addece3a229826200adc0c84941c6a42b171c4c4a34b8f95774611c55462dd154625ec1eb30441ebb04dfe493849fd1c2b24527c9068c84a31facc9f1283ee167d76b062ba3567c319770a0c0a88023f2d5ce0638bc8620b3680203091f845eb712356e79368fc01db84812e2cfd37f81d28c080601091f806229bfdc49fe3aca3023ad14f20b7197074a25db68fc6b5a9da31bb094923))
(br 76
(k 7 10 0x36804221c40c4901b7005aa08bcd88b2299560638acdbb54da08bc8e94a91009c2f207d4af20e38ad401a896786dc28b88493ca8d187939811141002223ad0347c2851e2a2ea0056e522dc1f6d501db784a538462f20111392dc01112567)
(k 7 12 0xce3a8e2468219e94412c99c0463804dc6304d2bc81d2516459919d49575c0bca099c44a40108c741481804e429c688b5594818a6ce4a384b3027bba82b070f26e114f0e56baa460aaa231acce6047127c249f02dc6cc8c59a042ea239752941b70b736c0818044f984ac6201b111a06012108a092acb2e24622c01d1590ac6357023bcebd)))))))
(br 67
(br 147
(k 8 12 0x7c119e9d63ff9d4463f5e20dd41edaa7d070a048d86d6b0dd3e8328c416d6ba912e33a6d1882da3f6127c4139c18ba893e1fed4359f512d53eaf5b0b36a3093494f48714011fc09011f9b81536a883621099705c0ba896c14548148c267c08c25060edcb10b23ac7c621725511b46d4f8491b982b82ad9466d5104f03ecac9b291439284908373d1b41403164db1a191f0c4246c05d6cdfa418327f51d7145b435097be7)
(br 96
(k 7 13 0xeaaa389194637578aae23a05c9a113885562c098ada71e12f0feaaa907fa908e2b085cc66e08b84497105512cd6a2108154a886e5d5efe08abce26a1e2ba35c0a886b151be1384228ad7815a95ab891848af2331544f45137c2aae08c5514450989d2351711f)
(br 88
(k 6 11 0x7106b8a7119c6a0611a9817c5578b6e21f07fe6b09012508a12738b75e838108cb5012db8bd906af16dc4fc0ab153409e7186bc2f02b8802351286b727b1f57)
(k 7 11 0x16a368025316a027f571b1b475747e3696bc2231498a05384c5372841544350a46b461af896c24840f9a89e6f01f0802c5317cd6c1f0c661c551296716ceb10948ae463a4a129742d8b66a4a2daef98ba3fd10126a1d33807ce19d5cda6599c3b02ba3f290fe0a815555c1fc92a3ae3fc52c47e4971b57b))))
(br 96
(k 7 10 0x508a413bb1ba1147fac6c0a80514e574e13d95e261842f8a7100cffc273021ac451f1b0f47e7f07d14e76c0b948529a1107c3d08b02ff2eaa0ab881a009dc93033fae9de6b2a83ded1791afec303c2a20e954069b8e43e0a806bd140594c068a137123)
(br 88
(k 7 10 0x5d8ceb719d6eb63d0e30a51c09a95ee47f22466465dab80fb17b8ab75b1276e46a63f81f6499181df72de4d6ccb339480928ef5111a14ea29dd926291bf4e2b60079ce279d7816012980e0e05ec00d0852ea1596a03023a852810d58866af215b3f)
(k 7 12 0x52f611aa7722ba5eec5cb5dd4f3bb6d87faf02ca63642bc76e05eed472a061472670a435b22357a67532b86a672b81dc8008681b6ae828a14f4b72b16e06021a214a5ecfc10d08fe0e835f40d2e81e88ba01f08bab62ebf81a21236f0ea23f722ca74272ac576d4d125cceba03c4a44912be99bc3b9fd7a3a1155c02cefa0e8bace4588afa890d032925))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch230 : ClosedState 0 238 (0x401200c000000000000000000000000000, 0x1101e1200000000000000000000000000000) :=
(br 162
(br 168
(k 7 11 0x2148a1a17a18582f088aedc2d3da2810969b827bf4ab78ac74110bc2cb12b653110a650b074f41d21930ca450f63b45328ab680daeb294465b1b30b43a169a61434b1288da7b12cb5150c7c21219a45d1d01a214b3da284bd11ddb40fd882aaa0f874867b455d651be151f0757)
(br 78
(k 7 11 0x552f98a4c931261f4f07cba256f5ab6c683d37d7a4c379f57c6f6d1f1502b310141ec6399940f3b1f450c41d9a6347ec42b4483a2f0c44fe90f63498ca69078f8cd98ca1541d2da60d874116932a7802e99a33a074bb51231a02d952dbd5c6b92974a10ec448307a8465257d095bfcc5beb9746f4b50e88c6931147a62658f96ebb0b2d43)
(br 68
(k 6 10 0x10225ab84b6d32e981a25b450c21f9bd8aa0b657d1b441a1bd8760fa4c1610b1a19282a432bb2a7842a5b6996d40e834d2433d24cc64238d0ccb02a68581fcb02a283e89552d)
(br 178
(k 7 10 0x157cd75940aa3e9e0364b1f456f3b0511f499d81f454bb56d0b1bb36c884336a7e5026eb70348668a7e4c5308172702fa1d90c8b2e9b7b44307c0a7928162b16a170e178ac1d22b7844c43d32c0a43262a8f4b5511f2d)
(br 48
(k 8 14 0x58b182d9a0e60d2d3d831f4192115c2c2f07d8893433d25084b122d99343eafcc52686571105a7b4d0a8341d57550254b6f3e95e930f82f8c16895bcfab52289eb53e9be422954b44bc61a0857c1f0c54442320fa54653d8883e0a8b66148aa0787514315798d267a5a7d4d04aded301f5dcd4f0da976aae5fb04209a960d2d3d83085623d0f0be0b2101ec61fb112cf4940f86896aeaa0fd)
(k 7 10 0x29194db6a0353c0d25be8ca636f2500d3d8309a7b2a26aa96852650a5b40fe452de2ba79288a109548a5e2287ad44311434f4b41bcecbab56d3d8d17d0ec86654f18ccade4a2042c4208a283aaa5a5fdcf))))))
(br 102
(br 153
(k 7 10 0x763793c8717818d86f178dc0899178d8374620c5e43cc8dc08a8fa58a8d021e11a04bd3407f685d8d48b78de118197ab8365f1887cb517918482e819060f7df314c9e7d21dda2cac5025e07a21787cb70f6f43)
(br 143
(k 7 12 0x14e1126bdcda089347b08a99680a488894ed4368a952a77349d2f5d471b4355ef35755c52ae8bcc42c888ef4ea69e0f89e11232750a153d9ca8507454770fbdaeab88703c282f5d7b471ec5a62518f76208ea4be1f855303)
(k 8 13 0x2f94c052fb78be5a80e742a7b0b5a646b7c39588618604e439230f6ae1ec6047242b08bd8220f2d311844f47298f6062780db411299bc6d031500c5d9d0a9ed5c111ec0d0c7c02ae9f44315818562e8f8a93a0f8a8ee81851f5ed1c590a607146d13d6abaae5aa9bf807ab958472b87b198a2f158e4c42780cc4434710d4c0337ab8fd88477f0de63021520c1e1d08c7c1b244ed5d1d9d132362315074190a8fc28da1ddda9e035d7b5755)))
(br 150
(br 152
(k 7 12 0x108c81957ea155412c484a6a398321e0547c16871a17c3e3201a340fd2703e330a17ebc8d1f1505a5a28cf891a83242aa94ad30b4b612ec03351542b858900c6d054d5124a44954060843e554bf5b98d0703abab90366907cd835b40b02d0c2f0c81fa8505879286901c321faa05a145e053cd6285198d5991)
(k 7 10 0x1ec1606eec8bc64681c0731ce8222a7b4f0c3e603e8818551eb0859291d0063a5e00ddda23d88936f1ac80ca4c10ac191f859b076901ac6611641c6681d645d9df8d9a2c9dc1c953c128e84a8505b081125070399))
(br 156
(br 152
(k 6 9 0x671c5f0c8964443294190342e44b7549b5d92c0342e0d965a259283f44b00fd52a5968214b250300ba35b8a913361887cb70b4359)
(k 8 12 0x3bb64f607c543e92ec82c4b7bf312c7f2780c94b3a20f8dfa089cf64252c85962f73602c0601a2864c408a28f822a1092d09e07772166cd1218240487eed0b36b20f88416047b40307092d690094b031fc7f3ba780d1f074240c940892da2866884ac8068fa282c08f99dc0e88ac8074b03092d990947f7b0347f25d101af34b0bc22058252c9409214c3e6f6060060b8104bdda81a1dc35141e9dc342c05069a56a120dc5e6217858967b09032d87))
(br 168
(br 72
(k 7 9 0x11090243e5b8580945089d9782f1228e0e12d20751d261d90c1a471f1a42e640b02cb321a28f8c21aa44748a62de31491316f1147c06a2884211a43a46128e2292212221b81b6e6103e2f0d450b87)
(k 7 11 0x48c4151f058156282c225e760347c094710a76173202d0c4548adcc50342d2c1fade0c44bc56f02862c5048881f9d0843a931147c5499854712c761787d0c1e30cc85c3816074ecbd324987d8a0e058b707e1635b41d8102d0dbd640910c08e0914ecbc21a3a4c3e0e0f8441887c1e6f907c3f2609148d1c610ec860f450b877b))
(k 8 11 0x2c836a79884f093fa38fe1644831894f3b2f0fe2a13c251c14f185cc85a04514fe0685bec38163e888221da69783b470733c470711416fb0e048c41607d1c1c268769e620f89e1222bfa38c6165e058167f2919611450596c3cebd88e114168b3fac88e1285b440b2d432f024167f224fe0b596911a9e27809470594ac8b6641a92f3c4b7f01d0a03ec1b6d0552d143b1a448452142c552c070e81615458d596fa5))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch246 : ClosedState 0 238 (0x801200c000000000000000000000000000, 0x1141e1200000000000000000000000000000) :=
(br 152
(br 77
(br 78
(k 7 12 0xb8020a2b17cb7039585acb370b0ff2e3f0ccc60bbfd280f245280d2372650e92e1145863221fd0ac5700a4836ca850ec6a3fc3b25416e628ca44c960ffd4702074a20a0ad3fea3244935ebe37ba1a5023ff2568ca275e086c01572f0cc2b02d895ab748804646375a440c0858c5f7e57a541524488044c961b5f1a41597e3402261b0b53)
(br 92
(k 5 8 0xb540597e5c2fcb804b44c0096894db6200908012d12a5c016d51)
(br 148
(k 5 8 0xb32e6040226ca2cccb0ec089cb8b340b28843a4a17d945f37248214b633f)
(k 8 13 0x989102cbf72cb13654f8710b9725c730e9281819059c407e52a0a2fe52f8995625215b075021c896c41d51063032b92909520fd90271cb4b80a5f17ab85f22c2dd4194597948aa5f0c82c192d5b0dff02c3f655052bd7f744c040091aae5305cbe0601a5caecb0b131cc36a200d7f6750de3405afec0305ba948972b80eac2fab85c4f76c408a341f60986f74fcac2f0bd631a294025eaa0086ec6060bd9410dd9b859622682d2a108d898a2468d8dd5421af22c53a7635f31))))
(br 95
(k 7 13 0xbe310c4ff02174ef18c0f2906050efd1973bee40f6c4a32ca54681958c419012d13064c15f7784a2e3f98a88965705302ca258ec94031d84ba5469885e8d012d5507fb94b128063b00cc4310180969082a04864a2810e5026ff1702a12193b41bdd60af95ac208895062fe222c0612625295d920285e34eb4097aa89616b655e2bcb47f702658942ffc12159)
(br 83
(k 7 11 0x36310d12e250d1babe6b188d84a5921ad1cc5f2a8c46c569296487045c965cc330093e63310d172292cb58d87fb936964852c6b008c4310c6d4e431730b2519b40cd4c1312fd5a4901212d0c622659a849356d0e2220dd2ac8c6155b45a920265cb8cbbf365f41bab0da0a933e4f85eabc1253b)
(br 89
(k 7 13 0x7f1fb940dac8927e3202d881ff8bc6417acb95620933012661d8cb5e4811592c40cb10d605242b2fc6e2bcf191347e4b8abfb08197d02425b12b00c4afe2e3fac4171784989e23128cb61b036b3d26ff3bc1b31ed0945c2525433ca1b2f5f16435189652c3596404625a3b21)
(br 71
(k 7 11 0xca263b750ec1a1cc1f62d0689c28c2173f85e323885c2c72a59f8e52f419e26b05130d752171884819090035e191b828023f2f55690b476371a47632064245dba978ea190533016bc129786eaf05c121)
(k 7 12 0x59690d8ec8102cff0a0cd96260d1dba8d631309babe36562a89502358d7d6d2128d23b0ac76d752128b97c1728fb4beab0a19876f1c10c4b23ba3210622ff152e91575b58562fbf8ec5f1798d18d8480d1dba8010d1dc28855509892ad59690ec6b3f1ac4c18b2c08c134f89ad646c3fcd863763b2183))))))
(br 155
(br 77
(br 153
(k 6 8 0x196fe532d5a6ae199fd0e6e1da7f0e6580d5c1c0cec44ce64d9d406d2419d46edc0300c36a65f49)
(k 8 13 0x2b9749a0d81cc6e50b8aebe924f9de0fff2d5c644c630ecea1b490dc016304d6aae0bcf8ca8851131ca96813b4aeeaca730cd0e9f2f8d81bf10e4ebca4f8cb49f86618cc444315309bd92683801131cb19255c172b42fd2038dcdf2f828774e9bd99f29c9f1b81f7cbf0ba480e378d87b1134f5319ea33d2067d232b3f52c22668c83611b1289387e3323694a653cf8dea4cd17af875df2f996320c846c41d65c08c67551177f))
(br 157
(k 7 12 0x1d16d363919496feb2398732581ef90a3901c96eabe1c8c898f17517c32727e6d93ed61d006ee59851c8480da3035d4653900c0a831d146279702204cb08bad184a051980fcba889cd88e61d032960a088fe0601bdcee759fa106b9f3b250346bb101c92ea661acec4b13cb51)
(br 173
(k 6 10 0x10a076041f201d5fb441c29443a24a7c6f76b41bfc1f2428743af88dee8ffdaca3f9d8ae7f2f)
(br 141
(k 6 11 0x580186a88123a6e8dd6802113b06c07c823db0239650e4393f05c38720b01872325e0456c113969)
(k 8 11 0x4e192985313873f83f873fdb9965a95a26363301a48fe14562664e199f0a61234ab8ab691dcf8693f58c3839063ff837ba56a1f2c836690e9fcb07c8ae2b9fd94761d594761d87ed1630a510d962ea661ba0cead22ba1cfe5694cfe1fc38990e5899812d36e21cfc34ab94c241c4383e4ad1df48fe661cb5612d33ed752568bc0508b48b1393321c3ec3a487effda0144d632e19865620e61cfc3b055a5fdac530cb1afeb234839e5330361)))))
(br 143
(br 92
(k 6 9 0x25c490745c0ca70751601d38c8ca9a497f35ce200e2f5971031101433038884ecd19a4803a524a2cd301d169f92f9ae5fab91179f)
(br 148
(k 5 7 0x1b10817c1870841d170861d2c2707473da0997896110c8bb499a9f5a9ca5f1365)
(br 141
(k 6 11 0x19a360319458322f69135955c336b4645ea6021c1348cd68cbda2234a44396506474130e9954c67d28d24b039f17)
(k 8 14 0x21328d621873483903358b9a60385c0cd301ab81717efad433074bdbe06221999465085a4390ea14a22fbea6b20585c3f4b994694381a499e3f25cb21f8d2215b6ef1968d33619644b36a1641c3a34f29c40c444881c0d0d836d3d2d6552f95a1d0bc67224916c5205ac8390ab82265085a45f88814cc9717c0c19b492e445e7c9c29f78a6be2995d3e29924220b032100648a5a98073e2e2b94d3e60b6c0da45704492060b8a32d215324492039f3335))))
(br 158
(br 89
(k 7 12 0x98136905c5707da5826cafe3952c193bc1fca32af898cb0251033133a9690ad89f9b34833214b352d5362d02ec60d92ccb263583c4237184425e66079a4b54b57951436a9b1692cca69eb0236a0db49a296578ccb57564044b6c40cc2f3eda2d51108c67f593b)
(br 161
(k 7 13 0x74af0d87815875106c3a0661b59ee878988436a58425aa2023486c42eb288c610ab8e8c63305c020d93ab87ac8591d04296a26a06b514b0d2bc745712cfc6b0b898aeaad20cabc0385c04cc856c0080e1c358986d0119836a5b5b2c5d446b219f3b)
(br 95
(k 6 9 0x308542e192b46c651696442308352d2c8bf8e78be25bf8d4774e19402c6873f8be610ccf9b82f3085c4e0f91b8c25faf1fd3e57195b)
(k 8 13 0x4faa808430e0ed543b0f02c01bf213308b5283e45caf2701f23361164767f108263b05c87c4648c80f9270cd8407c8645d6f3c09d681d0e650d4fe2e0127cee9c1fc0554af199090a6910b09bc195e04d94774e4f9b842108b83621ad02f3e76a22c9fc763f8ecdc013f8ee9c3b9b08476b61ebe0d884a23a88421511fc3cdc3b04c76a21d87d38fe3b07cd85a3f842af360edd43b5114cae436a1995c4c691d884110399a4c1757035b2f))))
(br 161
(k 7 15 0x6b4895c9f16e1cae063582e6b39003ec5a26ab9f2b94964659ae7cec3ec40d878e4222701e2757590e457695b3f0c2b615c4c761e162c801cf9d8aeb21e608e849bab04cd5e00c13919f2b8cad90805884cd4c220842c171081c3833245962e320545c0c19be9fcf8be00595541d215783)
(br 167
(k 7 11 0x7510622151030b8701603510d83a391900e1c213353059393f004b203211126c28ca8cc4c1d0357053a886c51370b87004b23e9f8b2062200e1c748c80ccd4c60aee6c06ae1a6dc6961094b23a1f8044c09e18274e39657f83)
(k 7 10 0x1f8ae323085c0c108c8e8225305c0c13ab8c813394ffaa2af0c85c180631a98c622044a6a2166e22c296e938046aae084c54d7c189f8ae325b9840c031d0cc311986206a6108fc06226e0c54c9501abaf8010b40c61329f8882121c4d6c650b988054c03938055c5716ada02149960113657f834d)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch272 : ClosedState 0 238 (0x1200c000000000000000000000000000, 0x11c1e1200000000000000000000000000000) :=
(br 133
(br 152
(br 162
(br 108
(k 6 9 0xce640a4cdf8d27a2d9fc138916cccbc0d30c6c759bb48f896b1033dd1789b986e9f691ae96592e8d81783ed2cddbb210f)
(br 150
(k 6 9 0x6d4b2c81d4b07564a40287c6c1a2c8eae91a4a17c8e33a90cc8e45271146425d183654958b13)
(k 8 14 0x178be42fa3248bf128d88418e6e3f0a0f8977e8a11975942d4aafd24ec1e9986e451f732be0634511181fc730afc4c2f6917d325f828bc2f13d8e6e191f3b096b207c80b5e25b180f91ba384089969121f5912978eb88e62557ec6613b0844aa298cc2764680c741f3dc74293992e8c1d81132d4d36400e6496ba42924edb499235e6964a04cbc8d30a557e9208e4b85333d214263727afc7c09ad91c814b1d2d0d)))
(br 150
(k 7 12 0x17c0a951983a22abc4f87caaf9881b2244c3ca94a8267e254cc5f19854b3d06c0e27cd50fe879ba2399a703b321444c3e244fd3892aff0f5cd9f1ea0f94903ee81a2112826ca59034427e1fd2fd4a076697ecd17c9334e8a9625a649202c6c1c3a0e86c3f23658d270749b12cf8d20f8781b3216258b2250f8535)
(br 144
(br 170
(k 6 10 0x641fa4a92a19d913126fe6c7334874af31864edc40303f224e491cab03eb12c25369dc88484a6d0b60f96ea58961e8cb48763513cc868625587c1e463d3f)
(br 175
(k 5 8 0x13126fc99549cc3b1912431a54b0d01cfa916687d4b488d52435a5171320f893f)
(k 8 13 0x4580cd48b214640d033d032e20d2445df4058999a066780c3fa0687e49c8b0980a07416bcc65289d1649370ec65c4038c88e4e8b06a91ab324740c0313a484832270b40c0c97e4524918b014074a1a0640f278912d56227f8e55924757d418fa0a0b8e8690d1f85cf5847d3ad242f9294926a3086619031844e03cd04e2edc050c985160cf249e2449019c603f709cc61919e49d4444908afa0a0b8dc66061e8c477161a8f46d3b1991bf)))
(br 168
(k 7 11 0x1324a0482f0cb8ac812710692f2847091c48a3e0499c285e311987c2cbf45a342208f1cbf270f44e127ac9a1197e471d1c24e91bafcc708a68ed13918424691df8496e0c9a86998c24ab1e44630e9aa2c1bdfc68c2bf11312d1852a47d917228d0b42f610cefc4422bf88a3731a73f)
(br 174
(k 7 11 0xcc0fd0244f30b8f2812338512c1e0d84e642c63074255e236bd1c163084c17d18e9882309332d062e2171fc631a72a141891c8cb425940cb1a132d3111a132d47265360d08c9ebf093302e8d9907826652f0b250bd5e11849142f4a85efeaf0b0244b7f471f44e09044bc693d333f)
(k 7 14 0x11c26dc04a38c4174e07c2365978584e7d4718c68388f858cc4705e4666126c8b416632218984c94703f4e17c60dd22620c8fa8d2f1397e0e6613864232f4a858c74f3e80e2fb04e9e4d07e8623d91610768df1d2a660b069eb17db0c4a340b18c8c5837312fc0ee33301d8ee348a380ecd15732051e8bf8d22c22207f2f17da442c3d471a4450f186960f1b31a73f))))))
(br 146
(br 162
(br 82
(k 7 11 0x4382851ecb23a134ee3a5a1c4cb4d7b33ce24d2d28d867e02d2a2e03b899eae618ee5a9a9f906637172bc0fc9b8cc1c321f85b472bc6261b80f9a729cae13dff497e052fc9c6e0caf81ff1d8c61977a79100aa71bbb84e193feb29c3bf181cdc49990fdbe7107e4ae4505959f1641725085e675a567cc3133f7d)
(k 7 13 0x7b108b23a618dc131b8bd6ccc14bd852b21356c425a05e5226968783606a8cb5dd860e38e18a6969656c4da43f8bf652228cc772484cb26e0e73084b6a7190bc0a1dc2653c63bd385eb6e2098135b0a47b8983f196a6819e304e9cb61a761d8b43f3f9283b0ef1ac87e2538cb65a3e8ecb67f591399))
(br 147
(k 7 11 0x9e0fc84f7b4feb89ac6069b48c7192f3c073ee184e42ca98446b67a4a8fb860c8972a4e93cd87d4f0fd3b1611939b8f80d51079c786268347eb605f611f19f817dbbc5a1f4a3d896766cbc2f09c9f62887e42d909a4a37e178dc4fd604cbc2f2493cdc9f2b93c9c8c247d076139d2504e1a091d41e2f3e2c8b2467e5799)
(br 107
(k 7 10 0x26b34a0e33a4a3f6106c260684c3b0d84e74940d0d9025b6d88c9d59133f0b14e0a3e89c763204a499e0489846273f071f46a65939964ab59d8bcf9da2d89e9d59df26cd41d0d92c26072757)
(k 8 11 0x292674c22547c9d050b09e611ac15c4133e268246105cb8c20b13cc674bc0c9880a4f0cab82c611840a199f0642c30d78120f90f4655c1c3718946190d8597b484fa8b98a24f969086af64f95c744f8c4dc9f17e1465a43082e5c310580e8b3a0881c324a8c29519e30240a4232cdc611922adcf9d828d2b8813d296b3af63f311442c1e898c60297d1674748c83ab82748a48be279d0c44f4a1d89c1c5f7d9f4b17))))
(br 158
(br 144
(k 8 12 0xda17c9945a369d84e30df84eae13848fe35154b245b225968ae0965cd1852a0d47c7a1acc8a81a118ec7a359bbf2fc4723093305f239e686a5a651cc3519089d8fa3509d5c489d8d6fcc2014ec2135954b1717c6e259a5334e612640b2a016543b19710e64c8152e545c1ef49226e2582a6405610165428a59946d3b4cd38a8ee15295f548bba59a226ae05cdc663d6a4544b1982a4505951f499f519bf01)
(k 7 11 0x3f9329b04998fe3b1fc5c1da784d362d33970764709012b2024d4b4cc0c0b8cc12b223024ec17036abb5098abfb285e993f8081b07998364deb8269bcd0f46a0ed201bb60b9b09cc80b9b1fc4c990f4cc0d2c135a836130248c9c137f650ee5d033dc1f028b6054fce88ca995d130157))
(br 149
(br 150
(k 8 13 0x9e238148c11f483c9c132746b27232a496b235991d24606447d24e11c164ddf5786a321ab7c4de915690d409ac8d42682f7c2a464f320e0ea644cca8549c42a59e99a4c83806966a2e0552a7a0380cd42301f0c1303cd8dd1b11cc93998bf056a40ccd5ff1845df0c85401b4ea433e311413074fa5e1f48a94f01a7ca92589cc88a470a828150ccfb4c190309d3807134d01)
(br 154
(k 6 9 0x32be81c994505c0a8394e5ee2060a803a72f0b00f2e3eb28fc32cc809591f4fcdc7b2ccdce812990fcdc0ccc591f9344d2d09b3237030fc0a37236fdf43f4f01)
(k 7 11 0x4854151b8d87635a925464cce9170037b0904c54351dce87d3b1adf846351dca83805ab458762799032d29903276e234a64241eb49f83d38ee07f9d2032fd182a191bb887768e68680d1f9ba79be190dc2a19e3549227d4bbf0640ccc9a4346d3ea44fc990c9d269a915a7010470597c58159f0ca165e17a70da36d38a8962e0d9a4fc134d017f)))
(br 143
(br 150
(k 7 13 0x51ed9eafc4c7b428e87a5f0f46467934f435bf150704e3fd09c542cb4976a33b84fd63613c28523a558748f34749183a232707650741b0ebf8d21d350d60a5f277b42a4604f6c6509918749e6411c297e23131a50a1391b297e351347bbf270733)
(br 144
(k 7 11 0x9fa208806274fab3a477eb8b01448a78d69111cd9908c1a8f51da40893cc847a700c44ec1c4f0c952030c86e2a19f56464e2449c077e222453c334a5488f9a11c8cde2ccc03fd9a06488397e0e8ee4444e903fb231607e4911d123927bbfa517)
(k 7 11 0xd98b2846119399817690369eca0bda45ac6a95160193f35951c8b52b342e4d21423654f337f13c0334f68d2510e8b80e81f683a0e076462aa50540cbdc41d83a3d690703f21d173ac75e09b86c0ec6facc123152f472141e8d944ff6429443f23489ebb1b42f58178ff51c71a747fa6e244bc8f92ed2ed0ab73ad949c8c489953c17da441c3f05e465a7b03bf3311)))
(k 6 10 0x2fe4cab86506eca8e197acc2160e9942602fe5e0fa3bcd1f4760e12cfcae020777c7d151705476010545cf67c654c82a5e0555c5c1d13e76133d017f05))))))
(br 139
(br 152
(br 108
(k 8 12 0xd16c8c42769c80ed200cc8732316d760f925cd0c723a88cbb24a1868862d2590c182486ba83e6b391ac3ed21cccba24692425a4a9a7f948c60ad908284639096464373264861a21b0484940fba80d313907da432d481c65931b52c5b73230312d390dc0ab64266128d2995d09332b21248cb23111c66318d6d0924e33238e52f89989373f5a2f8c44618acc49d672bac31c16fc85659750c67c6522a7c3d2c88d25b52c0fb2a7c1f450bea9930bebb8e9549011b)
(br 78
(br 162
(k 7 11 0xc8530f0f8581f191d03e3203c3eca4a898581d10c9a558ebf221c57cad38858640e9e81f65098598e42198d37318573d014be1e2b90c7c714083c863a8a03f531a38af95a548aca85316c686e5f71c707c27f87ea4915f5749)
(br 153
(k 7 10 0xfa17dcaa480f1665c882b0ac1fae38d458621180f5f4945e3c8b29164986a8dc749530361e2124d240f450f5329315a0e562608eac23ad1c55a1ecb4a34894450f2349636235940e49832641e1fcb57)
(k 7 11 0x624708a1d4f24d281246a4a980f65a38ccada509c0e13c6ab91aa60fd2948b5298865ad3307c9e22939241f193b43224af88a4e0fd570645489d5d24ed54b24254f94ad11c672e048e2934a2fd24121c9a40f1d24c86354cb4910f41f1e92a3b1a6593c3d0ecaa488b172e084213d332541d1b65815169424cb8d51aa62292449351241f4527092d21d3d5715)))
(br 93
(k 8 15 0xa660aa382c02999928e304f45402ad91a1e172e22c320fd04ea90297d1d4b9e0c89cbe920c83a83492b57e541917d264c0b03d7c1d078c81acb0aa4d3cf8be729383207af81e4f3e138f454830bf2acb0f0b5703db96c81f6d50f128d50f9b03eec1d1ea589635026243d13c686a925aa607a0415c3c4ca4430532e1f764b3689f234dcc61e1d250e4133d078931312e347410c8f1b8e93492d01)
(br 88
(br 162
(k 7 11 0x3590c192f83a058651a5f0f57d9176811d2d8e63dd03ca431d6587cb84887fb95a07dc591653c3064be6794fdc538dd13dd74534b65126fe075961e320785928157683e490147634835f9302cbe192b02c325f952d)
(br 144
(k 6 9 0x2a270740a8a5489c241e9895aab1e91856a72544eae1e16078950fc90ec7b524991a487229878955387e48c92987d48c83111f28948602eb4e2570c4463b430f5f)
(k 8 13 0x8e3311c660e83f672433e539454159cc3c86cb0b29dca238c7247f138a864d383f407dcd28a78be34885b29960c8f43c2b13856272f83f79433dc627fa443e54138f8af2c2c3d15570c4462486419e507e83d490c827243d1529d2e16a60fe1e1994c1fbca1991d4a04a9e48fe3d150cc869915c56730f0b2524496ad07a6615a39221602e2cc65c0924956174a24d7649a041f71a4b0f4322789532d)))
(k 8 13 0x8c1d0748c947f118d8398f9190c0042be23e11848d81500b29c80fa5ed9ba43bb005742565968e88652a7c02763916ada9b798d82ba5f28b32ba5f9897aa3a1e8a12d372e4dcf8ae5d4d8e6960db90344503d255c249d83404731d8367db46a925cc9f0d3a801494fb48969f009c9063a3987968e60d12c07cbb4b4312be08e929e80a2f84a4612398343a7a0461ee64f8686223078d858534f853c72d2313e0a1b079e82fe39680a480580574ab25657f81)))))
(br 158
(br 162
(br 88
(k 7 13 0x1c51a0a23417240b19816a44cd48146e191f2f899c954ba43e528431a0a21afc9872050df24199b81533521c8f5320a82f497e54cb0f997525f2b0ac3acf20c3a6e0be8706b61c4cb81593bd0e6412d4d64e42bf634e21508cd6213fc87ff60a660415844f83ea68602d9ab49f10d4c569c6cfb8612b0f99e5b1ca7e744952fc48660f0ac3e5f1b5d57)
(k 7 13 0x4b821229d9cdb4816501de9f12d9521f309b8d20a39591f83a2da18eca920c0a9672028c26e425a00be696398eda2b225b44fdf42d9e6729625b98e6388beae028aa580a990d770f46d213b054be069ea0415212d9f07896ba88c34593b0460f591d0fc6e8fbc41eda3632cea5a5907908da2d0141e335939b5))
(br 147
(k 7 11 0x3247f3eb0847539e109b81b2308a466e118ecb3363e1d8c2d21b126b6425facc3c2d5649313e5058b642460a329ca2d1308cfc05212d42ae5168461f1f584fd64e4119f8574f590ecfe2313990e41e499083e0adf91a07c95a3fc925c0e59369aefc2a0a114b4da5937233d)
(br 172
(k 7 11 0x12e164b8fd1c6489d280b4b2ad3c55b2da80b0f08cb236cb9b13a0b0f0be563d2c8db2c4d5c7d5a87e1e96c4659694c85623651302db23f2c8b33336468230565a5823051c65459cb10d9659c9892d53)
(br 142
(k 7 10 0x812d08e9626308050db0e9ad40b06d1c4cfc61185f430e9968950b239844e5c32a58b94b7d12ed440919961182a5968bf1582305618125d7636158b6c22d8f6552c4d4c1de38461306d4861538980a1b02558346d3b2b44c6c15d38722a1183c424e1ca65841db088c3921054b9f)
(br 122
(k 7 11 0x420a1b07a382c7d1842ad64a86ca74a87a381e4c8da1827212541b27c90d6a644612f8432a0851c23910504296810f07c83203c4c432a14acfd6b1a43a6487cb83a219105e925c8e43087a3ea219372efa3e89e47367c39118845aa58860c1397ce595131082c3c4b2d4269b17c830abf7945aae84d367e2fa56741315e91b57)
(k 6 9 0x25976891a92cb54ccb5720c6be56583e7c0986a09a596a995c2ddd8862df28b52e7c0fd3c1ca5da896d5135712e8d1fd2c4c028e52ed54c2548756534b9f65cd))))))
(br 146
(br 147
(k 7 9 0xe52326472c2029082607c462127078d0026e1c89e01371f042b6390d43c15145b12a3fd469c9da0044d3e4f9e01c7fa27c26479e8d053d0853e0292abf394517e729961072996107e5439bf1319)
(br 162
(k 7 12 0x95028eaf82d1d3180a5f9f3d184c6128ebf9326920c0b82631ec4a418152e7cfc1d07cbec91b09fe07af8de55960347e960a8a4187c8302e79921f324dd07ca842c9051fe9920682e79e86e1f02a280530c092c1f539846d26fe10c6c5387e48dfd0ff41a0e9693a1fe89a5a1e0a34a641e431bec0796a6caaf8c2952555c7e0d0dcbe1f431913)
(br 142
(k 6 7 0x3e8a029fb08269713a26f604c6cfd1c7d5a812452d0141382a592a271b1845627071353)
(br 172
(k 7 10 0x29f80b4a0293a8ac2138f4697b09c3e5f9d084d20993e64fd5c2b0c8c919271143bc90f43c0ef24248c23348ec841415814fd84990ec94210f0ee9e364c9a4760abf3e1e87a59190481f3f9953)
(k 7 12 0x3f8be55b09f82544c3a32621080a07ca992052fc88998d1c2f8e8199513570be0521084d22670426367ec20befa8e6107fd20a4a836be9e257a4138efa694fa333f5a2395c476310605396111ccf04ab8e84732d5ca626168e8fe029fb0b48ae09a98d623014231b613f99ed)))))
(br 142
(br 143
(k 6 8 0x4e04c6e2c098da6ab89da706c0a0e162646cd62d46c1d25230940a428e168053d1588c4c1bb553)
(br 155
(k 7 11 0x533da7c4fd6836ae2629a7c1b65b0c08360381487e586d5c1a2628c1f964c83c6e042c570680ed2009ec012d1d1a41b3e7a07cc2ea16d948c29a59ec618d2d404e4d25a81c4c94ad58431358980e019f1b3f)
(k 7 11 0x990b0c62b805fe0c57299ea688a7f07b459d0ccfc13574d0b42626949f4257f08cfe7ec20b5a67d0cc4d14b503fc9a7e6f8dcf4040134d33164c8dc1c21bdbe8fab512aae274e163e00b3c0094d3f8ea708502c2fe5398ea7231d8131f01196912506626f6977d0b12e3f0b0347e020ec274e811f8367c0d533d05)))
(br 156
(k 8 12 0x37538987ec2563f828361207ec2560fcae53cd9e8f836050907046e6bf8a32d4e634fca70b2b02ab23f3f87e0e3e10c72d61f274a7a12309650fe3f08c590f0b2b0f91a4b1a8474e1332025cd9ed28284aaa42e2c3d09c0a37458d1f3302c0b0967e8123434f4140d8e41a4345034f405d98340b4313036396506c729607e6641b6926472867e3e2c896993483c4c13191e8463906c72963e87e641b693f2b01)
(br 148
(br 162
(k 7 9 0x773b3d9741acf9284c7aa0c4d3445334dc251fe98a7c966a7865608d8e4452c87da8999d01fe4d6149a9c4c7c1147d943a2c8c61d251fe987625598fc1d159f114c21d1b4bacb6a0da4c933f5983a652594e1e99811305)
(k 8 12 0x8b25a3415ab843ab9fa71841caba9d94095955c8e1205ed13b164ed387e9a1960c4e89994142c1b1c6c230c5828092f81597351c2b1354e0aa757e0c1317c745f611b00f5d6509cbec79aae0ac0ab591c17340c84216618313f24353e81f24b89e156be90500b579b4f3f5a29d949d1fa38c24f4d99615937344d5cad1960f966d3cfcc8aea527cca276b4ad3f8b25c659d8d0533))
(br 150
(br 155
(k 6 9 0x27cd1130123b5a0d9a6b21184839d34f9f996027746ce914f961b0b0f13650f403ac8ff4d361fcf832071ec3d8ce687833964a93404d6805746c4da43f4d87f3e1286d960f1399)
(k 8 12 0x1ecc4753220c1ebe424ca0c2c0d899e87e3343c3d1b198987a21174f64b009fc1a68435f108075f7689c8c1d08d95324a13d64212727d5a27b2918d848954f16594c2136544c35266743f610f6263f4d18409654ca7e682745054f4132353c099ca667464cc4eda99aa70e6d74c194c8e53ca74c80caee6e99344c043f09833131f94826021f84c8c090c82c1ec64164e09fe33be05b7cbe026f916ac24fcd590cc3313c9aa795693d071f))
(k 8 14 0x774f239e93209c18580ea3d6848d6908c9141f44c53a956c86b42c2f89c217dad17c04fca71d8cc270741a0e2844df407e5f59e07e48ebf9a04e44cf6ba533c5f1b45277cf9103f25fb05d3d68420a8fc690dcf2f809e8284e3a41695160d42f9050141f34e458e9051cc364e5f4f1925fa745a3e688e238ee9f222787a271d82d28f63b8b02c2f8da3891271d82d38384847071f4f4693f0f47b1315ad67f4a15a162654848f69c34834f47497fd52a7d3f012b))))))))
(br 129
(br 143
(br 161
(k 6 8 0x87db3b1321df88eaf83a510bce47c511c93e76d60adb61a16704747b068761c9f3b00f9c16523)
(br 154
(k 7 11 0x433d9ccb12c9d8d2df1a4d476399a5be34938edaea46f01b7c2f039a886690e938ec0eccbb4d256be2985e0601ef80e033500cec7c1d348d39a1c87486696f0652de33247ede0ad7e5a07da62077b413b29782d1d430ca8b82348ef6c1d374651d979a47f61ced9d6c90fe08a8d20e806c7da565123)
(br 168
(k 8 13 0x15a0719a5a6503a78ad03c280e16ae2794e0f913f344b079f15a4b595304f2e52b1eb4c7b70669c1383fd30a2d02d0a1d598d6f1b665169d8ad07302965a6d3291c3932652b524ad5309e19ad9f0ec2d3683ff60b291c3d080d850561a73510ac6a7217cada413ca66ff15f0f8de623a2d6dc0d0ea5829168ed68151d87305a4153a4ad948f9403e42bcd2b41e7cad532b40b65570ac6b2722cc4760fab45e72b04748dbc3b3c4760fb282ac11d238725)
(k 7 12 0x13d0e4ca1d4c2722d967c4743a7c768c89cad32c582b230f8389b9d2f5711c2f03f427855709c562a9f6f03a96ad03a4635430ae650ea623a7c1381d1c6519274bd5c2bb28ed329e188be3111df8463a23a2c7c3f2cd5b781d23264ac623553cd2241929cbdbc650c5bd329e2b4d453979885ea72353c925))))
(br 144
(br 158
(k 7 11 0xa1d8745c1f07c0b660ba281a3b1f83b4b1399952a5164f2c654950b2541422cab2c5cdc65806cba945a547c1127a544e0a2292a0628e58b8a805015f476351732c04644af489611cd254be190108b2a1137c4ff748182651cb172b)
(br 155
(k 7 12 0x77a4de254745d2c0ba54743c258e8be170d990ee0ea501e9c0276004ec1e3acc876d903fa45c99078030d658b8ca884e4c83c1ccb078b81e9995003b25280654642dd68175b012dcab3ed68fa032a062621664950f00c254b0d12ad62afa4231caae540d944a87844851381b49f84622878570f0501f21f71c0f96f0df23507030b)
(br 161
(k 6 10 0x6b07feb9358d763be5f2c4a2370026392e1c4c540c99289d65b289183c2c07d2c04276f02e099dc1e24075381f8e95013b451f4175b1a8a20f3b19)
(k 7 11 0x58a23201d87a29b8b822ca8baf93217120a84e174517e2a319b8182ccb078dc3b155f0a2b62717c1e02089d8cb784f01fb1601370a89e01256c44f009fef82e0122c552abe0dd332a162b86b160ec1e9c2189ea70fc904f2c04641d876db224b0eeb46a02e1d9a31865be9c22ef8b14f372fd66669bd2c8731d38a851a71901031f))))
(br 142
(br 158
(k 6 10 0x2640a0dcb4fa2e8b40d6a1ba64dd05130105e0f0b0065e37171851c5111d2a260ab6328932d1d0740b021a41e3e0500c0a727e1307596a24604e5c035884d9401a289301512d3b)
(br 153
(k 6 9 0xf6f9905c37adb088a5123254de1e5e178442f29c767d1508cdc0c09beca8f8a20f19426512305)
(k 8 13 0x1acb11cc2171d15c023294839188ee74025a0ef344c973d99402fa3e094741283c224627651db786f03a04225e00822763e008edbe0b621ba9c5e08c4846138785e22de6f8a26208a1f9211011f09c02138073c5b0448f7c14fc991ba9c3f2f18c8e649b831e52c4b4bc0bbe89c54510bc8c4e7ede588fc140948c74010d002da42928da9700969d8776246ab496118ee5cb53452c9a7d01130ca692302a37bf4e93465a7013f1f03)))
(br 145
(br 158
(k 6 11 0x195321c86439450a627322654f36840ed14e43a2f288ac15f2cc8182b651d8883b59003322614cb4130151cb)
(k 8 11 0xfc194d02cae112f0a232be2557c5e178020b1fcaccc485308839be2e0e444046f8b8042606008c82208809f8f81d1cca8264a1c8729699030163f9505a0397120983b5a018721d5f9953072ca0080e64653f112b17cc22b0ac54130ed446416289f8ab650e82328b99f8883a19cb2643a6307c645f922be022a0044c163f2f1cc1a288e52d323a4e594760b42a01131d2b036f))
(k 8 10 0xbca850580b072d02c264a1585c2558c697c2f03a48592f1585a981773068221587b49f8113f0a65e321b802be25514be240cd6803532b864bc451b8721119011f05c4bcd0e44b0f95194440116e022606078ca254044ce406d6802963b51190e439399943c5b87b48396534889f9582f5f0742d6492856228a28b34c128b34943495889f99211634225a18c4c5f96a2808c62f1b916112b3f036f31)))))
(br 141
(br 155
(br 89
(k 6 11 0x5e7c6534806667e13d4a5326ca93f9a1114ccc330bb349a065a162333fcf2f82e3230c4c4d2d8d29cfa4d0301)
(k 8 12 0x1aa2691441e3600c4a3a26c3da45100c7411690014b32ee9a43f2c878db7e68c07898e62586a88335b289194625a883c6c091e87ab10f696b0050e0246c1f201936365e11998221b6929c3986cfe34061794e02be29e5406161e8e068061108a0b650f00ccc8c16d082e4a00464061e3a0053e3fad0fe1c091194702ca3302c29b2a1c02333f0f1b044a31b0f4030b0f6937))
(br 143
(k 7 11 0x279289e36030fe4a27d1c6c47065fc0cb50188d693e3f813a59f27928860752d8c0c730e888b9ca16888224f1b69094064599a073e76b3403269688822250da7b28a57f4594a9d110bf2d110307e86690d2211cd4872325a654f33)
(k 8 12 0x9464749503a0d9f32404640e8c93e011b473d14c39630e4640d87a3af816652988e1119663e91905cf8230f1c944fc77067252a030137026ca4684c00844dc0cb45111c6cfd340327439037f0740e8cad866720e8356aa20225807021c8746436a65e05f5305ca8be8e13fc1d1caf8cb511c874dc66b42529c392a0c93fc45bf27c510fc9b8b88d0c9c999362d0264f9d25136b212c4d364a0592acb192d5303ce3279286c19333f2f89)))
(br 143
(br 144
(br 157
(k 6 10 0x3bc583b4a08a0c1c432f8183a43349e81987e41c45a52ac0cac0352bf80352a58443bb48ee030d070144a037327294cf0701fd2d0335)
(br 173
(k 6 8 0x45aac032448f9b325ca44cd473a40f903ad2440b031a51c654ce49142700c8e56ee0e2ac0dd235007ba452b03aab03276f)
(br 85
(k 7 11 0xe9e111522d8c5645a38018a888ca5599a786919b5958ab3337a3d49920f5566e06470b00f999011156b01d6807c99533924cbb8395aab01d16ee660a3046f43250ca996b23828d2990750c4463846b4148973c1c8b55e69ca2192b78188a4890c075a03a2ddc3b80c1ccd45a448e0305ab3327)
(k 7 10 0x74837ba6eb78ccca4d8b576d20e486378e93f7856198949c69050e66527c90561a6f3a5baca159987a7f430f5ba0cc369eeed352d617e3266afd1c030b3747f7705284436092b949eb459afc9ccc728860325276f21))))
(br 147
(k 7 13 0x1b0a510d86a3bacb48567209d4473de37803112fdbc6d4f273f94a56169770bd21bc9eb232bfe4b587306c286a8600cacfed2138ace45c6f12f76e5272adfc72819a90803591bc9e4a650925a83a2cfc6f650fc06e89dc9407f444e97689d7ede3a6a524b40fd43b81c4fb0d0e48e7e13edca210dac81a4a1c91d97c403a2c9e7e6503facf0bd56de5fbb5d2a949036d23)
(br 153
(k 7 9 0x1b4306c22d2219a423918286cfc11970218737968226f4b0841123432517c2e0296aab1123650de426d9e8424e1690cd26a349586f591bcd21bc35b4b4789693d946f568ee862f252303)
(br 159
(k 7 12 0x1d3783b0e650b237326906c054186da47f0fcf50c0d0dcc8990332e4b58dd1b037330a418b236d2be045a4353f8d20d3d431325f031a43a220687496145c48d692cd24b8fc5b258707fe168fe8c5bc10da19080e2f1bc01d2664a12f01ba2a1870bf0606e8b7968181d870de06864a0061a212d6090c1b99349f803d10d96a0327d08eb2f256523)
(k 6 10 0x36114c8370e6f1ac4f0891b28174b1a2867e1bd2c151fa192811a484664111703a21490745e1c7317d923a01f64a42de5a359ca0bc449e6f2d236503)))))
(br 145
(br 93
(k 6 10 0x9f0080149330de0212df8e847a7448a60300a4801950c855bcf40320e8a8096b78020e8a866b57c030081d1b544052d0e0cd683215172b50e0a91c0704006025ab6393305)
(br 85
(k 7 12 0x4cb08156f158181d1bc5f0316a4822568a022fb7c491bd7c83a76307ade37a6414541b0fed60a831940cad4c150062ade0fd8c3d3f8a8281ff4b580cae7c2f158580a29c0a1a16894761c1d17a1994030fdfc93328e0597e061ca4849131f873ca1fa882cbc06ba87e8e1f9c958fe04d6406473f0533)
(br 69
(k 6 10 0x7a1a27dcaa112856661aa200cde7a86158b30627f742fc1511b0a615cf804661ab50fcfe456539)
(br 61
(k 7 11 0x20e145b5aba9444c2b42e5615998923f99751b57225510d224922f1442f3309f7730ad8cab23306861149f190ae48e8249bc64ed5f0ba99da171144919c9010ae7c45610ac3f0d3339)
(k 8 13 0x416560561b0e0a91eb4ca0f907473da0d892726603692661510a564947990541605d6872ca06bb40dba8acc883850b69913753045e991b1945300cc8bce4dfabe035330a06ba85e3d430f499f11b0ffe434c8cc5e0c914198137f8ca3316667c4e5843749915c080a9e8acb7c435d4035d4ae14831bcf50c731b50a250d51374590048e5b0223c28e828ca85a8519530ae7c51333917)))))
(br 147
(br 146
(k 7 10 0xa028ac2c02938d4649b3b84c0d25a6c2b13b90d456059196a982bcf14a6a2b11c693eee11899280920e5a1fd26f8c197da505cb18d2482ec9190844616a6b238c3cc21c8c2b60b872c2b2fa14821435b1ccd2b24e09ce4452882cbc23e389c148c171cc361e2389c5939232b3f)
(k 7 13 0x7f05c1828df8c8c210946fc0c16de04dfc03039189f90380a487f9b01a060b0cb78359cd884626019fc32435a2482a0b1fa7d8e064680dfc032702692024b995f61c140ff3ca626b5195f466952617d52bf807529f4351439f49842e0611806a50f0b9f2b))
(br 144
(k 8 10 0x8c23270e506c200fa40f95f0c25fad0f4be2f1243804610e43a1e6580c8eb43fc83a2181004fe96731705014051ee7842418f584641e83f421cf0f44626be0681e21270f584351e8b82e11874541abe06de0860c69069e8a2be1b97c5f03cdc1c079b97c5e242332c450f5f4181e0ac186c15033d6f0f4ca873785b210786e475a0a160b81e17b905e5c0741b5abe611cc5c0c074052ca98717e641e3984a3a2e8a25a1c0186d6806ca4186c06d21f88e03ad0f0b2b)
(br 146
(k 7 10 0xfc56168941cc421ec67e8e4aa98ad1303fed12d2b66cad38c5c139d2505e4a2f88c6c69050145e5f119c6561e7e06e422d8686e2b692d023432f4385c4c07838bc0f170841b5b360980a83658261e5a03c4c94c705e45a68d596f530b)
(k 7 11 0x98087ca81d15308dea64a159842f0326506019e87e0a8e158028dcb604230b8852d24041284f1c65898de4a269f45e370381042922b1247ade96a6c619f2a7481a0cb5019ba4827830dd2e533d6f0b651408b984288186c8c3f0b86c3cbc6907a0c23078d9582db4b0891019b87a8e462890902ad0ac2b1b3f0f050b))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch362 : ClosedState 0 238 (0x100400200c000000000000000000000000000, 0x1101f1200000000000000000000000000000) :=
(br 92
(br 68
(k 8 12 0x3981a731edaafe298db1697326980a538554dfc2a8251ca606829fe2c955f88a55b329c2450d39e4541a9f1e29a240d955b4347bb984b423686a78da431b43439df93c262c040310dae29973d8a68bd508c363fea837ae0d6d0fe9a05f69d698a9a7663fa6c58fea6970e3d916da21ea8da36eb8e3ab0e354f27bd1458071252488d53c8da0cd50f534581fb89731ec02598021316388254c04935ee24599343f610df82a4d1562d123235b4b6a58118d9de4ada790d07)
(br 148
(k 7 13 0xd60ad49848f552c4a2be11cc686b307f88f1504da852d525a84268561c0e8f6d1d2cc55150c79d698ac391628d98c96fd38488b17c8db8e2a6aac4a2860e6aa84968b209826921b6e68f9aa00c148615815341b6da0c4bb6948ac383e2b01436d89447ecc668a6cd74e38f814352b150d4632abbdb5345f2c4a23e860e0ac0b6602a188a21158f0f)
(br 138
(k 7 10 0x270cb780cb7e38686f29e3b985323d1874cb054a20a3e0291c15631c4d510df8c878d50f731963e1a0e4ca3c23a542b1e6a81fb29154b41b6d07a30a22329508e8a21b4a554050a9aa21bf630092abf11d0c35158f0f4f)
(br 58
(k 7 12 0x524494dcc064aa03c76f351544504954069481c78320b01955be2c109563d3c5103ec41b29c2a1e8a458369eaa2446a5a6d25d4e354f1c4050fd9834a40e1c1b07836cb0c6050cb883202b1a187a28864226c7c31a187d88c2050c80a1f1503c3f36aa25afd6a2a8e922a71f0907)
(br 168
(k 8 13 0x6f0a4344b06a84009bc54010900434a62c1a9686b862c4361e3506b6a8410b6a586d1a87816036747d140f2cc2a3ea20aacc84a61c3cc052c6a0163c1f010d145621b83e2a160587d314eda4ba24f64780421876d290c753b6c39a9123680868153882406853c011b512114a2216d872901415817c514b90561edb622cc1252a2213503e0a87b680f6d5ca88da429648923120107ec4b9510d07)
(k 8 11 0xd4e6008aa9b0e3685243a3db4d42be4a4053c1a878249503c15140f418960a4207c3c2687ca84b368787c16c422b6a5c26b6c39cc96239aaa83842068d4974601d44423a50da90e438d554071b61d441ab69084381cd5b6c43c63b78341b4a5156223aac38da00d081d6d1a94a784258caa0c212280a98db656c43c239a88e96aa0e5fdcf0290d39e386f351bc029600a196f00aa86e984d4b4781a0316114ab1e0680a7851078584a0f450dbee27d8a48b4b5587f3))))))
(br 84
(br 107
(k 8 13 0xf0b811cd0e4f03a294427868894d0393dcd544f1561c7d0ea8c373c1571c3453539f4d40d059561c0d1aa7f986d812061c960b6466b4506554a381288680b873781cd40c291540915d541d0e961a246f67aa1c9e0483b68aa961aee0d8e61b075b40aeec6e045444805cc36368ea68e60c89c9e361d09112e61b4300c0e75bd8470c98df4a63bc5a591e078913c4d27318086de83ec0949cc6a15f94437740a58ae097b7f)
(br 137
(br 148
(k 5 7 0x39904a76d02a866a14b5dec2b28cda81150550c033e854c22b574b)
(k 8 14 0x4e6a22c386a2b8252c4b0d070d41a23a5457029e138094088562960d0711caab1870ffa17f6053f3c139a8aa2991d161c37015162c93398ffa1e83e053fccb10f69e5227d088a04c58551d10ac41d2c071b50c5a4581d2c35dc010682a5f72966029603f202f2a588ef6a72c502030e508353c40809e51d58802429644804341c0c04854040a4a80d0abe9389557c9864b21a4d2bea25cec583a0aca9841d1c270341cac2d06a2a1e1aa241501434fbd))
(br 87
(k 7 10 0x1dedc4b7f0136e4b0724c0ec9a386ec60741e6e1603b26067f03c2c1427a2ac493511f870352fd81bafe618d266a0cdba1c634983e784bf50d41c0dbc0c8bf26632103c19018fd884fa124c32630d3d07763b70c696b718c341d1606e84e60d4f090321c8ac98372fa3864c4272053c245fc48dc213d63bd01)
(br 77
(k 7 10 0xe65b92dfc39aa896fe0e5b8b339d88c603a6909977a960279821b3030648a810543f6236a2c4d07214b0569a0b1c90415d0252821590819a9cdbc39208bd410eac5b463028febd2b4d03a41bd2282dc45528ac401828ac86cc31df8166e288a3e6b1052f4fe0b2b8187)
(k 8 12 0x2c061a119d45200d080b01a88683e4730a307c9e8681a108343a0f9872d08a721091474589c875bc39024aa3a02418e4e5108e8b6390868c3bbcd54423a022c4e43ade0f94b0ee9651c08fe873992cb73fa1ce64083aee966ff07cb2842730a37779aa8bd01a6908e8027cf5aabb83a580620bbdb96e7b25bfb286a0f8752dbc551898c0daa96ca20a831fc6dbd1d08abd28cda067f151f87c1)))))
(br 100
(br 162
(k 7 11 0x2a91a14a2432d12bca83079eaaa960249a960f83d0e843cd0e8406a048d0a512841e865b7a329324613a894234aac2902710f0648a4184912aa960486404864ffe89a13646c6b0f43771ee41bb1541e5a0d83c86ee03cbe1f43a179)
(br 152
(k 7 12 0x4d8c619038057d03db9685a960d81ebe03c9d1616304d243054186c2196878c8ca0d25a6c894881cb55754bb0140c91df554430f03eec0643d0cd4064c61e87125b7a028852896aec419b5526c6c4d09cc64b9ac64b46b9b14d2241bb0f79)
(k 8 13 0x12f544129bb8a6f23ba6c96fe0eea306118324d4b550d8c655058781591edd4e79771e6ec792d0a7e62d4bcd9904377971e5367b94ddf64bd049e4470caa96877b9154b6643eea9fcf2156145344a591236437765070aad22a9862da12108eaa4190a588e4f0b6861410824ff0602a4c22bbc580afe6c9e53e850c2e41fb22595de14448d6f2efb607de66c775e9e6ec6c45c888e3c9fc57ac79952f4f27f430f8f)))
(br 80
(br 137
(k 7 12 0x5605bd270bdd7478b1e53c0a42adefaa3c58a18922c5f0be4cb13ea9eee1a84b778b0d41b794f5311279690894f0291c56d37a0d887622ab48852c3cba9a472433512bca35dec21b91b0d0703e0f3912c6c4214f64032b917adec7b1aa084f02984dc3515437f)
(k 8 11 0xf43fed7d51461f0ff92244ec9a2f7af7a1e87c0c0c94d8c094706414470c8fbc8f63554f640f8d83db5fc14bd96e4b2d1ef7ab7d902ba31b6d771ae291f4a696fe3b8ee03b7051aab490ddd2c25a99b5fc1d94078c6270cebde8067920c722bbd154f215dedf97a0d1a9e8416bde87a691609edc1fa7953154960d0848a219a41e3255d516a1f4b0420db725dc8182d0d7903444b4ec9b40db9bd076f))
(br 96
(br 148
(k 6 9 0x294ce68571b079d4284e4ea0f158102b42871e028a1431ddb43747814a74eb34ae0454c5318a90f2b4d87)
(k 7 11 0x439688f4fcf1bc6d87bd23c815e8f21ade1b4f606bd87b90b4a1004373c0d2853de41a968047b87bd530359a018357ade0115415ae43cda7b00de88e070e9a02b23e6db855cd0d99043a14f012876e3a9a4861abd011d54221de86e8ded90cea1b1e0553c15010368a558b2840c388542ca7472dcf69e2b9d0368a0a82a0a16bd5308e2b4501af447554d8777))
(k 7 12 0x103823b8ffae1ef70e35dfc03dc9dc363cca4790f9e7710e9ea6439aa03350071e1a0e5a1b46ade8f35402604a2b1cf114aa09d5d70722d0e0753009f508a1904fac5808098b8f03a1b45588240fdc783a09650702e1ddc87478248f577f4b))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch382 : ClosedState 0 238 (0x102000200c000000000000000000000000000, 0x1141f1200000000000000000000000000000) :=
(br 142
(br 84
(br 148
(k 6 10 0x14e7e66abab49c7d1b8b94edf1b828a73ed780ff53ab4dd8466938fac22b7341ccda72b06ead0dcd4df21be47b17cbe8ae01cf08447da58aef79a14aa41d3ea58c21f2a8846c6181a715)
(br 168
(k 7 11 0xbf79a2e05f351c0a2452c177b08ab44c8b9840ab6fa3d92c7d1156817cbd81a3f910347e22ad29271be7e3d92d14423d9b497627607ccd17df3344e6107c8decf53ca8226e2c442811b2b4f77a8e6207e5be9529c99bf4702147bf599b956815e84c412fc6d32aa1ba9c1d05211501)
(br 118
(k 6 10 0x3518814c24e92235cf271109c57c81f9e6a9e5684e2b5b11c3e5695814d41c0ff6542b070d4826e0ff45405138573c040a95843208a808aec20a95c860a6f83515cf177d)
(k 8 12 0x16cc17239b87d172b14e62038f6911553958211500fb1581010ac9f9044ffa4e014c2271109d4c0a83fd9e022d8ec1caba7df3f09e2a1acd51c0f0554e4f929c0e1537085acac18946426e108d87e0886b59384e7d22c2dc589f34fbbe0d4fa2a3e8449f3c5d143b84c1fe7d02b039e508ea777d01dcfc34c93949e636835dc7e763c6141e6a2b9840a1b84e8a2e0369c0d37475b55))))
(br 92
(br 171
(k 7 11 0x605284f11b079420f0dbbbc8860da49420f0dbc81707ef837e206261b7e2368310e8402f8879f8c303ba92d420f85cd63678992de390f450a37525818ea4b8306a4fb28ca4c151a587852931b52e8484216d94e050f00087e4c3466a13cdc1c1f3ee1c2841b351aa4b36b93eca3599481c96ea2bc0107374c97e7dc330e9c6b051b55)
(br 94
(k 6 10 0x1be7d932581cb1688287ab1110468479588f41b615b7e261b5a28d85380614a457ba889b6851b1aed6db4b55)
(br 87
(k 5 9 0x6a879aac40181745060f753dd262649846846b1b)
(k 8 13 0x74711e0cb11b2c4441f522429227bcca826b10dc84146101f2371046c0e8e58884140c1b2d852a114c4c23aa80fb27b094e3e37b6148015501898d5368388e2b0094f0c6e14292465429a714cdea70706f4e951f01c9c952b0a4143c0727e5562480449271a68e2b02d383e060f8141f471583c894d2cfc55049910af3c440a4e2280bbf16015fc05df2a915f42158896aa3e93d16542fd1d2a369901f2956fa2818b80fb100d2a8a07a1405308eed5417555b3))))
(br 108
(br 82
(k 6 12 0x1240607124108ae78080a9589c39108083ec21dd084a46906adc89ba1c8356c52da1bfe6266a44065a803370fe8083ec06ad414030a8c456dfba06add580508938ee0e0846c390f1553)
(k 8 12 0x3538043c6ca7430dd6b1490c73b629e84a31e3a2771b1c9487a090a0d87873023bc3e7286c9f6c6d06f4614a5ec0c47a87021596c53b603fd65bdd0f4562987ba203870a1a40b6c0701ad8f2248ae9c0708f5a0623814574e0571c4e0a8aea40e026f9d1147020f4100a02a6261aad70f1b09800eeed96c342d8c51c0a03ecb631950f4625b610932a07539587953bf8ac5604009b8fe00c6c04140d5b05b430da7a1ab))
(br 104
(k 6 9 0x19b81403488560102be8057d09c2a9203b9cf0ac0d3d1844e2044c55254c372a80c1ec4d5c1a7a0e3089c0a029587bad184022e6e55a840f131ec6c7b81155ca814b157f)
(br 88
(br 156
(k 5 7 0x5f9bc540a87e687f158308e863c8b8927f151b0c2921737c6e61124550c490d05)
(br 148
(k 6 11 0x2958c20543334c22b334155c668199afa2e5481e0e28e14ea1ced8821e1d2929cc77d0d73d9a962198a2b0ed18d9b60db08ac831d8115)
(k 8 12 0xaa4814560d89c5c49018967ba70542b02d39a815490362a2e2b154060afb72138fa8b24ca82e47831167d172ba05540b91eb4793dc094eae06408d932a71e54f561595c99177d1ed4f16ee155844e158aa6a2a1545c172715585f45566924fb17af3a0ac2b1a8ac08061b57104f75a3087d0c1f3588f061bd043ab10f0f4f2360aaa8f20bae0fac2ae13b794e6f67a38acad0682dc8022b028560153816ac018b00456057d7707)))
(k 7 11 0x2780cdc2b0500c35495e839bd0d5275c0d9ba654eef3a2a8112723815e57a1e81855291ebb8381b450544ef20da4a98291ac7237b605ca10d8a9cc0837170e4522a1e07fad460f15d7a2940d5829a777757f))))))
(br 138
(br 92
(br 154
(k 6 9 0x1397c245fbe81c2939afccf4f5f470077d273313c074702812be171f4412fc8939b81a2f9f8beb11702f46332195)
(br 160
(k 7 12 0x342e06c0c4e0daf872213582848420f0157e4e66138e61b039995a0a6e0ab234e1542e366e3aca4e603fc3a36be01fe17c94cafb3767a441d1c13398db3ac55db6b1b39a4c141ccdc0a0ff67838742faa60c0f0535150542e028d6a4b10982a6a0d072fc2e15732a4f111cfdc6be171b95)
(k 7 11 0x2997ec260285ca4248040653170df202af804a64ee6056544ae38b8c122802678e4e4a8140515933502a8e0512a1e2e0d8151b8b87b98171fd88e1aaac5e540d836054a878bec87d934313014661ac9cea361a0e0a86e508d4540403170cc6e6380f9a715057f)))
(br 100
(k 7 12 0xb628404dd3593dd82e470a976223316d77430a6d9ac429a5ac3f66d9b6d62ff1ae86ac0887ec692ac6b0a2155086866c50ad8a15b0d16d367707ec16aad6c5fe28c05d61acdd0b5a1976558d6ee37dd808d6bb1ba53364e7f1b09c971502e153d1a9364f2237a6fac37a6f740537808d6b635951fc216b430f)
(br 88
(k 7 12 0xe8e0382803298b895470711c53937d5b24c152fa782e435683654174993cfc4f530d7a2588ceecee0291c663b9f6540519a1ad912a701fea744bb9f4a41c041b5e89e059d17ab64d9f4a4fca66cba4861981405e91dcde7dd9290cc33435b072705dae0b93c7d4703c141ca66a2ce15b68117c2a17054147f60a8049e4d8280a22e68bec817029b8cc8115437f)
(br 80
(k 8 12 0x5e8a6395d4421b070d05c470b94c33070d08ebe2775c9c0d071100f7aa114c353cf403c66d37a10d09ae530fa2235c8552660e1ab60b8d24e0d1f4279d00afa7e221f87e4e9e348f4489eaac2134be8888927015f4341ca41724844d79d05c9e12772fa8e5582a1e0a0e1f4454cd403f2fa4e1b8553c1513a98032fe28ab20e68a83641370550c5c293ac86ea5583ce4696b057f)
(k 7 12 0xd63643a108e52f6089fc21a1ab0530a02846e414e18e556856b16d1cbb68a84ee51938f40519ada18684fa1284770d0863b8ee37b61a03ba93ee84fa1069e8ee06f6c00a78443cfc139f4443b83fd4e13fc679e3d33d4e4e9e0e52409d4530f35204170aed83cb30bba8b3371987775408841e6b15437f41)))))
(br 118
(br 84
(br 106
(k 7 11 0x105d4608b5ccf70a609835605c8f822d5b211461f4b3909ebf9113c2e05d9758020527854a3179526c8a7b15d36ea561e7583c754592a330103c143135a38ff4212d28d560f4f0e5460f1526cb60fef43)
(br 64
(k 6 10 0x619866fb33c0d7d0fd87d4087ec1d37d8098600b0cdf60e87ee24d716805b4f6069de3b5a0543e04f78e986420d4b)
(k 8 14 0x8e18b4773ad68ab113683a96ad00fde6bbc441f0a80ab47f6fe4581f2ef0988e9515a793235bac6c9c01806844e4f06d639251aafdc089393c6d8b4506ddc9f21461f1b57f9461f55fb89e1715a28991b771fd9883ad707704b110969361e1ba6c6b094301100d08e83ae63b8d834012384456eb867a408ab110fbaec316c48ab0fe9f405ccef0792c5b6204f349e0b8afbc741f62423860fec2ff40bbd0c814b04e2217028fa0303a386b752bad0d5b)))
(br 100
(k 8 14 0xeed7860b40512266d836696bab03177816d8ee5a03ed5677bbad85a5ba3068a33ee180480d0d59dc0fee0c2ff5b6b4320c526d0a16b433500e7e03b68b6246b068fca161a08b47d20ec88cd85b4dee8b4115094866555086dae144a8553fe1bf249bdda33ac0537a6e54a44dc8bac550db36432a09f64286d61e368da920381fe353eab85b160d973564c96e14a10dcdc89b22d11bb)
(br 108
(k 8 14 0x215021552dac6090eec4b39b10b6134db5860bbded6eec91448442600644da1392a031272be9dd2cad0f9dcfaf652d200a24f616dbb466b30ca66c291ba07db58a70c4a8adac521e14b768c15f283ce52c5b518e4c150b5d58297d16d464e31395420f2bbb211ba1e07d18ee1355a6ca1433743dac0f409c8a504eb086ed0a378476c856d822fa521bc9236bb0b93c43408898811db1f522965610ddc29851dc53b62ac080946d1345242968be9af56775b0d)
(br 96
(k 8 14 0x12a27492b69406cd90cea220e942148d604e4138ac2e7214829bc3c0f509d6acad0c47a2b113d8726b3606b362f91d6b44945844b4df733a0d66ca3811366a26e8d57baea324f67a1ed5b37ba0e66cd75c3a958f606889e86b9b03dd4d6e41c219eb74524593c0eda14bd8274917c56274f0ac4e0f5a028241b0790c07dbae781e750701770079b353d8866681e6c440aeda045775017f)
(br 88
(k 6 9 0x2bdd8b435d91f41d8b1abd827892240c15814d69413c48d524ab05c1d278915c926a8b9db9112352d3d835219686bb21ff2b43d891adc838436cb48347b1d77)
(k 7 12 0x1766b0c46a722ada4425a0fa2218c4b4ec9ba55948d5ec0f60caa1487b481145eb89c84361080f270cc5622d25d9d46c569249c5608a44f4373ee43516f64357b0acab5b1e8757b350ff8692b4356c213486cac11588221a7a1acead23abd9adc8386b14b49ca1b0d7700515b682a2b5724b4886965c869efd9110d675691c9a8eb2915db243757b7f))))))
(br 114
(br 148
(k 7 11 0x2ac048e8e52c14b4916116a8a5d4093a5d62a967607a840749845aaa13aca5d4ef03c5605044b0441ea1850ef0f77014228b1dc06850dcc59a8e141f778522bb60ac082f8082b4e0633028fec1397c2a920397c2a03fcdc0415a7d90cc6b05067deb60f4313)
(br 100
(k 7 10 0x1ac5a5b013421d96d576d02048aad2b10ec852c3be0c5b5512ca3c3a1219b2c424e4b744c1505644158b85654843c008440103a104c421e2385cd349124440a825dc055614771dc261266cee0f27dd01e26761de270617f8d700c048684210f5b43)
(br 172
(k 6 10 0x163363bd5015213b4b08a031ae22333d9b1d869066dacd541dc0f9506331fd80f5f0a476abb203fe02ee8080656019556c032a9dca80a9ec187a660f4313)
(br 154
(k 6 9 0x5614938f4366c822088224cdebce869b5c3d0dcf9b5301aea1e21a6beabaaa8524b213b)
(k 8 14 0x54492a92538969253856932b7202924566782404472480554091489201a90052c899d28496f7cf170935216e5486964e02a0a02a793770ac0a029f556023eaad25127609d240a82809279aa624b4c3dc4d37a624807d5dc130174d4c0981954494985c0a55d33b0d0344316e5401931312a269b2900462292da58829b0856a96309062e1502906051fd90c5702926544e749b0668626a62a8aa214b36c3fb035372a43133b8b)))))
(br 148
(k 8 14 0x63b66b5c9d942352512d6a019d82b219b0849420c66270aab2e4f61c9fa583b8534884e5399b0e43a159092bbf7a4019d8520749a04810e76d0a7577c898766905466722105611031895ddf336098a60308a9c0301a11a928fec2846a756b189d862572514f7234b58c2a7312c4d21b579bd90255f0909c0fcaf902c35e309981b6b0963525570040c57ac55d092ca13b2c435d327f439055d57e6ca335802ea261a92c01132543)
(br 160
(k 7 12 0x3d104090f73c07360e0113dcf9b530522440c925650834f66c3d14a0bb80692252a1cf2480cf41ff91ca106a186d2903b128484ec0a5aef60e156062d06d047f600ca87a0480a1bb86b6500cb40395219d8982b9b1d81b9b06dec824d81b078501c0a1e765226c33bb1fda54bb4313084266d9d86b211dd58760143a13f)
(br 154
(k 7 11 0x13a9c1e928ed7c3b00f363b3d09c411d83848422be6cf4213b5fd50775e370be81eb2050c24037ac87367590c94f40d45373363bb1cf01a299b2080d9b208382903d8884ec3a9e80d7521250317336412c4427692348d252778364327324a6d2961b20147094c4276b018d9a4bb2f876250143a13f)
(br 172
(k 6 9 0xf41225084b51dd88563b057ca6e8d939fa58823b07a36ee1dcf47709250ec3a9e884940c3417054140511372410330c947f60057c01039505bcd2ba398677014313)
(k 7 14 0x598dc5c4e930ee06051283e362f8a9521b27206bc3b12c98fec0d9388e15934305c8e3ea9d63be09d5d7ccf31c9c0c3f3b8ed2654272384e0a1709c020367bb805133b10413a0bb8ec1589c2b173d09c243d098842e064ba61a0ec144a0ccec93253d0a73633c9c2e77620b8480a9d004ec4a264aa74a6208278ed33b4935)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch422 : ClosedState 0 238 (0x100040200c000000000000000000000000000, 0x1341f1200000000000000000000000000000) :=
(br 155
(br 77
(br 68
(k 7 11 0x6cca10986376a22595ea05bf94c8700a640101532fa4f90054d344cb10da9681211b4749429b2829259d4cc2e4235b4906293a8dcd99a348387e023300d22f7448b8060b01c2e014d6d730ad57fa6d324ea12b47e9b3341)
(br 79
(k 7 11 0xb93f9620b33c06425cde8174d05bfcd86617438994385ee534bd0da990205a582e36fe262f4228b82f3ee4a609fe2efe822e4359094a58d211ccc2e42058dcd84235ae52d7a810cc6c4ca13659ed129413f096bd1300fb368191c8a422044cfebd4125)
(k 8 14 0x1a69fc5e8439f725ea69fe6c7f412c44dd892d0242412535ce25e9fc0736e65c9fd3626c6cfcab3be6dccbd3f9427e83ba21cdf6221cfc9a19da9c80ba689a6c0a8297c66870b92908870b928e825813890e2a129fc5c7e828a3cd2d762684d950106d030e0c87119138286cb340cab787e662607f2afa6f00535ccbb0fe850435d687e7f070648a4b85b78fe0b339b2b4b1011fc150b09c2b9f0e0169a15136f1fd7a0b332553)))
(br 107
(k 7 12 0x1b4b1acb97d3943633770d2fc288692c3fbb7d0e833510d866460dc2bb846311ca4ed756e620d56e61f9dda433729dc34373609ccc0da559fa2706e157c41eda145cb92380d8462263f8c24ff0feea61359987fef02ff516b2741)
(br 97
(k 8 15 0x269fc05e0c369a5e80c1c6b7f9b01cfe8235aecfc19d1b98a31e946b116ca3b9bd1e8387a03246f5366ca31eb995a3d519ffb826de83a018ce8d2c3626412ad46e61feb450b5d58263f06d424346359ecdee8394b5d9cc820bf461d950286c662604c7b061b02cce6d4c1ea8c349623dd9046b1fac4173d14706a10d90cdba8822da86540ba59cc0e063a8e5096b0514685132089ecd0b821a34283cdc18150bc19bb462fc84c24dd485d6ccc855d82eea6b1b77)
(br 147
(k 7 10 0x6b16cc21775012d6367781a1b208092d736b5104ce6238127f6ba908efe0b01b088a5117850127f1fd49842e721f8fe3f17b220314f5c96b40b1dc24953e84a0e8a1dc1c50d5929cc0cb40ff768ca2394b211e26e47082ee4e1095213061084a771f8687eca735b1ac1fd81f24e1fbaa88123f3923)
(br 157
(k 7 13 0x3f3f898fe4a0866c263f10a1a1b1ac846b086464c0d771fc06ea4a41ad0060e0644c069a1d434bd018ee0331229088a3a4a12b9968ea851446c81289c8110d9f8943437544fc8413114947421088dd218312b9a5809aac0e1401a4c4c7f49c09c87e3d750ee4d131b65)
(br 57
(k 7 11 0x13474a689805452f89a06e61b6d4312fbe9f80183da8a6821302cbe03730034db517c4d03734b6f0fc50908be311b9b0fe2703134143f950d899462741ad0f4fe1341436262a462367e41870070a7520aac3a2f8d8811d2365)
(br 187
(k 7 13 0x10626c99d483530a69313019282509907bd0a419d4841ff80c62412321442230d9ffc1dc9434a1418465311e4c94843a0c5dc6cdff5a3f80e161344c29869fe18165b0e06874252114ce61092b784a04b98121081a689526be9f808070b0e4fe1d2c78c2873de12918038500c8c367ff08c361fc98263f53186ab12c287436ee6ff65)
(k 7 12 0x282c090580c9c4b0152627ad4390841ad32a1d846506eb50e6208a4b6aab00c748312803950758d66029604e154525072967f0e1ac8d0ab110a019ad4494343592203772454c9506421dad1570a1d0fce4050191b28064180a83014b20e1c054184606ca7ffe9))))))))
(br 152
(br 84
(br 88
(k 7 12 0x2b56c72608e8660b14c643cb5026b41bfcb486c11d18c16330fc703f6519695aa3c121829915d852c70fd816298cec879a812288e43a09c928c17218ea2896ea0e2320b0f0ea993832092f8665504e48beea0e80cc15f9303c3a5f530108e4514c8a6ff2d019488ffc064722968bb04630b82c3c5c83edb2c3433d)
(k 8 13 0x4222e388a291193996412180810b182c3c866a219e86a2f808029a1a8f54c271e87b3a1181a7aa60fd074433d10cd404b58a396450f50c9c910250c073fcc81074840e9083a8a31b04863309c712cea0d1448ae658884c107a894842464e1ccb473c10ef516d433dc1fb11421516d0f3515657c80f92af04210f4d2905f257c956354d73013927517e4327ea0224c8a24dee46750683e4b475034ea5a65170e61d10968422b8210992f7730f1264663433d03))
(br 100
(br 113
(k 5 8 0x9936d20253651e501246518314554b4c531832150b0f)
(br 106
(k 6 9 0x138e04c58325f05c8968125fb087b20ea8c19058796899322d0781ed6f2368d607edaa07db0e8c23b52d03)
(k 8 13 0x9907aa8c91c051b85992648c96aab47058485f02ceb18cc02865541d830cc321fd215464715f0148e23af8641702a283f4052a8463211e6c2a1738af8980f0141fa5a0cb1f66f4930d60d2d2305a0f710ba6c1a5206fa2ac1eda079681e54814bf56f203f9ab5ab68a47d0e83d6a5a062fa049a7130d0cc90913010aae55b2ad6a46154660ec3510ff62a80c1e6404f28172d4caa8e8466308446662391554140650cccbb5a821411340ca58c0fe92bbaaa082a26e5f0b0f27)))
(br 80
(k 7 14 0x21069481233618520a4e00c0a6113855a4f42feb54f22f4f25ad9354f372b60797f6752281a2129154420f28a64ab09dd27024660482eb56a3cd5813a0ea9e75c8c1561ff9179351a45e922f25bae068120b69b93d072ac1e04a64aa3182c3c9c6a34b94aa1b02c450ab1879ea681e20c66fa1087ad86619beab41e463c9a8d2058798e0a1b3d53)
(br 96
(k 6 9 0xc89af4052703226d523033226a0ffc0a812073c0a73c149ee4553c8ea1441eea524e6b9a85aab33daa79d723070477a3cdd86a231353)
(br 88
(br 156
(k 6 10 0x335b1a88efc391842f320cc18f2118c82802915f7d04fba1982d6c81231a8780202918164e3a0be5a9a170a9021e0b8642a0a1b3d)
(k 7 12 0x659142a2a52abe8e1e8d5844b5eaa4141a87a8b22322247419352f4320a4e0ffd024c834140782e78328149ad8dd2db3c149c050180a819d3db92a5261909f38e6199207ee9147415054339245052712c93bb489961b2a80a4f96bd5808522260c1e3591c32aa5a55dc9e80794a4f6407ed3ac705d532203294098e9122d22c7c92ecd68a324a906be03932d354d))
(k 5 7 0x465a1ea5a069a0725a0e0c89c231e8383f46dcfd700d2d3db9))))))
(br 146
(br 157
(k 7 13 0x454a807095f97c446b38828170622aa8cb552fd14be4c82d731fc891c990ea294be8cb5505996475f10d961217d443a5a84ee873b915442096b024be8e524e2549fe09e74cfa50914a137e65874130950cbf4b1cc3d44090c9c88b326e621286a9683f5cc5c894a70214b929a531909a5ae6266a0be321b133980d911891cca0c878778b3089d4a0743253d)
(br 147
(k 7 10 0x37a72786f160e6fc73a519019bfa72b41f4a5586e5982bb83e3803253981cd42991c337e3181c32c2fa14464610fc63bf21118e4dc74b58bfe5213255aab01ed42500c1ddc8c2404839cc263f992f4bde92f47e1e288322639de8867e4667a754a03064e72211a19224307210527)
(k 8 12 0x2381674a631955342a83c369a539b064aa097303c637d3f09eee069ea4f7706416a736028642727ce8324f7709c07c923d2c602c639232bb8ca68985213a786302f28421e1b4b014fa13a5436054d09c32064f133f0a6620188846c61341f25297c3717c94a0981f4abfc7481f29aee1aa98c819430dc03298cf488e5307c9392d68354f2648600d2336254f270078ac204f9212551919212019a8127a133921234e293828439b10c9441cdb483d43650b07)))
(br 143
(br 157
(br 164
(k 6 11 0x1a1b9b099cc00a1928ca733f9362539988266a0ff06c1f96d9e86a730ef774b096ef166d251d0621c94596b60e86f752ed45cb752ccab528437364186dcc7f3b80c026525ab)
(br 172
(k 6 10 0x419dc8a052ee6f93a52243cf012ccd2fe2acbfb2292237cbbad81bba13fd22524e3490cf44110e6c432535)
(br 166
(k 6 8 0x86e63f10c951412c0d7a4a7482c86e61e9f87f409a192c0fe8b63dcd7303facd3f04ebe37087be0dc8e6fa81fd09c623dcd9d77)
(br 174
(k 6 10 0x2a427cf0757ccb3703d035e9284e3d3f1b48235730fe97ecf10c82024e8264a7331075fc7f399a825433dc904c82b54e936fe1e9fee80e92a19226d4b45)
(k 8 13 0x1c6916780a747187f2221e78099e9e39848e7928fcfe7329cd0223a0504496749c20e68cf7aef84f3a91110fe3507f8417f13e6a781fd0af957de6b8ce9cf32c1f922ba7d52202be2749fe3bdf813c8abe57c63a477d3a03f29920efa749fe0052200a1928fce77e1a84b22be1fd09e358e43f3be1aaf83fc415c8fcc32599494c3259dc7e6192c96445f0b0fc012543cf1042089e79fc91558ca43413f9282991209f843ab73cd03)))))
(br 147
(br 85
(k 7 11 0x1f894470540ec9190fce6252700211731283eefc3f09d924b5a5489c1fd1fc9127f73043ffb5e4b76d420b5c1c417f02c6a0573ab09103fd3c540b1fc147f63d4818c9193f8ff534e06e037ea90d20259e38282c1c050080aa91bf4c58e6b529d178675803010cdf839d64a099cc8220d68e637ca9d9f56b5052777)
(k 7 11 0x8e0c9d69f5229c0ed6210501903df90956bf552942a5f9b99e0f92021fc323fd4929cca964839a99a071064486209cc4a77eb17ea2392fd0f2473128642192a78bf4305e9072bfc9ef214bf515524477433359e9fd19e03d239244860a148d4435bbf2127))
(br 107
(k 7 12 0x1540049fd2bf5513c23922a7494a9d3100e4603808d724641f9dc8c3bd380cc51c6b26c7e131ac07477723053342271a78040c8084635074728c72febe65823de0881596d66d8755409e88d6aacb2327)
(br 162
(k 8 11 0xfc07c84241c12506c2613a0bb90a390eee7561dc1f23be0929ba4286ddc4c64f49927ff60b748d94c90280a5fc12ac1f266f484a3f911dc7e3bb9f5827489b6d4770980f96d1d0c62673ab4d4b0fce66d8dc2a1b77691dc2702811054949c131381f20b92d61f9cc27077249423df8360a50b2c608e9293bb918c93b92b2c450d82867fb928fce606c1f6ef7e4239806c92514e0f9044dd1c0f43b9265bb9b82792e4d38c87e733dc07ce4837c83facf197725273143)
(br 122
(k 7 10 0x4c05088273b720169c6303104442728436469e7e044c68611f04631ac1923274357f92843130874e368d556073608f9b820c91c0a2743257f09c3209cbf360d9fa78be8e4d9047e250b046353fcd8961b3f0d423274109c6a7f25c9070641917c46c666bf818622708d8c2182bfd382332c9c2c6913a38387a7f1048ca9038febe27cd09e9c3d3a40e4627914f77)
(k 7 11 0x3f0fe85c584a3f110c446c607a463125095367e9e1f8864a11b99387a1d208814109a6c4b56fe086621885c598c472704f521b4f1b556417f770f402aabf8d643272ac4f0589d7f60e8f4c1abc96e918488540b367a037369e0f6a4be8e1e85afec28c37563d9bdd04e9e09c8c7a8e7f776907))))))
(br 161
(br 113
(k 7 10 0x18f040f9134dc21e08a8c59b0169a43650707ed205494471a2d62a2630b1a180822190d610a18c8c16b159330432c66d85423190bad0347f298c6930da68981b130a643510d869fc380fcb2464085d64c548a1443f2456317)
(br 122
(k 8 12 0x2d210ee421dc8ef5043514816bd0709c0b23772c416a62385413ce6c442666305bfcd85b02c66477a1a893190640666b64224e04ee4994e9d019990bf9297a1905835a709e942dc9bea76e42d938be036780bb8a73440c8c6a0180929269117dba7549be9735605a4cd534252190e43331d42c4d21c9bf898363920872dd2718c660203f2db0f10fac33397f02c411ca658ceb4c9ca7266460463216335b3f)
(k 7 11 0xe25502afe118e64d7d3fcce687320cc8779b6902d0c1c299fc7d3f86a06554d133040b43258726407c9a5329a2fd54541371144e286020648c033e9087f77558a216c8c85f41908c86fd0c7f1fd8442019fc32462a665f9dc4301d5ad426899ccb53992243135b7d17c1310818e641550115419133537c66157f17)))
(br 164
(br 119
(k 8 14 0x265543234a38991910c2307ca651e4c01f232f49298ea752a446117c80691e913ad00c463d3fe687b0e679fc735502195e903016306c1a89d689b69070b1564b12c5aa2e61543903011a886033d072365297c1f21910d966efe4a5a806fa352f4067a0190dfe6c192f80c75298065f0cbead847551f556064bb2c8ebe02324ea7749be9b2b9ab7f01f21911c866e7a32ee5b22d351317)
(k 7 12 0x3b9ea067f0149c8786d2cfc99002faab0c6190391a111d4e0c9cb0d324cee8c60b753b878773117e4c6c4c5ea987f6d5594c742118c193f8b97aa672319b55603ec0d5b5318c166aa26e288421d1cf4816298e8e41f21fc6aa2019c8b8fe231a8c43d7c0cc982c1ca183d1c1d63064cd37173d25))
(k 7 12 0x6d0a6e4470583816039ea982a310be0683630dccc830b7f9b00b5177410be160cce8829d7718ce92199a4cb93285bf89852351dcbe1981908291aa8858c65f1dd263207858986310c2e0c19144ccc60b3702cc6befe238861606b181aa67a4a0c8cc210d90431318cce4dc1b2584c833206e6c2629929e9321891c2537cb683d47910954c27415f3f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch462 : ClosedState 0 238 (0x100000200c000000000000000000000000000, 0x1345f1200000000000000000000000000000) :=
(br 138
(br 100
(br 152
(k 7 12 0x11a89c13b5884271f09c8ccc411a80227ab1115602359a8e2460b5149f94271b0049b5db4976ca1ad46a29b1440402a88749c1f0e91936513d2d00622cee38447135b746d55a2839daa841107dc4d59ee948470111dd8271efbb75acc7054c67a3580e28c73b008be0527710f)
(br 149
(k 7 11 0x1fc7f9900b420ef6c3b850fe76a2aa0a78e76360a4d66a7f0f170760cb48d732aa4cf286d3b1b01536990ee9c3c1c02b48aa1b9905a6b550da84ec4711c32d61e0183c363882a18082e19138146a31f3427a70733)
(k 7 11 0x1d9940d0103c466636c548a2e6680a1d8886c1c216489e115f010442da18ee843b1b1717f0aef10956d613aa48ccc2455014cc193182c6603ce392194864e3b77050704e056b0854e0643238083b910f65c054cb58599b87815c45e241daab341b854f40a359a9987a3522556353b170aba62f8435be904a64bb0682fa82e272f83fa369d84e171b512415577c70149)))
(br 92
(br 154
(k 7 13 0xab3f2180ab5ba88dc4010a53643068385cf40b81d9b56121a86a5fb00a2a334f0cc271f53a2b0e208d45f5d2437408e8fbcf11c5f2faab7507d51a20e1a0d66d562ac8372ebae0b86a0bd587f438be9046aabc90f41e07d5ee85583c15c43d1775296f)
(br 148
(k 7 9 0x3331a4ccb0b006c60b5f0338a931274224e86acfb5a9a0fc2eaa4eb54190dd084cd103a46da3593eaca414b55d41fedf68427275a0a1045c1a8ace8a915a700250e68a93429e3a745d146d014d550d3d58a7a153ad1f)
(br 160
(br 161
(k 7 14 0x6b374ea770f113aa77230521e0da4c77292310926d7421486d2626119d2d61b5a06c3cd5638b6a7a10684c8c4208d421306d6d49994e030a94e370ae3a4c361c654cf33a98737c4e3d03407fb3ca71c71a949952362e56b5c56a09b43a41fe91d51c45f203f7238f12ab2914c911dfa58f12ab131dc5a6d688687a713507)
(k 7 13 0x35504daab6894834ab132acda53a132c36330829129099228719d08d60d345fb184e66076545c199397f1c0e6fca75f63017c9ba66545c37330717c2e365f954555f19890cc2e19d48661b8b8d899331902f4aa92fc9a4829ad0081c191dc520f961435219e9143520f931c042e4481b9e0e0601cd691d48ffc29350399807a90b81aa15f1b09))
(br 172
(br 94
(k 5 10 0x37a24289d47c4517358d7a20a5488c2e1f3308bb65b3be586b274382e1f751b)
(br 106
(k 7 13 0x24c65c4192991c5465ceafd2695548b82abf7d10c2a17388726bb0dac862a47dc5f44d90c2e7b9e0a218160e83c15c40519b2c05658ce757e14ca8bc485b21df8541bb3c4ff5f8be4c5066fe44cb07e38bb787b551988e171994a07e8fcaa4d340be290639bf09)
(k 8 14 0x1c42ade1f9c55a0a2383e9a1346dbc499184fb49ba86c175c3f37841369f80f7571050ea2305ad2acda9a5229cfa8929025dc1d1bce27522878c749a9c7cdefa015f74407cdfe1e1b530642e050ee29e30141fe6fb2fc0b0b87e54c913804145f209c1d0782b881e7e0e8521bb9108b8ee138f13b2688d11f7d1bc0a1f43a983f5c8b71e270c0f29f440cb788e3e21ab415f41f04a985514c8a1e6ff067d8787eca4b91b89d5345ae56c39726bd5ab13)))
(br 142
(k 8 13 0xb420688f5c53a547c956282898c350ba875d550e380353ea83405a12fd8830f815d40f8ca0aeb53ae4fb1332a03539069a53a542a3e1f75c260b266aa849fb1341f028bab44c394c8fa011f09dbc270b83f529a2a7152a0bae3600401a71f1220fe8e2ad069b45f636e7d38a7ad2b73c0c0d7d0509c1a0f57e1ace818b97e22ce8ab789505199528e53a544722856a47c0517ec360f8f6a45c1aca854057d934d29)
(k 8 12 0xccdefa5a009bdb436a846c53194985aa1155b53f65fb01468e49147d7702e0aa6320f8164c4ca73790ba23787db46f7d14a0a471f4642e0189290c607c049c0317290c5050f8084d01948bd487d26df89b2a115be74640f8860a02144ea0a2f263785aa1010b8666f30cdaa10103e026f4fd97ec1af248a53191264c4c049980a8967812062e0741f12090f80831864670a2d0d0499e9d176f29c735))))))
(br 88
(br 148
(k 7 13 0xca4c1933319061617f15260ce9d275a9a0dd21879ac6937e87e40bdb12f4e9d318cc16461d13487275a0a1366499348389a021fc38c749f4a1c9a2e432c43626fab4419054334e93abad1f)
(br 106
(k 7 13 0xbeb8930e22b781202be86605ee6640bdca1c48c72d4d83eab2cc3f5dbc1c4900b0efa9b37a99ae9b0ab322081fb27c879487bd707ff0c05c66337e0cca5032a1bc64a91717c9530e4f0aa33bf2788e171987e541d265a4aa4c0643c5f22e3301f9549cc838951f87b94d)
(br 162
(br 156
(k 5 7 0x8503fe77a117c5f090f80e8705dd104cba9598841f62540a86455b)
(k 8 13 0x121f02b6409c6427bdbf4981b8e4fe9016540504912b6862088e411fd89907e89f4df2a8730da2867e105560ff2fc7cb10cd620ff05086ad0ff805ad04bbd38ad5587fc3f35c7e87a274b64050b8ce5419ada1bbc48192fc494e3e5882be8382e0cc2f927bf11c66179508699f59308e54a494e3e54a541ff56412541fa97d87365761987df40ff8a40fc968b62153bbc48138ceec7ed707d5a1ff2904e332911bba09ee0ffb64f707fcb5ae07ea50eee29ab074d))
(br 85
(k 8 13 0x124ad4f4382844e0a9e13d8e329349ad0121382a79995a24c3cebb8052494202cda7d68cc68a4a9e1cbd4380b8ede7e0330fc8ca4c3327ad254430793b78830d7d20a4c8d60a3714e0a4e675a9e0f827050144f7a1147ea527562a47cdf054100f901fe1983f6564df61d3463b7837490552a0b0ea61ac159638c18e21e0171c054f17c8320529ce80b89378d73bd68294eb31f971561241a647e140f815f4cc2b4156c33511c87432cde245f6f154e20a1f0f2707)
(br 71
(k 7 11 0x15de418240ad60282c3c4183c1d7caa1562492090fc439d2990e9a0a2e1982e038dccce46f5f09a07031984842172a83c746f00be46536b53c53871a43b7a0798b5662d68741c149c330fdbc0591cfc6f53d300b5a29b7de81653268161c47568950b8912a162aa3b78c55fb781693ad05077d)
(k 7 11 0x43ce88e053f0aa5f893787c4a8fa38450f2885f297588cc141c03f41a0f8be41c4aaa47e1d340383607a3090141f0299b2c36a22b4af6f5f0f80ebd0d828781ebd0d8e95a0283adf3a539f4fc09016b4511c8749b3b82c3e245683ee407dfebb7838de69076b4016454f5a9e0e814334ea554e3f0e2b54472168e889209bed0e5c9727741f70f074d2927))))))
(br 80
(br 148
(k 6 12 0x12654864ccc665858669a3281b3494932f10785c46578cc85d4436b1566d290875542735a0a1043669328385c34b693a50d3d59aaa153ad1f)
(br 106
(k 6 10 0x1253a4d298d71493d34cc0935d2424ebce8d717c93d341107a98b85a0be534a6de10cf59e7d10ca31c83fc241719a686adcb490e242fc642ad22acc8cc7c348e43fe315045bae536f07)
(br 154
(k 6 7 0x7ab270cc2e7a0f41c2e0a0fbaf3a3f491a41a1a6e4a4464e8fcbf072710c0d6bce8fcbf073d6f)
(br 160
(k 7 12 0x2ab483407944140d090356c1f8060507ad29270ab89070520d4ebb99603024c712a72752ec713828385255d09f8a7a153ad2314f06498246c061941a414ebb8fca60a00d4e5794e1f90a82c16b41c05019545ca74e8fc9a07333d)
(k 7 11 0x2b3cfa031ae0b3a0a49c13ebce81913919fb782e13b7a683e1b3487d695b00526aab15a4f49d198d24e460e02e3e82ebce9340856eb43d6f2b4a4ee53c71242e4cdc82eee0b836dea7a62b45cccbe94805ad0cc0ad2995b00605ad34a6466460280a2d6f0b9a469333d070d)))))
(br 96
(br 148
(k 3 4 0x17050878ea71f)
(br 106
(k 6 11 0x1f47ccf0902951219d4b462a88e41faede0e16a854c15544b428d44b49f20d6832d512a4320700a47199b9ac2f2a1fae0ba1c0f07b94d)
(br 85
(k 7 11 0x270109dbc07269984d07c120382bbd69bc0171ddc0e661a125dc0be415340931c142f94b81201fa9aa7052707008831ba68247705334f1bc444d01633374908e0b376f00453938394e7e1388f5278874a32a9a3e1f75ca61b4521ff11c4251d74d1b54207949f88e548854f5a71770587)
(k 7 10 0x697d443a0e83ca20a1faf41a3e091dc3ba6ba89f421aceb7aa102443288f86ee8087e0f8141c2a47e1d345687fc1f04bb8fcbd43a6808de04bb8126f071f81f875e93d349ca4335e93c2260853b621c9a521e1361eec6c2b4a53c220b95e629b82c3c087e27a6d08e534d59022d390b433bb409ad0c43510d3d))))
(k 7 12 0x221ac6c87425ea1cb1291fca7269261ee48607dfc1f06da35a528ef6344eeb90040e1f249bf5e1c21bd005a78704ede221948c7a9e53bfea86b21a1ab07c090f85b751182b484732430d))))))
(br 135
(br 142
(br 155
(k 8 11 0x5c17390143c07308774e26a9cc25482ef84e21188694d06d4e79e80e4d14cad07105969a261341f23333c5c5b0f25bd14c9a0b82e66cb05c4e36261ba9d040adf836c22733cb639173b490cd9a32e9cdf4d3c40d9d69c3c56a41b998662ac23349c4be799a722a2efe03e552105d433089bb082447fa420a35884a20fa9105841c4895c82423499e49176b07fbbf083a624c88b83637bad4878a8cf0501f239a2473c449c2701f21fe98882c23b8f1dd348cccf0f75a9a73f)
(br 161
(k 8 12 0x6b8340fb11095482138fab635004faee2b40c1cdf09cfa069a04e950f056041a92a6260d6f41707aa8f6270081a215b304d40c9449042a25b273f122489b5ac6b20ef9f87251078070fb13c4d60f130de2ab321031ac6e9ac4b75916f5519a28b6c546e5fb036aab11ad4443ae58884a106a886b07a88852f4c4b2b46c4d24ec2993504812b8340e532bc1f91b8cd344c35bab6c290f04d429a145ac34ec57821c1079bba8420f513f3d)
(k 7 13 0x12818fcc25e80c41018e858ef862061e53199b8630f018ccf43f8cc54553f92fbe1981f2062f069a2541d8d45c3a2a27cf01f21d4a9844eb60a84e151d0fc4e7b4e1e87b6a19a541b270b69a7f170a8987a7e0377ec2272fc542e76722a81a1e8ec6b7e6607554224e1f9055e1f8ec5f2c26e9203ac21d8aa48c2151857e3a0ac18c26e0601f237613d6f)))
(br 118
(br 147
(k 7 9 0xc184e09d44de241866cf4459e9fcdd24375fb255232d234a5f838b88212b593848032090916070f14d3a4d839a84a7308504042d9095a3d6b0f43c9c1454888d65b2c43c13511716c6b5100d9e4d0f272b)
(br 157
(k 7 11 0x208e4be2d9fc03062da6c7f1f9ca48351909c6a2a0a04e940e04596a21b2707232db0db483f91005229a961206e6c264d84c1c7e109ecee4a4d136d6db196839b5b1cb49367312937ba09905dc137b0f00ff24b37a47726c1cdd3f911375665be93613914d4b2b)
(br 162
(k 6 9 0x2a442038829a262a4b60983b43d26ff1043a0290e083c942b02824ab73134ee5b136914cee4d28cee2d8e813820f254b)
(k 8 14 0x192683227090d44e0a09c8411a913584ac2db488431138adec2bab09c2111014224903411699db90562749770c44e09cea42692b3f0440786c9c6a0a123721a1b09cf737764dab9752116dba0f7b2b079b01f2c10ac92db693a87a290f41007032b24c32274907ee3910fd3bd21de441c1407a481e0b2a0c98c2b87939d2561f44e2f903ba415344c57084ac66a98ac63298141d2be937f81d6107464122da685b2105c104e9a1e828274d2b0f25ad))))
(br 114
(br 148
(k 6 9 0x30808cc2e1d22a2a938f54b5f010be022e1209c2a5f132adea9633024be2e92268cc11172b)
(br 100
(k 6 10 0x43b198be03120b60226510f43c140b8c80cac5122c02261921e26be28802263d036f06e5f0b8ee4e021102eef16127aa2c64be8c5bc4b63bd4040f3301e0fb01774513b1749)
(k 8 11 0x26c6b2a9d8ca04a08127716106743d018387a25a89d889027728833b99b0f42a8b8cd44ec34004b5dc3bd69a534013b02e920c925bd72538562749056922e0282403028fec0504fa80bb80a49125bc4917254aa052240c04ef4c0480a74249be452a76188f42733012620497cec5d362c0c8aa00879388301610ec1ebf1203cf5bc3b87807ba2aad8dd033b244dd4d3d0502e3207af83b77168177791032b0713)))
(br 154
(k 7 11 0x241c19049d87a028544e170906ec92992853d53b192fd817138487625209e825209e84e13d695cf01c2b58884a73d3ac24ec211eb24ea4a064d972826b86ba6413b490b6eb07baaec1dba80ed33605dd6ac250d60375449d8ea82520dc0b2a34f5a58d2650240a371844f9aa71a436217dd9a13f)
(br 172
(br 88
(k 7 12 0x91a8f4941783104d60a15824be048b86c17831ac820a3fb0120baf8ac6c190d6121517830a4f641084be0a87dc82c8883029e84e17df0839217192e441dcc8904aebe9a014fc17078c817510ec3d7e540cc48040b8486b10f495952bf3ab25bc15050057c7f6950fd8605414212f95dc80a2b779103)
(k 6 9 0xec51411287660b24ea4a060ef54190ec25dc1adcad4b128884ec4a063489c07b49496c41815ac89033b3f4b03d4105c973c41d50a2be0b848f5dc0ae466c763dbb8211725030d))
(br 106
(k 7 10 0x136130526c2692170564e248b8d39b2e44c66749b20a994e65a5524170c8184fd97ec3d0480ca4278e2484c630b81e99d9de330bb0407eb3cf4511c89c2e1200a9c57f33042f9e423042ea20b909d40c3aa4c7f6951325)
(k 7 12 0x501b180a4e0297c1251174984a28bb8c80316c14fc41771acec1d033d2fa89005044117251fd8490b80c0a7e3b910de4983124326e188ed7c6e8ec3cb60b2a00d2a264104e7416cb402f297ee44cb9414d07a820f412662d8240c5b0513770b4ec210a2321583e4dfe1e824cc51048b9284920a982641771d800e24a6a21d190f4120f917c53091725d30d)))))))
(br 129
(br 142
(br 161
(k 7 12 0xaa092f696a2b11dcf62180c2c1dbd589284611858a6921a88ef50401ac44e018924e3dbedc802273ebbe783520de8d6415512c0235034d09fe2758838154aa4a989806c880c045b2883c9c0d329048cfc01f886b751183f7c036f898012581863a58445525445104ca2460f0b01175410151125bab5aa85507054446b4bb13b)
(br 149
(br 179
(k 6 10 0x2a835292589ce81600aa80c1c07919f853804a40e018052d541f84ca2524ba106a52018052c0e1e7613c02aa0b13c037a0d53d14259d88c6222ac4d4a7010325)
(k 7 11 0x183fe83f206c20e54ea2038e903c31c84b4e8a99df03fa72f4e4ffa1cd98039344cd403249f4ee66540329c22a6ef82c3ba084c7e925687296128fe9c0c8cdf0956a12d3818096a03906cb2a80d344c132640c94d40085fb4d551048bbe0b31c3937d4a49524b07f92bec174fa64992c4cc31ca64de228fe9ca46f07033b15))
(k 7 11 0x319f932370b07441375880b879b9f82e062f43703630aa6e0eef8bc1a684e2649ebcc60580c0b232649c0b8182cec540ba290616139855453859840cddbc6109fe992720f7ce93085d7e0b9ca0c259d9020ba5a4c4e66540b8e83b178304c77322a2bc9c1daa88c4f0fc778e0ed55932a1e1618a54064caab08720eaa9661e8316c6a3b95173749)))
(br 118
(br 152
(k 6 11 0x1552c344183c1911044ada4188aee4366c364af764b1b26e2b8900b49b2b91d130c456272b924271588a080f890860f2715889c6a90173)
(br 162
(k 6 10 0x14344b690743b8e8783a961dc750c2d9b864279b85432122d95b48981a1d0743c0d1c806cb1d4b1626e5f26814b10e84a192809430240bc6a973)
(br 157
(k 7 13 0x8906e9b5a1826e1983074731267935249b254dc723e1c87414d4052718805190fc0e5304d34690695a4a0e89ce93c0ec4891131fa4ca9bad8c34d96d444109474e61e5c80e4d098fd6da43bce81d363f0e4947b4d4b2b)
(k 8 12 0x69ec051a5241384814692b9db909c0d34a48564aada7bb80c89d24279db93b81915b4a689815cedc8274f0ac4e92ee66a980a0bfc27b93b87a6a081f048ada41107a09f80a0ea681515a6c98057d0d534311581b18820d0d55c6407c83a860e879380543112501a2dbdcd8430d1a9283a266e82b753500a27a9234122428e6cd44e1391848379b2148c7c25d18bf3a2f80c220f272b6907))))
(br 88
(br 172
(k 7 11 0xad7c3e318ac2e10d3c0212218592243198318c560bca8860fca8c8b9912b90c35118ad042c3c1a89c56163585cae01190ac02124a0a8d6430903c2cbe05e446414d56182e99609480f93485c87ee15b9774208d695126184f732201c902a3e05095725c9d95ba9a2194ad5c0291056cb12417703)
(k 8 13 0x31d8195b2500b4a638ae2f903065269202b03b91713866740f10cd60a033b394190f20819830643cb5340180724ea93253512a3200c7f615a4e44010192654fc248660d2a3185c320621829d815b29040c4149770240119324ea20bb8192e9819118324e2080d22560177244056b28491449481904fc548640c8301815ac19433b0167714c18165f0524684354881f20f883922f9194d4f))
(k 8 13 0x4d82b0d250446a8210a1a3911cd81a4a007b90d3dcd996114110c0d533d92c084e508cb019186a78271d894341ddc243b00b818c92868760d00677429e00c928210c34941915846127622a21c80a091aa03073b94805089aa0307b9024d23921a99acd81b8647c0709cb13e84190393c145f1ac1444eec4691721e763d8ec5388e0ca70f41136d2019acee853c3904605df512ea523a9441f424b3b02b299b5092da475118a7752941113f))))
(br 133
(br 142
(br 161
(k 8 12 0x1b0ee645707c803c8df94e165983407139f87e4c35e38d3c0700c027f7e0b09a9e10dfacf7c305ac83dd3f0b80fddb30fc984dc4d0380e4d13135040f036642e4a31c8c4e013f02e1f94b87e821f85dacee5413128d21048c3a668d83e5341e8d88d8269052231b6d879f80f934868230df58743b6e8843ecd1c071edfc5ea69fd044d132641e4a1ac04467e31d34fa0374e9ceccf07bc7417f2ccda0d3b490ca21255a8467e375d5b612ddc17756b3b8315)
(br 149
(br 179
(k 7 11 0x13a7f2649449539d86a2506be2c34c9dd187d1a906747d5a905fc351f5fc9427d8fe52008d8014587e52cec5c230ee46039fd4504eb1183c94513a88c1aee879dd981b259283637a59d8689e279b6440701e2dec0709cfe238b4b2fcbf37c9161fd010260e6aa846c0111a59228b29a73f)
(k 8 13 0x1aca81284ea4049d7f31c97072304c4a6a63aa401073b152fdbe4581fe00be952bf63a68a81703fd35172a5f88bbe0181d1c3b9fd047f131041a4a3f1537ce18a9030387fd05d443bb3956f0fb7e5f93b7c4d5eb1c4d070ed2e544d3f86a7f411f8410f3588c94511ef6c7b751ad2cec56641f938013fa92cc7e8e0955c1a22a64ff7c4c9296676119fca8354d3fad44c918d4fe4a3f88cfc4ebbfd2a59e3817d80d48a92beccab301d33b15a7))
(k 7 12 0xae078361d07c9a51c4cef9332a004c48e973717023f5773f86e9a2545c2a0d45c2b3a0abf89523ad83a169ecd4dd329a260fe4d510e9b89a7f99411046a3d06ea7158308e9a17068e8614d0d6962e15993b4903d2fe649ebc1f9389a2e2087584dc61102bd3525a445c0ba28e82f0603934823f1280e4b3b99951144d0b9b82625134ee0c275389a17373d476f)))
(br 118
(br 152
(k 7 11 0xe09e26e413c48d4029a448d40e1aa688908988f6e66c4d1360f9d0388805046d3482941368782545c134a6a1a9f4447d01c48bf09068096b98d20f036246681f16625d8348d2c22558420d4b013f)
(br 147
(k 6 11 0x950d61e6f323d137323d490e60726afd2b860b8347e6e6e8046a2591cc84b231e80e6b363e348d4370aafc044e03a744b1512cdc4b2701d3a27472309)
(br 157
(k 7 10 0x28f7836d61ac083a7b5b0312ddd89aac6b35c5ab7360487e15a41adcc4b120032ae6926e84a6a3e1ec94d6030d40282008d515343c24dc972779d039bab93da684944ce81c6d3da6cd852312d9f8b631254b)
(k 7 12 0x448190acd87a6e3e0be53a0a3b8487b570ae9a1398e2c2405c593ac23e8c9362525a6c48064ec59f44e0a269dc069ed2e6c16c8cb5cd247707cfc5b7312c9b6d3da6e693a02ad84a7b350eb124e0f32012ee5f9852a9a2626825cc7e0c80b2a049387e0f925cca31392f18491902adcc8dd3da680a34848d23e7e2383b12052647c7709254b01))))
(br 147
(k 5 8 0x3b399240d13d4e611cefd24f44d1d986e653838f875a5b4884365109)
(br 157
(k 7 11 0xe68b039e18e60e6ea21cc766e9b0f890760f0ed447a6e9b49051733fe18e604ca47a0e7f1470a78ed83cc3513b3711677363e06c15756dc18ea7a039ccfe038ec157fd9269ba3b950f104e60032bba966e88406cab59da88290a1b1cda43fa75352c02ed97e05513b09)
(k 7 11 0x1dc4f089d8127a9f525cc3ba6c7c0a0a8773fb987a6bad89a6b4815598f8960b62c07f83e244d34ec1c0f81413ea0f8141cd97f01507694d01cfe4d41214460a9469a096903f220f815f52dcc03c7ecc4b0b5cd342ff4c9ec7458992c241f03fba3a96916116b050d3b01)))))
(k 6 9 0x121d8d60f43050101e0a6603d16014be1e0e2621b98721d2e53600a087deb78bf391f84b393b17e271d6f87)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch529 : ClosedState 0 238 (0x1000000200c000000000000000000000000000, 0x11101f1200000000000000000000000000000) :=
(br 134
(br 96
(br 150
(k 7 14 0x630645e616919ac6768bdc6c361991ee2ea3f7340ac6c224e76829525e06e741b7b62af84f17cb34547b0ab0eb83681149ccc505f22abb871e06d3382e3422b23612964db0219e6cda5919cda97777502c8ce608de4da1106c117567290df63ba8c3a0f794b813e6c6b683a0f675d65)
(br 87
(br 153
(k 6 10 0xeb752f439bccd02b182f61118ea3e25dbc0f919787a28468103d7487a11d103ae731e4dabaca0e8465e118286f0508c2371e482a7fb2f0fb7)
(k 7 12 0x196e5bf1a5d1c57f192e17d384a98a5c90c3c6015843e0fd4729c615395fc609c953d907c12509426fd6cb091e1f71824af4787c1ad7f1827654c0517c0ac63648c425f0919c7d1e74b71954c8a01476bc1789c3d926688d7d8d263c821730da054e3c671e94435089438ea7451f0440a4780b0e47a1f654d845427a4cc3ae5d7b))
(br 164
(k 6 12 0xa92fc505e76874c8e8162b0561e15979d8070e2acca280ba56330401a94bcecc16902cf732c2308c7920891cf22a14636ba9b6da042f75118ba730f0b03c1161c565)
(br 143
(k 6 11 0x11e654ca1c5d11818d22f87e64030dd6f3b0e09e3681118a8178d9a57502239d65470ecce9717c0fd25c54ac32b391e65119d0eccb4e7b530a786871d96ed265c5)
(br 171
(br 142
(k 6 9 0x3a9447cee1d2a452bd23ca7455b8d8780f5d02c426123ea4671a8fba8163746318acaf1ecad4c37028ad1c0eb2a64149bcdd6e1e160aea42f61c581)
(k 8 12 0xc161304368a6318c2f0fb0874c5204742b4511d8a796307581c500b3a03e40c038d01b6d9dcd0bb70f6f182e52324c22ea02c8c758d83d740f756d01e367783c3eeb462a9d4563d08c742f044ce5272318ad8a0dabceaa30b0f816504f791b3acee0f751b2251c8d8f2c75e86d26eb361083ccd01a0c1eea075e46e8c2b36ca92b5324de42106d461f8a32b0c0c7926338f82c15a99e48e518aa0f750b8199))
(k 7 13 0x114b769182c202c3d140fb76f05e73110bedd947b13de4b70899dca08ec9ed4c0897984578b1e15222adc6c3dbcd26b80d83f53a8e3346c2d8abaca11c0661c702d8b526288ab70b304d2c2370e0176ed23158c8ab76f1264985e23aeea519a4460887ae9cd966c476286e162dcc2c94ea39e42b07858c38aca238ea17323253a8ec516e1e650b87818d))))))
(br 104
(br 150
(k 6 9 0x2103ce41aebb1ada3614b5dec2a8e8e43696148eb05be8551d1c86db4a6961552cda1dd2c8d6d1b5d65)
(br 102
(k 7 11 0x6293a853da394c72ae8365d610bb3a2ec2a3b140795406966d964bb023b13a036d1b0b8d0949623fa8721b7d039eb05a58774b1b6d0eb07a28dae92ea708a98a88705e362342aea38115d5309)
(k 8 12 0x648ded30837c2c686f8d0383f51c1647a1c1b4963516de1bd1fe6438fa6d6f479283f48f16496de2fb150558a0da1e1b4552c95bc0906d96051518b6628cd40b6d153142494097b3b9d0da204552c9403ce82f155980e124a76158152bc502a4ac31f4a28c5445b30486d15598f6120e22d1a960552c94259763565bc3b129ecb30ae2c781240acc60a384929ee1c0c2f5980e12128ecf61d92c2425cb9ec563c971ee047bb3142c30d704964a7b098753)))
(br 84
(br 152
(br 153
(k 6 11 0x178ea583c32978ca1f020e83a3b3297a640332a5c3d341cada3a960e9d9940dc0cc83a4e80edc3c54651cc3e6c11a28476e25975945d1d43)
(k 7 12 0x2ce740ef283e0795c28182f630841e1d30c783a56308224b1ace8f8a8b76525c079203f64da1acd83fc8fa1817f6814635f0f19c7ece741d159924eafb1831b38c696359d1f151820f552645f0f6319cda9b1f85473b51e0c985f44b329e8da3a13421154b0843a7677b29784d974e85f4a1797d66061b8ac5e8f1d6a4735f150fc5))
(br 80
(k 7 11 0x1156e9318473451f15d8c455b8588e1ad280ca60d51d8a530f11ca63e27b14164510a6122f1d286a508d78c634f530a5821ac29140cbcec0300f14b72ddcc6a2183c76d7675319c0f219aabc7867291c76fee08807b3fca59cf6fa0bcfa1fd73bc9e1f2939c482244b98f70f1e9c64f2fb75365)
(br 168
(k 8 14 0xbe930547c450e85896629a87f2599481f476286a536283982c23ccd614291d214f60b452f3b0256657219863b1de2a2aaba58e852598790c764b678f015538f2a49e31cbd4c242f30e29522304637c97aaa381d150bc3a861618ea76d1504acc863f0e11c162a23914241b33c0845478a83a1686038d4752aa5abcc8f3f728c89f34b1463f91efcd74f702566571ecce9aba892965)
(br 160
(k 7 13 0x31e6a98c6ae35c154366a98f6671aabc78ae15d9cf7c62986aaf9b322dc54090e87d320f21a382c4705cb80f815982fc1091efa286a70e0540ac3bb4049497a382e754a074c70d978a83e0d864bc2566a676053b777f7399ea89299128d7dd72dcf6675d12e2a33a24f68e3e9342c67572965)
(k 8 13 0x2684b3dcea942215c593454458a8449b8a0a87c33d2a5cbc0f87225947b1ecce2b328e459b49a16570a629c788ea529cc8470894b28a661478e6670dcc8674b844a596045425b5cc529654d14c538708e52cb661951c650b18c3a3197a1d1ea6529848e2e88f154b531142f450c0b1ed1a138bc446a0c306dbf30c23a52971e23dac37320892c673d94e96057b51e2f112965577d)))))
(br 92
(br 168
(k 8 14 0x972349af21e57594799d07c0e2e94d94654b856da8a29c7852a31d1944b2ecb8650e81c7d268f7937e8a86f08c075f2f1b5120899d7594435e92c04accbd9a6f5d594702b1e1f325525f0f84a988d08c547c1a8ac9bcc28688f83ce42a87c1f36ea2283f362ed99b4a5ec32874542b1b8bc1d17a68ca08ca47455b4659b1145d650ea18591e07f8090747bb966549b8be0e8f309780e0ac78789a091dc5)
(br 156
(k 7 12 0x114b85e1f091eecc674b9ed0cd111e1e1d1787fd0e8be8c5433ac9ec24053386ecd3c355641cca8f00a6362867e32b070569e158f0f1c6158f0242a34f1838f87b1aceacc12089ec1f059fe47b090d4f63099444574c3986c553c616293c088159a1f922abf44532fa9a40b83e32f9b)
(br 138
(k 7 12 0xda4d0365e03a1f050c83e5f3a8628c3aba06c7c632f0eb6b14546d2ea6b780a2f2f88f17b6c688f0f0e81b49b6978a9426d1b7cd353c31c180ff5f47802e342b3ade4f052a16d014aa1b891af1978160502cbc2a1adc8bbe61a89d468dc0e0a1486cbe278c3c8d5c82f8d0ace84789e31f9b)
(k 7 10 0x2185889d35c88e0be39b0dbc69e0a8171ade0a72c1e025665213d1c471f02c3e6e75ec2253d1d72a5235126f012ba8911db4a433ae9b513373a0a5b41f27816472989e3650161e0a97805878746d2f1505e0752a2c578ca4056761c0a78c299d472f4f18a0b2f32c363a1f314150b0f6f97))))
(k 7 11 0x13644b79a21781da51e6f971c6cd431c6864bd1278d2338441ba335c7cda989e993489e8607ec0769364e313c543f71f3616572badef2087a3a607ed3c79a1be986ba19c29117d590a38569364b2719f43f6c38f9b11ed17d4da5ab84641a189d275e575bc53a5cf2ba2246ddd3c448ae895925c0f795d1b0aeba4652218aa0f239b65)))))
(br 138
(br 88
(br 149
(br 145
(k 4 5 0x3b4c90c0d99c563c4b9346c0705ad)
(br 190
(k 6 12 0x7407b58e43394ba88e450ad18b8d6860148e170c855ac7275224477d186077d150b94cd9863ab290cd26c90c35b94a59cba1f6600c1fe44906bba603a9c0a03973a50e0b29ad)
(k 8 13 0x35978de17009b83a2a36730c8af00d2e2bee598b3c9631acdca54b8a8726590dd4cb33b5872053799e5fdc1c028566c7eb319d5244aac1c5ca400816bc00d988a2e6e358dfacb0e8d7665e0dfa0a528a52fb6b30e8a8d817971bc0ad6e62192f5a333a1b85432179341bf43f2db0e8ad188f378a934cb179b08db67e0a80a1b45430c91737804c92bec165e618a8d8020b648381d0f19b3055ee070e52e322e5e756f5291ac6fd5992e29db1bada7)))
(br 119
(k 8 15 0x264d9651bcab0503f2cb118362f8ce287665932f29469328ef66366c0b0164c02cea145f018f430aff0fc88c0523ed85f260c8d6412fc53f0049e3143c811d6f03f2230eb14bc2f0e828a852358ba4337e87e42382c0bee0740816523b0ded8d2464798c01310a42c7453814312f2fb28764eb4190d8b9ab02c62ba55a7086176e0321e160821e0e4e348370b0c878c3378797d480083878ca5ebf8a1d8876e2a4beca1dad934d)
(k 8 13 0x2a555bcad5f0f2b6645b06fd290f050865e078745c018ed68ad10d025e5f5105fc507316043c8102c3c75bc4983c3b5a0a0dc370ab38b8a71b8540c15675300e81036f0cc37db0a82c7cb826e2b78535a01e6e5f6f568e829ad9909a1e1d01e1d97126b6d60e94d682d7833138c40a8a0643c5e170074d0f5fc50329a268d80c0a678901d26812a433339661e0e358d93c791e50af833272f02893e51260b5e118749fa4ab8703fe975d014620c999caa1934dad39)))
(br 96
(br 149
(k 6 11 0x32811398f1bc8f66a8c5439175d45c513a8e4df663d82d0c39358de089dbacde3932430a575158f9325c524385c154d21ba80dd98fcddbe286945297158fa7)
(k 8 12 0xc10e99714698174a119b21db8195d4ba69c5074d25c3489b32655583050cad61142a1e524d9754a62889345306174042ab71344d5f0be29c88e2711694177141c8a9a2f9f4c52f558454d0b879496e05c65a92fc511750176e17c5eeb8b2ede6980e1ba51d41e5209c3f2f324bea915d30fc02178ad28ae53061f8863f2b85d66723d90c2e1b8beccae0dc9c212baccbc2f8aea220bb958a0b94cde0515978f))
(br 100
(k 6 10 0x2ab34db286f4d9da649b37a1a28006cc6c866e33a6cbc0d90f4c563c148287c1f078ca456b1356652df5e09d05e32901c26aeb28d185014558a76064f0464307b681e89596f97)
(br 92
(br 64
(k 7 15 0xa08c78853dbe8f89d1f8912f0adb5c88a9d0180557e3b542372d1195766c0547874450e8fb68a82239014758f9701edb2e88aea6fd3d9370a3e2e5c80c9e24ce43e8a113720e419be2a681f6d07c1f23f193e24853298c0887e5da4707014231efa7e0141be3809378c05c180b5e970bf8e8e4d7d2bd2e32a3f8c6b239fa786d150083b0a7b03ad)
(br 80
(k 7 11 0xf85e1f5688fa523c449b4611a84bbb30632a14118f578ba4e9bf47e851f6b11253d76a8d4455d114cb42721aa3507b9319140f91e240dd0a98cabbb207d151f4a3282a7b454d194c58f1175)
(k 7 12 0x970880508c7a18227ead15aba4788937cc2b47dd4728305e948f113153414e2a4da3219b5765c0c02d785e298fe9e0c239c95b5e6c9b47f060ff20e9411415765ca10e5b43f91f8455df34d4f2acd76d20c722c97b72eb4a9702f8a22559b5340746c551a1fc887a203b3a3e8ff11fe03ac80edb4a218880e654d5d6f)))
(k 7 11 0x11f567b338a1ab20c72ba3648f11ab3d99f45f4a11afb24d07feac32a6aea7839195d6ac33c18376507c1d1ed636422ca637514a118f395d6f0a2ce135a35a1f0735a8f7d7b0149ed12dc1f654d23d5a0fb2beae9481a4a41cc665af0ca0a378ca635b82a3844651f7519c05605431e4221b2c18c6b707f60f844a63c20c22fa892965399b)))))
(br 130
(br 84
(br 122
(k 8 12 0x185e2e9b808060127006be2704e12a72f8c80601371105ee5030bcfc2f014d00c0105712064244aad9409ce80489031d0b2740b0306c045ace82602558d40e0c2d674a9148086a06724e4e8de02558188999a60702c2bc6719f88913026d4336f9d1b4210e86c2f1feb2e2465ab0168521350317c42178420b261b934be0d979880a384703f4378d089a20ff0469c0c1b9b53)
(br 87
(br 152
(k 6 7 0x24542727444cc0b9b8cc210b87a46128e00c830608e251d2e160449a5e8f1ac46210901)
(k 8 11 0x1c80c99341f854410980c98285e02e6e8ec61b89a9d134fcbcc40745c4d2f1321c61118ce9a5e069b0b890426b1509c034e8fc5c1fa69798846689de1c75e493a620d9d782465e0181fa689dc1fd9d1f8ba38a51bf724ab1788eef3a178a8fccc6b134c413279e8e96b1180fea3934c4bc210b8c4740424b32ac826e0e90454620f4dcc658a8c4fc116223661b2f14a5e41d38aa980fedac1e21830065c9b11338f))
(br 77
(br 137
(k 6 9 0x2f00cac5f01a945c1c876cc0417318dc5e620dc5c7e08d9a6d4c5a9f823666619ad4819715)
(k 8 12 0x186394d817c52382d340a40a6c139f854cc214094451751712e451525dc6661f8582a3f4733d4e1cac3f0c4169a0ff5de4f9b08f025a9f8069b0e13d1ca665858bc48aa170a8044e86f0ec62ce750a26acc05551c18ebe069a598c89a2f81863f7469d454ac4d598be2a5e0bf24034d0bc445f1400d2e6f0271cd84e0ca393a6e2e17c4606970dc05349d01a5c542cb3336f))
(br 82
(k 8 11 0x3acef1d6d066560ead63cef35885be8c29099d65b0ad12736a7e01a94022a872008ef797ec3323b3818c740744330091dbfac330196a0201ad4de8f0e3bc0c4700b79ca81b55d09224051794a0e88d381fecd0303ba253296244c239e816471d6f11226518d874736a2e18aa752c4f69c65a8ee3a070e1b65c0eb681b78de37f18da890352979c6a53d40c5c6f1dc4c09b57b81d6f5ab68f31d5d014d)
(br 102
(br 86
(k 6 9 0x6fd3aecc730fe4ba29a31e2ebae588d6eb36798625bd903ec9b0fe5dc832cc44c10ba3806014d2913c0583f53a01b511e6c014dd781)
(k 7 11 0x198c43147090726ff199583103139842b1e04935dc75913463615a3c128209818ecc4bde04e6d460a3c2eea0594c174785025824628cbfd07c8818929f68538117393d20586772144736205d404a3dac6c0947c2d183f11c246fac292144ce61344c8d6c498986c19849198a31239468218b1624a702725e0c42e6fd09abbae398313ad0a8e12228c535768cefb31d))
(k 7 14 0xe0352b345c036f0062e61138bc443741844375983a2b2e02089886e15179361507074054c3aa1436218f0bc017755ad42426d44bd6aab6f3311e8317d18ce4177106ac474b9420606c2406d4170094c62048851c761c5a84a0c971decd094d85c7e150326c3ab5a50746d2eda808269b538f0de13b13380236818e807175365c0601b587c3))))))
(br 104
(br 96
(k 6 9 0x75146ba231ddd47511cd8568f11c2605944db786628c3848eb1f82629b50237a3c5436909dc6d511bd1e2b8117284568f3f0f)
(br 108
(k 7 12 0x1b4eb553a9130e960ad1e6e15d381e47050be01a30907fe451891f0d74ad0c63e6c65618da1e618316d0f5d06233e518ddeda96726188e0bad0cc3c8415a3c0a02a3fa5b252a6be88e9d52852d503890175a29d12070fa25681e5b6508a4785c35d13)
(br 102
(k 8 14 0x475d118811735c03774d04a59e60ff9dc3b8b93487094b025e24519f22380d7c09017708e04808bec6180818133b024794613caba360da524eebc089a9601cd9c9264b037138148e4f907ea953a037d0173a0581c480f51b0c6d2600f0e05744cdf0284781f3015e60201cccc2471148e2a4781412022fb2251e008cc8e133a2cc124d2936a6cdb26f953f66aa6cda1ff09a09e55d03ab)
(k 7 9 0x11e0f1b1cae81f567797451170a8311d1c86d352cc104cc1ab8f0877d0050fa226009bc47c081f5eacb340b5cdaba1e35a1cba368a80653b79565d014d0a2396b2acbbb61546c3a396d146263985174b97))))
(br 114
(k 8 15 0xa1e0aa590c0907e58ee4d07fe81028e44d5b3bbe8563b82a98817707ae83f90277cb304829ae65bbc0d5b288602848050f1b1de2e4d0aa5b491e8735d021e02c5c27ca6a581293431d01521a5e8843135302e4da31bd1f02437d01206002120686ba014258ad39340c156f6d73086218542e1e394915886538ac7966078a80f15008b8330ac7a1828395d5588e014328848a2149a35702149b4c5810f6f41)
(br 89
(br 96
(k 7 12 0x99817690522e1f8a5e8640e18b174c31628cce50c87ec8078f0cc2694524e41809a90b8c7340a37827243784ce8a5493f0bc0a493780a391e0908a133a35d748669079f8d265c50145e6f0111)
(k 7 11 0x9634d4a2901007a43330d4c09249bc0764695d590cca625812324e21e15b28e238c50ac500a6b2809158d83c11848accc030beda6290534452ce00ed3a200f14621e01e3c2f09159988e33050a59c9c00e24da520d8621f36096c30389132e99d340bda7445214a586914be8d206ba27ed9a511643365ef9b113f))
(br 79
(k 7 13 0x26a58163629c0a4c8103d2c0f1b0ac0b268eca2d9261b83591240f890a4cd0acd8b60f130508c420f2b0cfa21089633672919c426910d966c44fc4d90cc515d300be329cd90c1b124de2fb1518a369314c1fe2fb249d2833078b949326f03cad1c9b2185e2e628cd24330bf15bcc52b05cc59b8f1141)
(k 7 11 0xcc6fc50cc2e6f0b0300b03ab0e81636436504d0314b6808659b531b3c6c3439963310c2c6b0798681854726c2fb10d37a61f45e954d9429017a60ff8165206499365f4a688d5560205e0493434da9ac8980f23e8c54db1e26fc505878c50f5117075e0a8805c1233336c468e01090558a0581fe05d28468c0bf8d4a536907eccd9261191c02120b4341))))))
(br 135
(br 142
(br 104
(k 8 12 0x26cb94c7b0309c8f150b82e158251e2b8e4fb0a20f10a0fb6587ea26ff130c2de32958af1eeb521dcab3debb55d40270494d4091355c7e2600a5d741c0302404413dab9127e520542f0620e9d864bb78e4bc610b8a63f2b879585e610a96221278f0156bed0baa4972b80c210127091b0952e32a68ca478080ca62e0549b2e011de4a7b032984839539595212ae03fb4625718d1e0604c1fa1c87ec13576b3f4b)
(br 84
(k 7 11 0x55b61b448662b90734ac1709102fa8905e2e1220b4cfa5630b246e3082b92372f6f970426115c3caebc071de2c02058ac2e4685cbf4c17ab91e2efa05e3c6e0bb246e5e060a8fc12179f45c4c170a82e152f6f830c42e6304ea904c83da1207bb40fa92b32457a92f071044b907b41fa4b9078c410105fda311385f52066e0e8976f2f25c65412b614d)
(k 8 12 0x6af1960c034d02a09292cdf40d92d45bc893783a124d0397174520300c9c338eca426a5975bc3b03830565226855bebcfc330187e5701a68150b862014d650ec01f6361e4b213f832041387ab8922b3f185527b2b9067e9b5e159240387b78364b01c364ba34d065838795ab82b179be44917ae9f45c556485c5d45d4848720a879ba0d947041ece178272c3b032e260d85609291860f32948ed346f0ce1e575e6d9d440a7fdde47924543c37e0b0c490f519741)))
(br 118
(k 8 12 0xb31e0f348094dac9d8767e1de6782779aceca700879825907972c19b69410527e0493b113f9b09a92690785e61c1478d22f248ac490f15e3c4505d43b19d78d20882708c7878224d69411ec1fbe80d36b2479244947888c69a82767205c3c170222a088b95a240120822014481a683a12762b85d120b958243098c0c0b8e984c6529a962f82a020d4545c1736c36724e0b8ea5e3702fde762be19de750f118f25)
(k 6 7 0xcec31e004de1ebe1c944510f2f16a1365348e61b098261b5f3b090a2257301c07e5b28ee7669134d)))
(br 133
(br 142
(br 84
(k 7 13 0xb86e8e2395c140fc8cbd62305c74bc6102801371713a611706e674cb0a697c481332978074d3309a0e1d32ab80555d8f9e6383fc9d2f070038e03fe749e6e8e120099ea72bcaf138abeabc784e9b8069d2f310cb5e2f31c03a7469b8589d4b276351dbc37978dc2a6f8545e639b8087eb30fb3aa7150b0451beb0ea8c2e01c6f8e9dc101c9d31cdf26f370f471f)
(br 104
(k 6 9 0x1ed1a2384147c705f69e47815865c0b00af68e02a3d84fca71852c429d84e5c8d4488e614b02e9d9435410141fa704bd818272399ea7150911c65150557)
(br 96
(k 6 10 0x10251e05078363ed6478148e00ff9d0b19d1c0b83fc3b4e94934047dd4289ba3c758db6c368d879864605855447c233ab6c570f0a94414510997)
(k 7 11 0x3e47299d650da5214cebcc0979a780906062240a09293e8ca01054133a9e0f8bcb3372681412072e5592c12d1c7dac75b6c6c47060f93c1fd11848edeea0f6bc671dc18033b00c2c7b33a38f949f83e8120c5c12409d5ec27986bc018311c7cfc6109c2a12755707d021787c927d028b8c29a5732c9d2758e0257db099713))))
(k 6 9 0xca32928032780b98670106701058b878010f02c5c12ca04b48982e2f3080c170b2cc1309013b))
(br 137
(br 114
(br 171
(k 6 11 0x1980c4a10da814f490cba0221884cc4c2d41d1320a996a4136c3a26038e1054e745610443d2698b99f52ae379020a676187)
(k 7 12 0x1f452030a4291d250a5424b2eda803028cc043318d66af1b8cc07a4334315c33015d130847250d581ef61840629753b0c2ea5ac08a443a125214b32180b986274b642107a183ec49a185c33a1b0f782e6719d0c7c4e242f0fa4ab502f3a2b133240a82a6139065e0557324ce056109420b38c24b9209c195e375982808612f0145e61c9013b64527184dc371f0387))
(br 142
(br 104
(k 6 11 0x1b818b33701002260046c72ba1846d2c0106d2d9400ff3f6b2b0e4150506c96813761250c406f6415305405f4c543927cd0124e060085421270502e36218357)
(k 8 12 0xae0a95d944c030d81e527e01f4db21b14a0820878a80ffb644c6707a0a98a9108d852410f5710413208a46c4114b3b0d787e0fc82362a184fcc4d31481806149f84c82023e09c5e7e1d83f0ff89fb226a6258291b5d5783036ae3106c7d034506693959f49eae0e9b6faa61ba9c577d61af18c0127978cd0a8982f0ac0a7a9817d309c0c154f085f55e0c0d9f8c2a733674544f0dc2b4e06cfd840c30804dc1b2f311f25))
(br 122
(br 104
(k 7 12 0x1acb33a2c808a927184dc2206129ec4228764255ded12ce500ae84b3f3b1c885ac06d968496066a8336d9c88684961caeaca980300e3866210e8da6b92c94f6373a0dc3e36c26212a6c10929a8727b2903639eb4b09c0280f4c4fd2262bd3cea1acfd62e5270e87e5912898360f2bc4e4a11395d57)
(k 7 12 0xc020f89359831360142ac88a9836af0d35d430d8ec43060440c592ea79b2d308cd9c8af1b0af7d2eab8cce4a4fcaf0060c3e19804ae5226508a696350c306af344069b1121011034dd09742eab9484e1f09c3e3fb219744d9418e8896a1031646252131d25))
(br 150
(k 7 10 0x1042f3e92802259f986070a80504350559c2f67b7da60219c3a0677855f52c960c00928ce521ec95f47b33cd80e3d8562c9261b09a6250141af02b17818c3ef7d2507fa0ac3c5e1f9edf7be6c4e9ef8d860129d9e7d074111)
(k 7 11 0xd9f87e028a80ac35e0a82e15031f043393aa088822430b94a113f22d4e1593e94540b8547c3f0b8881928592082f308d9fc1808d186c09db4106c3e0d9384ea730889f9c8270108802009f8a501f78079a2f4e0bfbc3ec20bc9c3e9e4a6210c2a82109f815411fd7841430ea827b9b1f8889e8b528074e1050c055e01806e39b112533)))))
(k 6 10 0x860a48202330860a87a08727edf7a668941519874dc3f0cd34f42132d924e12d4848411f90c6c41cb1041310f7c6e020b1bc2653a08a8793a0b14e9a2a0eb04394361251f87)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch600 : ClosedState 0 238 (0x10000000200c000000000000000000000000000, 0x111101f1200000000000000000000000000000) :=
(br 134
(br 92
(br 95
(k 7 13 0xba218788d652091a021a8192d0d00edaba062e8ba1af232a1406bc8ba065baaaa0790f2911a036d3caef88ba4bf305a290fd5450298507975e4837a1887c0155097e6d512c371a160094c657a5c887292eb68293535574b40c430e34f296d2e435e54407d98732d6aa186a058052db4841a6d70b8d2eb685505a58aabae24359)
(br 149
(br 171
(k 7 13 0xa20440fe203a8818c61145af80e6119670a60e6332d886753bd00327458060e19bf34d1619335221903f41d8401c3832033512c6b1b3a8a2463491874a9a68b610b09c3201a4444672c4321e0e4685d1a8799c360e1aa44467408b1a3c17cbd41b91079579)
(br 153
(k 5 8 0x10d1a9d2353c4709e749e1914c8d91958521c9eca0cfc72a1961)
(br 162
(k 5 8 0x893cf5191cd0c6701d98417aa7574e636a5c691e850d)
(br 81
(k 6 10 0xc320640d140d63514632781c32cebd47116bebd18c4e8aa618c220700e34388341e74bc0717d7ec68e06b248f2a01a546707df81a359d1979)
(k 7 11 0xf2babd14cf23c9578c8617865c47923c68aab11e46427a366c868a6fdc90a6476711c47b18d2c40c598cb1a8eaa19d1c64671a8b29625c6a289b731a97e711151e658d5d06bcce81bf8818a6be1900ca77a2451d545d18cc4a6a2052ea732eb38e72e00f66066a23a74352e81c6a2863431aaf41a06974e71a4e8891a711c41b3a950dc8a19bf07792d)))))
(br 104
(k 5 8 0x3543c318c82d4425b11b484650bc0a8f03551b44b7159)
(br 77
(br 167
(k 6 9 0x62819c500554c507c10338a5505c2816b12cd5594015e92c6a7913cc42b1882e1d1453094c49d086fc3fe85feb910c682207157963)
(br 185
(k 7 12 0x19c52a8f23ce283832790c6c4aaca15c28535f0caf4c529806c4310d54c0242550142a1902be285609ff572398651cc12179632bcc6318c6620ad7af8c64e8b42b5e0a258c415872b45254af270c4f25300b1842452b0848a08bca388a21158f)
(br 221
(k 7 11 0x2551d54c51905c181613d14c58a628f20b65038028b5e4e93a8e4ebc94d8ac6be388f38a2a9c40c9e4df1704b121c2c71556513a8ec53c8058c31864d57a5282d3d14141111d3c7923842b122b6c688a862a916ce3c31018e2be195e9664218b16c4165e98d0e19452b)
(k 7 11 0x71628e6f217ebc71191c47107470ae08872eb3964c5b102d55941a858ae142791c1605d7af8aa59d782815872b45054159100a5f47628c6743122af44e9898e8ec55fa50d4bea60286e4aa757c0b1a0d57c55e58c3539bbc117912af29e1b5e634452fa19625522d984f5f228eac121158f))))
(br 167
(k 7 11 0x1b2fa64453bd7d441097cab0a658f2aa8a655b18b0a652298ce455308320b2ac298cca319541b3145eb17c42551558b822a8bd512ae0b09eeb904aa382c66a9cd9415547047311ad86a736b454fe8b1109541c93087146155c10f2be5124c846110858f2ab0a1e545623caf8f2423caab1816b12ab2831909ac62ce2565879515545a3)
(k 8 12 0x2cc6044c4c60bf11544232a7f46531816c3d23191c2a0595587c60c450593fa30f8cc90a451948a9fd0426ff6e9a7c4ac3101af48a993924c3c83dc8a60af887372c6108e5968a37574e6ca4e863512d0ae08692b3c85308bcb18350393855f17a55ef2353c452a968344aa393a952779114422b1e119546122ad88a56319942945390648a5599163de22b595415218f1e206578c4c6be788ce1b5fbd0cecb5f790acef8fb10d6ce2565a28c6769a4ad1e4255a3bf))))))
(br 104
(br 78
(k 5 7 0x22422d50f73045740b1740eaa3bcc64a0bfd74e42ac08aae257734b)
(br 168
(k 7 10 0x6794bd4f5530d436a5fa928352d096da069687fc2d0425a1b721a81d6d3970d2c941c2c502964a07a086ad9a0474720d2d05fdb70892daaca5b88f9d01b1feb1a0d83ec5388795457e5076d5d)
(k 8 13 0x25802252de74a612b98364b8283d4b2515d541cb725837cc1fa21cc3731a928ca608da1e652feae87397008d40d112d194714095c94812896839452a8db62512fe81d2529f9a5e78734b175940526c965d0f0da9ea8962d0385a0db90b5cc0db28cab957114aa82ba1725d0f15f049d4b96fb85a0fb05ac16bdb974e635d9175b41eac5748f78bd5cf0c2baa816472b9e8c68fb125d3a36b5e948157454b258d)))
(br 96
(br 76
(br 98
(k 7 12 0x1bb463651bab28a31b3a947045195c6c1f5140cc86d2068ce41d518e23ea25a3153a818d03e0b255789e05c3b6817022a32862af450e98a3123b1a68eb361461c794888b888f4f570f)
(br 138
(k 6 10 0x62a8aecdc05fea2392d45146a2393490d8c1f1ea8d943a2bafc27278ac78c30a4d6755fc8be411f30444547a78111563a30c6a2e5270f)
(k 8 15 0x55b70a2163d2dd57cc0b01f61ab6a281aaa369e87a08a2957cc355b97f73c1d078ae0eadc2d442f1447c3895d45ca81147cc3c4086db4755407d93ada3297f4f451ec803ee07d82ff5c91db44701f73a01f306c05856454a0101f6359d0f2fea2c6805ce82beb0e07447456d03ee341d229a88a5502d26a36e314f4aa0f8b42a2183ed868a220628edc813888ac831058793ada6c816da5301a94d407d81fb259018881d318782b1e02b7bd)))
(br 100
(k 6 10 0x2fee787a811088a63512ec0f2503e6fc407db0cd99b5dfac6851a89696f377a2043c28c1f6a25a28fde6c51bb7901ee20e85fc9487c096ebb9b0840b1b2f4f20b0fa359)
(br 84
(k 6 10 0x9f6810f00f041a2348de35295c166a0d4f23d820d5b8168d87d719d0eb708b0c08ba8d41a51c0cc8da8151e087a5900c875b8459dd4032b9a90e350898a03b7810f29)
(k 7 11 0x17a3ab38818d5e99cb41ec699c0fbd6d11a6a679b2dd644680e04220161f036e36de834815b8eb7a2186e7dc91a0326ef46a34ee4341e4b54415cd43c33af4f346ea4f903c87c088836e4a4675e8aa675eb197ac21686a115e87a297a3bae9a206dc1e75cb463bc80e6cd421eb966f47900adc79bb0d53))))
(br 72
(br 138
(k 7 12 0x511183506436142f0e853c71a8fa18312f0e86a3ea2ce03a1f17ce89c8c3d0f83223d98ec284fea8cbc7a1f0c62fa3408ea8aa80ff596c3a460f87544860a1190ca30fa881f43d1102a351219461fb03a1f51d935074a2ba220e88c35d98c7464207ecc1387ecd76a363510c7466b430f)
(br 118
(k 5 8 0x43670d60f2be8d0c1b12a6388428528c083451619066b07da8c8f0f4301)
(br 78
(k 6 8 0xf210aa0f23075460f2181214550791855a512c04a6a2e24496ea7360a7b2a3670143e2ff02e0c0b0f43)
(br 98
(k 7 11 0x2a864448fb03f41883ee443568ec88d3117caa31c6a3886174a2254407d5062fb1a428621f5121c5cb81a4f17c91191108a637d3648507dc8c681fcdd8be0b0c87ec59a8a14860fb8b01244d95b9766b4b06e986313a284e1619c701fa192457c1c78d189c1f858b53)
(k 7 10 0xa30fd946960086aec519703c1905c181645052a8aa4b08a5f3cbfa4783e8a5d81f6d9f1062aa3d22b284718908624755a52ec1fca593a2715615df6020624a8a51978d08c4183d465c069e8a23213add16164553d5)))))
(br 84
(br 78
(k 6 9 0x8a0b03d1fe2902ac50587c098235cc8161ee23d43f94b571de2a0c80b641677a3fd0c77a18b7d70f9b)
(k 8 11 0x2ba7c49ea554b0890f07d81f766082bd8dd81f61e3f928ceb2f0848f31d882c0b2baa8797f73cf57880fb47fa6cc1078fe4c31ef72d747f9eed99b12c1e3f91f45e3d2c4421e1fd177d9324325b0c152887f040aa151c9d310c52f8a0b0aa0e8f570f2fec685b0e88460d1855d157854b1ad023587e16643666facd1810dfa016b4335d726b81f603eee51fa4581cd7012b8fe4f79b054e2316282c0257290f67))
(br 78
(k 7 12 0x84c3578d9722ea2674f27798d4cb98d172fa8b2e94cc50594c3c56046903e511fc94d2c62a888d0a1ee234de48917c8537944ea8ba10a3f4b113a147f31a194550722fa87f296ae20f0c83eb3bc43460bfc0ba30f02ff41f5906b677d19ae51dc87a3fd0cb715e34229d458d59d8915ca52bbea25164f9112797aea8a36e8b539b)
(k 8 12 0x55bbd526e348510e6d9c16642850fbb10c42d19ac3e6c34c2842a9a1cd97765e410b490a5990878d11decfb2c316f550c1f3611fe27cc693a5307ec5347f89f3aa972e01f1b7915d561446468571b15e1487aa15c740f2328c6c86f2ba17f421e8c68bfd347d43f9d54b0871a0aae53d0f83c8c86f336ca0b32ba046ca22b9087dd8ae07bc8af0a07a88a2bd6a9e50d743d59d4c038aa19f567154551fc80c9bed9c1955f58d574bb9)))))))
(br 130
(br 100
(br 138
(k 7 10 0x1340428d1b5d364e3acbc3a0f00a3a5d8791846050465aa22a80a463a0c8525911a8879380a2eaac44a7238780b889b3d0ff607144143a058cc3c9e5c2d0b4f44308cb40401e8c7a1d2d270d)
(br 162
(br 143
(k 7 13 0xc1517fa9286c66830cc4a4e4e8cc3312938e2835af491883372691c2200fdc5119c69149c8428ac8b251252080f94689c07ca344e2a3b64c4fead61652d4e2c84d1d6a461a904872406ad49c372691c0327250dc19471b419ea118849cd222be1c4648e2711c112f0cd324fea6355)
(k 7 10 0xaab51081a660143dc99710e0c08cbe7f917f240dc47a98c0c44bd0973c2d1acca43258d1944a48bd46a5a069b264b91cb525c2547818d2c442862486e475f12e2723929e92e4713908a825b10368eaa210d8f))
(br 156
(k 7 9 0x21a6c434de991e93bb24d349316625c42b2142b1f2e01d4d2b02ec14d3d9308562351582a971391cf63c4704c8c56239a9de07d826032d28938e2b3124a1ac42562308e5a7a2c45b218f270d)
(br 114
(k 6 10 0x510548b032382c150591c8d032b0548e0b0740c9c240a82cf40b1340cae4c0330854fa4680cac1500d1afa6d8549c568f1e11cac4306be821092733)
(br 168
(br 84
(k 7 12 0x169a04b88164719e3918c1078ff38a629b8890b1b4a34b07e2a68440ac7a39e81e0998d1a6e71a4407ecb7d471631101726c54d239580f21c185a0790c2d3431c24b51cd468bd516966085c22e3a2c1f2512d08d0c2b0b41e43468581a8f1228c844651079984697cc65a15478f27)
(k 7 9 0xb8240919b145462968544424cbe1615e296a68856507926892d18a498aac8fa272fcacb4441596a6b88a2314661e51354da0fdcd90813a8b8a4c6607ede212476a04223c2958296ed18749c23c29e81630db4252633232d0d))
(k 7 11 0x8611cf44d239a91e33278d2242396b041e7a35672446a2441f71226198441547590578a0b0aa5f24c7a38220d12998038744a4e120951e3e748f19c8a0809471984e1624df44e0795b882b13c6847198789a475b1301f638f78562715592565))))))
(br 96
(br 84
(k 6 9 0x195821987826290119419dd4a43cac0900d0647c111d0c0182e1d1e1e6a4398243090aa0b870f2324c6609803ae1214b28470919a3f048f0f59)
(br 156
(k 6 10 0x4dc18465971017dc9c19c7640f246e25a1acd813cdc191ce2b3a624cf306478cd1c5971bb01c02138ccac9b3511868022397)
(br 76
(k 7 12 0x1ccc15568660bd92b41252059e6ee0c008b4e4049cec81999cb41e725200dda38832315965b22b54472118e80b873c879485776e20580cf27d159c4812aa39ca51270d1ca1211aa9140b19926092a8ccb43300e08661ea36a5e80caa790241579272b4e238e38724eb21982af24667a44156281958f2068197659cf0111)
(k 8 13 0x23d0e014a49c33232d4d48f204240404c184564c5199e433478070f3a33ca49d0527314165772148c50581958f26a244912d03058070e931220b9b368925a660a9565a0b792301575472b60c79710f24e22b202d0e33231a822b2165c4d5339651c2322970d41106be847769681233c920d1e0f150593bceb8aa672cc1af223c66ea0d0f2ea524e024166791044520d032bb907))))
(br 104
(br 84
(k 7 9 0x12204a4c043d0f4472e1e9ae6b3a0d9ae420d8853f6031a1e88cca08c6ba6d79d12716ab1a80f98b661919172e25ce8c32584a3c352ec980899563530cda118f52c6bea158f4463507115023d28ae8961c403165dc31303)
(k 7 12 0x85d40d3d2ac9c19c8918ab0db9070a43a21036e5347508c7472ba0991f3a258b4169c8875d720e04a4d0e9b2e08c7a0609a68721b1d4b68113b906c3a11c66124603cac7a5b24c664626baca1ea925a11d25b401c98ca2d094d0e44d1b024c3136523ccb092d5d01))
(br 84
(br 156
(k 6 8 0x6611902570e218342b810d87a594b890063d8111d2c371e134ac15a6856e37e12d8228a8d0d34f4004569b46971d93)
(br 162
(k 6 9 0x1da272f83b921e87443810dc68c96b13554465e1210d021e3d0ec786a1d069a32e2c6fcf52f0eb894632c883aba354d93)
(k 7 12 0x2a0b1985b230252656e20f71444c885a68893d05416568e066251e469991fc64e13e402c9f3deba203b8a7a058ccac0b1993c5cb86604a3804b882c8e33c72311c0baa51c251e468652e4dc53d08719a5e8832ba25c49398a0c998668f47359d1c48e059172e18e253489473d016470919a240d0ec99191a44a4dc48e4d2b1531689270cc29272680f29473503)))
(br 156
(k 7 14 0x1943064542e6bc683239270cd1ce20161924c17c6866c8ac19961d7117d88f23ce51c6bacae41ff831965a138aee467d932d65c74c11893432d23d26b306473150e2cc9b8dd80346c387a20e8c764c2702c05e534c379b6403ecac275b204f6e49d13924bd49a068c11c0865263a28c9100e1c191e93673d2d0d09c2da5a061c660552c1d818f0ac7a1d9397)
(k 8 12 0x710696435005c4068293bc801d1016ae5c290e252ca0ffc078a82c15032e3283c82939c8f23aacc18792913b88f21a23d0efa27979db900371593280e938d5e48317decaec67c85fd61808b6f21aba24d746a8900bc70918c578a06c9c88cb41c98082b710251c13c4a4c2c5c9c8af1402ca03a96810d84a1c2b2ac064e5c05058195d016ac9cab06d7404154340b832d35794d))))))
(br 138
(br 100
(br 94
(k 7 12 0x26c0f7ad56a35d4d8d82a332ac3a4e0185006645b430f4862d8741f0e808aa03999ec285b495d85b23aa8e919691e354b475720d944d95c8b47f2248bc271f1e838321b0888eb9551d853b)
(br 129
(br 77
(k 7 10 0x5d85a14af3193abbc723234af070545e9e6313d5e632e4da524888e39d8c12f2bcdc9d5db1988116513c326e23b1808162f0a8af5f029665eca27432475f04632470514432c159978380a1928b18be190742c14aec1c3a05513727)
(k 7 13 0x7497cec4e00e770a08a188c2321828463b0170486a21d80463337e4c84e0b5608887d618cc9de0142352338bb58012d1daa8c54402f58223b51232f07f20536c1c0a54a0e0508e39d8c463088140408817c4450cb07ace551231f1540bc8f0aaa760473b85552707c59550119c22620ec2f2396aa88e0a11231d))
(br 114
(k 6 9 0x5cc60d83c1c9e0f83e341f230a40f6d025026d59168228d0858c9f367a3181dc94f0898886369d85b231054443368e969362c8b50c6708c2966150f8f27)
(k 8 12 0x28b39a802351902a9d3b3290c59a8969398eb3110f4b34de385e1b8793892599b80aa8072902a4fa64a88c78da2091451dd104da53592731c36acc68081d273107e475523104462f934c4d108bea1fcd587eba19a08083f59878236516a2882ab8f2711bb03aaa1f108dda5268443c21ad82532119e87cc50f6b136ca3dc4ddd0f1315d663a0f4021e1dc505b230eb28ec2d9196a29481b108083a622703eaa49138cc8c0fe847ee26ee85f01c50fbbaf))))
(br 92
(br 154
(br 135
(k 7 10 0x6aaaa42e5485c3fa084141502d485f7414836e5826505c0b1e1dc92fc4d009b86ec664aa45447b586e2df6aa884151b9443c142eea0386c651041dae42994a5d41a549527d2a6440eaaba352f)
(k 7 14 0x2e0d4bb3a1ac2cd863489220faa7e318d52d1d123863511c7614349d0bc2b8202aeaeb11ea834ba926484eed2e7271c1f02ce99207c683e0f28ba8befd8c23156ea5207aeb29860a83c281a578557475c48d588d6291b26cd4831cae81d2d0d44f5fa54cc370a55ed868660bc297e155625a1a4a8be481a02318cc632fcce6c99179d758f))
(br 94
(k 7 11 0x2aed85a93e2149240f7235b6c0e169dfb65598a5e1f6b195e8a30fed94898ce2f8a22f8a0d863488f84e473dc300263290c9aaac28360db680fdae554a406615556c15544a76c77f99b57411c6554b474550d6ea038eb07462a3acc89e13e14a4abbd039990655db0aa2f8fc283e5507fc76c556b1b8f)
(br 64
(br 172
(k 6 11 0xaf4b95e830f8487a393650a2d1f4b8b823c89722f9a307d5eda0fa0d7fe1046a72afa51b65c546521ee4871a9698a829a079aa4620ba8822d4f344fa891317e9d1f0e8a2d50f5d71)
(k 7 13 0x1383e2e1905c9bea0483e2f8e0b88a20b1875c40ba544e8a9b7a1d592fa2f13a5a23c2b140c4705d381d9d270bc2d62818488e116747c0eceb893b2e2e539f59e1aabc45279d1513a71629b93a95454d8705c720ac18372e0ad792257a2a683a0fe55e178eaa83f90ffc3b06cb04cca1d05714f))
(br 118
(k 6 11 0x41b88fc4741829e383a9c7d5e0eb8883434d8fc5f7b205a9e952ec183e45395799a3181c3b060304c3a0ae34a03ae26e5c83986d9454d)
(br 106
(k 5 9 0x1366d0152749c9f6418c82d1f4183afff640138ec6272793ec394183d2832074d)
(br 76
(k 7 11 0x1c4653c6d1b5c41c1b06c228c95e37ea17da784527d86e1c0a8260c8d0a826bc07874dfee20e506122fb07d90369e31b5c65ceec872da3188cb48207874cb4187c3a2287a7edc41e941143a321b4f08a370e26f64da32a3fc4199d7c67712d08ada6741074d)
(k 7 13 0x6ca5c115346f5c056180bee0c7229a25a2e3b21c625574a44aad34d50e21f72218fae25b2e2ae9444aacb5345596cba7ec1c0e55e07b1dc57ffb26bb549e8d97225564f46a68c897c10e4eac1db0fc3f4fe804c5d76b1b13)))))))
(br 108
(br 94
(k 7 13 0xa3599750ca38502bf5d1ae8d957b71e10cd71e02066865a013f5ee8dc7ae89ec713ed7a11bb409882a89978110cdf63e8c19814011388c7d59063309c143111495b18d0a0cd0c1519c28eb5d1b8f3d027b1d241485552d0b42d55bb23)
(br 88
(k 6 9 0x108ca057b760789a0caf43fe10ddad9382ae987fc9a27a34f740e3dd808bd4086cdfa0dd9872835dca988e539155adb2bb23)
(k 8 14 0x5a4889e1083becd976820140e4e31ab0a27511a0823412d00708ba86c9c751c91d5c381b31118375608c1cc68f41bd0aa478d99fdc312d8727b861951e366719c83359d4727a230737d8ab1becb61c99c827a2307a50460e0d88d97646742a44ca4183cb6230d6751cfb9b4f41d34692099c5b1183af6ec691ac8603a096c9c8f0120cd6393a9e8374a8d944c46523115d)))
(br 88
(br 156
(k 7 15 0x314641902d791a0caf74c1f1960f1971c7590bc06952bea40e87b2d2ac70744d5da5c3e349517c3c090e36bd3111d5e1f1a5961d12e0e190f71230725d20c3ffa657a0f649a47869a88d9d2498ebd2057a1ac63883464041d00a5a720386c7c02a88469d8305c463a18ef45988d44160e2f8c87b8966a91073ac90a839a6bb1b8f27)
(br 164
(k 7 13 0x4ed7824191f05845193320c2d0d552bd0e64a7895c90591a873fcc08c90fe85eaf911bd48169d46a1c9e366215e3144816744f0b37454dc655788386050b47514c90582a6482d6cab29b903f25a0a88c0b01fa2a52820e4e06d535e0d9392a27bd2a44f1a0213e4824ea44190fe81c75452d35)
(br 76
(k 7 14 0x1f7e661a08637228dc41f6b3a81e722fb16dba07d99d722db296674410ceb659b9070b23681104c35907a501d713aaa83f9632904b30604ec75907a501f6d530d040765086ad075ea05645f61ff0e2831c81da406c9c3c620791b2906711dd91bad211b94234332d02bdddf30c506ec51009864316b74c46a72986f72d5b0d)
(br 172
(br 60
(k 7 11 0xe32232dc624470586737fa065caf1982c34314171b2eb256914ad050aee2972f05f2c7470694be92e0d03fea519e5cab0d5b03fe0eec9372eb2568e2b35695c1afa19c3d04568747f607ec99c17126c82d0e0dab2927)
(k 7 11 0x1360e40b5e0eb894e3e083935a1f17c180316c8a242d05a0e39189dd1364b24e818b62457e95b920b32e74154e8182f90696d58a52d2b41b92418a82d049cc32cb644f94e9048306969a84f9036745a41165b25db649f218a0b17c948350417c834b5f46c83f4095fe482c1505a080fd28c175987aac3f2226942b7e5a16625573a4e4198a720d35d7))
(k 7 12 0x2bd7d3ccb06d7a7fb2ba04bcc405f6e2af528353c5d978361df44f69a341a020daf48f57064375e0d8371abd05270e5060d351f42bf4d0e92068187fb2b8741d65c097988068e8171c8fa934d1a320e8d83a0dbd27b9)))))
(br 76
(br 154
(k 5 11 0x9ec70340dc9e500fb4f01f78e1441f60f0ee784e0e4d2d01c54450363c04352c8040f3dc5)
(br 94
(k 4 6 0x7abb1caa23d633747a923968c3e3d8f)
(k 8 15 0x17a873d53cc505838728bec0eda0e4f40b311187203ee418ce7386314e4ea00fb4f1b1c60433ea1aa998a20cf4bf271505839bec3aaa88fbd08d865907830ffe98bd278bec3a8e4d4b2228748c27c18e4f41e94488e994393aa28464198a727a35074d0170e05994ce9e23cc77a33a7e7922374791e65c96e82d079ca29d7d41d3289e8a9a57947062b60d44c30e8da1e462885fd0f7530c229bf43c830bface0f2d3907290660e0386fd7294939ca6201bb)))
(k 8 14 0x314a43d0d0346227bd0bd75069647529272041a7a2b4adc9e509c54bd21ca41a5a0b231d48f1caea83c19b31416b207dd5060d2d350340a888340d27290d77a0d3db90441a26ca21a0441aa2524e08ac85211069e9d60b0545a222489e1c1a463160c720d35d70708c07d70367a3102f903f41c9c3d1140e4f0e0549c450111290f44e01bd003761a354d06baca6f4c9a6a4780e8f9b23c925abb0d53))))))
(br 142
(br 135
(br 92
(k 7 12 0x17e7816ce2482322824491267124467483388464594a725913b265112960fd023aed3098220f3a388494b830140e23227e0f41b25a8a485e15091441e172e0360c6a12c484a96129359d4c53b894e9a1c49a112d0449a7125045051f61344ace12c483f483105c4631f9aa822322095c46131a6b68523a83496a23d00ee263139703)
(br 108
(k 6 9 0xa2af0463c1324c187231a89b836d31853481372f0a33757b6ce49d18cc346014c26e02d7a4ba96a0d1744544f4051b89d8d4d01c0b5e0841b0f13831c60a8be463491cf112b)
(k 8 14 0xe06aea5c0757175940696aec390dae8cb2d4b5316256311a86a064a068c6314d2bc9aae1586ec92f028542b125f6743d071167a9b2e224a41b97408573a1583974094d6500d5ab56344d06c492ccf7238b6471bb00c189bc6a686a3d0d2d1356acaa625c2c710312e16551c40d6c2f0be34161b819886e03ebc6e162984958ae033525130145e178dc2c252e818af204dc7472134bca9089ba898812578dc2cac01889a85796b6cba7225c4c15a8ce5743c11513d41)))
(br 133
(br 108
(k 7 11 0x5e37228185b2f22b096a0f2547c5b3a83cbc2c910454e6a9b4d74b9117da38c20b12c228e07c0cae1785f48c20b06509829783d1f1c8c033080f99178581e5b0bc1e468e2ae9cce2d88d2d5c9c952bc75db2146d1cf4991e906b5069021b252f31)
(br 96
(k 7 9 0xe8d5d8c21ea3e48620f9344eafca1886a9dc8a38760726b086a178dc440cb413b883e4d13ab86e1b938bcc40d0bdc5841f0e84e311a878f51e7406aee74271a8386a4a5985c67713b0b)
(k 7 11 0x352926844110d0e2521aa68344c149d83aba5983da8272681cbb1ace94e670a52ee44d5c0d84913ea91ae87d9d039744c0b0256614b6a38148448c3c60a3c280e4757bab89db28c21d858468e31016258d51f3c0b6702c62478d016475b1180ff7228ce4b2f31184164735139d2343507c8e27453a89ab8ba350a41a3525845296d3b062278916d2c2f35130325)))
(br 137
(br 108
(k 7 12 0x4449a7044972241ad71d1ca629984835a8341f308da39e822b58841e3d03d12055b4719d4e2e80a15ab8d57035aa893381ab54b532708d27572bc67275323402c6909851cac0dc184aa5e98ba81113901b278d06d02061a01da80d93e78370d93c680f9032531)
(k 8 12 0x6cf5d0cf720e23654ce039d570547d9d1f5120f2e0d7642dbb225b244856ce5a1a0f7242b2ea60195c390d884e5428544d4ed4b506844218241b15476507a214722cb96a656ca5c1a1099c545a87a0cce5aa6762992e2a07af41fa2394c243106b3a3b4711c4e15534914c6708ae82a76068215c2a261391c351d8ae78153b158ce4e0fd03713a991cac58a99d89d13318d02127570560e1a8aa982721470904529270848a764e92bca11efd2a9d2d310325))
(br 129
(br 92
(br 153
(k 5 7 0x6a5c611182a0c32baa159c0fba90a962325054ea028741f2af0f)
(k 8 13 0xce14524120543d165c852c425451591114ce5e99d0433a282562ca228464b09259d224ca25b69da470a99d124b07e8ce2519446748312c941f227e32c1e0512b56340f0fc96252e096145a5d07b39729703a2f450492a5a99624504f91ff874970712ce8238dc4fc412339b4236218c0f12110a5ef2e6d510a52e8a5a098241f450954614d52594e8d08a447f212ad4220e133f0a21e128744b8faa44e2452e3fd20f3a19c1c07974880e9111bf2a4fa0bf4d380e7d931503))
(br 85
(k 7 12 0x32f2894242d5101d17974444a0887a28bb7a00c93961b5743d4504328072e20eb838ca412244f9034d01b12bb4ba995abb5d0821e1d03a8a498a81803ad5d8483a0f0b25132d41ad107c5e2203795a20a8302f396506928ca410f3f)
(k 8 13 0x7eaf467175140c250785a08670580ee4672b512060b251304981814bd5e26b60ba8a6c8378102206ba5aa2827284946a99689a5f97e4867451965f1a17a4ce8bfc9096740c4c578dc3397a29c83c5fb18c26e1299cbd44fcc4510e8a209cb14ccb062b9066e8e969952e063bcd6b64a0517b5e6307544161e5880b0f13b501e16450481e5e98812030594a8a08621956a2667069a56c510f3f27)))
(k 6 8 0x5ca5c5d26b28160adf89d4c1d0f83c94352582a44ceb288e159702c2aa6760e862723d0462a3e2382c3b1a8a87a0876918c4e4151f3f)))))
(br 122
(br 135
(br 88
(br 172
(k 7 12 0x5b1e8ae5c9d0245f641826af98cf43ee594af0d83d065cf79722a2b86a5d490495e162fb590d426a5c3cf4b2821e906567e166d54a970315c524695c17de3ac80b01ba8bcacc30e904420d3d01603a53525)
(br 84
(k 7 11 0x1267a2ea9cae895f0493a892b81a0233a65792663a53530c498eabf417c64f44d5280cc47ac986404a5350fe80319372940203638d2ec5b0e83abb2fd8fec61188035b210843e5430cf43fa610b0b5ae29158372f314d8b)
(k 7 11 0x4685c00c68c805948c62c71cba96340aebe3676e415d7a0d6a18cae94158c6ec3da58b03fb1658723060f6441402d7cae99f8d35da960c248674ebcb92cda815c88050435743181904078ac674c410c61f72084cc6b8318c3cb491319581e830d9884148c998c06341943cb45485959061b318b4d)))
(k 7 13 0x512cae8b29608819a9ac894d4e4511b06860929a9080901948110729808a8e0929a840944f6e5761a01983350c124c19a8ac1c49115101c510d11b3a01113d03306af1df06af0708acaea08c2630f4b20e095641b2b0e44a7a0d9b259413488ae875212bd7611694b3f))
(k 8 13 0x91cae825091ca58032d0d2f4462b016bab217566bc4e8a2cb0883d76f4c423018515dcb01c9d5d111284a083a88ae85d590088c62721184622188141e048c4457504324bf5e22d27e1588c1713a2c3f8d3107fda2f86584163043f29908c1f22ba500c98ba310f0820aac8fc1c4d31031ac27158043c2df283c8c148d056335e448058e2bb1c1d16008ac0101a748e34243e8c82c0ec583b1a0d01932513))
(br 118
(br 137
(k 7 12 0x1a5a034ec04418bec9b558ec39591100cbf3e80869f8ba0f836e4155790a3e009bb0a1ae6538bace39855d35d014106c4110c1abc235f41e468fac97496720ab4e02a0e35f6ec2e808c4565b0d3f57)
(k 7 11 0x7e0e83e5f0f1f9cd5c010299cd20f12c02671319d040196857b9034060680968cb5359130961a69079f80a07a980a0218e4c0cee25c408834b406964ec04418bec09808ed34ab2c8ec446118c0434fc593483c4d039ccba39974eab22584f13722615e6a670087a097e7d07846011f3f5755))
(k 7 12 0x90e91612a781c3c4c0d00c850905b9876252bd164f8102406e60188b0115afc98160e26e2144343097e14b20f18d45cc631f402323199233a634c2d9215fa637d00af84a3b6102c57e9846ebe631600d3dc9190587606159f47d1587af8389e281a094a70200c9876258b0ae535f09c0c1c4c0d22c014e93848132c9287ace11c025a1ebe04e125a0d03738f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch698 : ClosedState 0 238 (0x100000000200c000000000000000000000000000, 0x1111101f1200000000000000000000000000000) :=
(br 134
(br 104
(br 142
(k 7 9 0x810681a7a12c34e21606966620843566158f38837150b0301c63aa454cb028383f4038286ddc8b153ea0886efcbccb2a592362b9e6480e4202bb46e461971c973da7d486ba910807c123bf0309)
(k 8 12 0x18c1686e98af0f82c12b316033660959110c6095918c12ee0e13dc41f31d98348b27922399756444244f12c1b160ba12b22202032ee5901d983ee20d354ee3d81964241cec0081c07d5165aa22ba0f98c7a09354b22296ca259179a2782896d51b0af9e4dac8882227a2c0e115f2122c2203a2ccf2c88ef8630727a2c22bf622b8e64b25089aa4b1b3d22cc94f0f69e3605244ba221215cba0d07278094b8b16245eb2842d0d9115c5f095d11038f))
(br 96
(br 142
(k 7 13 0xb70080f0b0480d40dd974f7cc32ca86c050d9e82f1c41a6f2a63aa7344ba8604140d1b0b14302a90d84bb8ea5d0d8f40dd190ce21617436d62109670e24d0a87804a8e08c61e4a5f89a6e0597824440ff4128fb1741face00bc6861501fa9a09013043a3adcbdde81b8bcb4f662068563c17c083714050541a6e388541a5e163248f32876a53c810d84415a9bf0903)
(br 137
(k 7 12 0x2a50206c9c34090941ec61e9e49dcd6e068ae09a928c355bce879d7168d60343023c99476015b834673c8f20901a11b29c09013cb9a780d3d2299c0d0306701d0c0942362c805cc262c033c8061b8bd8af2019e6fe6c3d019e4a167432b88a03005e43464a383bda05084bcbf5f0911)
(br 162
(k 6 11 0x318be3e2a18ef40b3cb8c79a91088a685e844dc1105af318e6bd1089eb7a7310fa18a14f08a2c0dd93429f4e2109024f25baeda4a131adc21bb430d)
(br 167
(k 7 14 0x5b87c126319c3e0931ce8b7310f89e1109d913c3e66b18a9ec30e18c79a13adf8c2cbd024c73a058c4111f272f4ce18c5416f3425a0586e6b2dc9e373a3c824030d85d088a0b27990248b088126f76610858d6ed23dd9cf29718c794f1e49dcc5919cb24e22b7650123cd0a79ee074c4c609193507c121bb1de8151f048b22163113b)
(k 7 13 0x6722988c6f227a2c24731cf1c792841fe9e8b0b08e6a11c32621f0488a1d3085888671f8b0ce3e5704a7815371e71d8c63278b20ede4b27bb3ae88b2e684533988c6f2358481e16188423d6305825a45707b5e311342c12223c8b222e6b765ed)))))
(br 92
(br 80
(br 167
(k 7 11 0xbc77303ecfa6398e64bd36300c0dd3191e4321f04896d3630711e63672cc587303bc82c6719221912fc1de4b25fb0cace05a85674c0b17e0e65093d4d23e0dace3c0c441091e63675f07c62061907c628a06c231e32988e66388b1bc81b85328d9129afac728fd30436511f1cc221ba3094f)
(k 7 11 0x116bc722b1ac4757ad8ae3c652bc63792a4a919cb2be21bf090735421030456411798fa302b8957810dfbcb1839624502a9e0708bcc787800cdc576234c9c9e8a798f3547b229440cb20550a2d4534ce2065194424354b68cc1515f673546a5d0685fb2befce3951179071f))
(br 160
(br 72
(k 7 13 0x8f5782cbd0c91e8a47908168f1500e6abd0be620b0fb9f1a190a630c82c03c4a28c6070ebcb88354521c84d52eb3d99d63908567732ea8411d501c5e6b4619dcc6aee508947450808f8488900a2af447a141fa07ec5fd016723cf122d19dca11d790d)
(k 8 11 0x1b2d52e8bd25a106a0fd92994f6ee2ea84117159ac97ad76a8d5653dae801436c801bd25a1364ca509b26a4a5ebdbb80fd72e80b0488ea9466aa1b5ef48f18c3a0dc7a18020b710bc118f074042685651fa2d83c0d0d764946c9a8343506bc9eddc0f33ae91ebd044ce0f732eacf995e8f1e4a159711cc455896575428633886cc2cdf8a700dfbb8b2254288cbc0717542023e120d68567250dd1))
(br 72
(br 184
(k 6 9 0x144422e8d7cc35770ef0fd889742cd7f20fd88d0ac827dec9dee65d345b342ce2243ee25785e62861787c26f47728cee1f670d)
(k 7 12 0x10e6a88802a298d0c137a08af4340d0d62c1a9ec0e1c0dbd0f2bde306a75599782f5104c3a3c0c447f22f46703870051e07c125e8f03115d00467c74599a3380888c7270121f678b03e2f790585e1223c6e603413aa06b38113386bc8113c812cee6049a811790d2bc35348484e691fbde321c710fde8126a4387c11095d024093c47d9c11790d0307))
(k 7 12 0x2592e7b25bb885735097496ce44824a350946ba22b204de80fc2b38691e037b40d2f1923e2c0482ab31f2f478880d890222a3e0907044962532a5cf70e03465162ccbd1e223b83e1c3510f0a1a0892e0f8747a5e991e3c8ca1c8f115df300487cdcc2652f0363c44654b9ee1c06c49e47b07c542fc51107d103))))
(br 80
(k 7 12 0x16f644a0487dac1fa3455b81fa335e081fd951c28ce28c847a0268d76ce5a3641de442b5aed65a467088a107908868567971148908908d6bb03e87b2ce5a03f40fa183d9c940d9e9b2bb1284346be278451453a7a2c2f518884ac80de99380a2d4f05fc617e6888695f87d9c43108883e36518783bcc7812db84a22b20283c43117965)
(br 160
(k 8 11 0x1dcd25d9a24a5999364672514e1147eacc78121f165a4d12ccc867253650ab31f9a1cbaed95926494d9770ce4ba20e03cf343a123c86ee21cb8118f28cee861b2874203d1e1fd11f3590241e68cc807d87f475acaf4ce8fd68a192809aa255d9aab20d90ddcbb1aa36437704497459412b885435c284834146ce11098569095943c914c90985024863c1887d14010b07c245f88a540af20f3c7320487c1c1f2f02c121f01df0c407228230a1263bd432d)
(br 72
(br 192
(k 7 11 0x310d38e0ce86c21526e99666907af0f21623f1d9217caa0cc463b38f93816cd0c43f2a004c4121f678b0c43e0fde86e2f1a4863e1623e84cf355997a59690903fa21e884e2fcf03d7e2f4d7911)
(br 176
(k 6 11 0x329a1712218341920c9fb4c7508648327112b743952f016192f88809880543135a44d99af31cca13844bc110137cb35f071f0f411458f)
(br 200
(k 7 12 0x3109c33122fa2c2431578245f9bb190671598ce794d31d1612d20582597b4092bcbf0e8487e641165cd2bcc61ea8c24791f0714408a68d212b61477e0f0ea19097e052f8243f660216709bf042ce591d1e87d2c0408a280ef20890a0e8b098f)
(k 7 10 0x5110d18a8674b7118c23990863c35a58230ad21228886cc0b04a3c2f0787c5fe19f44efb2048ef8e33884dd1204ded18096707d1ef2bd07c1e8302bbb5a18cf005dd2ca307f44ee861a19cf23cb4997b4653ce6912113c8d204a1b39787933a7e4cf0255e3fd47d80a833397ec21914624e0fd014d))))
(k 7 10 0xb270898c32058bda42282d2cc702c478cc7cd9912d9a114beb2231e5b8c607c321887cdd0ce2b3591101004ca00b381625b34640b65c718edd7a365dd7a670710b32691ddb203dc801a1794310cce3bcba58ee7965d3d1)))))))
(br 130
(br 96
(k 8 13 0x3182de4660ba720d02c94c4664ca0e4c0d8a24a621888cccbeb41399802ad93438280b790735a012b4bc3906cc9890602a0eb4a523ccc988e11c1a5ccc374c87d5d3901a6e05dd1a80d051c91c3a4856b891d2e62239947123ccc986e11884634a1083c9c8e660fd1e1cac0cce4fcf2199083f54b59844207d9592e0d06d027201929892e0d82b9b210d04256ebba03524f26a24e0c59bc8ef393f11598f)
(br 100
(k 8 11 0x1c52e06a49880d4979194020082932920299483992b930bc0d4912f363e8695998ca0b80b17110bc2e9a5a0392c1785e942f0ba6844b5c45ca582e332d0d04c0b034d81c0c9882c1301b29783d1a968c30fe898b936130bc1e06664b124d9366c898332d218334406198990b372e1f83f0fe9692e07f51c4c1530c5a1fd057440ca31786a2b0f11c227b364a12c0c85d101fe892483fa773e9684a3b9f4923d2d9b0d8f)
(br 94
(k 7 10 0x8724c2f00988052d0980fd03870468e66920193da2130a32f5b0bd47320c9e96c4831690c66438d34b4264f8711cccac168190cd600f1c31a90cc1c7d0ee5a06964e018b42ee88b5f4444086cc41b3d01422335b478f)
(br 89
(k 8 13 0x176252ea789319a3c7fa3283ec32a3c47bc115d1a4668fbb0371e778192e88ce0282b8125b38b131119286223334723c2b8723e2489249880e3bc0d2c32664e0145e18af8965d7d8f09c626a80fb4b7d891103da3779128718f2a597534b415b4926179880a2b87478b6bb33472251e05064cc9c32c981e1b3101f6d961c3a6898332487f62793e4c431499e892332324c4752894653488c484e1b3bc463cef33599b)
(k 7 9 0x9b69338863c1e8ae4c2b3324c0a03cb4239b89117501e18cc86256d22582e875167710140baf8b2230519cbc4d239ec4849a3b28c3078991e1c210843cccac671086cb10f4564200cbe622b1b478f25)))))
(br 138
(br 100
(br 137
(k 6 9 0x19c6707cde98449b2141b9b11bb26c218ee6e740ef440c3b1309c0e089dcdc280f591d8acb80e1e8c4b485218082d436d83611853b0d)
(k 7 10 0x482184a65ad775e1190c0184814ee5c014c8128900d24ec342cc2862230dcbea7014300462236900207bf00c742f88979d82f0ba683417179d8260203414ce01b4d2e1e0f12e20d936460b8bc6b01434c833b589817c706c1e6c06c2819d8cd08978cd35171366a230708de9638b80d2d099a20f9b073b05e15318dcb4051301711f))
(br 92
(br 154
(k 6 11 0x2f00f464297874241d3182a0e3e1781417038bc2714976d8c151b6d7410dfb6c2e51b6e6dd4db0d372841b320484f8a2f1b8f)
(br 94
(k 7 12 0x36d0a23d0e36675d24c0e233a974072ec2e88db15629721ac2f1f5df30895edc8397746140c4335a1447aef990ba29e2561c9e2e76c1c491903e8f6b42c9af44c174791f1a4795a8f854f067d91ac3f70a6d9aee41e6c0fd93cba449aa920e3c5d4460b88a3e2ff051e2139313ee84132e833ea87278928f24c7c1d9c27daf4af9308c3e0e19832d)
(br 114
(k 6 10 0x3a86f5405a090a478a8180b41365ab360e0294e129eba2782e0b23d0605338a8389e32066142b261b13)
(br 164
(k 6 10 0x227264983693138d05d508e91504830d83e1e1090cd638ecae47f42277a1257479ae819265a168cebac350a098a50de907261b1387)
(br 54
(k 7 10 0x5698e0ff5d072bce30e21c7f220cd41c439060efaba5a0dcd90e38a0c1c83190141f83a360e4c1f57a1c23c7c68d81f46cd8078357848bec8f239263eaf03e1e0c82b880504c38120e1917d4e0793835ff8988f11e36728e0498c27da4c091b8f830192f8307415c405af4f)
(k 7 11 0x1682107360e6a0e20a830e23e3449a25c55e1ae4e0c931f07130371e23d1ce55e710bd1f069e26f1c3383e06ba6599c4c1c05871c55e9e098273609c386acd9a87156a0a6d741f219061207d65c44c1c132b40ef40903a2f0944815c441aea86b53c5f61ff))))))
(br 108
(k 7 14 0x1f5b2186239b689bedb3a60f506ec41bd1ec1ca4a3d743399534b4d326a0c391e19d748fa107f85d1cc7e988333ae88343769e048ca0a1f284431c87236ba1957543371e224c90a5a2ed0d0a0445b07d17d1dd3c21b6c37ba822d8e43d852d8f0d1249a0534863320f846821e21d6f14270f8b7060d8f13)
(br 137
(k 7 11 0xa10e49c13ba80f061ff1d450ac8d4e45d098d60f4c931381c2750a7a1eec1597126866ebab6c3d030ea6a0a189d67a361a014df5f1789d93ca2f8d4b259939680e2f0dc9f1466f9836b3277b0091baed180dcf27035ae5da10111)
(k 7 13 0x487d0e991242f0b8f96823092642e3e2a0e4240d491d5760d1f0121c03b4a1c5404f350fe62701d0e92f603cd4b207918583e099641f10c24d68c028bcfa220d26d085e4e18e5e6a0d038622387492d710496935012d265591941106b49ee282737d9061ff0f6ec3d0a83fca1185cb88e274ba79a64dbd0f42f3125c8e1c1e88d8cd303a48a32886cf44931bb0dad)))))
(br 142
(br 137
(br 96
(k 6 9 0x496119dac422482206620450c810f0136a0d1b124ceebba0884a1207a49a8920540c84120186d147e7636cba226199c3c0d1b3d)
(br 104
(k 7 13 0x1c816041a1d8180a054267606420298407c9382203e480c4ec606f3c0a8e5986cbc39029584a0f05f74033b37b10c41b078e40f052b1bb2210843bbda1b988084bdb429424b0f3b3f0f62106e787b750ae14420987e187e81069b82b17e187e6e367a0f4770a39549162f018b876391920236d65d8c135252109)
(k 8 12 0x86210d84c211746c27066984456169880896a5822ba07fc4d6ce4033b49c67a78095e30a39585a1327822470331250043d1384fa2060039eba774f0c47a16efc5e491e809691201130d3cc0d4bbb924ce069f80d3d58915f434d9c34673e9287a2104c19623f048896823e99ca0c25a39287e7b168890a638acb84a12a5f45e649844b4340caf418672d0d02444448440c47088492a783f0fd1ce55e33804010ff91bb30649868ce0501b0a150397133b)))
(br 135
(br 96
(k 6 10 0xf40e8f4dc725e0ec7a2f3915eb5069e8ce766e920e2927657834f414388426e6a129d8486e3483ebc3718814696154a686605272b)
(br 104
(k 7 11 0x3f370de0c7a09cc2b61840c7a720182cde2456858b665099f8ae7a5e0842d6200cec65273f15c1a7a0a034f403d68586b07899f958e23f0fdac5b288e43d2d879af240d00cfc840280cd6961b6109c5e37314904c15178d82a1db5e485e151b85a0e4242944362886dacbb21a906a062f1709)
(k 8 13 0x15c6248982d61c98968249b9889c7a060ac4e0ff0ac31892522434033d8b63d4b09c63129a26224920906dc972d631658f6d9128bd25f37d36409110ceba9a0d0943d24af47f20713575f4c11a8b975f719d744933d08374cb4029c507a60488847d969ed34b9168680944e980a89048fe4051ee241c940caf19e0cb97100306af112012d5cb887fcaf0060ce3b23392d34930d133b)))
(br 129
(br 96
(k 6 10 0x51f82c079c8ce5e33862bf19f1d2a1e6e188ee64351d9e20b409448c15241a94225e92309)
(br 104
(k 7 9 0x4e0c5880c166f120fc0c830b2f0c2cf3f04c0c0f0b0502b062f1c839a141851c70f371ac351db08a21e0bd448c1524011d9ad520ffe2a12d7827b632d425aa2075e24a12819520705c12309)
(k 8 13 0x34834b42f4f20c0a26269060f4905cbc0a4e248bcc403cbc12d2460182c5105c18062f52627069a4a813019ca388e959909e4a6702c0cdc0ba280c165f12418dc937d20c83339f4dcb419cbd455e1c99c553263afcc230ac4167d9537130548fb488fc39338c26e5a0acb81a4851bd5885a151f8183a1602d62512d492c4161183fdd7a4b130505a250336d7fde0ce2752d63d942cb08968d6304bd3c77032523093b)))
(k 5 7 0x2fc7a7e0672d393f0e505241048fb441a909))))
(br 122
(br 137
(k 7 12 0xe8e535008c4e4311b0904f08ac9c86ec435089081b174981a0e4f09eba1b9e88d6a80cb42e9c9d566c43321113b07a09350dccf6a8bab2121bb540daee7964f406228212ad4272d52c1c9e409a41da79646c128dd081beb21a58826928db618999c809011e8729b311b5d113f)
(k 8 13 0x24a0de8227e0ac51113b2083b113f930720db504aba3508a0817bb58c3a07113b0901d163497642220374c0d07164a7028c7e6fa1f9666c051786e125a318c23731fa85fa6048381889d832318641ba609cb2960c9ac6810dc868b2962d964594b084d55c1c05825443b0eee6c44d210ec627e3a8426a3ace43b420ea583a049caeac88da82726de80524e989cd4391e8666e18d643a30c183359370dc667b4e05069a90b838665d059b84865332f1141c5))
(k 7 13 0x5dc42b104bc41330be2800b980e11399db881a038980e03ce80f0a5a817d36381c4c05ce3c0241a5a7605c0e0173005af1392a9e02089785c304953c02824b6bc1cedc4069346613844bc3f095c4130d073bc5bd89))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch748 : ClosedState 0 238 (0x200c000000000000000000000000000, 0x11111101f1200000000000000000000000000000) :=
(br 160
(br 100
(br 134
(br 102
(br 138
(k 6 11 0x2318c16448431dd1b182e543c0ec28ec991791aa8dd5d20888860a817da2f230505eba075460f5d449486b77078bf4477411b)
(k 7 13 0x31823498a8134ae2017cec68fa2b09920aa230949f18a81f9718e34411144ce86b1185eaa12630f64d120fd4700fdd90aa46252d312edaa2c93e4688d88f94178888e838d150f4110903fd2cd76a3d56155ccf1bf763b8d1e60d949bec418d35c5222b25dbb808294249a5dabae89b593ba088d577dcd055c68d2355fb4088495c5dae904df7d8d010b))
(br 162
(k 8 12 0x3cc71295908c1a5a20545040776976858131928208a5646c0351de4b32bac8670d2d8516681c1084b457408792c78464bc28b3660ea15c408acabb48b32268daeb579ac87fda8c24e2b306969d81ff33c904795d105dc77759de21a328c3c9508912ce4287f9ac837448e8cebd8f01e4f91ba258c94058780b0fbe8c61f8b44b3867930dc2c671fcd0325f899502c09898319cba411640b07f7d9c8fbd7d112d43)
(br 137
(k 7 12 0x11449e31a8e3111c2a9d411b3924998c0724f8d1e14071dce86334d8e8d7188f68376308ce85f03889552a8e5a1541ec693157909421ec904b23392ce8431283c5f207151644a5d9644a1fb8557)
(k 8 11 0x7d12410128f2e08815e4f50621f4531ce88e831519c1e1f855701f04a38c40f2e0741e4f94e812892d0dc8a1d025270a4e85421c9632f793b02c6305cb90463790750aae06e8e619718de40f98e155cbc11c24c96379085774dec81f85595707691120fd22564291691a14b459c9694595288abb2cf1a09260b31912930597ec7da228dcc9632f1125a0ef211fa0759164cebb255799))))
(br 138
(br 137
(k 6 9 0x429e8c4f5270df2cf010c4023b0b42a8e9d8ab074087404628e55a6c892bc290a76085b7360cc1c3b0a5a00a5a765b43270d)
(k 8 11 0x6612178cd241b8b8cc31aa992625e0cdac6e27050ec3b170b4cc24330b82e4d2f899708d0a08c0212054308c03322142f6b0cc8c2512798b524ec341d9e8cd321943bda268380624010907a271d83bb4660b5e2f97e5f0717ca9232f0232d328ecbc64fa9d22a3bd4839eaab23a9c040c0ec8cbc1499179332a0241c02289785e479903002288b9b96657d391d7c479916736a725664bc3c991681cca3b058971))
(k 7 11 0x1a533c60f8380404b4805c4112178c1f1f4441c25018f05b060d01c1a8f51c625a1387c04d0a3809284a129980eae0680aa8760729c05c42f2b8512d3303e2fb319c2137172b824040385c022f551a4862f09719789)))
(br 108
(br 138
(br 137
(k 8 12 0x3de7a6c5b4d8153220884ddf43b0cc844333886042d8c48286ba1490429211d898315d0c74c93a50ef645d0c47736220d6770adb4d83ca46e0c1dd47ba4e0d637ab3eee8090a19a186cf409ccc22868107ddd5d408d98886291f44c198441fe088cc1c0a5ab61de5a5b431465a2906db6146bdb3b0d1265719c18420dafa38ca22028fa0e17ab938118103c33ad179263308be948086eb319ad84a8889ccc366206b856d8d9483489133b39)
(br 122
(k 7 10 0x66318261946e529a0293999c8c601732372f87ca872411d81ffb29048c15c4a106e462133024295f1b02ff2db59421b0cb43c650ad9185b132105af0b6a109872448986ca5941ac1e26522498c8d0431d0956263e9b4825276046660b132183)
(k 7 12 0x1d838ca118843ba7632f194633b01565110dd8cf4141341826850d8918c06ddc232f1e869463d044ce1b2f39090f462270cc6272178cc4526dc3b328766519444c65e318c402c1c321f2a76863325f17888ca039dc1a49060eca43e24650040e7617c040e5497ca9232f11090830e9904c72769ac3ff2365124c6508a5946b133b0571)))
(br 130
(br 141
(k 7 12 0x23c491a424653495b88be00d380ff0ee864b9a08ea4365e2d44a371e06c962407d4a0436568e1c88f17a183c941c998865e1cc780693520ca4a12324e19a12194947257524c872ca324ca1cca369a056ca99ed0bf27090e4accc1cfbb744da186c334a9ce4c78122b0111)
(br 147
(k 7 11 0x13afa119580e023e8ac7d0da519e5e3b48552561c9d59207f81df4445f84a3c8f7d1da42a92b47089113fd839a905f62cf180c44891907f821c132846868f15833124a01af4320a068e56a10959371e4e80ff03890727)
(k 7 12 0xa7084dc7a40be8ca219940c414c994178880e06d2e2328235a138b8585e34b056c2197a648c431c8842f4c919391e992b1940d433486cf51c552d46ccf5a888ca3ba19280848028410f2bb50b02427057107a230386c241b0e42f0792d495a3c38c2078945a8ae044c116926435c41088e6c210c8443c2b1b3385e0c9391e7a2b254789)))
(br 142
(br 129
(br 162
(k 5 7 0x11efc17239b85512c497992552ac1112978076a46121788bbe2a9520703371f)
(k 8 13 0x18524478905cbc12098286e8324cbcdd329a415c1090f826c104594143716c725e34848826505c7112267b068720f692080a1f04b2f4919126511482f64984a0e44a9ca5b4ad1044412a2bb41147899d1eced8907e81f04aaa0c0f814a43cd536d08da1852a8f124a4a8545e23220f8154e48d68ca2212c481f56a9d1252da067612513322f154d63056ca260f59184882030527106af49132925e1f31))
(br 137
(k 7 14 0x1841c808f8c215af0344a392701fe0187f4255ae790a39108361e522a8856c5e8441fe349330a211c83ca41103ad938367a109581ac6c7feaf07c295507db06c293683c2807f88a3ff1b2d4520e3d88879421ae24da364a768e3b43fa0a83fc5dcf1dc26ab3d01e820986eaccd5a80ea90feae93ab81fe94e06cf953048a1c8d978221f2b07fa4c8196a09c5e811b25cf4731)
(k 7 11 0x2fce4394904e46121c872863e238bc991b813312297c483293ab84a0709c8c236508c4c17f58f6151c24270582823ba9d802361486c8c3ad32ea53879d81ea74c91a28010f1d8981da38d9d26645851f55)))
(k 8 12 0x22a15824a0f3b3484269044011f305b6e276aa09ccc110f8764e620c495c60d8364a768e20434199381ff4725018f0243e0104491449382506bb8113959018f571a476410ec2341931a4722d91d783bd511c61e3488040652078140627121482f8d94a3962148d8363903d0d741b07806c21c8ec291b5f284851c441300d94e7a3abc1caf88be97a2e8880852692e80ebd130e4299b1b27578fad))))
(br 104
(br 134
(br 92
(k 7 12 0x1aa02416ca0fd18455588251c620be30548923d8c0d1f04a380e1f04b88c68f3105ce88d04c7d281a068f824048385d092f0261c0d8f47024c449e49133a1521e15c40a8261c2c0c3b8da06522c81edaba38836db422c4ee516d0d01)
(k 7 11 0x1dc04004b574094083c04d0e092818f62c8b5ae0e1ec0c023d8346aaeee0180481b6904b20200db4b2aeba085028e57084b42b9a97431810f258f011392d3da6c01c089fb40db92836ee03c8cb736b5474235b55c36ab8da011f4515c2c6af8a8cd577091b5d65))
(br 130
(k 8 13 0x23c0e5761e5c11858046208ddcba001772309c1079984904ae89200704241e1c072a86201098f4135492478930e97024048747866921ff07268491240e1d1e066468151068747212ba02674090cc1352190cc0906c3838191e118480bb96835674248c2609a686209c7835808c46c3ff96c4719f89184ae8448c89802311b776500309c4846188b8625e018321b133b8084b285608f0424cc0b1dc02123045a12070e1dc268e318f25)
(k 8 14 0x9b28edc42505a0e66650069d133b5500a0309578074e8480e240316444098386aee16425755e3eb40944c0c7b3290405150540d241f08c1e0a162888d962b8283b008ee1323c12501c03969d823c12503090264a3b17413251aa5a772e03de3489ba48160a1991c25040aa487c24c8b8cdce3a702c144709650f65a7725d7444c280911449690405973d9d912118ec24940c138482a0aaeaa1224a121e80e4e0601988370305c4212020241c25cf578f87)))
(br 134
(br 92
(k 7 11 0xbd1c09011f0212f933047d84078590e56012070e0d9781243011f4517fda2f4333a0abc9782a09016303e3100c24f25e2f6746d3d81c385d4304808e833816f2ea520040f6d4529c02ee593c9467507b3aeb2822338f82147229e6fc79109150c9315006110dd1836ee1d098f)
(br 164
(k 6 10 0x221b09498aec631b487919cf22f9d7284ee338475f8c45498241d0b2be68ee792d9929c22673c85fd3b805e68625e36ce795d6507b773388f7bc6338ce233a19d2e8e0fd87)
(br 84
(k 7 10 0x15e75b20a87ec9d0aeb83ab70243e37304f58c040f15f04150fd88e312beb8018f6057a86031e01de30b0fd82267d7012815d50834066451e097a030ff8674360806bd0fd1005f44e80c028638a043c238042705de1c7706ca3079de06dc57048d90587ed2e67812903ccebb5d65)
(br 76
(k 8 13 0x4c8af1e229e4635bb480b6d045ed4a0eabcc822a5154ceae3d855e63f5c5292607320440cf31e5a11bc546bb07f47933be8291d06e8c6d17f43d779e1262a51aedb21236aed5c6c930d83d0ddc8f01fa032bfa8ce119d9b6503f7e32ab8930fa06341a151955ea44504a046369146771b6521a382a0eeca36134e10d037e498a8155557067a751c4e62519b6eed636131e0217f44e804259c0499e74150480bb8da048f601f50fe8a2a30e87fc6702d26da7b770387)
(k 7 11 0xc62dd1c04635bb48da5bac99e646799ca4b7594db28cebd8705412574dc78ae5bb4845e32bcc88e033c95e3c470a80e1cca5081aa1bb026dcca0238caf322bb4806e32bc797a5d868176e21d0809973c2bcca3cb73496f323dade3f5c994796816630f8bd0da1a3c24ae02650741dcd1c42a6e388f8ac1b09879d77)))))
(br 130
(br 84
(k 6 8 0x668708c11a3c38771b1c9d69b23650877723294169d3111c4223bb80a18480f27008562a97cc10901470060911012029d47318f)
(br 172
(k 7 10 0x922b3304e922395c3801112cc2a108699c78663386d1c0d958d4521dccc8e0c2b2c9544ebb8a77717da948dc449125642326d749c5601112ec11d596b5cba009c4010cc8d1c1d65a66432327770d09)
(k 7 12 0xcc22726287046590ff823a2068473c24471d4463c2b274240902de8640053a122b4786a384ea48161c91018ad239d097101666a751c0212006f43511d4864ce0ddc1c8b438d291cacc4810c92eca07fcb411a944e6647ad0e52e021206a0c008da3c792e0ad1c49714bd480915a38dc3856938ac021219802122b310ac62018f115d)))
(br 138
(br 164
(k 7 10 0x19a283a058cc1ccb066585f42438760e2f0b8f6c933450905c12438cc7b2a724bcc433328730e465090e171995574f487022e25a6a02b0e6708ae8d408968222a0ba13b4915c648db2c0b26064b43b1e842fa1b938a9eccc83198463d050bad)
(br 92
(k 7 11 0x5dad18c160a8f1ec020b00b5e7107f87fc388288a1d0919683d51aa85249302527060386d26731f4a12639178f00b263320d5e396305d69067157849482b4b4160a092908a43a4b688a02f1d241f60282417fa4eaaecb803b882824179aa0ee292168f736098f11)
(br 172
(k 8 13 0x31a4c66318c64185d3d68568be52e33233e8d452c998c220b199e8664e0a1e8e283088345f205c046a3d27f87a01a3198710ff9dd4e08e78520d33eeeb49c24af058243887fcba11590e506a5136bb2e2e8885ad73b86918d70d2952e115d83574f4a51dc34226a9214633011a89c0089cfa523539470f40235024ae530606cf4833520c66020d8cc9c343ebd8cf273ee49a20fe8bb9e7d01118f)
(br 76
(k 8 13 0x198714904c385ee5650080de53d81a031e20c8c41f2e48a76323bd82c035a01ff1ea711e5a0ac3a48920748c4e0a0ed3d691e4908a1209d9633ad43a4a3c3feaf91251e65024930e1248c7a0493d6805dc0561d24a725d760d05ad29c0a398f7df50243334a4849332d0220a09650090641e98a47ba49965c3d00dd81d3294a5c2700dd837d6b41caed1c298300434c9719945a01118fcf)
(k 6 8 0x20ef43febb0251e08e0ce2afad291141196ab5251e1a1a8ad0504d791e090a6b60c0504b881996804248756a49021b8f0df5)))))
(br 142
(br 137
(k 7 10 0x129a8f476138195e11068084e2a0f6bc2f03a744404ce81215072757254952725444c4a73382409005547b034040d74d119c061ff0ce0ff779d003a23380206550ff8ae1504835dc1c3b808ac6235252f4aa05d5aea569c8940c25093b47)
(k 8 12 0x725381ab3371f08c421200601b3069b877322cc0451dd1e89a76ce0ec7ace1dcc8463d25cecdd240a138650393ab87a27074ed1c13df88e5e070461d47109b8084aa8160dd5453a38066e8a4a86a3b370b1f00c160a4cabc390ee66541dcc8a872a72f12a74b24541c155e82aa2760a038d46c835dc9a462f67406766e922a8a46a089a20e5d26894a112bb918248ac880ea908ce95211033b0971))
(k 6 9 0x16af0060e9d09042765d19e0204b3cfb3a8f1e048048089ddc11078f01c33038055447528441f06bb8024a1386b4a11078fbd57))))))))
(br 164
(br 104
(br 142
(br 133
(k 7 12 0x88f6354905c1738f6854c2310c482663d96e4b3d8bec4b07ea39f81702b7f14491b988543709c7a0e660f65441c747015865c172483e49710dcc449308826e66104ff230d49eaab1a9071d1c0c1f12c7685426147fa09dec7413ba54e3e13aa42a120e6157)
(br 129
(k 7 10 0x1020fe383f529301e7244978c6178308ca20a055bea23e7e284e40a018fd88548a877a400cbd456cb10030603513703ce524411d8c7920195ea40ae08bc7c410fd1c029ff680a4724fb596025707fedb2894225c1032309)
(br 130
(k 7 9 0x12491889209479700a2b17d857da0e4acc41183e5da0f0278d1cfc0b98cb44a9718cc4850dc23092d0a8fd1c0c6300e0ccf0b5631a3f2b02b5b1b8e4b524210250d918851f2405036ba06468cb1bedf5170901)
(k 7 11 0x728d2b0c45615c68ae17318ca632bdf3f14e56608292e169040634970095f3cf4e9042763125c82013d18463e26e12cf4767204e5c3d28884047eb6927689c0a24bbf24421595ea46ff1892022e1272804211d03a226e0cc15843d630c4c20246c9607cef8265d1d4903))))
(br 130
(k 8 11 0x2c09ca85ec606493117c163a4ac0a0649930e4e96b01f203e423debe3b8fc4a4608988483f0180292621fc48126d988310480b68ee5a3b84c9451098023604a4c62727e962e008250e4fc064c02c0c94239c814fe240304a16020bdbaa20f108e4367e635a0163d2280c98390d959882318f685c5e0e8e45f1885c6c9130d75564602120f6343d05819dc0652ca4367e028161b4999633da058c4bccb17138965)
(k 6 12 0x3159403aa9d898553b730d40302898394b0e46e0513891743f0fd2c260e0380ca89b80e195b2845272051306c48a71b8580c920095ec4425092c395d3f11c5ad)))
(br 100
(br 134
(br 96
(k 6 8 0x3085844c6690248a0d859e664775da9c2204c68ae4685845e59428cc9a4571e44421630f18c630f4301)
(k 8 11 0x89994b82217a5ab86397234371101e96c64a022591a4aca10ad208ccbc80267251dcf2ca5206305a1cb876f26c96e164a5e2241fa770c47a450499a171a07bcb2cd81131a240ba599224890702d12308c58cbe5c1a51cc607859e80b3192845159403c45c624e34cfa722045a7e6675d234338f6364c6725e358c1124e342df4212a99c0f120249a24d362a4c2c2f01c5e6a5d11792d))
(br 138
(br 149
(k 7 11 0x882d35990d422274a80b1a66228221269b386b325e2741fc8a4899b09c288a5a7600e145a6a2e23acd4e23acd4e1fd248ba6d264ca524110db67af1968356b1345010baab36f18231e8da77c63f9b0ec02351308c6a014107635bf0f46b35952d07)
(k 7 13 0xd2650b8cc578d99c178051c0c1e89c46ca4689c04ab1e838283b0d171985ad31940c6a4d80eac655da08884831410046699af245ea41972643310c04b4761a920cc0e011300f13292d01e5c2e40cec5a1a09cbc138188e264a87fa2a9be98082f0fe85e168e9b8b8b9134d802052d077189))
(k 8 15 0x353e806641f69551a714030940433570ec02e2019a47601c50045c89b48ec5980846665a11847130119c2676e2098cc05fd5b2d13692e4b6778b2f1208404973286df5558d40c155a71a3f0d5dc925a130270ba7e5b40d12ae8d425ab0301090062e4ba4822128188d950884a0656490131264ca1b44a258fe4520602895065a418944c064c0dd32e20d2f1a44616869f80596ce86a06294b4a51317250170626e347e07898162f03256589b7)))
(br 130
(br 146
(k 7 13 0x343d18a590e4a060b6ea38b947a23189ca580e4a10cbd0e1702c1d321a5a0956c2f02c1c8c63362540a1109cc606ca1b108724385d32eace00e1d321a520141ee23148e310f0d84e3d053936451078cab60fb00fb5b18e192986870d13)
(k 7 12 0x8809cc8685a9b099ca49c60301ba117348881a469c81e4a025662264c4461c81404ad329e826390bab4ca11cc95c988e1684c060a2e8ce5a0da2c4d240699c253396f188e0dae8995c38014b06e64ca0962267392c4ca4a1544ada1a1cae96808b4b8894250d9ccd9163499436ba26017c9782f957c80c88020b4344adbea19ce4994385e49010d5d0309))
(br 138
(br 88
(br 172
(k 7 11 0x6183e0919dd89c036aee41fb154bf2b93807dc55198aa330fddd8ad07ae9f4013ec4e1ad976d9231577203e2557b2156270cecbb03427f79109d04330fbe807ecb0d4e6fb09c03ee0d8929)
(k 7 12 0x15a0c85f7c9924eb5f46916c170f816446f5a4e09c2c3e332445d267613a55264a85f26e0bbd43fa020f82d262a85f7c930fbe8650b0f8362e4e24cbc2e4a85d275a620495e551f06e4c074c0520c2ce9668bc023e0c99862890ec7c5c41988ec19a0c0a1fd01938d0d62d6c81b499d8c6e6ac011192662ba118121f294187))
(k 7 12 0x574d95a9919949772226e241617199bde8ca0f82e6e652a526925a34c1ccaa4d7525061c0b8be445d244fa52ca2eefc3b32e29b87dd30627d2d20aea4888762d88c7aba11af4010e5767a235d06a083b0d08cf73d5d2d0cc65348be40f825a41b6537d81f6906eb7dc1a3683d4711c7da6ba60a0c380f8f41fc6d35d0f5a722139540a4c8fbe80fbb41112907))
(br 142
(br 129
(k 8 12 0x3b4620fbdab4ce04844df1f9d0081f6907d9f8c0a4e5944b08a02315d6707c12d214a84ecb425975a4b950bdc1de15729712ab3b0ecd255d08ce694b1a403ec04b631675d2d2240f83c8db43098d2cbad2309159c0fb6837391d88e2594a40c1f02ab41f5588e2718c5a59165d7b11c0a231d89c953104e52bd4981c483e5d3b48e4981c49caddab011302975509d8c475d083e050f2341)
(br 133
(k 6 11 0x1e3d4281cc2450315d112387aae228fe983e089b914c20f822893730914a40c232ac050a23839848a5a0468a3e8203dec1891caf16ab4b07cba4107eac04451880c45018913)
(k 7 13 0x24833233d047521204d0c7c07e41cc20ab282b31b6808efb098ccaba3298e2f4c61319246318c5f61fd18431653b4620899f4d278cb41889c4405612f5a66996a48169c9eb18182b610ac1c391e8ad8c3d1da4a0956a7175560a4e506b42f1e8563b1e8c62c6372d5a58b60f7b3940a638913c5)))
(k 7 11 0x663e90405541781da714052961a21035a4148580429033b550fa031541e2676697100e2f3bc5891a43b20c98d241af022524989c4831948b52c1c83fbca23294b165a2606c72410707a27189c89ab8c63734c65e329084725a1b98c0c1cae80e37294111c5ad))))))
(br 168
(br 108
(br 142
(br 129
(br 161
(k 6 11 0x2482f620376d6624ac6fc042da64d632927add409b5a88e4290f3b18299756d944510f271822614a084bd35a9e24a0998ca4ec16e0855944b0d23)
(br 149
(k 7 11 0x1d505124483f4ca14b681531eda542f4ac993a9361e90ea2a4512a61759902f266151df0254e48a9c613fd892631ff83b2906ad41c0f25e90548a51df23132720f0dc8c3717a8988dfe903fa5e17b7d3217d98b329039bce83933879a4a999bf0344ab506edf6329a701)
(k 8 13 0x1a4821b9d826310170a0585dd41e0885d44ec63230a2460b0b846b4bc4702cc64783046c60b239b8164799025612a8221e7611f7dd246310344ab5012f8911c2a18c2ea21583144115a835d2b61d9041b4e099c8a2ce5e2f77c5a8348c63021d88c1cdc69004621a3b2081a2732921528e0b24844ecbf2724cdbc92a8084e31ed496a76301b520683a4d241ffb6d42250b1a4295a897051cbf17524a92f112309)))
(br 135
(k 7 11 0x90f414a7259ed22921042c92078f462c66e0580ae9c78b848ab41c6e133b05063ca1d8c74d260c2f0b98449092a26e62092ea297b0251249913b05e4951199a641319b9e888222fc0737118905c67838dc4424150e41237df03a4842149c8940bb7545b61b0d0cc2a549b81fd3186f125fbb50527)
(br 130
(k 7 13 0x5849310cc92026e02c251203a48460a4e0bc0ba608414a4d307fa19c3fa5a1090734a4e4cd538bf01138f407230909c7a0a174043448cb532da921888e24341184ab43111c4928922f224926e178f69c3d2d82f2d6091848b63d0cd820f2305b547)
(br 133
(k 7 13 0x11a38220f69d1e3c2704e6e1e9788c482213ab83d9d638023d11d3a38484e53a38287506ee83311dbe2f1bce8da14a40fcafd2a4e004dd32052349614bd81a021fd6696a2909d39d833853ab6c571b3d29d325a8943ff94b286e0906c234f0a13231f)
(k 8 13 0xe40d808ec344a0e404a47c6133c047a679388802b533c023d110bc2a3d1f06f90adfb340a4eae2560c6e0b924c64e218e41e4a8d8f9666329d9f2a5f93a57dca984dc44c40f1099ac2088261b2504c341b10da85eb50785c1b1f06c84a4046b0e74c2206c7ca40f8dda8f736a583e364a36d846d00b5869d8613904201812504ec21ab606c3e5230c6ed4061f185c3408d869e872089ba64c34084230affc5d681251b3147)))))
(br 130
(br 154
(br 137
(k 6 10 0x420a52cef9b2cc5e935912c02ba2c41fdae9398c2f6959969c8662e8bec198af3cce03fd126ea71fe831892d25004294b3456a7d2d0d)
(k 7 11 0x1881719a64c42f4cc9a482107999665a8941b426931017754b328eb3326560680ff2d05a0dd1f515f29b67ad62c03fcb40259410bc5106e7c8855319a52c6924968b5156500ae848ea69094ca5917c8421b073de1c96b29a42d06ccf6859169c8bf27184add42b25331c6912b07336b5df0a33606948aa3fd96be979262f1e8c2199fed660beea5ad25605b14bf33270789))
(br 146
(k 7 10 0x618563194a58665a1588c1c2b059951e11998075f31866466f6a178c69503a48512f0b028d2991a6b49546978ce0d035a41cadc45ad6817da029987225264661b7a0cc35cc990157e6632348e56a058cc341c9c730984f4a1994ad41599862278f179295a09cc64ab58f0464a662fb0261ff19ca56a18c271e1888ccc5e4a5a4784223330d47)
(k 8 11 0x2fc3339090d1d30c52609293900f312b24c37638f01fdc70925093a724c3fa7d8f0f5bf1787f49101fd55f2121a8e1a41a56930b626393483425c46991c2fd9b9588e059304c66650c7225d4b0909c051ca3c7da932048c44316c98450918939c86933988235481da42526e201da4a5344050c00ae9b66400ae8b6316d4b0d123094984e625299968680ba59889612930c63c3100926460733b549)))
(br 122
(k 7 11 0xa44a4e3184ab5138d2944a291c44a38d289c583b7112c264e3184e276a0f8a0a44a4e8d03c784e0e49ef41f01f21515938385a83af4264f8aae3098c53b181c24178ac1ca7158bd844b50a486ec78a1c89420acaacb59b16ea936b516a5833390d9a4a425a18f11)
(k 7 11 0xd2022760e0c276225e1399e283b2d97815064c939321d97888025f998faa8c6318f82610b1a3834969883669590345276226281fd6107c954737c86647bf01405478d278f1242707002071f5534d4a00888c32d868fa490ac2a1e724e2170c1e4a854272b391f8f57))))
(br 142
(br 172
(k 8 14 0x9266224dcb306ab4142c2708446161dc4a462147090026e0597837c90835a1086acfa5242156acc14c91aea401704940d2d2109c52241bd9a487c23d982822491995c12cb4c17bc74709550974496897495d0b482ee2244c948c119680f131c929a82309029381c84ac4a25a44928080b008487c0b008288292893b7115c57290128e573d12421110551cec1de18960d770f5742129018f18a0a11014121f0110aca0488494091e884b4097b47e1)
(br 84
(k 8 13 0x629c684555bad9424b311028e112042f84635b9a896a1384e156d092c6a2fb3840170d0962814b12cd4e15092c6acff57c97ecab448620e382124681f70c1231d848771218c7d08e5408491f62962b4bc55050f8c6b70935d32b5023851f621d88cc1e109a139502119c223e540848121f47d8a5922239b83ec2b735f51e281552891f621a88cc325f084ae85e0544802120d4c1230903d823e89710143e0955014350944e2881318f13)
(br 76
(k 7 10 0x4dbb84726e89804e1c29adb6772e0270c3b945aa1276826a8f40547d8824c9b8a88712aa4a3dc30225c022fb18d1e4b8043fa49a4fa8721dcf092d03e08c541554138f708e51b0e83b0a7081647b7230965)
(k 8 14 0x1304d9470889566a5a568244902825551e23f0bd80d2d328e14b1abd87b8b01a5a7b35d302384aab848540c7bd94802be91f172e47bd916ca2600246752883d04c30e247aa4b069681a5547b85ec1b65f5771243e050480d8910420888dfd42656acc1ba692598341442874925a6da084e28210b4828e316fd9424bf50ad2da10692f4c3d109484e3c0d11c1613c20232900684b5456213713b))))
(br 134
(br 137
(k 7 11 0xe98f5252e8ec1b1a24c06dc07d12964987d740fae9dcf62d0d012241a00aeab83895498082a3e1d876521d92c1501f503a386214bd40e0257164ebd44b2c8425a3ddc838814b50928ec0909cea55575d11)
(k 7 9 0xec5adc1d5b809b7f52503e938d088136eba0ae25262e84822f5bb84eb35d1f072340902714090b111271a116841b160e888098a710864c0d388965d06808f8220109073b1ea46bb80dbbc483a5809b7026340083abae816010ecbc8948838ae08c542409ed02404092f5d1165))
(br 130
(br 162
(k 7 10 0xb109884c602e5636a48152c2b02b2c9832ae9cc710bab494ac92621cc925a04682ee0d5eb421325ad1ccba4882cba4a96186d113253b8a30bec2a362db45e2c3235d650904b623d5165d25130a1a356a04736d25211cce90fed224a11c6e36395d098f)
(k 7 9 0x2b8f1991e07012ef5a82048135a158c63cf52e9cc0e665a048038a84b28635a1889c252b3315a3fd0686e188496c78881a7abb82711998380d08c24cdcc399692d1e28811a12112c4eb49409bb80bd328497ea03ec4c942b1984e230b076589))
(k 7 12 0x18a6a09867bb80fb25138f8b06a8b1317217929ae29164b8f0702f0496904a1593b284964a048385207084ec4b1e223281276038e6133bc50133b07710440e008edce3c04a263263d30b2ee258d0129728564eca125928883048494d4254b068b2b90d4b24a260e0962c0d0983b8877128ee2c25110ae4e01078fad89)))))
(br 138
(br 64
(br 176
(k 6 10 0xbad0cd260a23c78018357c48aea70be4a7d51f12633050c6731e355a51e3ebab707c4702c786876990ea231e9d8284cba9eefd26571f06c823b068421f7b8f11)
(k 7 12 0x15c8e1dc8876820ba8cee19844bc7a1208e0c2093979dc1e24444a7e307f4827a0a18cae1e2b9784e1a00c18439c8784e5e3d4704e3dcf4d8ec463c39348ae36139dd0418c17074e26238161eb4870ec4c910777e820ff136ae1da0e6847036478c1beddc47d1d309f9d1130ed069c6d7a802821fd1f26c1a0148c0f244f76a97ee6da24e2b7b4040d38abc911f3b1389))
(br 88
(k 6 9 0x1c41a478243f762883c9c833569441858ceec0feb44fa1ab6177aed96abea6cd95d837448cc330e940fd39a2ab491c55f13b20d3b)
(br 96
(k 6 10 0xdf639dd8662882868a32883edcae2202445061f010d6395dae8395d5d88819a186e3c34f417c96e4e330441a924605a6bd5113b)
(k 8 11 0x341cc7ab5744912449275b2b492460b95a8e493d4fc83e091388c7b561d8777ab703eca675d0765b8f0d7d08c760df6bb3d36576b6235d03ed60fddb988f6e1256c24f196c464e6a875653490d74f47634465d95d0760a1f47eabe88cd8b6231d9f4f755b674c732ed2aec2388feaab4944849671260f4c1e82912ce23c187f40fb3a0c1f3302be86892179256c2ff3c93c64e012acec3b1aa0d3b2f0d2ba0d490f8b63b8f7d112d))))
(br 130
(br 154
(k 7 11 0x1685a1e8074f44cf68a095a49158d27a489049e6c912291c1601b50903495cd9f5c4b53ee2936b50b890f43d28cadd423958f41523be807d64c415a8cf7534f185615a087241b5270091e491245f6017d33)
(k 7 11 0xf9952b478164c0f494b4822cc4e0b6a123e91f6a66034e2b5091c42347930468e11da99a4892034a42b24969049c2506892037474c0d0fe969a268f183fa5203c8d051c1b89cac667680a2b9103d042c0b198082b290856c7a048ca4b07b04148d1ed61c2d1381a0285c2be32d0522fb1a4cf4a259b0a41afae2028340515e280ac20d858ed2733b589))
(br 142
(br 129
(k 7 11 0x48858128e4901e16610881207b7c7d1c1320a488291638a2393583c5f60a7602e240b239781629ed51c2453b091c7c0591c3c478349124c215124128e0b3b4496b32f487649c70523022122397a246b0788d240a4e01444a9f8c1fd1f290140286a488e3e5a029243e26248243e127b48e6b05b501)
(br 135
(k 7 13 0x2276a481a0841a0b5e02926d4b520889e8830b01607e9b81607ed78426b83053b4b56b20a48822276668142e9043cdc3583c4c21370849d1dd4e9c18052130d78365f81484e35a906a4b520b088958ee291685605131542b2487f689203c2c930615999540a246d446e40295924b5116b0562fb509ab856490247222054127)
(k 8 12 0x23186241c96905242706c04aebf308f811610a41b0d104440411008675d2907c4c114119e020d9edaab80d5b2d482763d04c525b1e85a5b149fec3c099d8f4b667b7c7a524204d6b1a53b377d84291ac6e228d9d8851b3d1f478f0240a0bc2e0c4182916e984c942401138f4151c3d0047a29d3004765a4111082271048c2c275729dbe6f918f51c53b4c1fd2909904047c0f83a83cb61b17d9d828580a638487c090fd3a3812a757b555)))
(br 122
(k 8 14 0x2525cd8b659b51ac1eef292d53a5ac880fc8ff4b961a8d289e28699b0736a960a36b060fca814592513710ad4a208860c5f084aebc8327037362ca09762906ed52c690561c938da08376aba2d654295a8d96a4a271eae348899b224a4fa7611abc12821086d261f46cbc6931a3c781b10be83b3eec95cb21d88754b92ba59766c4b2eda84e690d809058bed4a76521d83bd92b948ba755941c511)
(k 7 14 0x4e663a87d061607c4c4a02aa198063c0e4eebc9b3e84c9c1dcd8913b7d11c51a4011aa0fdf196822259b099db880d16445a603e4708beac81bdd2d9383e5736126bc8e2712ab23e2600423ba08aca0c78b6089588f117d0cc5b0f27c509c2723845f5123b84802099056499231f5557))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x200c000000000000000000000000000, 0x101e1200000000000000000000000000000) :=
(br 140
(br 137
branch0
(br 107
branch37
(br 122
branch79
(br 92
branch103
branch153))))
(br 124
(br 134
branch230
(br 135
branch246
branch272))
(br 144
(br 134
branch362
(br 137
branch382
(br 130
branch422
branch462)))
(br 148
branch529
(br 152
branch600
(br 156
branch698
branch748))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x100010040c000000000000000000000000000, 0xe7200001000000000000000000000000) :=
(br 72
(br 98
(br 172
(k 7 11 0x1709578459ab84b686e204abc528050dc49f22191ed61c4ac173584d19c2350bf4bce11a8ac2fd1f0ff8fa1c92297a2355d542816d1c41217352ff80957822e2a670c58a385146e2864b09a6cd6e47d1585fa8f9)
(k 8 13 0x37a1ca52ff8ea8125928de388c4bd4c910082e8700be81886a2e0fd530625e1a8ba3e762c1b44afb0e48888a79a478bff4a179bd1f17ea9fb022a502edfb010042fd8b27e891015282efa5ff22d1f23f90c17521d1e1739116aa871985d4448c588ff33cbfa02964fd22d1f203f64fd13e427c97f4da4a523e8d48f1785e4a18a3e62c1c655822218db86601af0de4e37988e2312cc7c062c3166804cd2bce39e00f18881787e949c62018b175313))
(br 90
(br 172
(k 7 12 0x471c45f9cb2181137ca442fea9802da08d02c11fcbdeac47ebdc1fb35e70226f911f020991197ee4bd107fe436d07fe470f50c37ce5a987a1f519a87fc2fc8d217e8ffc554721946bbcb773342201456ffd91335f51f26894acd488454d5607edeed535b9)
(br 64
(k 5 9 0x245722523e44403ee05c0c8e47c89573560091f2256d)
(k 8 12 0x24a94224fd3dc94d5770da4a47c98e015311f2770bf24353f54fd83489d254a05fb8e02408893f401528021719e382e0111531fc82e55b782ea612262070e1188e2ac880c5fa025a4464e2b1bc2e6a220c8624e048650ccb2a8f4cc950d49c35116f0cfbab32c62a6519a8bd28c109c8c230c5a6542e4fd13f61bf72206da6399643e3533ad460f3501e70224900fb8c6388cc4452b79962fc8f406bc316384a2fdb1e94cb01335c67d11175313)))
(br 88
(k 7 11 0x125b8b85baef2c5d66432100eee1e862175b5316c4433158245339b70a7463914d6d2c09658b621c9f346d6519c491093109f25b43bb690b60e1896d4c4a90d4c1f62d88f90cd4c1f6225594233534b2fc95e8b1ad962e6b8399e07b92cc11175335)
(br 82
(k 8 11 0xeb71478178f02f92dd29988090b918a47ce40ee130a28c0aa8b651710c43e722fd132aa310563c6e9c9442918cc8b90871070c79cb30e4b6e216dc40f942d8488b09e50274414eb013ba29a3a103f668f064245b17333ac0b8f9161346388faab17244256d55a41938a3c1239eaebc2d9c9d4af17e80ee703d10a446e1439245301a10de00948c4841728e2da4010bfc17ff445fa37544a48c17e9725356aa0bf5c213f4a602665f9)
(br 86
(k 7 13 0x181c3f96b8a4d71497e42fd02ff97e4a6444381323620a5af4a0aa47cc584c8b4dd82fcc09622fcd08ee3b83895390bf75da4d71483ec0bf75c52da0217e42317e85f9182f76badb485fa1fb05248ebb4dd8880918d885fa189ae358384b4db946049c4e75c983af7673ae5ac2db8a040145849486f17c787c560b8ab161346d24789543d18ba048642388111562da446122fd35)
(k 7 10 0x71230242e45e8c08dc84c2b49726d0b85ffb32106618a3c13960fb1012220ae3c13963369430628f22cda7a2fca18a3d55b8a3cb2a80fa376d2589a423111a6ed6e58b69c9ee2ab45de233ddaeeb766d219b05ff0c61c3694c79761eb6a1d897618b69096e2cc8daf761c4630eda2fd25))))))
(br 84
(br 82
(k 8 14 0xee62461342e520bc5cc4843895784713bd556c1f027e8bc2aa95e178f2bc2e8b71291a2290b824ae14b6aa8330b848f8dad114b8918e8b60f147422deb9b5a207c051e428b949cd881ff16fcc004c54f0ce1b90ffc251ade8916910e4e20257296704604c2a045f054143d544594c6d4594c3c040f1197b887222ca6e217ab87988270e919470a3398223050f10e1e723e2fd)
(br 87
(k 7 14 0x2d88ebc3088c5084c045f2c24b11cdb43d1588856ce39ac4ce02e20ac955480c387a018b0f4442f3bd82815b1e8b9560133802daff1e1086b978655e1743e58d9ae8f35cbc0517c3d88611588ec4e6da2c4bedc58ecb0c0e6c4e756588854e8411d89cdb404007657302136731)
(br 107
(k 6 10 0x33c09382427af2bc1214abc845ccb048580b0f759c2d614e580233ad8c11517eb8604015d9ec1fe89fada46aa3846cea1b7344fd05cfe2b031e0022e2605eecda363daec276d2331)
(br 77
(k 8 14 0x2a8bf43a61b982fd0e9bec1d6d20447763a98caace0226d339480a1f17e96c68dd9b48dc40bf41495118f8065eaa579c47b2c4065eae630e178ac3d99e0426b115462e6b639ac4f4b107ec0fd88adc1d6d05f1627e9b4cd45807dd9ca4b103ff6d730e918b82ecb3842fd5532c8c23589e99815c09ee6d29670e8cebb0a5b5cc5987ec224aa1db57604f72b6003ef665202e1fb296d67b18f)
(k 8 13 0x1561d1bec3939884a11d6d244914905e9417cbe82fd708ef3d7305fb031776398741d37d83ada074e6213d0bc5fae1bb1559c5505f2c0bdd844193185db4f4cc711c47455189c4bc551896c71eb0502fd33aa8c46d3db88fc38e61d1bec210e8885b210eb682f3d21cc5c37604d6cfe297b384620fbfb3c7e0996089e98223399b4548d8842fd1f4dae6023ab397fccb1bec2f1128c3e08e44beec736d0331f7517b3c387d111ac1175183766d21730527f75678fc3)))))
(br 90
(br 68
(k 7 14 0x99231e9322fd7087f23ed243f93f694554c8cd1f2202e36c140d29f5a22f90fd833e710c630b9fda533464c8bf407eda532539a6591e999114d0ca30bf734434c8a6d3c20e03fc4d0c5f40bf5a4e23153cd28c9917ea48faae9615c3c360d83117e87b68fa07d13c40a2aadd5c38c11a5962ff711c2d3460154c4b155a49fa6de70e2314b348bf4ab2901)
(br 64
(k 6 11 0x7f0d4cd0ce1c7d01e710f57720bb351f27f6900466559b61c5580a1dfc36aaf34de87b923d9a8f9c12e4fe47ccc8550bfdb419b6bf8fa3508fd016de702ff6db94b)
(br 88
(k 6 9 0x11f3a2344fa0747c90fce264860e29b7a1c3ff760bfd4603fdc188ba98d605820635f46b603cd532c175b9)
(k 8 13 0xd36fbb6916c36233a879778224804069634cfe60a045f21fb0d22fd1fdd734638fe417e8d263a6de4b14a1fb2194a2e52998530bb490f3443014b6d20e10c3132ebc3e944a87e6b7922ab36c38ae97cf7273818b493f755ee0ff8ff72218861ff1b556045d4d6e40f4c9b2867b8eaa33555dcb3ec1c3674c9fa7f0d5b2f736f380869218d41cab33422ab07b92ac8618e08da350fe76f1b427ee8869a3b94b9b))))
(br 66
(br 80
(k 7 11 0x5083d0c729ee17fca43c8c86e64c92cf714b643c8614d58e4bf2259d44b5572897a2a10a47f2e6bd6eea1e42374dd0f429820f219ed18c33dbb1ee1eea4c9c8d85e21d187c3f809bc5ff0f67)
(br 82
(k 7 11 0x3a18908421c8ee883a21084492fcf3dc827e9bd1e1747e84d232e6acbf20ccbf239dbd321e3917e899a30bfca3e528e842fc95f44990c49fa1e423bc474230446177147878168f332e4ae17f82d1e712e6155474a41197e43a3890e332140554622fd77)
(br 86
(k 7 13 0xa7348f1990f5c430705f929155ccbfe1784fd0c84fd2f05ce32a158aa480bad89fa5e1915585f48f0717eaa714d8700e2ff83f9877302fcba97fc663ac780a5587d703226b1a2cbfe8729910de1e43b704327c87f23aebb99dc47ee8aa33c11cc5f90f2901)
(k 7 14 0x35cd726c39085ff439c9481e60b0d0a2d86f29067222ff95c63af761e425d818bb83e00e1c1f7760a990c5bc3c6c311bfdba21c677786c11dc3c8c1a8120501a14373182a2431d744188843d0a00456e2861088f4327cbab982e5560582a2390b955189c544af15d0e13f4049c315ce69084fd390f2967))))
(br 60
(br 82
(br 150
(k 4 6 0x19ca40348e8867290bf4627f8b)
(k 8 11 0x4fd870fe4fd558627f53cd05fa7f490d42fd3fc58ab1fd4f34351fc17ed599aa68fb490299d311a5fc2fd8b67c8ab1a94f1c05f29a4fd558fea79a0fea627ea3ec6a9213407e5373402dfa578c062f90cd315313f40e7f47dc587ec38534d403384fe9a4fd04d02bf8c44d17ee6d599aa6338d45331015fc9b17e4672aa6948554d17ec583f41d07d1e421997e41f04b48e2dd2b05ff8b264669a2b2901ee2554789a3e6a0f8124d5503dc4332fc8bf44799a5f3a0bdc45f9030bf292533191))
(br 86
(k 7 13 0x34825364301c0fd0d3ae1583d288b6923f5c0e398a4bfe479c431438791bb0cd1e12a7f330545e941747c5f182e090289a17294597fc0baaa3c122aa3e2c1c2687ec439187350bf238a6c5f90f1bc3d3300ae30e3ac7e082fc9c4121fb254eb4a87e4060249cfe2bcba50b6e29b17e4270915c8b488f351e9fc8f389d4ad0c44378790c6f69b7)
(br 88
(k 7 10 0x1c51e6915f220ba99e8531714e54538b27244ac19a64d21fb6b9178645b7db835ee916524e4894caca5299866f8b316722c334ca68170fe30d6d90fd705c0f6088a2c1cd34881c758bc301c714d8735)
(k 7 14 0x2dca51861e30c3d0cd684a56c8a59c01aba940ff0891e8706d7f3220c43c5b0bf462d3160ac62860f1c32270c5b98a59cb3409d40ba05661e36348d299070a307b745e94178b2ffa1d870a22f5d86074335bb1463d69218d969219bec1b34db8d3aa0a484311e8d85624988f5a6ec618d986866a22dbc5ff679b))))
(br 54
(br 80
(k 6 11 0xaad218879090c9fa03ea80e17fc0f2376038690783fb81783afe644e73fe88fec30bc69a3078093f4440701c9f29168db9ea913785187dce4404a50095f225ff67)
(k 8 13 0xbff0a0d4b622478d4050dcc2180adddc2b842a216fc2352db4c28e2812373bb0fb0e01da42318cc8cc3d1888e1e446f1be959c6988fd423070f4464394c880bf3e180ae78708c1daefa11a988818a9eb8fa110ce470cdf6e2ec1fae0bb786b5532c862e0e6b85e17299cf0cde6088cc135c3c5c1c44731c41c554d873500a1e993b8bf9133cfa27791186e627fc430fc97f3ced701532b7777d134e66a07a1e696b03cc4a143530113))
(br 48
(br 80
(k 6 12 0x42c355887aa4b0bfecf46508d30cdfda6acab1130d420fe026f69abb70fed243350d55696005cd9dac08602fe6a48ea92ce437f3858e5a18e4db1b15d2243ae48997165ffbb)
(k 7 12 0x4843c6b85002356b437310d6eee17fc7267bb06991bb2440141202d742e60d6d24337dadc21eba1eeddcdd1772221e444472a84df6284bfe6a02d248827e9bec0fb010f29ab1225726eb8ae3517f32228406ac0e8bf2aa4a9343e2cbfe55bf86bce28d76d20a4a32ff8aaaed211652aa3a1b8515619c2aeda436d60da18cf922c3f62694d172218954e2022fd774b))
(k 7 11 0x10a1a5291dc60c28df65203560a6ad43364db391643937160fd1a5ae2907a1f699b015167d05c1fee638acc2e22c2f0a0b90949a936cf4a1f516e66757bb0696b68a5842d295603422ba94858b48ddb9885bb0064d3ea2da485728ea5949aed535c0434f2800a2da49fad6012aa0519b4874370a96ee1fb))))))))

set_option maxHeartbeats 2000000 in
private theorem freeCell : ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,true),(128,false),(136,false)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,true),(118,true),(96,false),(144,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False := by
  intro c hr hb b0 b1 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(110, true), (127, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, true), (128, false), (136, false)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b3, b4]
    · exact hq q hm

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  exact freeCell c hr hb b0 b1 b3 b4 hc

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := OMA.Board238.result

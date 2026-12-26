import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
A stronger result. We leave cell 125 unassigned on every input board.
Even then, no extension avoids both progressions. The final theorem
specializes this stronger claim to the stated hypothesis.

Use a search tree whose left edge assigns red and right edge assigns blue.
At a stored leaf the checker alternates forcing from red pairs and from
sixteen-term windows. It also looks ahead at up to five more binary choices. After each pass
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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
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
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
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
def choices : Nat := 0xecea7f7e7c787574706f6e09070401e4e3ede7ebe6e906050bdd00e1e5e802030f140a0813e00cdc1b11df820dd915dbd70e7b2117d012ded6dae2d11dced52519d8cf1083161f1ac7d41c262f80bfc92dc47dd2cd88291e23d3c8182224c6b47accbd2820bbcb8ec23d27382b362cc3c5b8ca31922e764668c169c0343765b5773332668c413f302aa26bb1bc84868ab954b649945035713e3c893b396d5eb0643a6367a4859d72967944adbeab939f42914d56ae47734bafa1aa60a94a8140b39857b2ba906c6a4fac434897b7878b455ba6525aa79ba08f51a3614ca59a99955c9ca859558d6258535d4e5f9e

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
    trail [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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
private theorem closed0 : ClosedState 0 238 (0x410220c000000000000000000000000000, 0x220c1010000000000000000000000000000) :=
(br 143
(br 98
(k 8 11 0x4e941735118091b1f4091ba505d762147cbb2bbed281ae88cff03f5bc246d6d1c3704b4a3e0d81b05eecdc0ba3e47e956c3120c4fd1b0175b1fa5496108c0491dc98f7676aec233fef44c45cdd894b93511d280fd296ec11c9c8f446ca4528982e7860417f97d28a6d424acd749754b9172b636ed02e8a4a152b9152e724dc0545f26fb917350a50901f4b722f901f4a0b734cc053533417e8b696e74438c7ff02314bdc403e4bc0fdc0d28987a87ed3faa5292303)
(br 154
(k 7 12 0xa51730ffd1bb6501fac1fe446ca0b8128bddb2adb0857efb84b4a920463513166ba3533eb2cc8a232529027cf7a91876a288a462e19e462f0f98319492e30b847ea1945fb432c985c328bf683e9778a2fdb734fd0d43511fa86517ed87cad8238b1da477a0cfac5e6475a28451711402ae914a5241fe174d6a4350d41f2470ccc92fffa993da4605f26a11948c95bedb91503)
(k 8 13 0x1bcb64a52511146491828b6ca061681725290358717eea9441a8bed7a08dbf392920bf4993fc8990323094a2d52a43fcc380a46066b9e32594520e86a2e0ff20a652a4d56c232ff81947b45405c1b47254906c6a59b286bd6a205fa09e78885e0da38271b6d25d569005c5f2ed02fdb4fd5b324c9ed2fc81f786505447c855bc0fb411f2b623e4ba2a066a6e6a9aa2e3b42fb3533a8d98b63e91f209fa3a2a063c6d40a87f4d7545fa324b615498670606d52db9)))
(br 149
(br 97
(k 7 11 0x54733af01f1da500a8b033900dbcc4030b117f8980db4b13904c39af046ed1cf481b7b583e194dc3ebe42b780d0ed281a149cd7d89787f91a802b7ae95f620280527e946c4515ea2f1a489d2d1fe41fe62c5a8f91925a930e00cd467abc0dbc458f8b51f20297a5f9228661fe41455248c6fb327)
(br 95
(br 76
(k 7 12 0xf82d14d5456bf60a62fd15a9419de2de2c2a9a8a9fe45776992aa3e64992331517e817e8a83f925a4f91163e04ede7d8b2d0d7b9198a8bf51f21fe4311f2dd925a2e2cadcb717b300d05730bf3921387ef47d2b8df522e5e99e8a330b4356f051549)
(k 8 11 0x1720d05f207e8f84c080d5c84ad8ca579ecc91687d7ee45982887fa0f441517cdcb7f68a20e8bb5409f3e1c5d0dd1f3722a09fbc6b303492b35d1e22b0e5fb19e8ab305e1c2eaf83caf730605d6c0bb587e640bb5ea82e9fe42a9fe4c43fe8bf49fa1fe524d71715a9351660a6118c173fc8a476828d4edaf14d2c387f90ff20d7541a9fe4178c2c9fe41fe5ac2a2fda927e82d3fc8661a87c15bd2437bed9ae82cca91ed4c5fb5f4b026fb939))
(br 96
(k 7 11 0x48bf4b6098b30d02fda959dc849091832c84a2d6120f8ff2b607e3f20f8e8a98fcd783fc8bf659c1d7a384213029605fa4605caabe8b97d47dddd7817e8b217e9fe6bd856c718bf47f9d514cc2c95139)
(k 8 12 0xb95b1a8121fe6bd2c0248ccf04a586d049180f8cdadbd2ebc842e5ec8c6a521aa8898770ff35e9612ccf5d029a898c617e8c3c61fe52566b9166557b45c39cea82cebc84084ff6ba920bf4495d5b0902642efed153a21094baa2605d144945857faffc1e2f52125c949a8922be94843089feb60b9533f92a5a2af6fd82e4ff21014bda9490917c472a425ed62384bc1245fe1fb81a529230a4c26aaa56605fb026f495d14c37d780b4ab62a80a0bd4c0817a96f4923390d))))
(br 141
(br 155
(k 7 11 0x6e1680b4e5f5dc0bf514d52d13b5bb0c922992131fd656a9ab62298c9658fe8529cb28737206d57b554585a11f201b5ad839dd195ad445fa0a5231adc818945d9aa17feed29c8b5b90e46baa1b1fd93)
(k 8 12 0x1c81dd8b63a0c6c2720ff3aa355dce44e14027e8a9fe56c74034986b8500d6cff22e098343fce3816bb89c2c59384e01fb4a72294e4145ab4a73762607f903f42ff2bd1ce6ec550ff3da3591caf3917ead818722e40c220bf4d416f182fd16d29cc986a5293fe72ae03f917393fce3be87f9128342ecdc7f9170ead83fcac833b0a94ff22e168a5393fcc58393fca986e0ffa2e529c9fe56c0c05d52ee2e9c9fe75413f4ddca3fc84a639309c6b026c794b5bb0a5b9129061ac7266a8c704bb8e594ff22f1fd31))
(br 153
(br 144
(k 5 7 0x3922f1cd7049a42a5e23fa2a3ac7f2256927012ca03006afca8b18e6e00ccb8e2fd5f6b)
(br 148
(k 7 11 0x62630da922d72a5116bab902f9814986b162ff0d0fa2ff17fe8ff18c8be931b70f81857548b84b31728b7313fc82f770967fb310e40e05963fa74a04251c93a7fd0d02539032071c12e898e22318940cc6dc7769d5)
(k 7 11 0x47f45fe7211fd776501b5811818fde8029c8188c0186386461380663263e1640c6aa58310323c3062c7d51dc3e8c574e40c9fa7f98b01a41f2f6b2ca198ab241af1c6b5b5f0b2a615810d6be0548c5b024f9b905415d500c0d2d8cc545fc923006be05ba5031581b9c317cfa1cc081c9ae1c397d035b1646a9fe401aeafb582ed4ea9942cf1815a95db981c71acbc9fa2fd)))
(k 6 9 0x511322c3451650d75402a0776692ec09dd8bfd6ab22fd085533fc801e3918fc5be83254c42463e512f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch14 : ClosedState 0 238 (0x40220c000000000000000000000000000, 0x61c1010000000000000000000000000000) :=
(br 144
(br 155
(br 68
(br 108
(k 6 10 0x5c838b907094a4675888587d86b3edfd2c56ce69465052fa3b391741ddc3b328297d1d9c83b119fc70b915070c6690ed461ccead9bec39c707346294e4eeae7c11528cf11636509)
(k 8 13 0x250741d27f952a6072124e1d7787e67c4f838d33f8887d9f129cf7ace6c0747612fe045dc1fc7444258c07048e3a3b1a56505ae59c824eeca0383349ceeac267c7d07b53efcb3b5941e07720e91e2a348e3eab65abe806be1c82fe78e674bf23789f68f0fefb98e0bf960fb90367f8fa3b00feea8aaf948ce4f8a9729f00fd56c27da7df4651387432e98aaff68c961b593b661d1acb67d03f647b59d8abf8194254c1727f82f0bde4dd981fca9938ce7f196dc74934d88fc30bf275938315630b))
(br 145
(k 7 12 0x2d4e4650327c0eef3bd2659a4ee8390be4390567ebc2433b28a62a0e03bbc2ffc1c56ecb3dd6fed281c89e7cca120bb4f9f19d66ca13e7ccb5e12dfd3b0d7de24d98d63a0d23f99313f8f762afa278441adc45415ef030298a8fe67cb965095f)
(br 156
(k 7 11 0x218393281ecdb909126592fb49ac2c9c5484fb650719b724cb284801b7dca7c655f0b1d1bc4fbb317c7f9f17d3f364982f93e818073f724f8b96b8bfd7c4fb65ef13ebe5c90a4fe58ecdf6428b935d74fcda99f4048121fb6bb08d777ed6504a9f33ff34d3a5094a539ed0f4f)
(br 57
(br 233
(k 7 10 0x24d6659b280ab4e94060e5893a1ee7d659264994f76eebdf364f8be2ab300ec23b710feca1217f4c0c2c069b76587e87e4418ac98631518da4091f53094096501eb63b3927d80b5742594650bd34f)
(k 7 11 0x2a923a27d247793ef598698aa64742fa4f7acd94589853e0e0764cb18f2ff7cd865610151d1fc8151fcc28dfd42eed284a58b293ec18425974c03d6c7672186a41c03f698595dd3c35abe75a66e98c6534d3f0fbc0256d3d1e01c12a607db18a9ba631dd98d3090c60e0fe4395b150b74e94746547839a54f0c69ec2126a5364f9f1362a27c56a4033509e4ae2bf0a6f9))
(br 46
(k 8 12 0xcb661a63ab365092cd362ccaf91fd81ff72092a62ab3b1070261159b280255f34b3f720e6966fbc3cc1f62a02d1315b7035131517deb90a2dd242a2ff0717f4903ab61683ec545f74a02b4a4a58b293ec09b2e9a7865b301d1559b28489b99196cc4fcd9767766acee4541c93156b1a5b90e4b17117ddc5c838e6966cc91de6c4508a4acd97bc29c284da9b8863ab13150a70a05b6e262a4982d131517deb818edd4de62a4280fb1517d85bd8a486307d8a8bfe943892962ca4fb02acba69eefd)
(k 7 11 0x1720a876948f3f8989b5cd2966b90e40f371e09af9726527df78be03895c485598be9dd7055d45fd3130b0ec1d9281dc4293f90a31a98c25d1fd863b73f8a71faf3a14e9898b60a8748417fb184a14f090c730b4a9e09a75b90c63e9f3e23fccf636509))))))
(br 140
(k 7 12 0x1259424115c82c0c7404d3c4dbd8f04f69090290bf52f57c654bc779013ec9faca19426146f694d1d16c0ead84e143dac0f03c4c070bfe14071157a0601f6de221dc2d35a427b2e3a18c9650ca9e2abd00e9e074c94f65095b01c1204c2c3ade3293ec3289f73a1726e6515c94f6923c654fc77f)
(br 146
(k 8 12 0x3f2a99fb1136e44f80c247415da50c29b4bf85cc9a3d0e1409d8da40fe66c01b4939bd0c1309b5363697f15214b903135a4741c07f4b710992845530e43f33f622a41e12659c42207721f90c3fb8b48697b0e2c772060eeba878f37de4f854bb839773e0e6c47f1c8124989839a8ff3f3aba3f82d81f627db49f83afec61fa0b88691d04cee8600ed507d8a9d2277d7f110479cad84816dceaa7c4c9f0e46a9f27c70f4f)
(br 152
(br 88
(k 8 12 0x774306ed2fe3b8ee1fddd3fe2e3bcd865770f24e077306138fe2e3bcd829b287f539f152f49fa927e815c701cdae9529b1acfe2ee33a138063a4282e4ea301d0a194df64b1310b460613e3aea181767c256c13ec3f60fcb49de27c77f6300aaee683f22fcb8dd47f1715c775f9b0ca23e43faab150be3ff3c853d71727b9c90267f09da78c27ddc835c9f61213eddee594771bc7e13bf898385742bb8ee61c79b4d)
(k 7 12 0x94ba4f81c257127d758c3fb18ffc63bc983abd17112f534319c69a1fd8c9a3a120749fe0189a263b80cd23a13c2e1829e198ea4541c636482e23deca10b321dd153e2a0e218e24997ddda44dc718c0ef41dd0e747b086f6eb923b84e06c763ef9b0654d00aaecfb182a654d270915c5b13ec63ba693a159409fe7d1d57cd05d534d3c47f37eb18935dc91507b9))
(br 161
(k 8 14 0x12ae403a96ee13651c47903b9070724a24cf879b74fdc99216d2d74631ddfc4597bc638a9dea927e8ef262ed984fd0c6eb26b377e82228d0c0c6caeaa47f3b10c27eacdff3c4c0450f3c0e24fdc0fb2701e8cef0384393858fdbb8ffc651a8e465ef4b24c4e16efb3b66f202737db1b28ba36d18471c0eeab8c38583f096fee2130705b3f7125011b1131c81d0fe8d73a17aa18e8c4b5d0fe267711654f)
(k 7 13 0x2a04a726a9e219ac2cf1de41363879c832d3c5f93a8ff2ba87d508a3ff03770b04fd7e181d9f5b0901f0a6a88603ad9bec7fe278b899de02c4c7d10e140f5b37d8ffc09f0d1fef2778b81dc864bf8a89c5ccf89a11651d02c935c8a8270f4f03fa68ffc9c1107a7dd8980e83dc876bcdc85818434b01ee4062cd0c31a7878981d13878fc26141522b3e1605b540f654fc767))))))
(br 129
(br 140
(br 155
(k 8 12 0x6b09f6ff965027b209b503f966bb40de422fa85ff36093ca027b36a1603f76a07ecf21612ca02129725c8a816c91ea3fd07f26f1e48ebc54140c7708d6a2d3c8b5a54909651d02c3e2d54a262e86f5d07eed4241311651dd8f369e012461746e16025748d1426d29c426030aa792309b91502c16cdfd5559b906f151bd54ed520a66c62aa87f2f35e2aa3e5145c1518b3a5aa6c54efd45012ba0257fa156d7cc2e8bca9e35c2943f7522d695bd144c07d67340fd892df4a2e82ff0087eed4590b09650d)
(br 153
(k 7 10 0x2b81504ca1212449830500abb92014d34602e88881826f455da42ab69040143f2b79206d61464b65090a54fe9bc0c496983106ba1bd95a4691a2b66941065a36f07d8188936041355c02a488a956d0204907d92b8841713a4440dbcc900a821a0966fb1100ff1141650931)
(k 7 10 0x545cc91953404026ec4d17fe3c09023283e9d268bfc5aaec07a71c59165949d0d093108219ff5ed78e0146fb030328fb789b5c2865090276a856b10438c28189d0d096f5b05424c542415859d215345e8fa098c785d0b0830926814040507c453d944f166f66c012456f714102c0a20462b2bb3a02e26dec74d0d69)))
(br 136
(k 5 8 0x63a01bc831df4c7314f1f1360a0ea284a08cfa78af98bd1f59)
(br 108
(k 7 10 0xd22f0ec08a1e2de80d010071c3b454ca054046b8fe45c3424bde463b24e227da444045fa2db1c0ada8d4bc1ae2a3eaebb88cd85e0fe8263e4a1725a3e3d4b5a443318122204978acf82f490142fe54524c31814c4e52f49b126c4a9f9d0247d71012bb3a638258c0983e4a8a9f0f16f35092f150df3)
(k 8 11 0x627690544e5e0ead45c8aae8bf401e79aa0a81dc80b8480cbc35e44307f42301bb8279324cba067acfb485d630dbd00a2f59004092f0462a5ca7414221c77205868497acbc84902469110261a9a2e0218c3aba0488ac8bf59407724114540c5de4178698e18b9e065ef23d88c313b80c0fb111a4810363314dd15c9bd5901413e8ab22a178bf789ab900197a28aac8c74d11403b92f170df39b))))
(br 94
(br 108
(br 155
(k 8 13 0x20887f405fadf97987f431c35d05fa0f91f4f2f39d1e42fd6509d793b076f2ca14afecac60021f90fe81f2078dd27f955fe75f45ca73c8024edbfaf22e1144c132fe8efcc0f0222e017979be80721d38043fe8452fe8edcc5d83ec92a7e6c608a35730934aa61a3798c245d09d5da5450de4337cf888662263e2a1f5fc2fd04c137d0f04c130a4271ffcf0e45d05fbae276a1144c1e9cb4131ca7e2fd016058b8482fda579001af0068c4ea099a0b013b0905a02260544c122a9e455dd39a50f93)
(br 137
(k 7 11 0x2d02be6fa639fd7a3e1485a3bf5e746208dfc3f4a2614d1b1829630c33a3e07fb1f9d274b44318e86793fbe87c575c9d13a3e5a275f409ce8f8aaee4808f5e74038e08c7e94c7570afa515fd276b57d390f)
(k 7 11 0x9a1812fe1fc241b4fcfe261f9fc25758c3f83ad3a20e9fc24262218cc42e8aad8093b05fb6a52a2898353b045171c3c0a89379d7c901507f8e8f27f090d17d793fe399e3ebf8988805c9ad8391104f267e0e64cc40f9f807f4ecf7b222b6048e4ff76261844c1f6ec3f627571e4247f1f7b4873911c70f01)))
(br 136
(k 6 9 0x935e9e604b2af41d31dfc03bf9942f4f46c63297a0605bc817597f1108a2e3bd9d94c732af4313e9da722e02a70f)
(br 100
(k 7 10 0xd45030450d0fc701a8187806228be603b241c8687d3879a50459d557d054fe02fb5d8aa2f980f4ec65e03514114343f1c078680d45175cf98031502ad72ed2bc83cbe4c5ee48c92945de4bc038aaf42f17b93c68f92745ec9431f0bc2f64d3be82e7b5e814a7ecb9a507a76359)
(k 7 12 0x2f4e0062f4e026a446778bdeb1802a3b4d09b9795ec9827e9725e1e2d4545ca1c541c4b4381f73df4e0b61d0f091de1e626903c17e9de1ec60243dcc0404856940b0ff922d93ec243c77879e5f47f0bf58cbc150c6730107a71702e8a8041ddf4e08a2a0e3269fbc7c04fbc2f3f8feb9a507a7635965))))
(br 89
(br 159
(k 8 13 0x9eded227ad8c734822b69fe60045c2fb30636ed99781f9014f0aa8a2d18c57cc3100a9fe6593fcbf855b90e552da97845ef011716a620b0e7cc2ab280d98b30b7780b17013fc8393101673265884e35014e4a5b5d504537f9a86897cc03f64ba20e59444b50680b3b3d9cdd80855393580ab4acff39af1fc8b51145ff4a7fb16c83ba1be4030a5e9e1e17ac4592b82a1727db28d59d1fd8cef0f3fc882770687f90b29482850681cd46b5283f8e2fb50bb3ac91786b850f394fa7)
(br 164
(k 7 13 0x9e2a166629fe60353c4517d30ff21968a2a17e80a61ad53563f317ae82f17e84b45f3714f00b030bab14f056e7cc030a2f5641cdcf998815b9054aa0a98a797d99f8d50c64fe772058390b013fc80d230a5b50db92d4722193f4b5011fe42f4cb133c2c0b2c42745f3055b5a52fd5046122d08c17e9aa2835f317ae868855b002e1cf2f254f0f)
(br 154
(k 8 11 0x17a0a0d04a0ad50148cff201f6a1a07b546f0db3b90ef5d07f937a58287f3fc96adf674e01c4e015916b4e2fb33f16602d331e9c3fc9becb32cf4fc4a7170f65043a60c62a258c417cdfc0c4140412d15c40d5d0c417cc0d1c843151be7c463312f3f0e40fe8bc350105b0ba6318b4df3e20b7cc02b29761a02d31ff80943f28be6d3170f0de004550fc443170021a2e81594c4430de2a1a3190c1cd41703f2ee0d2300a07e4d51ac63ee0f95d2d39a74f)
(k 8 11 0x6fbd3fa9c1ab3aafb5d09f66a13ec9c05ea82fb024ae6f310d05717a71f83c0ee6cc0f29ca77f0045fa034043c5c37d3ac813878ef0fc9f8088f3f2f3bcae6fa7b3650caf33f05d4e0b808785925027590bd5176b359657f3fc817e9f85c8b988783f430343c040fcfeba6a3f8717f1105fa6baa4e871bb1c54a8a5d150d1bc18e7bf92f98150bf5fc138584e0b8393a1a6a253f2f1747f918f9eca07ed9e0e384348c0bf694378a868fea50735a74f))))
(br 84
(br 164
(k 8 13 0xbf40901bc872017ed288c24bc3401fba52f791c7cc1d3c0c74a2a5e1f406325543a03f9076fe9f45694bde4030f1c43f1b4741eee0abbc0f0d03f39b0c40066fd233f15015313fc901f40cc725e4030f27d82d12c63ca9e18975cc3f10e14436901a12622be61ca408abebc83b7311f22a7e5f665985e1786902d22a1345e2e860bdc4ee04bd437b886586a684adb3f4c90bcafbf501f965888bc15c95bcd05431b314c39c5034b62a5f4a3a0be6c2d8581805f2deb6a50316c6b17f282a6b31090d0fd3)
(br 159
(k 8 12 0x33b8780fe94285758f28ad381c6ef621b4e77835450df300d0f2f53b28b818da4545be603816aaf54e40abc83d285a038bf41ee25e05e6c2f0d08f36ae168b62aab4d9c8a538b182b9200f9551716854bc1e9d3c0a81707cbcb481a23c0e146207fc72d3e6039aa3a0551fc8a93e7cc0d018b15513edc5e4becc03eb81a8a05476cc348bc745fa0be6c40e4836140aec7360e0b15a759)
(k 7 12 0x77d381ea7170544eb203e42aa700317c8a863150d599b01e1a329938616cf231031a594140f0d1d0063a171783fbf4c38834c45e0de1a1fd07c9e629cbfe0187f59c541f93f4189f8a87ea7c95900d6fa700d6fa7c30de1a69d329cfe1bcc4fd6596cc538860f9017cd3e18acd85316e595c07f8bb862a0e0c4545a0b70c1fd2f05e5257a738c0f45d30d4f)))
(br 154
(k 8 12 0x2f405119fe477a287f964828ba49a28b5c908fa3a5635903cb27f9bd9b02d7966c14042c829fe40d072adb9878080f00adf92b63ba65181a1e2eca1fe45ed31fcd234dc4bc943cce8a99d451fe409539a8382e04ae8d302a09a65e0f909b45d39d0d2d4d307ab84669b784b2a79aa0974c8c1034a11815ff1ce4005fdc49434974241d3c6f05b1dd31fbb86910592b7a67f0020098bfaccfc59ac9a5e424275929e024c6cde71cb309f657ef0bab37707a7654b)
(k 6 9 0xc7d51ab4eb20b2a70bd53fc80d366738ef2038086925038e7cd3c089753c7f790747f9772d4fe1675e0a8e6d405e71c175dcb1528baee0e2a0b808d159efa765)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch49 : ClosedState 0 238 (0x1000220c000000000000000000000000000, 0x65c1010000000000000000000000000000) :=
(br 140
(br 104
(br 148
(k 6 9 0x330843fc502c3c13f555e617e44fd1f0505923f60484a77f657329c85078087acb064145565214f0f4125cd55ec7baff40f91e998a7311f8b)
(br 141
(k 6 7 0xb6166e14c2c5b031d0b419858c23303370661b82818f95817851f85b73479582d9be4243f93101)
(br 92
(k 7 13 0x19b47c99f25f9046ed1c2772fcccaabcc1d83e5132aa15fda03e64f9001090fea60e966603e06464b2bcb22b132960212076512c550b32896662e0880df98aa33077cc9f22bc2504840c43a3f96345e35266029607e40a370143799550b4f)
(k 7 10 0xb0c2169e0487305faa61796049dc17e858cb094ba9330269e47804fc01816248198b9806ca3a092027e02d3c840b03866650901fb724b9818ea08282b1700b01b98285b03651d0f4fe1980b3f98bb8812d82818e85a2d8e27a3a198b9583ec02fdcb3300d94ac05fa1666c500c1403651d4111))))
(br 129
(k 8 12 0x3981b7306f5d5431d2c6400de44432160e632263c81879af2c8de26ca0a0200c1192c6594246503f20643f332aa32b08039d330b0e24a026bd9415106da00b7b5879b9a956c123ceac25716f310dee702060a3a0d91e11184173a269b04c8216c242622ca06d2c00f927ca58fd48408852c6ca40fc8e25b108baa732160963ade770629607c4f931591bd6c244b02cc47a8f131b4334bc701194f)
(br 139
(k 7 13 0x162e3204232020b15e0a04c66436636198322e564a0d8ac610f8b96717360437615e66430a0e5af210500507d90d98d83a564a09861a70b0705c392cd5e9411619b01773990148117a705c3a0209f205af538c50049f3521c8cc960a571321194f1842b410ac0b131103e9e27d489f4e320080200eb80b73995506eba548999802a71fb365)
(br 149
(k 8 12 0x164a2ce9cae291542e6c0587acd940ac0a65157f3bc9ea7058b8c8086050ed1052510366ca5284f7f03a8ff52c0d78d104a78ca0fa7d7ad8aa1f593bc2a95e2ff04f7bf8771c652c332781d5b0aa3ab226cca3b0641050d602e5796b66e2bec1c8b839595537c83ad6621ec20953c778a9214f25418282a85a7bbc04a6eafb5b2b0f0ca0913c55658121b31de2e05929942a8c42f4e03f5e8504a58f61515296ba72420457355990b4f1913)
(k 7 12 0x645c0711864ccb30043d946510566290712c8ca78eeca026210d38b63113c11650e54f41ad8ed4fc719011d02e8b3100249f232021cc86ccc4fc1e0cacc2e0f2b1304f2b06537c8e796623a0a0149e7e30cc4655b1d0de0a1bd6c749b01c445cad043f09eb63b3a0deb63a2da4c2d9bc78de93852b0f611f)))))
(br 91
(br 149
(br 148
(k 8 14 0x3e8776f3c829a52114a5204d19dcd53572c550f81fa248ad49aa0a51b2d7c083a77166bd8efa960b9040b090f282126165ff31d26f604af7d19cfa33a886751931bc07dd78258f7a4e7600c76052ff9241db3e4e62e07317f97f4a557a58295eca425e91f642819bc798a7a4a904f87fd28280fbcf049be484c4e1396949311d793201467cc0527d87edf42f42cb72fe97fc030842c212503f6de37c7ec4f03f6166fb1ff80307e83cc49c4c5ec2abc2504c9fa676d1ab7a0fd3c86c83f46ad282d78cf05fe960a2580a4bcf6513213d)
(br 92
(br 89
(br 83
(k 6 11 0x13bf854aa9d81bfea78c7183fe0fdd4eb81eea49f2cffd92a4a9d905cec3fdc09febd9f6d615e7b054f0552583eebd94840500fbaf656f)
(k 8 12 0x1631daef431029b53c292a4a96b6d0ef31213e828bfc1d97a4f91706bc72f56c9f247fa5877af60e04c76b0d65fb05c021f90fadaa8ef0cff6bbd172f465ef3bd7a4f903ed2c651aa2a1635de8cbde559ed3d545fe1ac7f35909de2793e5f554ef3bc9f207d8bf4d787355259c26b02de8772a5b7542c65ef08fb4b1ac9f202b183c7b36c7ec54a58a94b27c83ebd3e145ea789ebd0b13c3b368580f6d8fd8ffca93b4f6ee07b6805d58fd813ed7baa1655a797f5546f3127))
(br 69
(k 7 12 0xc702c23ed2d0eef08fb4b4f21dde6a8a53c3f78e82194fabd5913f1c9c1ad2f1c5e81f2016b13fb5d9be51f60df37adab631dac47d8d6dab7d2058f62fd8fb529e0d6978f7a8203ec5eb6adb1c9ebc54c084efe1ae650ff98e1fb31cdff5200f94f32b3fcb267144af1af3fba32f43f7538ecfb6b16465677909)
(k 7 12 0x843a119aa6ca782d789e0af4f2bc2c0309a343ad8538ea2ba07ec1277824a414a79683d849524f6dafed9f097c87ec3b465ea04fa18e1fb29850ed2952122cac5dc27b681665b653f542f42f54177cd7baa092b7e6de2c8fa7d4842e102a4f9d53cc3e9e0a0e82428cc87d3c23ef65af4b)))
(br 141
(k 8 12 0x4fd509faa1b5dc2c13ec2c354f515d2a54e032c4da09af9f0169f6a847d91c2c13b784b2836aa8286d17f8585f7375e6a80ac70b024030b650cbe13682cdbbb08639ac0a8b823ef7d00add7f48b62dd78774fc7410d6b6188de6b5b7763938a92bfd9428cf994df60056c1bee1c9dbc24ecc712812ef650a3525e86b8fd8ffcd55518c98ee6d03f2555e90abd0fe97e46d0fd8b859de13bbc2ab2d7859180481352766a1ed95dc4610bab76e1054f13)
(br 78
(k 7 11 0x962acb2eec2009555909dfcbf64dde9d817f9fc9c07e53c27ac97f55467faa59167f3113001658704cb204c3fa5eac93e401f30f5e132f565248c1d2f4ecb1075642c8ebbb0cdc18966102c46058352ffd4a7898460bbe7561a87c4d3f54610637a46060e835bb97ecec3980874eec3373a09f56094b09bafbd3b26c3e1989baf77016141)
(br 64
(k 8 11 0x12477a0c7a95104f54d41d0a99926e5355bc2c9384e927b85fb27537a160497a6aadd780f93541f622c9fb335eb7e6ac356aa7c4c1bbcc3e5fb54af71d3c2a4ed9401d18e893533985347cc591610835a36b5ba98e83317d952a631e4c9f62a16099aa548185ac6f4091dc126fb1e62a0e83ec14d29dc12df9ab1e64e3281ac59397fcdf65e988cf1519f70a96260a9e6a21aaa9a36b1dc74f63)
(k 6 9 0x1b694a463b258039f25e78039f08fb02c33ef1d3daddd2c7454b3ec3db3ed9428bdb7805b5802deca7613c1bed3c5901a91524652d6039f09))))))
(br 137
(br 148
(k 6 9 0x2e7f4080de9eff91189988f9440085e0440c585c0fd36b18020ff85283eebc00ea9944f5c0781213d)
(k 8 13 0xf20b9f44c2d05fafaa201fa6b2eb187a0a06bb12eb1cf8a8380f35442b5a88c859166b18819137d09bd77d1f1acf24d90a2cf414047d0635b1f16cb414e382fd5b07e1435bb80e6a3b9689d57c93befaf86faba14b46c60521407e694db5e327a1695652d1b183ef0918d43c3b368a4667c3b9bec6227c7e741f3cc3f3a3ccbfa316332829c21de15ac3c3e82abd8087c5ff5e1debc1fbe90147b772bdb614644d3c6781cf416a884655a7c5cf81181c5803137d1e828a218d3e7c3c1b67c593d4f19ef))
(br 152
(br 89
(k 8 11 0x17a0c6f6ce4c4f04f830508ecc32623e17ab363090de62318a9630fa7855630bbb277f0164e13ad85b276305fe3eaa817de5a8082d550b93dd8a654de8bdd51b44c9742ddcdf65ff05afa308ee16d5bd5522cb3811aaffd0159f6af7d4b853d000bead8c6d435dd8026235ad848026b0ca4fb16c4fbb1951f927ceba7df47d0079ec6622ff2f40627ea849d3fd546b1718cc42c5dbe8b7553d01850f)
(k 7 10 0x3a02ff6b1dc7012fe03bad87decd81ecac23e078fc4b31988221958dfc1eb6318040f61c701f7a073e015844701584610b6512c4bb5184ba0a5984fb5d0bd50cfb10cde833de3548c329e0c97aba610bc73d))
(br 158
(br 89
(k 7 11 0x328160fb2eb818a7c5acc3e0a0254476a8c2827d4f98cb6662320282213adb181da78c80c8fa2d2c16ec4f0c9176613c44df2394e7665bc5aa96ed71c6354f0515fda32970a7a215f42d270851f272edf41f9cd16ca1f6ed3e9feaa09c5fe089f4650c87e9e4f0a5b37d90a017e8bfc7f376fa27170b58f930224e088484fb70bfd5fa2f43f21fd63310f)
(k 7 10 0x12cbb2c4fc35ad99d8458b54f52e141d32807b2ada880f6707ec76207c0f636701ec762620883d6e7c241ec667c0c0cb58449f790f27d0fb082231989f67c3c6b1dc632fc87633760cbc87661113dc7))
(k 8 14 0x240627c3c51b3c70b3513d31dfc0305878980f650b73e1205a7c01e3ff25ebaac2f54ef651307cf227c243289858781966650fe0faa25f99d5d096f366098785e3c98328a424073e0fc1227599aa2e1e59af4bd093549dfc4cc40884e7c2cef5742911c727e6c0467c242e9aa7f1c110dfe07d9a80fdea8289a7803730c73e2901de82604bbb188990d480fd81f6fe529e0984bc70bafe3f134fd523c3a87074241d16c241ff92c4c9dc74f5119f3)))))
(br 147
(br 143
(br 141
(k 6 9 0x3361d11b4f9a2125d9a20b9f02d7333ddf5888b60c44e75ee8fb76221627f469c11044b4730c40b15edbbd513)
(k 8 12 0x169302d1ff97676e611cb48f95beb03af751cb56c4ea23744c3987c170fb7f5bf6d13f0459f27d813ec4f754fd62a96c6cb418de893e66a9447c24a88e6f3eb0120b1114cfe5875aa96b54a3db760b65a2701fc96ad89ced442ed4444bb0dd53cb3bc22765a533e04f7307e94816b9dd88f583ec649b0946c0d928982617a533fde0d8a40b13c71916c7d07cc50e0325aa21f27dee8a20dff0214d84c47c1504dcc6ff43bedd88c19ba8f04fb8f3b0de622881fa2888ee84fb8f130cf1e03f407d8899c093fddebb3))
(br 149
(br 141
(k 5 9 0xb7a24a3589c02ebd9eaa274f19e1605eade898b607ec2f95d876aff0b09)
(br 92
(k 8 14 0xef52b1d2c085553c63bd1331c1331d2c6381fa95b4b554f0d635e38558303ed6d2fbc9312e3ef4c707c0fb0420fb554f021551185b10aaeba5f7af45ff5e04caa9ebd18e5214d7f7f48c7290ee9e1bd3f6d90b1327144ee2980ad152c7e40b09f5e43de1096259d13b82a9083ec6b5baf650bda906f535ed78e963a33896b21952c65338cab2cfb6b167449f3bd2c0b12cc70b67db584baf0be4849f1ac19456a484a297a3960eccfb6b288674f21ed09)
(br 78
(k 6 10 0xee090bb37a7ec124e12756f41f33c8466709381ac2d9f79eaa9e262784c09a78584912d3c4f553623fcb6184cf442488ef4cf4f13259d0b287650c30ed10477a264a9b83)
(k 8 12 0x13e0cc9373270cc542c3cea4f37d130e826099280909d4cf8aa7809d49bc2c0b02c61a9090316bcf299f0c4bb2725bd1764f909392673458ee3a21d4c14f1e4c9f62a16023e45ff6f1626024eeca3a0cdbf204ad8ee29c719e9625908d66fb13154f0df63b3a437d849480b096512f784b13037d8be476126789cf867f48992de80b00fda59f063b5bba9475952ccf290a4de4a09602f967f9bec2d94611d2c2ffb152c34fb144b157de782ed48a8b77a6fb9f6b09a363))))
(br 137
(k 7 12 0x15ecf4b03f613eebc6bcf13019678199f0fd9542a2ff2903e152a8aa1fb17f80fb1542d3f9e4587c31359bc542355e9134f0678bffaca40b579d665cf4b18c6219415d21fb5781975c5fe439e2766148cf019af7d17fb2a7d2fbc059d6521fb03f06d602dc432aa0f4644b27a7d8fbc1f43e329612d944c7d14abac73e2a1886723ecff607eb183d17c83d8b8121b307)
(br 146
(k 7 12 0x1d6329f0129e039aa2a58c0a11b135466f43ef481c4e08bb89d212a4d50563cf4fbb1313e33c9c4d8c75aa87c84ef09c220fb155d30601f60715779080fb77af4678993b19481d7581fb1389a7ea988831d3bc291442ffe102ffd5114f63c7)
(br 152
(k 8 11 0xef581d170452cbd37dcf8aabd0963e03b3d541f0110b4fdbb8c609f616239e4e3549cd577092c63193e7dedd89822070943a3e83a5830a58b41fac072584e1d0614b4907eb770961113c2fac2707cc79e14c744e0c84f615b18d26f72e7c2404aa896d735d021fb03892136625803f5258c3f60903de83e2a823aa33a4b19389988639f0c6530756e7d84098c9484b3d114b3651315e121119f7a273e16088320652c4d3c3b9f52c24ef574b3cf130bd5c7)
(k 7 11 0x2c51275e8ef095b1971c0ea8bac610c7de6fb9f2f4270397a1385e7dd898771e82277075c52c2ebb8228a261604c22173e05546160f65c79312c0881c77ac02c467f1c1981385b1b2af67c08b082d6627eb0902d7a355741f662f64c1958f3c2c0bd5271331))))))
(br 154
(br 63
(k 8 15 0x2100da78980c5fe000b1a5b280c030a59fe5d07cf8d8494e018db7822d3d8c6c3b8ed602607b3a70b3a721013bb208087c280f03dac4226367a0787b7628827660087c28132cb189e01848797b6616554592fe828d9389f67d8c6d61666f9014b12c0137c8e93e031b2cc031dc70132098c146309d99f86b2904f5409828054ff9ff40f9031b27310744dde874143d018a412018287a2282027aa353ac8c5ca3660e8de1b8bf21459c132d9907ec284a5104c5a72b38083ff0267f6e0d83ff13e503270f2b)
(br 77
(br 108
(k 7 12 0x189f874192154c7e0df0ab61eb20c8b61af14258cdd84e0963313f061c7030f688a5adc187584ad8c38ed63a5da1437b3aec7eb61e022c8cab60ca6ca4066044f760cb5808591912c4f546c078c5bc570d66fb5135ba7)
(k 7 13 0x4c4406321d9866c8513ac8320ccd8d83d188cb8e3a0e837ea9ec28c54f676a3aea4044bf3d7662bc046a3214b0a27592154e1b5504eb20c206da2bb797fceb308aedea5552fe86103a30aede63360a0015b06ebccfac61116360056c3fac0c5b004c400938784b011d00c014b1b65090258c98c04c43a165acde7a06fb856ba707))
(br 49
(br 78
(k 7 10 0x1e60f41e9e078c808983644c9cfc00dbdc474c45b1ac5b12daebc5fe0f59cb68215fca30abe44fd5b1d06657d103bd60604bca663113271b04c10484f40405fe427b674e01fac0701d18060ef59981d6f312b)
(k 7 11 0xc4638c808469b07ac76b191b26c130f0625a32560eb2b130f3ad3653b2d9da81c0f7983f0f010f4b603c5feb2369ac0eb58bfc071c0a81f4a2fb04fac07b398e6183012b13e19290327661056333eae0bfd6a2b13a704c130754b46c60849ecc00fdb08c21ffdb93e8898a71acceb6c2ae1e3c67c256d1482629350427a03f7a20bfcb75e1db5faa01c76b4b191b4f))
(br 42
(br 108
(br 137
(k 4 6 0x23adb1cde5230845199f57)
(br 143
(k 7 13 0x7604404533e2b824063769fb6127c76122eedc63a2221bc7a4aeb710367604404533e02f90953eb19410a2cf66294d4d116ab8cebb110642d76cf848782e889e8076f05c94edc32cb0812148c85212b088cf93e0bf4a23b47fa5d5311eb83)
(k 7 12 0x108eb7818908e8fc240c52c671c03a32c33398832650df0641908c6d63a4f8c2661eb6124f857a58ca7fb468b582919bb350c73ec38e020425b3f078489f0103d871d64a50642413e2f95184b183cdf607d78528b102526117670a73e2cc84298cdea5ac80c80b552c1929c71b)))
(k 8 12 0x13e0080e334f8aaf64c07186c266001a0dd8070656233e2e02f533e18752a68b0b998e60a39a2c331707eb0241e08a07faa424564c27c243c222e047ac0084a5d9b2811b52cc220e5380ca529f4461032fe836a7a30068beb0560e116131059b0a40115888c70131c6d2c4b070060aedd44446a328a922b28087ea2961584b0115a88015f06c25d4ac8bfc29ddbd9f0909ba55f094ec32b9f582d8d808a5aa0f405667da74b0519))
(br 56
(br 108
(k 8 14 0x627e109e8987a1dc704c312103d6d641e84e0cf88e266014fa7a977616ade7e6212d6a7e08ad43d6c4c0420f145c17ebe818ebbac441853f7763175a0827610f5b0664a758884a27aa4f9d632a2184ffa04744e923e5041f760c84aae17eb380a1883e405610c4d109c088c18095807c938136315c3c52b61298caf19ea46459b3210141e09b582a427b9cd9c0412948615d13d51b13e52070ecc29f57014469f13a7)
(k 7 12 0x26c07a281833aa018469b26e0c4409ea846061e1451400e0cb75464ac4d88c3d666a8c8d8220969fd38a28c80808a2ea8114511cf8715708cdda801f193f4d502b33294c44c0c8c290a45406d519064e57345803b327ef58280a0280a4fda90ac5c29d2ccc0ed982f59d6031900256a79b07))
(br 143
(k 7 12 0xca267d5edd80c13d52893ec37588c6ae1bad3cc3758289e0ff414d5025461409c700daa223306638c2de1b00e32052056e6ae2889e809190110fde88dfe0cad40a9fb1ff875a782464df67682027ab066a93f47e53813b5d51723c0fcc2a8d99361913eae75a94da276a07602eb1130c32ae9e51828c7288c9d60609f619179f090f)
(k 8 13 0x3a04a8b542917c0c1d156a82f99860784b0503824644c0f4644e140504b051913057a58e83c64256c19013051926c337a32d99f8d15b1d3104b048cde82bde976fa7a096324f88c1817ee8abc61d76b1d13e221e9f8e024d896325e8483204878090f37d8335e078659c9d354671d3ce3346145551821194baf003ca00af80127f28c4859c01f29aa031ff842b35ea580490d99889828d8621bc643d9b1e67b660a0d70a20acc84f41c071c4c219574fa7)))))))
(br 77
(br 175
(br 149
(br 92
(k 7 13 0x4b7fdc289ceb0905fe03264764b090de9647f80c009452cde030907d805f581823eb091523b0cacffa32bfc247793d9fe13dd62e1959fe3a134fb0fa9ede96b75e267ac093b154cebd4b5912ec427017b20a967ffa85b68ded94baf13)
(k 7 12 0x9f6cfbc74bd5017c9bec27ac27a58b18beb3322c09eb03033d9f696178e1842c0ff878b3fc2fdc767da584b28c72a6f75427ea898166a9a8a90bbd031264fd533c4c1d152177a0602f1c27d84b2b1ae8036f1a827e8188b13f7aea46d4f0b1b66c142c8affaf0b02d949b571946dd5130b603ec2c3bd6378746701f7564ec213030f))
(k 8 17 0x2e03c5e4c288c4fceb18f1d0a066ec63c714c36d18fe40fb85513d063623adb46386288a3069d00a2e2d70bf5035f75b689657f5848f56c3d42d8427b2a581981fa92dc44b11c71d010190913f5865c70e605fab707324284e620ca126f93eadaa8655b27df58e80b6d0130a09f6b63bd61e11feca04fb0b0111fe71bdd51764eb605a6d7a18d840f0b6500f27d8585313bdd58501d0b63c73d5903d7d590ce2fdb18208581cf4de0200e027afaa23e83c378bfc6f1ec289bb107638ba7))
(br 168
(k 7 11 0xfa021e3ed3898010f0e85b7da7510740de329efbe6be4d9aa9b2718e8fb3e8520b294dbab027fb2bd8e15f4a091908e161932aec08260cae93dd82d1304d9c16ebc2f5536de065875b31c2d5b5f5d02d66d715216ba0513031b)
(br 182
(br 149
(k 7 11 0x3e157a05e0c0408d6617aa9b35464f4d131c0c0184b798867bd0085c1b82acc0bc7e402d2e8cff6ffb8524cbb458085ebc65a789e32653ac4761030906d0b0ca97aa7fb15fee1031d810820a1902cc675968e83bb35d80a1967bd26c6501aec58d56d3790e33918b632b3f59662313030f27)
(k 7 11 0x5c0f31c764cb309313b33106227130b64e0fe4132731eb0f0e819bb00fd502ddf59160cea91657759866e1408cde39e808196f0fc3c2f938e8089380593deddea808b0cd88b5509ef756140b17a17ab8e7ab211663d65105c2b8089b018b633da7))
(k 8 13 0x559f5819c2633cecc4c13f582d44c9c07cc2759313f1f413d9c98670164f8ec2138c42703eb2d413e4ffa67214b49c4c045b75ac879de7d0449cb301107db280e57c8c8c7619b19ecc0403ec044e6abef9800f0aec223f650aa7593ec2f544d858640f7ab30a7a063d63d17003d899c058d4401902cebb0103f9a523a7bed38408b9e81bc652e3f270f48966f0f7863f70a5e8a209dd99c64bd33d9805819bf946217bca0639968e56d3789b61017ac0d9e9fa1e4e00dec2ce1613030f27cf1b))))
(br 70
(br 168
(br 149
(k 8 12 0xb606a515c5b6d0121fb025be94641ab1c2433a798e1e6502c655ccf066bccfa506aa3a24a763282dc28b63b4a09024ce4083ec4f09f30aef32add79ab8e329609f24603fc5f907ec5c230502c0b0302f54cb6602d140a0bfa07fa2e39940bd5191317b0209f96ce0b93ec728185c037a1e00c242bb385847a3e6f4bd1cb7a021acbf63133e59c5ea4a931c4fb0db8ea9bd0b4500c6a4272d9d3c667c4f01f62fdb99bf26adb89e17faa54c0653cdc0ca7b98bec22b54649f62281233e60bec05d9952451927bd5d)
(k 8 11 0xc70cbde07a703f90f05e9c013ce9c010de0b0652b1c3d6656fa260641927dbcd14ca4f17a1ea7064ce004640145bd2b79b981ea779b1cf81a83e53e2fd003edac093119c7790319f8c8082113f4c4740fe4018c9882bef9af8194f822994fc644c2d832cf3e1303010740fbf31ac0795307a51fc9deb6fb4e09f61e1b4130a111909c0f8f20c74f37d5d01ff8fe5f437fc79d96602464df201c65663ff132b51))
(br 175
(br 149
(k 7 11 0xb0ee38520b0301dcf84a786abd9d5d0bf6279b89e0227b38284f02c4f519f090a2121d19c1733b0de8186ade8b898785e85af8ec1de380ba2ae518de0fde88d5017793c01bdaf4b0c7a327ebdb47582e8818e60b02daac7bd197bc4c15eb6429e0ec2d1e4f80de9523b0a99f17c9535e3b5ff85754cf8ef645c338b40fd9f0bd07dc7e78c4f07c84baf85510919)
(k 7 11 0x1d61445d9c33c28779ea8bed38c71931806096a65719c75f032ae3452c7f27a638d527f5b88d11d1117e8711c5f4f4120fb3e220e9f47d9f12d7c671de41f4974e27a6e7405fb52a67d26d5d8dc41303a2e06222584b1d5b00e093f01cf44c2d8ea7c2d85af8185707a7195101))
(br 149
(k 7 13 0x650766531e753d7400b2725bd3b0a25f9018bd3b9b5702e2fcb3b2d9896289142431c2c12b62b6d1442b0249d4f64bd04b7a1625ea944ec1d858852b5157025c0d2f78969eca320a64f01730b47427d8af4f3706a9949f20fb1956c65364f01212c426018064ece09f2329b01bd050041b8ce5b0a562144c4f09b4494f437c98eafb3109fa00ecc03bd6714caa672d270f)
(k 7 12 0x8f0b944b30e96617eb3103db317a700ccca999c5c14f545a3a0814111598bec2988dd8b9e8598fe59c5d80d9c5727d96817d9b8e8b38502e1e6f1ea25613c27a9b9cf80ffa6a7f660b9cde43a0b69e123196c0c17024644c3fac5713c5fa0c58e3217795f0c61d13cb57679c7177020ffd76811701f64139a0474acf4012322607819f90a14d8e9cf42d87f31e372b5101))))
(br 63
(br 175
(k 8 13 0x30f170e98e018f21d9d0f58dc4018e9e41479214a27a220203a0f7331cf81e318ef585ff05ff8bfc5c044e07897170a31e39eac827816e2a2023783d643d0780747c859ef27e831134f638ba713e2901630a7cf9952f1c162de96ca13feb167d813c044f5117fb3ed9ff3e1218e00b785b0812c79f0314d160771c8b13351520af2cfde9620ee38bd930b4429e26c6ba579940f52f544cbd0482a41272ac61676f03052bcda6500fb13d9d44a30b9f19417e82c6a1e89d167c4c09185bc6703ec13990173e131527030f1b)
(k 7 10 0x1210840cb307c28be2780f9f932f80636124997c0f3aa9766378e620e8119f09f984a05898090981878253b04f07c89ee64a260a0193e12b100b099f27c0f1c128fec450fd9524ea7a9a4c4d746c9cb309c09f68a2e1e939f02709818043c6c06c265b0a078cf664e1d512b))
(br 149
(k 7 10 0x1cfc0806d643813334f06ab999a7ceae84dab9d801e3abcf9de0b2789878330cd3c9537663192c12ef71c9f2b872f413ee7d1457b1d2ccfbc1db38516727ef6a409deea858014b09297e6059b42097ec6b17fa5b3a78c8bd230f325ef124461935354060089f61af99293e41fe158d6b602c4a264ee60cde627d928bd23035d05)
(k 8 12 0x29c0f7988b17dbce9c067ce9c4099acc1e095cc2fd7993e4adf44c0ca293c0cc2cac4527d2ad81907959394f8e079e68a0af2de69e0ac442b1394f8e1e66fa798f3c7a7639f0b6078980bcc00b583f93556c27b3bcf1df69cd50c8190643f612e895fc44c4f13c0b19d55d13c4f0f02d0e4f199f2b5104ade5e898388e9ff4ce3cde8185a0113a623a00c04fc0d46414634f7df35f)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch113 : ClosedState 0 238 (0x2000220c000000000000000000000000000, 0x165c1010000000000000000000000000000) :=
(br 140
(br 139
(br 158
(k 7 12 0xc91169a3781c85e4c5f49160efe851bc2e8b430f2e61bcdc5c2aa0e480b7319fe93165e27827d20726c654d170655961759d767160ec9f21549f3160160a27d604dbcd6ca02d55672604653b4146ea0ab96a57bb0169e5313c144505abaa8528380f5f860d2d46fb1053f65ad289c082adb85b2447c996cc9b4d8b21)
(br 148
(k 8 12 0xe65a2142f910a164f9409bc58eb0aecfb1c82e828df9dc9949fa2e43457da0595cc16e29942a9db6a72130507340c2968da36ae9e07d75d61967f34a368cb8685f701c399d7f8b2100e57d9044b1541d1ff8a03f41a0e48347ebcc1fa270a2086c492a95f641c318a3947ebcc821544ce2afb8521214327f0b907ec283bb2c28c3650787d9bec414fd82e4ca5f91ce183986027da5f90cbda720fd85a5194853922c07d83f4f20e8ff81c9)
(k 8 12 0x8104fb1f0164da6fbc59081f4590857418d8375981c9014398991ae4b90b97313235905e19174501957170e7739266c585aa86805154bc7217e88b550b07e6c84791c8392ba3e66c6f4d85157154e7b47c551d76a0b85a08bf7240fce8215b016b50397e281ffc7fdd21e6d41e07240325ce48ff4e7b4790b5513a427986d03930a5a9e164a20ed3537166e278324d1f0469b162d4e433c2d544c55072f21ef)))
(br 144
(k 7 11 0x96211367227e3b586f0126d3dde5e3781b6f1522c1c8bef37015057253dfc011cad37a5e83ec015ea68bd7fc907b5827ff78044f0d69f921d93ec54bcb47793c427e1a6f426ab89f645cdf79da07969bd3dac2e8cbda4100a789b4fef2f1f)
(br 149
(br 173
(k 6 10 0x17ade079c8036f43055c9b3811bc0f39011d0c3c0ceedf721a00c1687b59c817430df20fd98b7883c90deafb3702a621743811304fc96f325de04dbc34dc13f25bcb40f435b)
(br 183
(k 5 8 0xb3c98113ec10f1dffa0260b6663de80b810d0fdab8ef3c85836d79020d6387eca4b9579b4f)
(br 193
(k 6 9 0xde260a84f2d7f1924f068aaf5bebc07f0b8bef3726c2aef0796b58725b068fecf1fcd11747276de1fb1331)
(k 8 12 0x132f2101e371781fa21156b0e427f5898d1130d310e43907d8bd192f53564b32f5344feb1315cd10462bc2261b020b55427d8ec5409e5afe17555e8179690d3c169cb78aad86e459788b0d0dc557a2f02054e43703c556c03dbc55ac3722cbc45868372f155e8bc088b373ac4f0b550a827ec0d9908bfebc393c8720aa725e424580d05458429eaabd1060a0f0aa1e7f2f156b8ff81eb30d6265e2ffcf))))
(br 154
(k 8 13 0x340505975bd6f1762e6c9b192b62f074f03fe2d8382fe50127b289a16ade1a0104598dab7d9b285e17862de1a0b66418a7fc5abaca0daba327505a620a729e328620a26de845e6818669bde13f5161a46260838e3209f6b60159b2a58720bf25b6f007eebce2536a26b7aa8687f6609f62d0f05ee627e90f7807ed17452ad83da81544cbf1c5d768c9c80f170bc840effcded9d0bd645b93369f723785e325ff2d16f5ad981755458382c839c60781664f35d13b54feb)
(k 7 11 0x6fed45809c582d989a1622c265e2ce2e041c9e05bda0e4f0660216bae0a45998a8c93a96a78586668816072052c1f75e0164786154bd920fbab20411bdaaac84b0f6aa47c23793d740ce2cbcc981b513b37300b92333796a8106b2fb5150702ee4da968027af936a5e2fd4f5b)))))
(br 138
(br 144
(k 8 13 0x1c83e82c605428d1fe72020b11fc9c8ffc5c09a78fb18475b0325887d8c1fa72d27e09e3e1ca0fd27c934b5a46912c7c1913f24e5e45707c76136e217f87ed5f940fdb3eec2bf2806afb3901fa26c045bd2416f636b26c4f87f464768c8f89a04c1fa01e3934b5a4ac0ee5a162627804274fd8c4ea5bcb48136907ed493e4d4d85a578520fd4cf8ae640e32a6167aa9f0b13e9612c2ff9f0fd85a0067dac9f69af158c857367631acc1313e0fb0fd84fb6b0b09f62b12c8a299f190ac2b3b01c19299f9b157f)
(br 149
(k 7 12 0x812c5842187cf80abcc081f4b0f22b3e863201b027f1ff3d0ac61bc34248682383159f43052c6af0d6c610c3e7e166c31d5dad022050ccffaf029cf8fb5902870a32b20de162613f5920ae160f9178101a1fb00ce44285b798d98ae31ca407ee6d5c310cff81af679c9d857190a57439170721e148caccf859e1058bb3e0c4d63e1022ff0fd8db9ec6b339134f)
(br 154
(k 7 12 0x2331d2c00ac95839991d57605615ac1a1143fa7599599f3248a0eb92561cb7ac8191506514751d57432ca4eabb923a8788a148685332325a0ea2b46c92a48a3208d5ca9750f599f9b114452ea48ae075918c34b1e749d2d5d0563187ed5c3c0578e8aae1c82eaeda36b4416e59a3334a52333e188ba7539118452d14a9945191173a4e80ff312d5d9f134f)
(k 7 12 0x1bcdd0de0692019cd98721345feb21fd341b66323783f6175b432070b14b0a1b45fe1fb679ca789215da441a28a88a5a32648159d8f2ae5a329e0185c01d1952ba92708e440b5a15646419078ae0ece4ae1fb4281cb45710ca43f95f22bde0a40c350a07599b0e4149cd2872368c8622d5d134f639f))))
(br 142
(br 108
(br 148
(k 6 11 0x491198e6a02e5f9e72069231308c2c9f63500fd9189b1f585e10c08d813ed24ce5ea215ee40d44c04343681d8c6d8102e07632f02fd7b5038362ff21393d)
(br 141
(k 6 12 0x360d2d6e4c79f570c6761f454358771db86edf4545ff5e06cbf3c295765efb6a721f96aa55b638d6722d72455672f13)
(br 155
(k 8 13 0x657585513230a4aa879f04c2c653901dc41967dd7921967dd7174603e2fbc90a5f427e8e17d29410fbca0988c330fef5e1ae81f2b6181aeeed47b07c315be9687d0687f0c1f2b06791b1c581c8bfc39075aeb82ff5d9a43f6faaab227cd20739e0fd898bfd8c2aac8b5d67107275ebaa89f65c8687edf4b90682dd7393d172e4b9071dd94438cfaa72679776a17fcf8a953458bb6b14d8df41f0c14edc3ec66703927c80e8fd53176a6fad6021e59c0f94a4829876b4151)
(br 162
(k 8 13 0xedb9292d40b3d1304d721a16c7b720e0e4ec332d41c721d40fee58a83716533e01fd9f05857962a8b2d41fae8c0b7862ffe2f5816bd63ff81c32d01fd798fa1fc3b90de0ec1ff57c71fe82c6fc89fe0b1bc04392ff87f67c7683fa239f058160e08dbc4fac547d0fa2ab63485f60d44d3e02d6a3ae06b4a0e1949fa6303fd6528243bacac4083ff0fbee1902565a3289f7d32a0b0d445b08ff7dbb10c6c0f9f51f26b833eb57ea9e18435b05ab7d63180fd2da05f6ec63a08db7e427fac36b6638392d5b7df3155d)
(k 6 11 0x9f61fd1f21145a411f60f72c7001131735924f5f4679c83fa5070a63e3e80fe8fa0a48b40263eda820da262ff0fd87f9e04e941c55743d7498e82054d4340b077163)))))
(br 104
(k 7 12 0x1249f1704fb2eb19029f16ed7241e2a1668c49106ee2e9a16524336bae72424b1a1d74541c2e58756690305ed22893ec2cb90549f6175de2c1c22e050cb72f289727b6b6635d660934a0e134d170f4fb920a5022eb304f247fe1f0fa066789b485b87118b772b3152b)
(br 96
(k 7 13 0x6cfa16df503d201d749f2e40ff16cbfebb920f1503c045cbe8bc21ed44607f50f72fb9256016118df721a1e2a24808fa5ca695ac88b5d3240f27d85813ec2c9fa022e9343b973769aae165262c0993f43b82d35242487d345f724fbef51037dc868789a3d0f434812b8d33e1602172ae5a89a6958b852aec090236324c947cdc842725c916ba1a7a0be2cb56f51b3)
(k 7 11 0x13e1f452adab8380fbc03068ba0e408d89d17649e8dea3660acd7068adc82bb926806d4cf815d70c66fd0db955170af540fc8ce0d755239f0da98b05da90e43f3161b03642d50ffd6e2e45d161a7b662b952b90709f60601daa1caba7eec27e93ec0445884f434c597d9827c3d9c5adce4dd8a96b8b28d3e4fb15510b))))
(br 122
(br 148
(br 104
(k 7 10 0x146608ebc2c01694ac661dd5e4616521a8aba5177d46f1f0bb56c60a08d8c2c0c05259636a4580aff90fd9e2e105f4b6a0fb01417d28ee7b6a1f90701507c9890c1686d0db4218c6d40c5772415bc053b9c3730204d05c945db8423e7a22e044251007e157d99e6add632dc62211f7f13)
(k 7 11 0x9ae41701d44640562b723e5ca881876c38460a28dadc85d3d2887a76dc87c146439102da26076e2a22bcf4e49608f93d6d1307d97207392967a4617aa0f47883ec2c4c288f6ac0c574141e83ec2c4ce4289a2266a098581fb144c53daf0267b0a72320e6c4150f55ee4b513074f))
(br 144
(br 118
(k 7 10 0x439267ca90b1f4790303c7901aecfdc8616b97a8c5cf6863615c85b8a78014d178d67fc913c61e4dcbc828ed78d1f25ca6807e6e5352c7c2d8e51fe7f2c5342b2f2d04cee09cf813453b8596277392c42607f25b3fa54b6365)
(k 8 13 0x19072ca32dc8641f22ba483aea85ecb0e37e46b75192d09a870c83e4c30cb19861979064b4041f16c72c601f27ea686484f42d0f8359ea683e4fda905e5b0e170f29a2d0d5da3e32020bc6a9f4913f0e192d15c7687fb3ad63e2a0e1f6e4439da322a374a5fc379347fe13692d214eb32da97257071f2b035c28c9c8571d974e7b45d768195d01fb0b6bc67b4e47c05ea632c60c8f9a86b392e4727a038e5e41c43f6c61ff9e5245709bac655d2d0b4f))
(br 156
(k 6 7 0x6527c320f8189a26da89f583e0ac2a3eca2681f653eb071d6c63acd5245a0d465235b3f82313391f4f)
(k 8 11 0xdc9206e9217163b44cb52b1ac1c7c75b1bbc0e58fbfcc09da832073504ce47c109a8392e8981c15eb8b026ca759a88c5504d8ce47d253c0a8382a7f2b0428cae9ca7807118c92319051c61907011a3f41724ac3244b07f82a4816ebdfd2c67bd941c9e9920da32ba72231300a2623eb4f1f0d6ef0f828d6158f8e60ac147c1fe920d8567b0e2305401e1d34041f07d34afac3d758eb098582672c601603e595744c1febc94f8b2d))))
(br 144
(br 100
(k 8 13 0xf9dd5c6bf69c838935d4a4389d4d3ea2956c633ded3bab8d70fd90e0b54cd69f5eb5393b04fc90add4a406588a622e5f6d6ee0eba13ca4161581827bef6916ee0e18c3ce5842b8a4571b4a72c7cfe1468f9e3324b417a143f60763399f0e21dd34e2ae7a3909b6b8e15d63ca16a78ac1f3279403f6723617cea7806566f90ac31abf7ccc97b2697fcdf6308c36e1b8925be61585d7557c8bff93e20ae9a6e4e99fa0f55fa724691f79b9)
(br 96
(k 7 10 0x2d0785657b312cba58978724b12d743bd197bda989e2eb18b5752d6e4ee5e2b972721e05797db663e2581ed75707fc387176e6ec4b21ed62c5a89972ae5615c276a2ebba7e485cd8a597256258d6ef1607cc9b93d574d)
(k 8 12 0x7e42fb1a89d27d1f30f9245a69460700249a90e61e7ec45715c1c4395819e28710e7231d5c16d79cabe43cf103863a52901863290db96a903c300c0337da1d1f2bb3f721d8439787eee4ed588d40fdac46a0b1309dd70b04dda77355d1f43eaece83e792f0d58d845b1e41e51f62e87fd4e9f6fa57b90707c2907d37dce86c4cc7a3630d6723f948163f94872da21c87f33ab19aeb8263f94aee49721f2d41c350dbe2870fd86b467207c7577ef8899783e570cf3563390f9f4f)))
(br 148
(k 7 10 0x96330730381b9039989cc580e0fdc0b283b42b3c1fb394f0acca1198d3c960640f903fa2a04cfe753c3103e403652bb91f05e9e02826ca418654f41c9811b20481172e60e76202cbca0087d3c8423e53c4f0760fde55d0649eb210b4aafb04d3c213cc0972132b65c9073361c61f947c8ba1a0e69602fe12c5f69d1f658b3d)
(br 150
(k 8 11 0x13e1f44b1b47c81cbe8993f78c028f89ae692748ba2b87cfcd8922309f55cd13e40d268bf2921f930cce08e7c36a41e93f409a6a489d17b24f48d9414b4652851841d8c0e43f62ff0733f0a363f8344fd19c9ecdac80b2cf63393b1b01c721cac9e8462ff823d735c1554351ae1fd0b0703f6a07cc4e5944c0b10f921c97d182330b1ac90e5a0ba263e368a46c36d585d6d0661fd231363159f4f)
(k 7 10 0x3267c2b3e8541fedf45793725b3604c5438dc87a6a0e0051563076325b7204f963593d3904310df43e2a6496dccd831e4ac83f8f87e47d10afa1fca0e43d4c7fc92d0da320f11403f6328aeff3fe82d0f1146455dca6443355d5310cfa63c9159f4f))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch147 : ClosedState 0 238 (0x220c000000000000000000000000000, 0x365c1010000000000000000000000000000) :=
(br 135
(br 140
(br 139
(br 155
(k 7 12 0xfb6e83aaadac282371aa8025790f68ca2fd3904227806ec5fe2d405a781752a60521017170a0ee2059941a598ed05aac283bb80b9302d7c12b68b217edaa78551fcb240fa99948425084e56a2a8593e43280b1413c5ff9e075a90875d5aac2b7ff5c1912bac254fb7067de7ad6ec77e78d90d32da908ef55854513)
(k 7 11 0x538b0b792b2036cc045296c5b3709ba507dc983a1843c507c278fa081f77a58393ac9b521004ef005af191d75e9a0302779de2e07c649a0243761655e1659809de1922ecc05fe974a25b7ec826e194658bb32680a184f7481fcc9eb8a56581b30df605ff3a39d98960fba543218513))
(br 154
(br 143
(k 8 11 0x13493758a59a48ed13416f14d8a29c98dd2ff9b81ffa384609a684a483f4e109a1fb09a12034707e800e8edfb1ff84992c5147b49a26ded204626ad67f6126f91348f010ca124789b0826d2ee94b7988aa00e2b74dd0ab771ff0fd99203f776dd4937c8af296eca424e28df20059554013313e12f026c7e4a694a503065b50937c829dd00c7fe0a63fe760e5bbe914f74a4017448c4a06be1fb02661490da26021a2be1fb017bb8fcd294f081ff83892325356ee403a6f59924d5f4781)
(br 155
(k 7 11 0x4323b9591cae68a1186491cfe6941090c8c9fa1c34ab513ed650cc6203a6c72823b54c09b29082686aa9e0184c27d93caa45e1b0826030ccaa459748b86c33a51ef041207144d241be4e486ccb52ec3f604eef8475e2a182609a797cdf2062a7860d2d46f92d7846539138f01)
(br 161
(k 7 13 0x135949fa32f6825817b45365b944fb16c868abb3a2ca75545b3dd4486050a2dee21c9a2af21812a29632829e0489e4513c24aa3953c238be99d0a31e27d8329e83de13574b245806bf3a17c0e6c28c7806be324e89d51194fbd06feb4d815046f4d8bd279bed37da1da264b6f27c8195bc4fb400f9cbed4f4b4119009656f4d01)
(k 8 13 0xe237fabc2471708651c84d7a0b7852512483f63c06553f700b5e27d4f984a089a048e5045fe1063ff02420f5365536a410f13433240289865b52bec6fda380cb14cb5e9e96128242b62cd3c4d650b33913027a58ca0acc24b32cfdcbd194904de565038f6a0a982ca59be49f29ebd01a92f414dbd05dfee648caa66289f9626ddadf684da08293405845ab7837ee83bb8de26769729a1becfac24a437c94a13390331))))
(br 129
(k 7 10 0x27daf42f6e8090db5553246501102077a921617b0a07360bdc424c285f6a269a0bd9409b2a682f292782f7a89bba5257362080d599d081b90dc901a269a6c9b40480cb5718ff87ec037a81b523f92f0b371745b13018131e1920632924042c130deba121a4f6902a65176489ad2562fd)
(br 144
(k 8 11 0xb62a212f006131fc926b62797c28ef27d89f7a2f5253632099786f134d6909f6bd22c17c8652b09c95ea48bd0381849c92b9b053091505449c92b0a66b834d808160d62b060df60fd1a5fd2466f534019342d72348ae6fbe3c06f09418fbb0856c4d2d80b27d49c443048389c2837a991e0216458046f298a8389bde0ca7b48030b0094d5d190322ddca697fc14c7f31e0983f95b85172b37)
(br 104
(k 7 10 0x1cd845a4808584dc085b552f85072780bc904d072f13536020f98f0ded22f0925c8cc54ad340109257922f9313c2b33f77437992569a920bcac9ebab62fd0f69e0270b1e2697c581615458afb00b57c89c28ba620091e8540a495e4c99063ce147b835d087740b11a48f3b902807b97b9b73b3)
(k 8 13 0x218ba0b072d4229182ca4789d8840b85847710bd745fab6121a0b67653362cd1e52a1817e85e58a8462e85d491e5b02d0c3c0c1092421b3c91b856b301b66ba2fd6502119325957471166ca2cea4869eba2fd0339a03286614f5def00cca114e202bee42ba2fd0d230243b391956aef194e410cbfd40e1cd9e7859d585fa7353ae116ac39a9191fc451fc89eb5027beac0d5a926a5c41597a45cf251157a063bcdeb52e57fb3a459b8682b370545fab3655d0b13))))))
(br 122
(br 144
(br 143
(k 7 12 0x34ae67d2465ef13e2a05415839f77b7f424848ffc4987e87ecc9399243f213e4d15ed3fa980187ec19490b0bc3380ee43cb919065240b00ee41d87ec09d119839f03fbc0702b765b0cb723ff091fc17b9134d270bc16f943d764e09fa20a3e4545c87b9c780c8b89b48d20bdd8d2dfd1a57c091ff8694987e87ec7313d2449bfd84f732e432ce34a4bfe43f23780fdd03d9c197327d11f)
(br 155
(k 7 12 0x2a0e1c83e02318a85b17c80fb3b57938487583bbf8c1dfbd964c07190c6727105fa129e0f81fb150b63e0647c9c03ed8c5424df3e20c85fa1053c7ca949ac49fde0541dde77a7bbf427b180401f612c62a6f9a309c0bf5941c9e328775ab2dcf78b81728f927ab09047c938481fb0b07c8094f0267c150b493b4213199c045fa2e4240e6ad6212ca25ef87)
(br 161
(k 7 11 0x64df67793c940e58e8c1cb2ae8071f19773bc0b2790acf33d8c7fe0593c3fd7ada5ae89e258385d4b0b1919e3ff02fd00d4a58960eef4d1301cb185d18318ffcf216ba058c818d6016975e0fd00e8eb60c84c16c5fa2a0efe6f71)
(br 173
(k 6 10 0xf9f152169ad60af686fb0bdc93e0b779c8518ffc2cb9ef0300fd8f3b40b87dc8c632899c93848b21383ec016b0640ca185a485d65ef77)
(k 8 12 0x630263c1f01f01650a9097a073de1f9f305e4c1af3cf4058c1c8a972399300919ed1c80c7807d9ff6324fa68595d02c647f4fa6a7ec0ece4643285c32b967dad534249c09c7812c61657467192703bb00e4243016da05bb9387a07c5484935e8b50f4f77a180207eeebc0a8f83bf8d93b07c0b455ebb819268a83db49c4c008547c00a68ca4d17ebf82a0f8ee021e07d2cce937f63065ef7709a2f7206f190f3287e43b6bc2f94d6b1f27095b)))))
(br 152
(k 8 12 0xf804249f1723e9a0e027eaa9783c032de48f9581344f3cac0fa588c232e4b6008fa6b280c135fc01cf659f090652297cf803e5145c0fa382a9221b94d07eb07fa16c4c3c392f0bc5fa072f72a813060a2f4910c39d50d2272a82ce83c72aa978f91a787184dc8865cbc90a17e8864eb60989e27e7b489eee1aeac052326dc83e7ac0e44c430bf4543c2daa97c98324ad1f3722e6759221978a8271302f17fa180449bd03695f007857704f7601e2ff390e5b2cf6b85133d0b)
(br 156
(k 7 12 0x9c4d03824d48af7b189fefbd02a0e0aaa415948273e8bde3e06417e87832c6260a8657c0c8a86a89ad878fa7830a6b197c0f268bf4ef0ac3c7789824569a259df7245118c8fb281a818494d13cf124f20545fa4f85fa2a918f9589a8b09fa3e4e1204cd40f8ca5a7830b88bf4c917cf811c245396b91507ea42e4ac5faca8b4d07eb)
(br 108
(k 8 12 0x431bbbc0b75c581e12af871696317e82b17e82fd212188615e886a2fd011f18a020a87b62065741909f59af987231f58f62c1c5a58c5e2fd17434a5b281189f59d61593f4020a188ac650431205a58c2e87e46927ca2e741a808ac6275aa978fa48432d8e2aa065ecba922ef7f986924f58435d03fe24b5486bac60f138b01e21ad8984363693acbc5fa78954714b01eca54897ca54974544d6c097e6322645896fee26210c645b716900200bbf68c623549fa15552f1f93)
(k 7 11 0xf833354f8082c32cf82c1c2b006d10549012673e04e32050472707b907db4534788d524a94d8b03519158280606514ca025c8b91ff87ecac243fb5a4c1c7c32ad869711a5341c930e2d26634dc858650a6a5729a562fd15)))))
(br 138
(br 152
(k 8 12 0x128c47c31b34f13411d9c989f4d510860c5749e7592be09b761c836144cf42c5f26818dd9a58a3e3dc959cd8724300c0486af938f45f1e8069dc9d7c7b07361fd447a9a27d7c4d51006be51691a5fc090f614e42fcd89e931c57c2ddd242498893773db309c8f4b09c0c04bf89c86b6268766fb04e864d1ff8134616c4317fd781c65ba9dc252da45f038064d2713424c447c894294d2b1f19)
(br 143
(k 6 9 0xd3c849151f5f00f948caf81fc9939b07607c8f81f49194f07f9f248c8fe3f8aa68d20bb3b49c97f06526065354c563c3acd875250ddcb094d191f51)
(k 8 12 0x1de025a33e9a0a4073e00da4694387212922ecead29aa2b31902a5a52544649f0d3ca4319ef13a3113b34f0d23b174f4beee175eabe14cf81cd81641a68399f4900727362689a169b07c64192d85b5dcf8099f5f6901f19272d89b4d38cbe32d2cff3b26c9b7126d3423e140b5f8317c7c654c43a4c2d360a71f061f19155101c9f0907d8a28d4936769d1243e9b63710130fc8581f519f194f01)))
(br 142
(br 143
(k 7 11 0x4f2f194b34f13194b3492ddc8014d0b74a2e24c37ca497a78f89ebe03ff158f0de2ad2328c51f3f98a49699305d9343998b7722b921a4b981170b62f916ebc5c85899721f11c476ebfad83992cf03e4be5b29154d04cb2171ba3e69932f0547f93b3eb)
(br 155
(k 8 10 0x24c1fb655907a49a8b2817d60204cf47f22da57209a3d16936551ef01a7f130095d6323d440d3d6501c7a510345572ea867875193b90d445d2db84597ff965d637febb30d45cddda8019f194b27a3aa89c8353d02d720ee22e5d60eee0047ccfd016059467cec2a67e8c0b3b630fd8513b1860130eed458ce4240e64c045a8fe41f22adcf45aaffd6fc2e22cc6f9f13accd74930cf351710e4fac49aaac8536351d7134f)
(k 8 13 0x126eb195d60205b3ca52f84ac8eb012c806fa94171214f0420f15590096bb1878b55102fac1bc54841e1eb1a7b88308bb2817d69a02277603c11c558c07a38b84a78aa3757cc5432683c5564eb093430f0bea2eb0f41e634f71017b56575a68988e035c49a427584de94b04f7126ddb5bf8480ad81242fd61d2b69223dd8ab1a780d1526ac826d485d44048bb28924f8386f710933e6f4d09eb05435a98554405604244771634f0169)))
(br 146
(k 8 12 0xa406be9f1504f95f4f837e72ca6be29cf8ad487103f352be9f4501593b9b302f91fd149418e8cbc1f3e018ba18c243e7ee5440c8548a11436e45c153d80bfe2b92bb7326388451fda4ddc4294959c65cd58e29238e481a8cd80f17167260f52526ff9b10321dd72322f99303c78a64652514bbca0e43f5e42a3ce803ae88609134fc989f10c4d6c16d2ea4c45e3e049094b1912af8a849b11a863152ba4ff299a8a863179ac5872099c4d494071ccd809098786a492f9f514f)
(br 144
(br 155
(k 8 13 0xfb27108a73a07d6c041303ec38928e54c2b0fdba807d8a81517deb9920a8630fda4dbba8c6318a8089e64dc845655c8ca64dcabe41fe278c9b7b90fe89b62299739326efdf106b3e498582ea9db804b1a99aa7847ba81cd8070e4258cdf20ac947558cd84a3509f57e9d4d54c3e9eefda31364f00add4c1fc3f216b924d97245c032a487ec65937bb7458bec690091e0e28f9016313c25710e43f6936ea600f75723d8efba719b23ca5dd65c987)
(k 7 11 0x428f09a03c5c2c4d652789dd93e26b280c079389ad82cd944fb451cfe4b3133909c1eef0a26f247f71012ca9b4d6910b1e5989c0fe6de3ee4148241fa07935924e3e1da7c121c63c95fc095ff24094d692b))
(k 7 10 0x24979ca15a485f4f97c9cd81e2b2ac9f350f40a87f4ca3e925e9e194967a1270a0f80cc5944c0310e4c409082ac5054864c76b290c3bb281b189821b2c58e2109c95e269e7a5e0ed650313cba65131f2bb3)))))))
(br 129
(br 140
(br 143
(br 106
(k 7 12 0x2c0b330c89b751b4649465034162f90141ba20ca8f9cb3a9b6d55c61017ac4fee8832758cc2dc4441f30857dab282fb5eb012d544b56783d2f71196cfd0cb6858983c8fe43c8bb2d055e4df21fb1e47f38e620eb378b07ec29720faf42f525e8a5ebc9051e57a0d85ee42d05158106f4a24a3fe1fb70814454b43f66f90fe41fcc280b53173769315792f29)
(br 155
(k 8 13 0xed242cc99b1928f93247f200dcd54010c91fca98055432b9b242a9216055929336f241ad4f2248f20736007dbca08f3765dc7fc3f60e3321e54f3eecf4eb5d892d23f90b37172aa331cc5127a993ec5b03f92912d7f7d4150f2e6195cd566465330398e7ea0a46064fbe510a3c60c93764a07edc206e22d94c03298f60a60b32060b5519b9816021d46e2a53c9eb2d0036fec0882d2328a4025126c55045e4ed26ec51548513fd8466f97185004248079784493dc51f)
(br 162
(k 7 11 0x31da416e3988031d1365337094b46d6c19067b40cae8f85fa014941a0154d165c8a81918155fe8925bf59be50f21a429e80468e5a070a2bec7a3ab6e2052198bf44575da0980a0646294ea0a028882d05039b0060a1995f69b3c836c082c1803055b67d840c185fa79cb3b0b66e014b40537025e75c75cb150beb)
(br 92
(k 7 12 0x41d2f40e85ef40e6c3d154388b86b989f604de85bc807f346ba05bccc8cc0f2469b05030e2d7050b5502c044f12bb4032305d534f0b27d81603ee6c00dcc3f25105574df203f5020a4178e14dce06ffa1ce04df21fb1b413e40ca3ca028ccd2cd9481217ba3f9bd2d0294f710f494519b0247a47e90257d8f4ed040b8baa61fb0082308dcc140c8551831f)
(br 85
(k 7 12 0xa247652f4c33619f58a247016adaff774554fecde88b63312b883a0ac0827ec0a38183e1a51f44146121634a38136fddd016129fd650548134a38655d7282bba1206144b417e8e8328bf66407ad04133897200ab927d9b2c3ba710b030061baff77428e888e069fd9b13c0b0500b32aa0242c050361eb83)
(k 7 10 0x79370fe28021f810712d030581d2d9bbd023e4df2523e69164dc4d948f2160bfab617f5b4214bfaaaa307e8196b985304fb031fe9035e5a371507c2f4e6065a2640c7c8c238185876e8818c71f299b04c07ec24340b037141))))))
(br 153
(br 139
(k 5 7 0x8302d25c46fd936050933216ee225e0c82dd1650a3a2ae16ba22f5b77c7)
(br 155
(k 7 12 0x490b0901fcaad7a6c450281fc87ec247ab5b880a7104d18442c0c0c8a867fb9b24ca648aad83a8299664662de489f6a61954c0df69b4f0cb3216a6e6a20fe4236f0679665324542c1513632ed7307fb53c905030aa1cd942a6f907d8eb4d47e9067953012d)
(br 171
(k 7 9 0xf80c99a78194fb905fa068f864bd19a6d4a9801889345fa26808a827d8345fa018f80608c24b4091f190c70b4b4d02fd09058349de8c240c4594311b56a0304c781616614b617795d66f69032d184395cca69fd345bc0c53a91f05)
(br 167
(k 6 10 0x37f50a1bca303830b4d98e9a15c0327fd9bd1036f0dfd0b50d6fe9bfc2c24030166ffb50192ba6d48028fe66c0f471de432aa8078e295944d30a48040926cf3ed05036f1f)
(k 8 12 0x5b8832d785848650900b9226c16f40cb40a994240884818bf4388886cee045740c01c29a469106d22fd17f82d7709fdfab882eceb242e8c0d6db4418bfcb606b88194b688d802dc6bc0dd18505daf71057f8296e8ad906d206de0c99419065e336a204632da13c0a32975e0035e47fa3d340d17ed485a34a58929b0a90bfde4652ebcafb512409a8fdf55b2d770b0e2d10509fd059b0cbf5711c4db46770b03c76b)))))
(br 138
(k 8 13 0x31cb6a2d60064d17f8078ed6208034fe8bfc009df289b53023e2480fd1654e04611aca405118aa251903311b012062140c2cb542cd98e0e2136d6b40c28246416c4c6f1b03e14ae8ca6f1dac13b50190b13854d02b03920bbe60602c126fb019bcc40963225a68de3b58018a8dc0a0c78af1902ff5794a68960d0a97482a2ffaf4b19018580aa6b24a66c024346c0a6ec1717fd7ad4138f020e90fd81c080a5043f606de09d490b0d090294d191d253360a7a412b50bc73179)
(br 108
(br 100
(k 6 10 0x1605bb8940ae495f1e648d86f850b70c732cb242e9bcdf2c5463fa9bcecf53782979488e7711)
(k 8 13 0x2e9bc243400223e2322500dbcd79084a3cc547632521ec648ed054c1541f98c8dd27db2a8ae96859195854c851950442929790832a20a4c40d129780db503d13348ca58e2288992c2851650c7530135242514b19415d152168085e69511931d94091486f68f811d95a4443312837245fa0c216a0d74bdc40097b741b17ae8980bf5a4443caacdc555920edcbc0bcdd741b97da9e727ac1989f66e3c82812221e56bb21b8497b28158f3c8820baa7e24fb17724b40eb538f83f104fb097955190b))
(br 98
(br 158
(k 6 8 0x5a89a6b2847f8ee91e1963c6e5e92478121963d1f2732fb505aabfd5af1ca93880c326ec3f66f092f790b)
(br 168
(k 7 9 0x37925ad02362a8b22e5e22d921bee5346c5fa359020602ee42f375305db9c901f316921790c78623b43216125ca04c931017722288acb54dca497948368106487ec166c16624d8460b492f0379)
(k 8 12 0x4f915c5c1f4dc587b394157336384a405032491ac83cc6f362482f29018f9182b985e108c8ba28035af6824884063e5e192305ad4d795c845789b0a6b291647a08645345a6871330eee7242d62e3c8f4d9b80fe4196f530928c0de4bc2c135bc6cb9549c26b7126cb90b6f2f017fc08ca0281925bc6c6f358651bd654c922137c978f80902524b6c22c914a43784812e216379140294c080503edebb5ea309038f02cee22ca91f21133d85)))
(br 158
(k 7 12 0x348645eca046045fa067afb472807eaca194b472915947fb4292a44c09d7985953414288dcbc17a8c7835b6898d6d20b5ac1338824831e3df1dd10b1e1363d0a5e195848f331265e9a9ff0cd161843f6111853597c5240263c3ab88054d132feb0125ecb6a0a9eb292f0bc242bf0cbc0c0652c0652d345fe0e35e977613454d79907db58c90fc97696622fc7790b)
(k 7 11 0x408c96f003f54d7493022fd09b4d6b409b8d90a6f06f1c27d92464936e54e0400c249f6631e1346c0485ff8e638dc08b9c9317913435a48d6e24fb10772492e54724550149f6041eb53053aee724b4172a9b82087ecd6a62ab997251c9792f)))))))
(br 138
(br 108
(br 69
(k 7 11 0x478322fda3c83236d60671c6259324c72c8c8d88105a6306221685a0fe88895da32c92b1f08c160889823360a212ba309b3a23a899da12233e35444ef4b024020b49d467c0dae813de0493858cb4936008b93617eac83201f9d1ba95d490d)
(br 60
(k 6 8 0xbf43f2609894230d4909f490faece80d091dc1a25716324c07e4baee9206cf8d3de2886d9f591f19)
(br 177
(k 7 11 0x642b1100fd7a58c856234fb11c47affbd81f3b888644f88864ffa8a27574e22393e163b84f54473c190d2e2131107c1a06e69980cac86bd89d5d3883d710487a26239effd06a8982dc724024067c7709c4f54444305ced6d0b02c0b45d519d9)
(k 7 13 0x354e204fd690febb4ee223382cceb685816088168baa4fd1245a1f51190f479e7b55740593f4024ff69dc4401f9ed0b6d0a33ef63202d2419590563e11c45a4b40582ce38f8ca58947711a300cb496f69dc1af606dacee0fec3fd2e8f834a43ce75743d710ac276911cfcb53))))
(br 100
(br 152
(k 7 11 0xaf15a18f430bb8880a5dfd42ffd2ab805e398829a9430310c036908c01fa828f80b5702717ce8948687a27771902731d1019dc460c13b4a14812181b181f0340b7ff570642e21b549fb8a03ebbaa0515c9)
(k 8 12 0x2da183418a1bb8770b40d3e86d20ee169a52886da05e38c8d62c4a4164e07d9042c434a4770b4d64c982a769dd347719511b002de4a53434c93a9347c4390fa20f81888160587e4114355e953406abb95620b00607da0e7c3e2a322e0a8112769033060bdd8fa884ddd33819f2ca473571919c0611e1f44443fa3747f20891fa4f9e0a3a2ae07f27ae88c8184e6ae880d9e22d20c4efbf535493ba0c811d57500b8e8103e51f2d2b))
(br 92
(br 152
(k 7 11 0x9f4904c4303ef09c58a7c2d245d31c9cb5de13fab48270b10c0ddc5d2eda24e2e80fd1748fbbb0b3443107e863773e921a204d527691ba4f92b0efde03ffcd27ccc8349fa25896d231154d5692709cf41893e4aeec219184e84cf81a46bfd04a2587f51f2530efaa032399831f)
(k 8 12 0xd2b1033fb0a401c1cc8073fb2b1f06b01c7096d614826046c150099f490d0a4063e56f276809c567c3fa16f6803830d8fcc82b9f02b6df5690573fda16358360d94bc86b3f40fca4c2b1f129daf51da5a0b0fc819ea09c543fb3fde0d85404aeb486973174545d8302769830b4d13425c393427368584b03f2da17ead226bba48016b3cc2ec29764e2ec9fb4ac5433f5246b0258e048fe4ad7407fecfd010273e4fb27692d0277599044ed092b1f51))
(k 7 11 0x5c941b3641253fbc6873b06dcf4da969000a6e7d48acf82e770c753769dc044d1b6b00249a90c92d2b87498a9ea1b536a4139d8575438b3f5de0ffd0eba06d21bd0c491240ca99f0fe82208cf82a49fa2ff4303690c752089186243037700c55fb5292ba049743d71630460f9c90d590b))))
(br 142
(br 108
(br 85
(k 7 14 0x591dc05f45a83decdaa1bbae56c4c38a381216048cff1411333da2099f01026b37dc1f88e88e83a27704b28679c4eeeadfaad23adf43e93076658107df4b476a7ec1dc09c5a28e32848a83e692044a1acf86a493cf58ae4827fcc79c90fe8f235ed151242e3bfb4b5a5720fb015d73aea8096902c011315eb832b)
(k 7 11 0xf412b602c041b8e3582afad2094f412563841a5d1a47b478ec61a7ac1ff968297d218a815c714c2ad22880d1e67c7fa0b15d70160dc708eb6d2e20210d4c5d2180b0084c08a829150962082cec4129155d7d1b1a434a48b54c71c50d2264f8343e52fa1281b1b47fe26253fd81f297583e6a710930e3e97fd76ec5dc08299f0979152bc9))
(br 104
(k 7 9 0xdb72d2173aeaa5c93ed644d1b0a2d5130cc0c81090105d6d032e465044560424740ff49a2e62e489a05c4c07928f9204439307f2811769024030463685ebdce48162e5b44d340b1961c17ed0063f96ae788e6db911152b)
(k 8 11 0x1de00da42d8a89ad636134250063adab63d07915cfc76b01354b90317206d5832e4155d218f674ef172c21a775dfaeaa08ab9150327d81dc70486b1ac8582c8ee3812d20ee3ab20b951ef930d82048c34540243604756675741d1a7bc3bf7881691d59013775b0122ed2023840c7a09087d17d470ed5cdbf774b94fe83ecac440ad1fbc00bb8580d8a8042c690df7a89de0371caf1ac75a404098688715b92b174d65)))
(br 122
(br 144
(br 118
(k 7 11 0x55da0bc2f15cf13fb42c0553fb6c4a902c2a5704dc818a9691539f6221c242778c257423733e17222d212ddc4db924c7751b18ee5e5c9dd365f62ff2d48a1580c3fa26846e774775181f092f12c3d2bbba6d489a2ff565)
(br 88
(br 172
(k 7 11 0x29a2c26871f126a9d48c71b0747137dbc4c7872f1627137d99207d95c7fe5bc39587f454270461c96d21e8f1d51a5961c16d0c54329bed9232a9938ffddc32ae93e4f93fdaa1fd09f0fe8ae489f57e93eca07ffd69f4d53b9)
(k 8 12 0x8bda32196ba137225809faa73f539e0275319a924d95dc04b37ed4eb8adc8138d326a75209c13a9d4bb8c86175c9b26e60c9311e2a8b0eea6035211fae2ac9b947ca68016b09da478ea8021565870761fd3b89a8a1d4575464649399243a98adc89ffa98318ad5833da1fb0362a656b4f07c893271756a14d3fb6dc0bdff36add064c3a3e4a6ee4ed63c53ce214c1fd2bdd1518faa8b3994c178c93c6a8c8a69fe306dd18c3b888ffc2f8727692d))
(k 7 12 0x772f00aa6dccf800b5a6b2e385a0f808ca0f8ce490f83f5223e6bee67c9c2443dc834979381509c126fbb9831a45a8ffc2e21c3dca4cf8eb5ce7a6832c39da322a04ec44f88c3b49680be189f049bec56e44f968c8f958148a752eeb919064ca0f13da9ec8da2a0a9d8cf6968099a928ed6d03f227cd482f1a4adff2d13b04e562f15190194b75308112f5d651f4f)))
(k 7 11 0x8ff0b47cacdc81d167bd9408b282f67194f1f01f652d04b93033270a2f638fa7837d9e43ffb905e256aa78fac9e8651f1726e2a41fd498b04a01218fa78a849278aa2c0c87f42502a226af68ca78f968658b0031950e044e4f00c24647c5c0bd241fd0b27c0a8160c552f06e2a14a3e7242ee410c8c9423651f592b))
(br 144
(k 8 14 0x3b42997818f3dc4bc36d61a8a859524f13fb6c47a87e4a9351d42e2b87e724159e50e37dae84552178a822af7206648a9cfb10bc3604cbc1fd15044960a6c65e12d20e35301610134611751f4f152120181fcb095d08dccf8035932409ebee44a9a360751f5caba68d2e504ed3ba2256088b9490da7797d8bfc51b69dfd451b69dea40cbe6cdd2dd7200c397811ed03bd18bfcbc22f6a64d98c2b111ddea04d4978f8260ad6c7a0bfcbc1f61fc8b92b0df2172f494d65)
(k 7 10 0x315926c6c59179e80d6505a3e053269a1b36560a43b4b4ac0c0aabc043e9594a287b522e0634a0601422065e05b73928b03e8a16dc8b958432b089ecd81784cf8b9091907d2947c886d2178f958131f3d4ff3))))))
(br 108
(k 8 13 0x354e4a5432cc5afe2cc72089391ed616355744633c9c7216ff2605809c985d9307c9242c0b016767367aa408264e0da1626724a2c7bc7503fa0ef5326ea76130b191b1da0b250ed7b2d19016223b4b464219281b2587fcf130bd50f65a3fd98c83f764635994c4a19a9064860c898ef0761570b3691c8d892ef02719692d2b3b5103a8c7e217aa26ed01605ea81c4dfc00d786d0b02c643685ea89811750b6c44b0bc7393d)
(br 92
(k 7 12 0x1da74ea76a64750b2d510460b9328d985a0b0304305d98d8f41ee64163df69684369b35125086c60922b52291b02a9d5d0fe10caf9cb54f6ce8061fd0b072d60290feee958a82637575c256fe1155c2b3b08a6df50b077a30ed25a0764e6d6907a1f93949519f)
(br 88
(k 8 12 0x251167c054fe1f3f520392fc92828c60ff0d501aea7d8ea5241b354f40f9f230f454ba87ab654a4b18fe3dc90e439551d45fa1f260864a37a600d0c6abfc981189928155d12c8f546c1c89823d51b05d47d9e4e71cf6cc572cf2c1b0e27669ae958b31b0f5a6699be7c43ff1325196cdd30adb203fba7963a869433cced4ae8a6678b36d1ffa189818c613b52921af3c5484bfc9ae90e9324f2c467c3fe392cf14e8989387598369613150acf1933bd551)
(k 5 8 0x1646c0609daa220952575de3f8fe12024699d495d05c467c25b3b1))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x220c000000000000000000000000000, 0x61c1010000000000000000000000000000) :=
(br 130
branch14
(br 136
branch49
(br 137
branch113
branch147)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x40184010000000000000000000000000, 0x8000491018840000000000000000000000000) :=
(br 157
(br 87
(br 129
(br 98
(k 6 8 0x2897ad3c90ec35c9076ee1d9ab1d186a22c18e6aa1e01f917c956968a3203f28a298d14b355105)
(k 8 12 0xf68cbc3511df86bbbdf80feb9783c11bb8497fe8a60ac2fb9ffe5c51bfbd871dc70e89dd1483b12bda2289ffdb63a5f86aa20a83b0abfbd4fc829a61aa88bf730f1920a288c8e8350500b1651bf4fc801f957ea4a28ed4fcac5bf77e10f621f9a30edcb08e1ff17f9c24737d9484fc94fa8eb420b7a12559a7961e82a1e3ef30d3150ed18157e6a0121f9017090fcafe6fc68a1c3f265f6d19a20b7a1607c54ab228bd638713f25f9bf21c1d9a9151fe3bb1eb8799e77e70bcd455fbee798251fe630508a1225814f355ab1907))
(br 93
(k 7 11 0x5e9a209bf02418d2c76e618ceddc6c58bd8ec351d9147412267e0eefc37fd0878b31f5e98a09efda52d7f6318ab3d8d74d7f6398ecb30902f9b31d3f00116d19d88721cb68c4380e884802f18d407cc05157a2c6190874135011d0fdb)
(br 109
(k 7 11 0x351c6f4715f9e87b133f07c0ff303dec352ccfc0ed19ea7e42f0d87181104a546598e9ffef61caf3ff428bdaf7d43ff948770a27ff7fda087ff0fff775e1ffc768c1451d597e1ffe8e1c052be8ddc02de80a51d597ec3d01e6fd730b95e1da335710b01e3e579a8355f9e835b7cb8c3c3d0787fdcc3d171da82055f8e12921dc4ffe0fbd09)
(k 8 13 0x146db3b4b82f3b4b9480d2f546127e035c4327a0f4346c4c1a8987be53dc1a7b733b2fec0032b469613f201a33b1041dbffc5c173cdcc3b517b05117fbffc9f9102c60347a228c9f99506899e9927119631f1a8895633da3344452902877c501b763bcaabd040d7ffd1a584508e8e5412260e3a229b11c6ffd31851e9d102a65f729872c4512905146565ef4ffe098bfb1d97e1eb8ed858517b146766a076c6e28a1a045f5bd5fd84c0e80282bf3ddb0925))))
(br 97
(br 93
(k 7 12 0x11caba51426d8648b4ba268b654a766a294aca47b0d907e55fa7b17c85652ba294adb67617f6860ec1f7e07cb95b6f46c403f2afd4c879ea99cb01f7ea16de88ba8e0c81e07d09c2be4cedae82ac5ccaf6fd14245f12ea65fd806bda48f65dcb5f18d7fc2622fd7c8b07aea5d0c4bc092ebf430bba6bf5f1177ebfbdb77)
(br 99
(k 5 8 0x1b2c4ac54670ee6258958fef940eae3b2ba055676396118fa65b11fddb883b1e3)
(k 8 12 0x147620711da3b14fc8ba7128c4764b4d3aba07e65c5142c229c41f4607af848fa17f976e0563fd83e6fd147fa5083c316f88abfbbfd90ac5295df87ffa10ffebe82388ac5faf75c15fbe5857939a17ebe6f87fcc4e25f95cca7e403d77845fd83dc40f0afe17d5fd84567c83cd3529d95df8311ffc3fe0ffe4cbbaef0af858f5ed0828b323842bf5cb06ffcb1f5145fd8ae9664a50bd857d5fd87e6fcbf1f40fe15d17f60f71a117e428ba4e1ff310ffe2e832aff2bc3ffea777d5f0929)))
(br 77
(br 93
(br 146
(k 6 9 0x1168606f4c20a0656fde429988139525c080a83220a63b0298c8817fc02ae83e524c6f45f98c2af8bf632f87697950bf0241db0f)
(br 83
(k 6 10 0x218ecf51e694777e0cde129051d87fea2d97a8622c1fa7e028dfa02f098aeaf85f922a580f007168c2087e8805155fdb)
(k 8 13 0x1e41e6dc0847f8d8c95f8dbc9f92a07ed9b6b60635283f4cf91fe8d707ea7e46c1e7e07e763662d998a6d9da885593255a43eadcc8b0055f5d87f81502a29764c3f2f8683e12efd2e146fd4f649713a3f7e17f63e0d5d8b0d95fa52e8973f3676fd416ac099f9b287faf83f635f8f240afc3fc45ae9169d2f74efcbd511fda98be59a8868a2318dc99d9890e3397fef9606f185d01746ff248b0bf79956dc0922792057cc4ec03e5e54d952ed8913b2cf645f93da5d5822e16fd7c06a8c88d2db0fe12d)))
(k 8 14 0xba0a10ba33d3f1b216750512fc97aeaffd23ec257c511e45f2897e4246c9ffb0a1fd790bbe01f27a6f83efe542c850fc7ffaf1eaba12ea03723461f8ffef27276428474c89ec81ffd04b39113a50a322722e8bd913cdfa84195f0917e26090cb3aaea8431135f410c9bd3ff83c5e898257cb32f54645f7843112626a1417101e764889ca80990a7766e643967c23881413bf489d9893245af849f9487ff1962658975d50f7a3364c7b5987b7aba191c8287ff1a47ff193343b1fd8ba992ff348c49092e27a7ff139597))
(br 82
(br 93
(k 8 11 0x68ec99219a503c0f14414bf7e603a1ffd117d7f4a1e68a1a961ec544f846ca38bf212e8c32f617ca51fda893f22ff642c16ac23d191427e4962f9007fb4aad44bf20a126c9a7562ae66fc4fc8ab0f5107fa4fce586fc8f8b406ecaad44bf24381a928bae398367e078043bb622868a10b1a62a3fd27e72e8c07f84fc85f8c4fc97f44fc83fc1f222c98e54fc82c15bcf2d16fc36c7f75671a7e43c97da23fbd951053b)
(k 6 9 0xffebea2558583ff9dca82e144ee8ce303fc0b80ffa33b07c83ffe8ceefc2f7c1bea34628af86848322ff7c07f52c2703c75c6842c5f9455e9f90a2bf79950bf45790b1329))
(k 7 11 0x2fecaff2192c28afb44ffe0f4ffe139701ffe5f35ffe079131f0fc858f31ffe5c14050bf2fde4807cae82c2a22e58ba712fd8f87e424a4159ffed94b02722069f8068be414054bab310cb3dec827c36214b56e1db0505637fd2b84a474bf00abe02df8bf497fc858a6228283c1f20781547cc28828cbd1b10bf63852d9a1acb5d07d960a2ba6ff0d450907)))))
(br 97
(br 162
(br 99
(k 6 9 0x233a81f32975d6f4bd03606f2ebec40f9884654d3fd55d4ad3f2195962f6cc3f3620192bcdd70265fb0fc815cd2ebd91da8ee336acb30aef43f21663e1f90dfc72c03fd43f25d7bb107)
(k 7 10 0x1b5f4731dd3284277a3442c750da36df0ba10f035b8ef878bd7908bae03c7c3f2577e3e8c47ff13f20603cf21f9095f2902c7ff0098da181345d7bd0d74558de847f90c6d3f37ebe6796a06bf01a06095f045b52ac2c0c1b41f6b66909a10f5703c0f3c96366560243e84598ded88a5d6986e064c51de47a9ffc3d7c03c563e228ff41f22f5151c27e46cf22b37bf07))
(br 172
(k 7 12 0x65858160985f473ccf42d8d7407fa3d410f58c75c43a8273c7676b6d9879025f57f600cd2562f5f411a290bcdf8bd7d0647404e784606f2be520685fdaf8f42c2f4f4ffe05b9da11d9e8eb88bfb0bd629f44cffe0096a233ffd09ed98275fbf5700bb35fdb6c0c51de447631e4657c55858d4cb0d42c47bd45bf070f21d4fff7a0bded6527e5d4af3c099e852769ec4de4576a0797)
(br 167
(br 99
(k 7 10 0x1b194b1328feedc59db8588a8ffbe5865b1e317acbb12f5d4290db960af2ca47165b107c7a2b07ef5d6653f20ae267a0e333629f9043135f021130ff9c5e6f4210d9c4aed41e403ff6b7f8a266d4f62b9614de7642b3bb107)
(k 8 13 0x16a6d8e85f0b4eae83c8e9d8210eccb6b885fdd89567603f973204d5b6d98588244571790ffebfb2ccad740e332350ffb4de404bc80979713eafee842b0e5998b5e9f41683e4e50cd990bcdf8bd1d032bf5fd97fc24e0243fe1d81bcaf948030b0687ff710356e5e97bca2fec813df7cb17f61ffcf6aecc455993f217e84242fd086c2efd5cdb0a504cc8128e27e53f6f20eec41b2fbbb1ae81ddb1e57c640cabfb5eaea88795fdd09a7b7660aeb3695fd8ac07d8d859c5e2885e40243fef20d53f286458d999e91b8ae0f9275fbf07))
(br 93
(k 7 13 0x2843d7f632ec46c59879e40a6cc3c5fa38dc29b3795b05f848ffef2049dc3d6d041b03cffed79e2fc1e5f090d4350f0d4b15fa50aff2fd2bb8d8a1528b1a517c243fe588d53f77ebfb430d604afa843c5fddfab822cc8b107cde8192283e47c6b7e1ec991fb1972b17f62b18d2fa61164ebfb0dd0a862bbfdb)
(k 8 13 0x5a96a33c2675742f546823ae20273cab3bb30e36ab117ca1cf38858be121e006376a0f475c41ffc658d9d80b3ffd09ed994221af8d1cf0eed46efc0688612f55f02d9e0a31b3db5033b0518eb3c2c32d3f63669b50316cd213421eae032457103f3c56ba1a4ac2d2f47c3c658e28b321cb9a2d8ac841fbd99a513f27d084acec672cc7c3f2f37e17e820ffe825b713ebc812df0f0f21a93b8afee84a42aba80c878d27a557b0b1ab3d1f065e68fd88a4aed4d738cb1ab1f052461e5c4862bb10f456eb329f997)))))
(br 92
(br 167
(k 8 12 0x2ba5c0daba5c1eab9ffc0182c8da83684af83d5fa5027f55f572565ddc0f72c6c5159c88367ffa565c3f01a365988a1a7ff3d57130ffe13af823211ffc2cf365c14130b01f0fcdf87ebe12f20152c0f87e46b7e11ad4f31184af8160f8489c89480dc1fb3db1d166967ff51011fa2f9c9b3db04c648be447e9bfed46c1b793f32c57e1798a6f37e3c9ac2883e451271920a8f83e5e7d43c8aa3af8133cd7eec4e02f907fc7c54f35f5fe58a2fff2fc1560f9f3f55f059107)
(br 162
(k 8 13 0x2fb03e2a8e2302be60f90f31b0705a83e6cfcc00fe3262b8dd98e83a0a80e0f9f379130751601f2f3e6be7e0153ff838247cb30b53ffd9ab80aca81f23e0bf655e506cb53ff8ad983ed817eecc8c5883a544fd81fd07c83ee5b101c56ccffe598028ffcf25fb07cf9cb8786db301c6c3e0052fda0c1f3e6be02be61f68cef6652127e60fff6649f9e58a9ffe0e27220f2c3090d5ccbfe00af213ca0588a0a0f9bf)
(k 7 13 0x11802b30049fa009e7660d1717dc24b8272201a0f9bb01cbf6bfe63ff81a0fc918a87f41e60e024f90049fa12e3d7b0112e3d7b06d9f2ae87703b87f52cf4ffeae2f8281f92902b1f1d0563e7ff0d59605f3070b0aa6703f21a2e1e9ec790d8b13a1eebe183ff838ac540fc87b96163e35c142fe58581f5f15f345)))
(br 87
(br 162
(br 141
(k 7 10 0xdbd57c0a91bce5c032fcbc1d018dd08835f4b80e8a91d0a18555ed882ab9d58586ba2dec98aa0ca7756173a2d86cd16181f92f090e8ea7ff151f2c439b1bb8b67d3ff8123b02c1c17cad4fffb60a5a27ff2c5ec6573971d4ca3dd89561743660a8bfe054bf62fef9816194abaf3d8dd9b982a47c8af6b4a9780f91b1f15eaa01a5f6b10506bca7886bca5f90bbf2d)
(k 8 12 0x5a9f979af83109fa5a9f90c65a137ff8d8070ec26fff1b06e4ebfa6047762658a841d47fa2a6510603f88beec46c12e360f91feaccd7450ffd12def529f958ba8f9ffc1b01f23a0afd0fda2ac40d83e75cd7751f3ccd6798251c6323435fbd1e6773cf6e845fc5af8975f063af23a12844181f3e636268607147e8a6144c2ad8cee760b139ab63db2c4071fe80fd4fcad44c6c05988f65a89b6c747b0776c27e5cddc0713853cc1d67e80443631ba1b33f))
(br 129
(k 7 15 0x7ffbd10c743ff81e9ffd5603736dda8243a07ef40fb5a8876d9219e87ec1453f222deda87a1a2f5ead6370ffe8e0fae5e1c228abfcdc31d597a13ea2327144b410abfbf5773d050ef0eb50b53da10f5dc3d3ffa7e65c1f116861f4fc80743bd14204afe4dc02fb5dd565e84fa89f92327bf)
(k 7 11 0x6d83d8a6140e7e2606ff631fed966070680d3d16b660d3b7ff898d85eb307107cf995605fbcb558bedec0e8cac693e7667e027dc1eed614d29f901ff1ff84cd2027b420343f66432cd7f60e82a5e17a2876b289a5c9704d7f36e4906d2e0e89e5d9de8765d83f67ffa568c5ea1fee23763f346598680fefb5448b2a2620d05036a7a7ff)))
(k 7 10 0x2c4b030159505c8b4c0fafe5416f226521f89f907fa4c08e96fc9f924c23bf450306e95e3006df07f9ca17bfab0b0513f23d8a85c8a228be0a156843c69eb8151f0f1feb59ae0574c1fe158f89f90ed5fe1d8ff6fcdc798fda62605b563b0fdb0165f902c16fe5407df8268603e42282dfbc83b7ff9e4560f1f4707)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch249 : ClosedState 0 238 (0x10050004800000000000000000000000000, 0x81118140000000000000000000000000) :=
(br 108
(br 82
(br 99
(k 7 13 0xbee1d2404f41102301253f004f5a404a1b9c2cd490c6f9beb24373189164a027e1ce078b10dcc04f63c7f11c520631e7e02b2be238b7159648d0e4403fcaf91730d3a3e15843e1841877311230444671250f63b173dbb04fd0018711c32306b83fd0eaab7173d2f053813e922e6b22bbf839c889eec0883ff027301432da7)
(br 155
(k 8 12 0x2f61eaf87a1119e7bae2e02907feb8b9120b9eaf82907f847c345276a41fb7503ada2207403fcb787a7173d57df22c104770c045b022360202e223b4eaa0bed6cd2d17cec43091f9b19e44948cf0f6a79c521ff410924104388a48e9ff405ec239f83a1b3d11c53120ae7a1d55a71703a2a96d3bf9c8620ae7b0e2e39cfeef92d1dd641b7d236520ec2fb870545a374eaa148539a1e8760ff0cf17d97e40bfa2fb3bd7871707d0b9d9eaf807feb80ff5d6d010d)
(br 85
(br 176
(k 6 10 0x3fea3c04154b5fc3d209f44080b58732ba3fc536b1cdf4b4769c5314a9c29538f8523fd39698a3e8b4d74e023612825611ffb7c6b2447fedfcd59)
(br 183
(k 6 10 0x10c2e15c2fb8710f0c7cac2b8860ec26d948d81bdb00ec322b20124db14b46f6c2b890e30ffab81d4947839e80986004b39a3d11b583e8085c747a388bb3fd14a61e117f8da9fb25bba7)
(k 7 12 0x21852431b1cc2e2990c7cac070ae247383a0e927a020bfe2e1f40502491f4722b7615dce46039db58fe011cc433fdbc38ba01d747f617474463b872ff81d073fe196d380bdd918025a2e800714b5741deb826f6463fb2ff85a19a2fb1b03a72538380e2a448e148ee6e1c0fd38691f2b10c1022fbc56b2b01c335c15b090c3ba748f186fdbb081a039a1287cb70d235963)))
(k 8 13 0xb42fb0f4462d0103a2a2d06fb151cd1f2020a8a65b3f907f8360e656431fd8c255029d7e7549ff4314ffae63fb37e825069bec299590cc41fe025ff02d2939384d21da48f41e1c248ffa1d985522635d38e80396d3bf8a9531484b4e1487d3faa94e9cb4291069c7c25368d23d0711f64797ed8a8202373a122ff4e0e51c3983fc73879b10f0c04a72f8bf864703645642b8253f37cf62c86020743400474ff764b4e39ce4231bf86b70c54f3434912559410f600494396b16d38e82da77f0bfa091d9530dcd599d71))))
(br 86
(br 99
(k 6 8 0xee4434c897d2c1db0644c10561fd132570e774e220d76d130303eb2be2a644913b0430fdc6817f57f2ce559911a723)
(br 85
(k 7 11 0x13601a28460326dec2369cc3be01ffe3394dbd8ed18a7030f7363a760d74e5394ec23bbe29c7f671bdcdb684dd3e09367652618ce1f5932c1db591a3a3fd07f617f57f207f74f3b330e53b847a33e081da73b0fe830958e8c3b60d804f430e0c89c2469e8c287c1a7e307)
(k 8 12 0x3b1fdadd83360083a7b55304f6ce0dc694e591f3907fbe03b06676129e345cc114e7672f61844c52fe037fbfc88992a065388f220ec49c8aa3046d9c0b47f7ca3f3607e6c3f390fc29f863476577e8c8304606df6101323b730c43150e45e0e342da9f9477d89177df2a0d3ab23e1edf51611a294fca1c8764654f188b9545b72540fb0e47525575cbc48818b51dc887fd729c7cf712723069e6c1d1ee9cc103b4fc29d950771)))
(br 76
(br 99
(k 7 11 0xa77f0d71fa72b29c1a0894e53bbee3445bfaaeb81fc0c4e443f96d3ccdb8a757048060e7323e0ef5d336e6183f0fca15774024082ec3436757cd388f183d2f0f44ad210c5a0111a714e224c89c8e094e27f43fd0ef9f702283063fb07303910229103a7996700c020fc922618e71308b99bf423c7f647e6a9abe75c9100e9e647c35c0203a7110d59)
(br 85
(k 8 13 0x11fdb08a7a3001a3a7308e8db07fd0c21ebd3f389805f8c3e765b964a75c431821ff02fb830ed547f74e2c837a51fd94bd9c82544ad28fedb47d3ba714eb852255569dec159f4ec104ac7f652c24a0f5ec73bd922da39dec916d0ffa1803fe3b46083430ffd7f3bd81df52eb68fa0e82efa1ff1330e00705ca41aceb8fecee9c37083e31fd86eff460bf24193f67d158fec74ed842cb746317e08d82bb720d66246d8fec07f45403824cacd3948680f45e9cec265cc2e60bfd39480fe8fe3b99a75703)
(k 8 14 0x4a1257244e40b277ae722b842ed8f50c3f251306d8d9483f4fca6bdb85ff1ee1f04e70f9821ab273460bfe5607e37ce261ee8c1fd97fc0d87395d6303fbbad90d4e618081fd0b71b4300d18218dcc87ec43d7e71339477c32c868772dc6e2406e24a56c0b836dd82020d81fe7914335c35f8c5e1c1e8b8ffc1dc3c88b70ced7cb0e374e720521ff410b836be06985c43b17ca43f8b23ff17cc47c07f6dd544f5c0cbc1d0067a4a06d037f131cc886cb680c94186d40d5c0b868b2f6720f83e0f8bee94360313a7bf)))
(br 98
(br 74
(k 7 11 0x5789b50ab1b38afc2471292515c0fed19c491bf2ea5859833043fa7b86ccfffddec07cb5d0072ba08086f1d2454e5a538bc19866c83de1570560e76eff01d073bcb0b2020ac74777f497b37e30dfa05707c53b2fc8bf3482dd9a359cd9911)
(k 8 13 0x11ddce412f19c6ba25897c48647a251c24830f448c1a1d781f42fbd7833b005c46d38d786d1546c3fa5f85c2fb0ed575c7f74e00964012b21a38881fe84a3fb07f853e088859112f97f4e4a1fd094720ee9cc1db11cd2903d5f4b03844d183be355b8cd92e96ae29dc4894b24512ee05ebf6ba744949c840d39594ecd3f9ca2fe5976e365a1482a0b7df2c2de30ed269c743f97fcd237124fa0214fce77f83da4aab4f18b9e9b6a71540416c1b5c837b1fe81ba7037b60bfa5ffa72d99c11187))
(k 8 11 0x15d4cbf4b90c2b8ae1fb2f5f8db385215c12af9e31f00897f54e6429d5e647f60481b3947cef5c3b29d5e645788bdf19327bab0a40f99cbd7e720ed9c3eae14e6ff1d1e80ff285e9cec472e1c0b47f5c16b3cc8ce0099c44046647f955f20d933166b9ec5c2f54836a62a1fd0bf99570761d8feb80fcf08ee64297b11870178987fa7111fd719c87ca1c7c2d45f880768c469c538e9465fdbf539904c01117bc345)))))
(br 93
(br 92
(br 82
(k 8 13 0xa61d1e8626c9546c87fcc45fd0107bb22fdc3ae8364764f9014397f41eec8761db5a2c05478c00e4e1c21b990f1618bd21ff738e8085d03ba53c7478c295d2fe8093e5ca1da7fa0c4047f614ae9c2250fe9ea3b8715cb0088fec548f055ad16a30e0f47f618a8b07ff883a297893e4bfa3d41fd93e5ac07cbdc57e1812e60770ce62fb6bc51c78716a22e83110dcc5f60c4a78fdc78ba22024c51fdc7f62a02f6768343b1e3a207ff683b5117f40122fb150df617d9db98e71303fc111e9dfb8fedec041ecb8004f5ac9ffea3d81fdaed44bfa770e5f9)
(br 106
(k 7 10 0x6b0951c6c3a1281b458ed1c263c074051449a194428c78088916511043a02127a16a76009eab8009f9294af8477b08ef6da288940aa1e08886087fd0c7b51304768e1322075ec02f970b580a2ab982523d84a1f91fc1d813b11a7)
(br 98
(k 6 9 0x2c6d44711c52f660847f8808dc0dc7be202cea3624a07e43d608ec1f98700400454a3eece03a6e0ff83a15f7a7cb5d0a34a0fc88fc628abc3d475d7b11)
(br 66
(k 8 12 0xa724ca73729f0d3fa17edda3044b4e53d784a0947094a53fe2a0526ef57188c381d0a41fa60b19b851af144df8c11c243f29251828651952fd81d11ed06c22abca92e1f94983624be20210ca2c34fe9da10c7f6514ff8a8e3118702883ec7f6375d0a32a1447f64a5fb06cc1306bc8e23da08aaf2a22962d1c125f101670fe4929011151b8ed382b97ec7f60eae8116318a3a825abc4afe302937e98a223aba4f92fe822c970fc5141d06c291d2fd8952b0f62c951df1c10155)
(k 6 8 0x6c60baca81b1da02578221804f4443c51404947692a110fc8a83aca83b75250fc97ec5388808808ef0822765382a450125cb1f)))))
(br 80
(br 85
(k 8 12 0x3a2895c6c048946c00735b23bc503fe553d9870474ac2b11f6024781a1ff2651e1d6646a1ff0151086360ba3b828f01613d009a301239e0d18c5cd60c387fd0c1d29fb6b218d81f3b09fb8256a32206e841c2d342fe00ff8beda61d0c13fd0e821475f90fe8878a16a8fa8a26e370a076a31e219446caf6c60c8802a23f8fe4a00544f410e14b42b3150c0704ff6608f6343f9ccece72502d877fc1004cfd13f4f4dc9d06d42821e95c869d2d0363e2a89fbcd60887e3519d6b13ad21e95c3d432d0347b8737831da7)
(br 99
(k 6 10 0x4306b911e8092256a223cb416f09ed38a203eefd0b9549c752ba732cf62e851f17b35012508606acc8860a1c8a9c433f01a1)
(br 71
(k 7 11 0x19621a9c3fe0f40584a70f47e0214e3f1e80f88a40fcdc05858c30ac81a738c47fa6e187343f0106c78f50494237356445928018bb707ed782488e1315f5963018f0ac94e3b964595e3c911688d591d1281d3f1159ed7823fd0fc3f117859a3a0903a7ea7c19941a1)
(k 7 10 0x2c8e81df88d8b23b6a0e88dc111a3fd17cb583d8ff45f211b823fded37074b506e7e2f9c199a132ce11af3564069546ef6e30dcf68dedc1390fc1ffa83e40095857b600704fcdc613d2500137591961a3527e81d809ecd54478b0a644c93fc4ca999c072c0a167cc98bec05ef041a968a5420d8349fa0f74332308a667cb075ec07040f582d6020fc801c17b519d5d))))
(br 72
(br 82
(br 106
(k 7 10 0x29dd8a5e16b03fa2a062a74b9629584ec592890e2c07e2b9a2d1b054acc51dd3c380ecbf21d812d23c8f3123c3b47275f0631e2188a2c62fa9c23a0933cedae4430d5c74679d8a2aed62fc59e87a2bed1f6219ac618f91384123b473f01)
(k 7 9 0x1fe610dae1df99184f62fe8762feaa98a3b31244e13ddf0100c1201e68760ffe447a0204812c2f51dc38db1e80b342bf87d42b8be4ee1d8c17c809db1efa9740961411107796238f4bf2245254e048ae8be1435fc8060772c91e730e2d0d4f9a0e8931e10e44b437e5ef863e2481d2da75599bf))
(k 7 11 0x9282591004f5dc0546d0ee9c110cdf91dd38f44419eaff993d01fd993b5708fb089e8218de08ee4424470f7c32a11c3fd3f709284a1d8968c2abd985758c06d7f20057f282ed10e3fb831df643808fe580ac1fa9740ab060d9c29cbfa2a8b557b004251d8f83b8783611175))
(br 68
(br 82
(br 85
(k 7 10 0x1256075fc6c015cd2d438f0fe004a39a825a37b60f6d612185ac863a054f63141f61b5fe6a196c8856d319f6d63361fa1b1acec743df0886298862b96e7cd0d2d6765b4e3374d1629c044bb9b4b58576101ee85101314a23abff3847083fea276cd5d3d)
(k 8 11 0x1a46c5413f62fd97e43d37eb5a88488da388fa708ed723b24791da401289ee699a1db488f3b4914435a89d82d51cd3d6302e1ebbecbfa22dce8616d387a079a17f261cd5d13253c7dd887a60e87cb4bf37e29ce49100257cc8b5fa83f17c85aa7ec74f509918f0240906d4e5b9a8e0fec73cb00cbfa0edcdca628b97e4c30b9b211f63aa670e296802278bcd3d4d29c23a1c88be2f91f4e23a3cd7225bc207ea7b58f1454f22762454470b4a1848a20098beab58f2f8e12da73d97))
(br 86
(k 7 11 0x3a41d71b2d6ed63903f2309bf40fc8c26fd635d07a53e0ca91ae104d08f61dd0b18cb156091a7b519d710a2032e23499510f62fb15234673dccf28fec8b02e7b1bc63947d1a3d0a729dac562beee505664ef2c61041014995b3883a78dc111)
(k 8 12 0x66eca2f9472bd83b1101dc34e8084e6f185a0546edc14d2fd1f8a8db38748db3bd8153f15a9f37042e8c100c888e01a3ecf535dcc10741753e0a6948a77107e36917705fbc15f94e9a52721ec7f3b0f75ba19ff2f34b41dbf88722658dfee10d9022b359dd38e9ce739bfeeff02de51fd83a17cb2ff9b628aeb49e88600958c616bf8c2874e0ad7feaf3d3dcaa1685c17cb8300486082a202d61fe9c691b2d99dbc1110d)))
(br 82
(br 158
(k 7 10 0xc3c61fa3ec0fedee2a23899ddec0e9bf4a5cd550a57b0a87b2ffa88fec772a8a25ff0ff84a525fd0a27a17c473de16b01d3dd306c12d65623c9a3a3d3fdf08f1e14c7f61ea3af87a0ff8cdd961244be8e9a11c47c5cb0bfe473b6331)
(k 8 12 0xa43fa13aa261310ef7cdfa149872c49df94ca215faa20e89a57ea9e9861539314415efb194f7e0ff15007f95faa74eab9a2882706dbe3a5aa62185f929cbfe18a9ac945cc17e4bfe511f1bf249087a36e4eadfdc6ce69447c3b97f4623794f23bea62a238a429dcc7f62914ce65ff2fe86b15d3ef8430e96df93fc2902a3a05fd66ceb596d3aacc82a5393fc2187fd5e6cb0db8afd1869f2248a2622747457dd4ca72754403fc545308ecb0e699a09aa66262dfa18bf2da7cb0d))
(k 8 11 0x1659f059a66859cdd9010246b1f8af04547391f611d8db5dc0f5ffa8e5093226c7ec7f6da121c69db65287ae28e38d7812155ac862ced968b52fe87747ee3fb110118d250488d251b222125f924c08827649d8d59cd039cd12bb99a28cdc94472d84342c99fb4aa6087f62a2c8bf627fc1fdb045634c105fbc1016137e8025919c0eec83ae51fdaacc81fd8ac687e42b72964593be6640d9247f60111d8317d99f0454608a80dfbe0b392ff71b045f6020a4741d0362bca3fb03b4201e3557b75))))))
(br 99
(br 133
(br 143
(k 8 11 0x114eea034b003326a08ac487099a89baf0f753320d58d070eeae600e6435130334e033b066d440d38fe060cda8feb513dd132ea00d0e223d898076a6ae6460ffea99350bbb5814307c350d6eceae60dad21321ed63c1faa213e58a6d102768fd2bc764d8d6a5cc04240648ca70bda52cec03596da3221873990109b50a79923131d5ae0094c01679926801870d11c12a4bb33dd69c69511ec40dd8fd1fa0ea97763f730125)
(br 152
(k 7 10 0x436189469c1006b48b5050c691050cff144c9240612d7c049c11cc97c580237cd5a400d4952ea06f90109b11a435b518bb229d4b06648d0dcc27f70c299ae6962299df258e19acc8a73b003b723c10d7f)
(br 151
(k 8 12 0x136b06a271e1d68c756d0d5ec44003ce8d11b12fc827b3c57eda6b9a14fcf862ff34020d1b46d2d3987fcd49339ce7629fe2f0c113aa2cfe5a3a97e6ae7c60a916156d3f81a39db4d70c413f9693253a1d7e6ae76e46439dc24b0e041547e9790262e1817f3c0952e71547e98ae706a6f9a973010900a9f826e905f6b747ec0b684d930030d930adba2d04bc08e042f6d0d01c1)
(k 7 11 0x228ff2dd8a3dd9f05ac16b5c7839b5e28e7824e0b63c251693d3812a09391e12b746bc32703ff1a41fa4e0c36b816987eb68258488ff251193af808d6007ce00dbe1918249b6ecbe022fd0848019926e097c580602676c10350978c12f18c6e3e0228ff4906ff3b032da77f))))
(br 143
(k 8 13 0x52149f99e761100d6a5cc2e020d61cfaa27bbe144f4012ef6c238e66f9013f00401db0a41ad4809f8492c79be103b2221fc3f91eba0444ec1111e085d113d0d076962584725979eef8719c61a35d740ee840ee9d9183b37ff5c732082f8b6e7a0230ffccd89d40aa1841016305f743704461c197496235b7064cd35d70470414c792867eeb86b8fee8c5222460ffdbe4781a351ff83517035dd17c505c7ff6ffb70e6c607a2e5f8a06a7a2e737d23c733d0da6a4e0fdd704e0fb12c1727dd813bb5a7)
(br 98
(k 8 13 0x27182c60216487cea13f02ed21244e5e1245c040bc9c5da51fce7a1a8a1313f88f015923051018f0b247421239cdf172dd1ea2027abe00d6be1d7603173d2f1b643d788a85fc3361c465a11fa5aa216a2246862a0f61c288b9fc7fdd3b02e7b1e0f4d77c9c2856486365ce87ba4604ea28fd2d0441143046c4670450c8f041058c1167510492f3505ffbb111186a11b1173d01a7)
(k 7 11 0x11ee7144f48f149457c0cd5a9aef81ad4ac8a9418b258f3f05c3f07335e7418f3d2a47b57cadcb228664f7621ee3c640a9df2f490e11f8bea77cc4f4d910e31d9cd1dc311fd88b17df8abdec3bc582f92fa98f355f01))))
(br 87
(br 98
(br 80
(k 7 10 0x521d8243b38c6a13263f9693f41b86a7aa32f0d5c420d64746117fcf444cb3da68b8089e85ff7788c87e4117b1bc5fe1134ec7f0045ebe7b96a2258dfa7390291bdb03a3611f259e901a711c1)
(br 68
(k 8 11 0xe72d4761383fcaffa70ec25ef85f27abe4d8e52a4486f6a449cb1d180bf1aae6ca50bfa766a539cb887a01c482e1504983173d0362a172da7bf096259484b0112cbd457c0e94c4817ca580dcf4bfb36774e32204ff4e06f6c7f890765fd051a33be9a72d22425d786d3be9a71d02957f80214b5d18d9b6001af99afc97f4611df4d3e09ce20c6a7b6ffbbfc0b5442e1d9df25fda700407fe669ebc428bfb4fb65ff3d11)
(k 7 11 0x89c43b4de302fc60b87f72c288e20fea98a85c025f90531228af82fee08151b99c3fa36d3a77b1ce5f511a71225af9486e60b386fa74e34e9c17cbf2cea229022e2718ec0ff14f5e07ff8da8b508a7fca4bfa0ec44146d46ebc521fd0229ff718774f90034f823fb7b19)))
(br 103
(k 7 10 0x14e220a69c6fa869e8c5387f2c51f2aa666fc03f33274bdd388c38a11d0a441df50d383a0465b4230ef83dc5305045f34f46ea17c549d0fec041daf8e101a7454d03d95a8c48f11bafa1ec7d780af8b53d0223a231f11534157d29ff01fe8b6a2d785a26d17c94a1fd8461ff117ba719)
(br 83
(k 7 10 0x26804e1fb2f5f3d2fe24d77c1a850c4a0808e8be2fd8be2fb3942ab322f9a9781587516646b7e50a6cd8ed08c3f25fb26805f22687da0a626d443a188907f9e2af131121f915e0fb136718ac11b5501237b19)
(br 143
(k 7 13 0x1b6f826dfa706c46bf8903080cf4446c559066d1f0a5ec6624a30c8105eebc641ec1fe325e0205f21109cee0417c845040e9ed40e9e8725f8f6322f90bd461ecec66d4350183697a0ceceff17f2832ffcd8557b1911a71c23b390eff17fe6c4453cddf81eb3e582329054a2cef63312019d04f69c5d465e26c3f26111df87)
(k 7 12 0x3a9c8148be8ce24c91536847a08afe24149547f2355191e9abe0a89a26274b4209b8d4014d28472aa5fd209cb47e9e6c5394eda0dafe58f55f4d1da10d5fea9ff1514e370e0bff2f1fd79e28a1b46d5e130dd2f1b409d8fec047aaf8034e9a09c013da7557b19)))))
(br 81
(br 98
(br 129
(k 6 10 0xd9fc7f0a8c80fe8c8592fc3230465e5a8c848011121ff12f5dc49a6a1184f6a0365fd7d65817f41fa1b07ffd4ed2c64742cbe83efaacb89341512dfc8f3f0bfa157d1925)
(br 135
(k 6 10 0x950e27bb5e721c31d191d0800e098362005ba15c1231b09d59b1711ed629a6e80083fc1f937c82307f83f346368f1925)
(br 137
(br 76
(k 7 11 0xb8df5c5fd110fea30ecaffd72f5f8021b46c54645aeb9ea1fead45fdab1b65fd990bfa1fd1137e8220ed465e1101ff7e5fd02f95182f9d72f02a6a01acdf8455ff9a5f8c23b0ed642fed580ff60f140ac197e08883b02fb1507f8fec1b83fde25fd197b)
(k 8 13 0x370ff59a03fa23ee0b44408aa85f7ae1b35c0704238ef34d4107644467eb3c04609784a9a0755fe22376205dfccb0b9fc7b258ec156316a95151397936ac4a90c51e50cf92be6dc5f14ab1abe9ff34b41d86ce455e5835bb1ca6f9655abebf25fd0edce1b67e86a259ac6f57ae223a0bc1d0ba69c81d2f1581f97f132bf9269335f92fe86b1d05c5afecfd1acc60ff60c1ff74c62e9a99d711c18704b1b478862212cf66f563d9d8e96206df5b4377f39c2fe855f5ec94054461c47e8471b08b69fc3f20fa36ce1553fef1017bc119))
(k 8 11 0x2376fe3058f9c631468fd0be28aa08c2bfd08251553382220b7ab0aff35cd112d00fcaa8bfd1fe8a3cb005ee6447061c10bea3fd1823fbd71f45662b76d4dfa15ff5e6295e6889183dbe9ff0411e70827d3f888f7ce4a32360b82d0c8fe417597d02f08ee8b8363b00c4911257d2b036d615febff1386c9d592f1064199b468fd597d32c4a088f632b2563a2c674922ed564c6e08c44322c4972d4c0be55e2208ec83a1592e5e282ca9926aa460892be8a124eb9c42b111ec5fd193b7f89))))
(br 103
(k 6 11 0x1ed9a87548cd01dd70b97dff65101254502396055d7132f33445166c2fef81f8e80929361749505c4c11b6a74ff81da75d251106befa4aa88d0acfacf4f824485d3fdf092f75)
(br 143
(br 83
(k 5 7 0x85191d6f37c7b019158f4d253f082115575c009bec3b557b1989)
(br 68
(k 7 13 0x18232088cd1acec44747d030741109dfedcc13f8be4e41188860888f67786608776f9013048f1d6ffeb81de2bd8be403e238667ab1da28cd3872854648c7486ce40fd583aaabd9d8c8ec48de609783a31e084b1d6f11df)
(k 8 13 0xd21c89624030cd383f250969c3792c4889b72241925d73b00357d9fa9c5f3ba0d537ae12ba912070a1bc6f2f75df0008c929fa246cc10234e893907bc10048e9c005cc8e246411df1283b02a6e808c91c4863c112846104df736347c3ec03ec64464f9d7006e60658f04854792a2d3be81cabff08edfd41631b0cd534d8f253f0364d04636c64a0477dbcdd0440ca3ec8f11bb17eb80eeec04644a8b4e2ac8a1f1a83b557b19891db5)))
(k 7 11 0x10a1b397d04d31be9288223d8c3b4786c1fafa32be04a824e138192707e8e5f4111cc6472874e6f8e4d30b2d3a1bb34846364a17c043fd0766a7b23193f0191bdb03b197f890942abe8caf8191b4484a12c788f410824a065063c1fa3590f046cfc4e9288f7b195f01025710f632fabe1c95ea171065ae240cb781b6ea3c3f66f25163ea23393f1d09))))
(br 105
(br 98
(br 92
(k 7 11 0x1192846a7289daf851250364a122189448a1894dfa4621a244391047834e2346608578d8ba60f880928483f1b3c404cfa706c07f8090c24344bfbe243b52312306609741fd9183d489060d0ebc1eaea383be30ed743e90c3fe474e22f60440415e468fd15432f8861d0054644129a81d2383f4910ff88802178a81507e83fef67887f65f923a76d)
(k 8 11 0x5f368da46129e22452459d7474b002e21ec02965f621ec021ea450cbc8c240bc87221dd3d181d171bf2203fe5f4eda02f9cb2d10c43a710f6f068e1c489b50c38f5c5cd712c4b2fed5d18ab4feb6d3919822ec74f52230664462cae8c51d10637b641c8a1d7982592447aba8e162ba3b1fd8465daf244348e9e80199175c2cd11c1a187fe9dec440f61d63ea4b03d2fcaf828abe6bc8f9aba0fc124bc04f4124f4be9c5c2887a025ebe763345f92f04a910ffd892213f69c512669cbf229c3fe47cd5d6d35))
(br 133
(k 8 12 0x124a17837f97a58f621cc88898864110dcc3e0dc6886a77b390a91bf5cc5d678ef34668d81b5525808230ef6721ec7f3a111ec877e14e36017b0057cbc4c71088fc4e4a21afc04f8716465e066a0880197c58d6031bd702341a308d7c1187e42fc8468baecb6d1f21c17afe78b5016d35182364903930604fc6c551546b5e47863236bf18b011c50ecfa700912673828fd208bec0967437b19)
(k 7 12 0x190e421bd8c9e8327e144742fa2a64111c93a11257b010e4289e8867e3a03d3907af626bb3a05cf43d1ee24e4bc890ba8f7b3d1101350f4515f0f4a23a09f2410fc8458705f4286fc515575c6d350ba23af06cbf619c6fc417f4ffa17e5824286c9f22fb3059cbfe87224be115241dc13d557b011909)))
(k 8 11 0x712504a123a17958119d9c8e21125910fa22489221b0939b10155d2517cdf1149474242529e8c5e563683fa33f82254a7f5ece4710892c890e0477db425146fe6d111b58604a7f50e5e8b2aea2e98c092f05c539c78ca7b12e94e46fe221742460c394e4622da0bc28cbc8cfe841b03b465f2211817d24bc7f6595d090465da717446fa0d74e763a125bc9391538a16f4883636c3d39b817a7557f117b0d)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch312 : ClosedState 0 238 (0x30050804000000000000000000000000000, 0x81118940000000000000000000000000) :=
(br 108
(br 160
(k 8 11 0x12a25664457b5504c763e4e9141ee0ce52a0ff6707f1c87ca8576115c0fb990ceb233d5d68427f0f0316455d73d8c31399972303fb8730d144507f67503d1664cd22bdaa80fed1868a7599115ed9c8721f9472e1a28fcd8009543eeb2e2b92e7f139b0b2725acc82609a9c78b236a5da44430ebc44f41cd42903fda3110cd99116126c6d390c17f5520f0c0205d0c62d7bfdb88c38e51085ce4030089887c52d68c448c4d87236427f07a220f6dc7f7fdbbe407a19fcff66d07350d)
(br 154
(k 6 9 0xd17f12f9a6d398c4ec430eeb2098b3ae8b2a06757cdff18ceb20284459d745030c357c9ce996bf2f18ceb2359723)
(br 152
(k 7 10 0x1a5c350d12eab35733dc1a88a5242a60854c4c97fd062ece01a0692b3252436e104c6420386018d41040e659dcc8cf70044ea60d8415307c81a1b0397fc391ff90a0c5188984e52644bcc97f4bfe0044c723ff0271e01a32367c1)
(k 8 11 0x67814b8e64b8ec977360c79584e9704fce1ed46772ed211484213125dcdf5e4339880393da8442739c11b00783ff87ea9e08392e478381f56339d48a4603d4f051fa2999dcd0c0cee6475a608ffa01cd5cd8c18c5704569022382ce360eb2e461080e827a06b07114104c4d9a8887a1107630441139adc12b0421ab99d8af9228209086813759735231ce427af20202336561e554034bb38348c677304387b712afe2fb3398811612dc5715c18686b8bed6e06a0a0c445763553d17))))
(br 93
(br 139
(k 7 13 0x5c3485a1afe0b8daa81caa69d2137084b46c2d4305f68f1020fb2d5185032a219c8502361b89d37210e26fa62d7f270a31e02c5f605f7070e02855251175172b0349a835ae0410842cea33a02eae0581304858c1099c6c06b598227fb3a88d6108881b0fd0810d21cf2b4101)
(br 90
(br 163
(k 6 9 0x69259d0d1259d01a4a82e217495a54104ba26b9d050d48b7e1a86aba1bd8cb84223c952a3fb12c344b6b19)
(k 8 11 0x39c3c478c8a28ada23d4e5c6922bf82d7f0b46c05d14872296bfcaaa84aa12d46b71952240d255091e478468696041fed6b621240de3a31ac3842589881a5a3512ae9c82ea992a8431f090c44691c65f203f3ce28b2aff0a1a81b9d10f4d743925c1f0d811c34339a32bd7e6b0e30c7f228a1da60450f0db51435c78228f90c7f34a10e55b421cacb8c8a808a1cb89775096949ff27c81a4492c08a595452b))
(br 97
(k 8 11 0xe771412b436213923c3559042a2624795cb84acb83f4e713f41c43747d83fd46ed042c9ba3c47a3fc8f4a9fef6414a5d6436820b86ab292424e15b121b809581a0cfee6e0208968112ff5c24927ec7a88317b9b8631e111b15a1a29814d566040147fa2f918c4ee187d85a138be453e1057db18be744ff61854c846907c0d2ae095c2ef082b188805f6aec621ad1a4acbb0c7c2cff1093c480a7b01fb0561957f)
(br 132
(k 7 14 0x6b4b01654b1a10116b2110c4af88230ed60a9887818c787a084b50cc80a07a2866547f210e842cb590c440522866541fada05a011fe886221a5d0221b6206886af7b9b390c48f2b087110d03fe2d3543970644acb83f41ac043416a89641fee5d0d4cab8a2b53a969521254538f12c6c10a5aca093842d09b8d2430b45517631102d557b957f)
(br 160
(k 7 10 0x10f3642d88b1cb7700f557b4ca28ba1515fed614e063c0aa180f816b113511487b10151fcb0ef0e5aa2cc855e37b9b1747f87588078ac3ab868116b003031e6a761dc266fddc9911459b2b481852d5dc739fed16c45acc897d90be453b58f1fc4bc3afd0c036b1135cd)
(k 8 12 0x7f1acd4b13b864973501fc37fcb531144b1a8becd24bda9861ad0c072c6b0fe00a1db9fed6a89d9c511e1fc81fa219ca5c7fe07c9d2f8a21a3e0454452a84309a99a81bc53f8f9027f004d41b2d43fe321a0a007c81fece4c898aa186a4db3c787811a3228f7622c88a01b3cc8b2451f0b18a0feac81f917ec1125e58f9ec6481138818f973506e6b391fc9c170fd08277f892fc810f8f313b))))))
(br 103
(br 105
(k 7 11 0xb08c4c332b42c2308ccc1ebb85ccb387b268c88e3dc50f1cb08787321632cf60fd1900ccd9d145107c1fcac908831e0aa1a584799a89041903238d7c2a3ccdccf60669a07d8ce339d5102c960a6bccd64849c16e140b1993a880048c3466423eb3ac8831511e14dd274317)
(br 99
(k 7 11 0x220cd0c4e0948433057050cd1094849e1f61ff08c4e2a87dd5363b8021f754d82521305dc9e1f60890c5515405d536688831e128cc849dbffae344db1e0f344d1d77703e91e2e88c123754d88f482505094ceea0ceeb3223a8c348edc3389ccc6094ba822331c5d61c113acd826518882e1513998133375232d)
(br 81
(br 147
(k 8 12 0x161189f21ff10e23551dc9cb44d450663fb068460de101885171197d91217c80da24493a4e43b2068e24a0b885a61996d589a8a6fb08c4a182aa5a6656a1c35ec7707b44064489a4e426298bba22128278507f080c4b3a88cbec0f2244e43b2448d30b01d59144a6fb57f80f908dc5b8a0841fad38937449412dd54bb851717e19a6ee80fd0ab07eec9d49fa2fc5c3f770a01fa8fda26b53a424e8fb)
(k 7 11 0x238e43308e8fb853b938752d8e64e8fb0e5dc22fa1ba2e012b042a3ed1ccc4eb649c8e4a20df40382a21dc6fb4736807eabece4330cc3337d938462b392fe9ba19938335d0588ce55fe0fe41fc882da56ecad805250585a664e8fb592103347d83f422b3a2433756d1ac2d7d390f))
(k 8 14 0x21471fc96c213b939822addc1d45f28211c18880691dbd690b68960fba81fecc4aa2e3b846238b0613e99124e939080309988ab820b9ed18266e8ad25892102e262f930687640fcd8aa2e896d7f1b40fc4e186e218a98b043c50a3823ec94849c208863f9b51d4449d22506845108b0622a08890b688908a270a8fb09c2689af0a3165160c157f4205b0e2e439d443a3c5117f08709bf8265ab694a3f967450da46185b445422289ba8a28f10f56368c8da7f451f1b4137f2d890f33))))
(br 98
(br 90
(k 7 13 0x67991702111833183c2c51d9e641907ec8d82f1217fc064bfe6e17deb88937023063717872b05f616a984210907c497996716b2e24966fc44bd9fc64dc9c2ac6d7406d9f048cab11e1912bf224a31b0b8bee1c1b14cdfa0db38c8a8697921c32360d9b8af4b9121efe5a0971fdabe48d62609e4c183871755)
(br 78
(k 8 15 0x13adc09c6e7f20360d83fc8d04da1fd28cda32155e6fc2304e373f91b4352b988211bc187b71060426aa6faf220d1fa87862a042255304383060f91835a12ae8cd149091dbac80bff3fd2343833766b6c43d874db708cd756a1cac2b060bfdd74955170224d8c9ee258c91ee8360dc1836420ddd9282e7f09c6cf45103c6c1393f5fcc4dc2a8ffaf62bb6857c11ea08191ff5ec97410ab822e0cb6dd815269547fd7b1f44a3d411545de4128c85246128721fee08f58cc13651273a5919ce2925412101)
(br 87
(k 7 12 0x33da8dc3fc07f6d51f605ed45f202e089df2ff6f0e5a1e51fa3cb95ecda170f24efe10fca175ff8e50bc38a9680fdc0a5c274bbd811816d224428b8b445ff74ec008d84101513f97e4d0ac022ff888b9e8788db39ec088d82e0887e4677badb10041e8bc183fdb8d85cb61c7b06ff7bb50fa3601119bc1022f603fc1fd08e81adab03f20bed85fc2c1edea9a3611d04d97fadb125)
(br 99
(k 6 10 0x10a3a8ce4473068c440430fcd470e4234646023464732ce04232461db64d49c609833222b1044003322383460ffc428f472317)
(br 81
(k 7 11 0x73843b27f10c192180802b20cbd8b2449ae681e7b05415cd35054f633ba4656839238d7343f91f6b5042727f2fedbd5c38390f5f84403eace46b5a15ab34635cd1642a87d5bd91968ad350361e7205402364c8b88ac4ad08822f64604427ad0840ff6c9c8d81f94b19c10324e44b65f4471c837b2426b80c111b7f25)
(k 7 12 0xf65f21e7dc2307c8367a6fd2106a112102236839a0448c2388d88b80dc08f44e420442cad23588b9d8962596c25ecc09684bf52d8224b12f6607068c2591c013d117b0131bf6ac32460b04432f6b16d))))))
(br 113
(br 99
(k 6 10 0x30419f2cf762478846405ded5479005ed9c8f1f75250b4750644fe815d5575c1661f679190bb45ec2bbcad6648c16e562a017535)
(k 8 12 0x4384e761dab88719b625a5202ab9c846089b411c11b1ec9a8bce0d84b089d9083e590f17e62c17f0396b0e49c84117f290a16d13a0837d9380b47d88e241b19d668423023c86347a113bfab83623bc84b8143214420cb3842b223a0442b9a3f4822390d593f381809a0f907fec9391c031c4df644a38ea1fc8c7c237d88a8f9e2682747fa247f65fc28984114d170763fd44845ec47bca054a05de44286cf2022251f62e0fd4706c9d04589629ff5519f63446f64141f0b7f5725))
(br 143
(k 8 11 0xf4133307b1907867173d02e01b5c1579b01975cf0b77f751fc0241ba9d8281107da14bb1d615fc6704e02750508eeb9e42521fc2c23ec15d44d3c80ab9281a4edd49411ac5d4443446ff25bb08d823466c9404044955466ea0a1c8460f90ccc23204cc2319cc8b982e94098202b7754d88c382ecce649c2309c73c533d11a26bc399871ccb44cc8c1116fc77671c3d88b9021ae087b3b259bb597)
(br 88
(k 8 12 0xc31f053108c550f9881e6182998bf6d5703047cd3308421333b11c175b11436fa525725017ab0c97ec770140e64253517eb607f39b4a06d042e08974dfa52e6a399f38ae0843d6d0503042762905d5c9419c950425019cb673d9de70115c3b2b8ee3b05030e39e3b042760f83e1083f0ff47de78bf2fd9dbf8286e19c339ff90c488ca41706ce2bf7f572500f8bb3504143519e727)
(k 7 11 0x2b9e80f4ff6f282209092806251d8834204aeea14104a8242e26988fd09505e40f4ff64a510f90d7e18a2d33c83d634e90898415113a41512104a07ebe8173de70849a359779692745304153084ffa6a1fc3233df0406b533a115e4962341212559))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch339 : ClosedState 0 238 (0x30050004000000000000000000000000000, 0x81918940000000000000000000000000) :=
(br 103
(br 105
(br 139
(k 8 14 0x18a10445f403ecdd410463403ed5fe4e6e069bace02420be42be4dacfba072436e4e042060ff0ab0b37f87f42701fa92066af9af36b38462b86dbc3aa8211333834045cbc0dd8709a96eece2e820699c4126b980a189a0d02c45196702c068cb6832ee0ca28020a4ea209826d23904c8fb2193a8ff8f12c2ba5a7ec2babec6907e85ab7a221c789613348e4842585e8a2617abee8be41a46514d3008d33a0a0e438645de2d584b874fd80be2d5d284c4401c3fea9050f15500bd93464ab46859a205c46347b4b0d771d)
(br 151
(k 8 12 0x30f2c7ddf613a9828ae138cb347430c7c43b386968ad1f3444d451973ab027150925e2eae0080e0d1519c10450504c062b5cc2d9e64228082621c54659dec172af4411467141927d74c8f833c3ab84c171a0aadc2d046978bef04322b0612d045e020542fba2d670d2307359156720ccb9bfeec1719cc122968ce2f76022a0b38fa0c5441a48b8bee1c05c17d42617a581807151b2972151d04270f73d333)
(br 155
(k 8 12 0x9c2e22e68284e5915645270de343c2586968b21709c378d0fdd2316426b38c81119c3e1c33ac9186e081e370f85cce2ad5f62394899872eb888e34f534c4cd337d8268e15246e257a5450a501a0ac843a69666066ba5907ed4af608b683352bd8f6978a0eeae5296d1496aa4e10e07fc180434834d03fa2ac361ca107f8668a2fb124af900806c3d581fe19a28bed545c19a480cc5f6922eaa0b8660d41378d1d)
(br 163
(k 7 11 0x39b061c673308d560cf0d528a3681d2e323e1e21d9a0a05a960a0b3c4649419c112ece2bd6d0e2ff01ece06259145f61c63c3f3a66a2168678242a3df4770dd19231be7c42502c8d2c5b338c35b3700fba515fe063e664216f04c121175900e8a3b81f1437dbd4bb7d019ab38dd9669473085556cbf60e4141f0b34c595333a91d)
(k 7 11 0x7ea288aab8d1f0f01422b38171a0c92db42e4a338671519e14842e66a203f8a07c8f6e64625914b4058fe4912456c8d05d14963f94711e82916d08d4905972504683f51c233985005711fc85238a292d1d2e8266b2398e24b1fc8e44b6d1d)))))
(br 109
(br 147
(br 160
(k 6 8 0x7c1a0db0e5789c313b362b4143fdcbe2c88b62d82ab49b9d3146e5e3a0754b05d70034b050d114c55d01f1217233318a2ff2d81e62316ac93869d7b55)
(k 8 12 0x2dc18dfec11142f0305f62f873301660d27a424e1a29989255c11d24533737d0671a5134c3383590745da43ac6892a272914bf6b112dd62aa978f86ea0c18b9880f451ec23970d1c2234503861e11848c1fab570b0d2491058796451198b5662274df61bfcc47718c18c22b9bfcbc742c827071b820a08e1c44a380a1b51d7446dffd711d561a65eafb2acff6dff2ae1f62f90af3987104f6c213a6ff41052348fa40f00b8659830aec25ed3453337))
(br 155
(k 8 12 0x6e08bd82212774fa4161051f482660cd042299bd80a85a1ffe5294ea11410514a00d154b6a4490e4503474133a30f0b4110b346ea46258ea8e672e26c3c9b1d08c6616a5aab11878ea3bcaf64d86697cf4adc4717c811cdffd29ff10dc62f90cd15ec1d61c87c31d41fa661b8e87fd0419dd4b2462c998ea591d175708c0bd79982319a087ff2e15e826600e9965f4338a8ae82ab0eacd55f2968153387e475472302f900d14ea38ebc6fd01c6a2504cc3c0d2ac110bedecc2ae331d6d)
(br 151
(k 7 12 0x330260a33a30060abe098784b3fd914060e0cf3c67a8c457c410051747d83f4d61188ab83306623463a1560a22be11f60fd358adab1157d95b0491d2dc5414af2ae9419a496e2a0a03b8a082d1dbf1ccce1ccb47403e188a3f9150f6d03c750500a6d755701f0519c382c1ce4165d4ee57230b4ae66068155333c197)
(k 8 11 0xb74b8674500edb6e3f9150f11e6b25c3e0167e107cccad0796a88661980e9ff27c803e187a280fd5b05cd70505d6c19a29beae0fd6d0daea5f839c8e82bf0ac805711d00aea028061e66574702e0a08ab9c83a2c8281703f56c45711c415040e828cc4d8e96ce82eabf8ccc5515c3fe0517f8b28939144ab1f2a8741fa1eda3ab04661cd6436a8ccc5919e0b7ff5c1c828b22ccbe48c7557b44cfa449344eae6172d977d))))
(br 113
(br 78
(br 167
(k 7 11 0x11a0783ff0d7e468da2e561b474397f02de177575b03a917f01f2420b5443c7f0e82e42b60e81f897f0b43c7ffea37644ae0be4752c0f1381e272dec82d0f2d9c40fab4711e8fb0645f2dabe2b8ae460ac4b0dd71923c2d0f47046ea57a997)
(br 163
(k 7 11 0x424b83f45b1d055ab872d0aa560dc117c12cb88e5207554591747d908531e0f8a4b70bc2a8a2becb5557e1e4b852451d1d4b5dc7f21083e1e1099fa0f0be7740ffb3556571d0e4ee7088d5cb40845c6f1a2ba683a7f55c157f8be14914239496852065540caab7ff5c2ac6935145a8fb21304451d8f0bc2a96c28a6875f85aab861e0ff)
(k 8 12 0xf03dac418b80be584237636b58a8dc74971649701005bffae4500f9dd00f9590be088d25b6a5c96dc844bb0c541502ab74a391d03e2e5a862dc84149bfeb72290e182ca5868920ac18ae6f1b823942f8a28f94da1e5a085240d2d034042bc69b803e5f655b687f45a3ff05bbab646abed5474bc1d2df040891ff92a4ac9ae3e422242e4ac10171a3a6e114be97c508eb60aa3fd5b0ff8afeb12172d7f)))
(br 99
(k 6 9 0xd9cd2d05f061cd1230fe0fc1570c49921e37047112d7494077f958adbc691a5baaeb91ba875250ebd2d706e086ca59d40fc9ec21d927d72319)
(br 87
(k 7 11 0x178041fe8a0b81e3a02e1ffc1e9097560be0db8c24b6587fc10aabf9ab0fc96868990ff80260cca7fc07f60c028a062ce2be10b52fdc6e0c38be4b2bcce596fd91ba9562581e3a3de09564f90ff875c111f4855956ce9ff11bd8029a8a3201a1fd6d2ad8437ecbe460c2da4a9ffe91dc0fcb2d8402e1fd37eb09ceac8d2ad1a6197c91807b2d85b496dc61234ab6107f8ab9973450b)
(k 7 10 0x7f368880ac195514c111b6ba81bbd5ff64388ed1846be2f88a46188c245213d5fc95b42c450e9966283eac3a2d82d57d87fc97822d97c1788a5918683a19cbc0782ea0f81f9259562f92291956439dc4bab17c9568d451d0b29))))
(br 121
(br 147
(k 8 15 0xab273302c2575198148ffddd220741712442d15494669208555a41f0265a168ff496ab5611644154c25a6216456dfb373fd8aad20b80d034ff7225a0b6442a96b0c7fa5d05928c2489bfccd260c03988d69fb28d222583b8857e10db06bb25774105094ae070e6a2699b83137f8f998c8420980b1ce18368cc40e4260b225a1086f22665e0844e3e07d05e1310ff66d10928870c9a68b869d33370bb6b0efdab7d00fbab13552d0f)
(br 159
(k 7 11 0xbf1224f922948bf17c8b7db42f04583050c92833a08bd5f233ba86933b581a74cd442108dcc0da920b069d5f9292248a153a42732d5916439ac84a0c9840d5d334ff84a1ff27c86d39918735d1868ccc1640db497a4398a82f370fe18e6b28a0ae33a347e8b242732d0f)
(k 7 11 0x3c0b54714414e908128c6963cc37a8e60670e1fa9d33d28f8793829211466df50aa1523a50c466f2885540ff8439e2a261e5e0323e17332fc5e00fd17bf57032173307c5072851cdea12d2938f80fd1b403db916947f21ae949e3c670a8da13332f0f2b)))
(br 129
(br 139
(k 7 11 0x135cc050c1a41c9c01f4c9cdc046ed545c1a55469270706927ef155444b5fc17c84fd22a905068a1260c5c830e2661c447d6ecdc07c9cc9204416ec0b8290809a65d8b60fb1100a1fd99a6c9bcd27ce88a9a5a3a0665c0472f155266094044d2d0760c141119c5f204d6fde88be423badf5751)
(br 147
(k 8 14 0x2749eec276b08e4a6e8984e520a4ccbb25af8509d2d107a2d2aa17631050cc18296b9d1d2086907e46ff1a60c820a04f9d1271909d3774172ef74d60a4e33a4f0a2f90333730cd25a4e1685aaa851301a16866e6e24e4a1e168b21f3491a6e820f8695bee8b8ab9b0b9778a5aaa4685c74441c5145f20289a8a09a8aaa1c414ea4fc25a6c814154df79a8a571d0e3d217c80517c8c8d2051ac3d14ccaf0c431e91d4757327712507)
(br 163
(br 141
(k 6 8 0xc4eace062ce5a8619c94738719ccc33b6b8433b681fb6a3499c1cc63cc30d7873a394b473394b5ada4330668a8717d85b3a39514331975671f)
(k 8 12 0x1a5b4dfe52b7ed5e28c2805330704a12d79084a0e5d8660e4f99703a0a11494a44b0299800b7ed155c2b9a6675e0cd461433df1a41c9f20a4840054776bc5719ef80507f9bf20741ff86690737ca68a5007e99da8a4df62f90ce6619948eaa50be437f566bc9484211cc3a5200484963c29998948f30cb27fb1d0715c660588a66e3be820a6e90f999d24aa23e8856434b7ec29b6b88d21c4ff60e2ad74e3be4f91ac6fb1c5b7a44f2b8ae33ab2d1d9d))
(k 8 13 0xf3a51e215d28f5900cc0fa59c7c33a0a15643d1c1fa6f8422ff018320a87b691e0f0661f6a1b4cf7e947f210564df478ead819c7f297150f04c010b99c941fc96c0797e1104cd44c309f24513057dfd95b04207f20e330616fa675b474c420d5906412301e2607005ab0b48c6622b74a098660e032d8418f0cc1c310331f67410f07ea381f6b0462a03844760c310bfc3db419d643246339743))))
(br 147
(k 7 10 0xb22d0dc332d014056d0dc5ae21b8b52d2e7fb0703a3e4e8068281abe4418294c6b18aa9fecb66c20df52417988847c045f43b06210c1116d2f378d07c754ebe8738701674dc4e8280fb334b96837fa58382d0dc5aaf90bee1c2c96ba8420f96ce948623707cc1592113a92ab2d77c5)
(br 151
(k 7 11 0x2d83f51c7210432463316e6cac91b988d15c1970a3753928e5c0bfd04528bfceab6da305b42d97771824f9305142da3f475732d297d05a16d18e7b2b63d9cce40acd81f2da3a16459472289723c390e43d1a4914a51915331b4723a1691a3315c107)
(k 8 13 0x2740ffc7f2390700141dc53fe4f930d1404e8f656ccf039c8a527c9141f1fee6c5292c1c1f2da3a094141133114822d89a0fd471c9484a2d9708a6733004cf8222928b5b4bf088420a015d4cc1d41fa8e39290ea2221970a60f91068acedab237d4635ecad8ea2d39023360649f2308360c1f2da3afa6082d677d03327fba85a019b0845d378d1d2f17edf0eab622fa01fa8e390029a04c1fa5e422c85f825193e48317a2be9486236c78738a01fb06420e0984411331f7043ab48eafa2375c75b72125972b))))))))
(br 99
(br 113
(br 76
(br 163
(k 7 12 0x5707f7c646db88db733e09ae3215c571fddb82f822f8e4afc6055ec67643ba19a25610a58eeaedfb0a975e30961a323a81707fbbfcd45f60a43aa38951f71e0b3aeea191c496440d12ce3aee7774101a6a389c87bd700dd737e9c2f7b23201ff0e713babda807e8b9fdba6b8d437ca390843f4a3ad43c3aa386499359103)
(k 8 11 0xc100fa45de4a10f082ceb21c8c51f754685701806aa40a0d08bbf873082e66a8d750826a23c5e340a9a88f178db7fdb89105f231f937f8020d63c5c1fa05cc41721064df8c590aae62990808298f1707ceb88fb18c6e8bbc9d83c3380c8c09591a0d03cee3ad195d7f21683e013109fa478bb385a338bdb806e296a04cfefc607f14812985c5a4cb9b3ac8ce4b3a8c8a32c6a5d4758d3543))
(br 97
(k 7 10 0xc83fdb138467d86aa63a87e5c48101f242963f90f7624781f2ea3573096322abaac440c79a83fc8d0c45c4e2347141055882d5575472c4ddfcd11a8d14747811f66bea922a8ff6a5d4070e52c4b751907cf635b12b)
(k 8 12 0x3900362e324d081e03fdc371d8d081ea187d87fc191aeb96223ba9626faba58070d3901b1e010b9adb96247ab80d6c924e51c03a180ef74702e0f2fa1c79a80fd88d9470d3901cd734b44702731f548831a90c5751d248d4cda8b281205e45e718dde3699b8a21a8b9641f24e9606ffe931031e9752fa13b2c42d2c9e446ab834bc2702e0f9794795a58b5b13a9620b8072d06d2fdf48ba3c3869c8b54684e0175e90345900a08f2920b84eaf6b3213879df07ab8b20baa804351c7917817e92b8f35c1)))
(br 105
(br 133
(k 6 10 0x840138d9ce307cbc806b2968d0fa519652d9d1a5e0068c872c4358737f80d2d1a861a825b100c03471291886105e46f923479aec8031be51e6b320191c4a354b27)
(br 108
(k 7 11 0x7a46c383bc6b4494147921b440350edc01a233283c659170439bec1a22821f10c5634392b93918df873b84ae2990f6e31dc8c7f61ec38ee5bc3cc87d79218262a869e83fc5c3ebb8af11878d35)
(k 8 11 0xf534233506a7a1a93cc82527d10e26a08c9d652c3cbe817790841af886a922e7a5e478baf274a3c60a0bc9798203c3f61de0c1f9e045b4ba8246862a3050c20a580fb208b9e83d1124b040d51c227a2e046ef9e965e02010e8a3998e221e88c9187610f346fd4708f1710a3ec9865507a2e0b96db8f2154bcf40664d4e31dc8c10a39c619fe3c646ee663061d5cc10b717873d354b270d)))
(br 109
(k 7 12 0x24bc8ee574332c1fe32f0c11d4568d0c1c259762ef22083da65e182c54b0315d47072d049b7c1177f0b4d33302d7d2188982364ccbd1c2596bbc396ec1231530411a597807bb0b4b1c111d1846ee86021a305b49d338b51fa19a08a347e8ce154116275f7737919d641bfc54b25e1c88d4711afadf937f82cf4be846e92de301f3dfc010ea4746066967523774391)
(br 129
(k 8 12 0x118cff0841fe4a4e0af6688c4714b50c29a88aa2e7a0a66a314d734b41aa9814f423862e1352d1506a8e1c5d2e1472d16a4b53689981896a882d057f3d09658bfe43f62687c3f20c802a8ae9c6c54c949c1c2de3cd44303c9c430068703ba258876a62460ae964e6615cdc2e17815c5f62bdb97c38baa8389a94f6412cd5442e0a0bab809e868118702753433506a861a98f0802a388886178080a2e6a7a07b8c1d50e8c7547590bc77274c826ea6a4626c147135254f)
(k 6 7 0x39be83507d90e1a2f00362753a4d4af043ceb8b4208a978ea5306be8da21c468c532c47f60d471ae3fb352b33)))))
(br 95
(br 113
(br 147
(k 8 11 0x11c175c2f91f29435174682c88ba91a16760d45c8dcc1bfa0593f49cdc1aefc6c3b07286347c43508b988161646c1d8fe4231b83fc9ca107cc4832a83f45c1405f6c631c19e45c0f275705c3f9138831085a38429860c2cdc1db188c692822370736b212dc9c6eb2749423f91380351d5c0b02f22f8206b03fc6c16ac353ab8876cd0365e2851f6414340b9d20ff5546c6fe83e3fd27052303fd55156df92ca6a280288c7fa995500ab23e0d4f2d)
(br 155
(k 8 12 0x5c4b6d811086ff0cedb0219d02b2420becb20d16f320d67170424e14c484f9906b3e19181b5f078ae469d81f05231b44e890d636af0c0b08d3c61b08ec40a3b84452307f8460bab576708c0ed5c2c461fd06e0a85edc143b57870d3100d47e8a80ffedc34ce2e285b6041cb37940d228b20d3391b6878b20d60ff75675f2d067f56fbc8441136c086a1a896461bce06c4e721e48b74372721c1)
(k 7 11 0x3a4ed9c9c3c038de0446b984f8204e0f9c139ec84e18cee077485642b81e04270dd07c93828721382b682291b049ca4c10721011ba1dab81e0460938dbba422e0f8ae1f0b12ca5290455cd40f17eacc40f07f2be0b902bf56038a4038a85d020a4f0814d051aa2e6968270f102aee739f35cc40ab837ce2e2385305815f2343)))
(br 105
(br 139
(k 6 9 0x268cf172f2782e0b82e2ff0fd808774bc5c811bcf064350c8d28a9a0e0200e5fb190ce690705c353401aaa0fd1730cce0d212f27)
(br 155
(k 6 10 0x1d986462648c1728c477fda0b3c4e66161aa84c14b07bccbb99858774133815411b1b4b22e21d1c964e461a0ce364611a3846729e00fd1b06c1bcd4106ac11b6d151b5f4272191)
(k 7 12 0x2ed23cb889ab24a03ccc797301405ab5f928041904a0ff0f270b1424b2d05883050791868723d48e0a079192a7836471383fe1349c4525acb98724e9393aa200b4a66b24217feb21b6d9117e162680e5fc39a80e41ff9a8e23a293c14b409a1947073509b0e1b821c82609c17d40b4b47330961a12c9e448503f64736a0828360583fc6419c341fe130f2343)))
(br 109
(k 8 11 0x1c02916d1c82d0703433071505a0e6088d5c060417c14b507ed5cc42fd055c1e661059c5f050108655ab0b44dd5956662a1e188cd7c35225e3688207d8db86e2692c88167103ef5640a48da8a1783e0a0216304119b02fc6ab230503c39871c60a46661a011a583e5362c8d82b6c8be823998b3820a11017333ff50417cf0970e0e03996252c82c28681ba3ec6c4d070623e33c6cdc130e536230d2d0fa4add6083e232d5905917f)
(br 121
(br 159
(k 8 15 0x34a3613303fe11cd1d90d210ae8c140b28c1ff0166a23f5034a30b6133035231e867f87ec820683fcc24a07a4a02910ff9081fa503fc0d0ff815c1904961fe2e079d40f00a287a17460b9e1c4f51537cac6895c8998aa03fc6ff150f404252b0b25a08f8c5947d92c882b683987958452cb986611895648412d28336adb224386aab230d29017810f4046d270b0362e1a0b904bfdf0884e810f2b57)
(k 7 10 0x230cca48467528662a5588c52330d0f03642026cfd210103602ae00a02a21ce1407fcbff0546908bf278179073d017330042e7a1b4cd041c02e3ff17c94a22ae19807feaf7e2e013d0781036e19cc8c05251842f13331f0f2b))
(k 6 10 0x51c7fe11f60ff9cccc13b9948476b6d7d09e7a279b5022784707eb68855981e913c7f2428469efe0810551013d255f)))))
(br 91
(br 105
(br 151
(k 7 12 0x81204543d07f95ba248ab52c9109ab43d07f92da219d64027fd7b12c27488d87a608f59fad12452d1fa138f5821d3feb681e0781f5a04d1c4723a248a5b9976268097e1617a78375a2e07a0ff33866e21690a2f7f0e0cc7fa3db107)
(k 7 11 0x84ae10942ae1f48fd2154748c1fe2e2fc5f648d582fb2ac0ed5e7f2b581dab7d3047d2b91802f3c3357cad60ff1ec2e213580be50babec8d8160dd695607eac141605999b8ade31eeac8d2c2f0d4640d61d341c0c9a80b8d83fc960a4e9341c041ce7432bf351ac168d83fc17358842f91da58281ae1afe1c35b1071d05e057b036019d06c7d172f354f3d))
(br 109
(k 8 11 0xb1982e9a077941d1704b1de50745ccc3400d88cc4b0445c1455b692c23171ee464287444cc3428c07f0c155e1c1d304ff762d61ff65782c38608ff4ff762220e860360b2206ceaaf5a00ff1f7646c9d2bfd2c15341b0b83e9b8dc897e25978e8579783cb42eaa08eb5b24b0c431ad891b24d172c491b72d0b4d6b2360a1a2c81b2d1886912162b4140b41467875e199e6fc0c5c65a8e1b0e16912620c4312d06346d66e2dcc4ff63fdb1077f)
(br 121
(br 139
(k 7 10 0x716f8ac1b8ac11553b0d0f6df87095be163f8222e1aae036da0e27602424a678af13bf8b5011c49c84ec77570d0515421045fc3417be8362f2101154cf002fa7602ab868ba78719d204a213bf9690202008bf812b1707)
(br 147
(k 8 13 0x5038ed563e2ae44b66c04f866e660d64e02979b84e2e626caac277b97eca62ac15860178d0e364140ebb226e5688749045dc11a391830ff62587fa11ddf61fdecf19243942e0b0e02918051fe9ed3ead54b4343b0ec1c5683d1fa20e447fe01d5f61ffb1807550c6441b2707e8375b00e1a07ab988ad03aa8ad8cff61d8a471035741eef84158799e9e07fe36058afbcf0f57d10b4191f0acccad1725b680756aa831050b6741882d6c887133272125)
(k 7 12 0x3c0a3e94868770b83c34079f434a407b582efa9e5a0e52d0a878681e9e62036fa3e9483c34cc399be3988ab96e0f8a2c84a39eb8f8782bf098868bd9b60d764a37cc4ea661b4946d2e9986d251bedaba1b495865f3d2368256dc31889ee7aefa05e6c0b98868021d95f440f6d05d4907bb25812b)))
(br 113
(br 147
(k 7 11 0x1d73c3847cc76430d88168e0e0d554d90502fb6c8d81c2d5c16b7ecae0a58c9c07e55db207f8b85a07faab07f83731d9053642d094dc1feae360dd8460b185a0becc46e1c16b1831cf1b5d070d08e11171adb22905ad6d9571b0143fd04a42e14707fa113051e1c1d340523805172314a111251cd41c418b61b552d05a0ff170d4f)
(k 8 11 0x3ada168745c2930403fec45d5d34170c40083ff3c6c11b6a581dcf1ac10b3f52246965205c87310ed587b70d88970f82ae1a19dd4573505c07f8d86a784b12b68d90f07fe1d1d485b53c085bf64b0e8681e0be087534a440e88621ddf0ead6179387ab8c64b1740217c111c941623fd4b40b58e83958168d8785a0f12c74a44b3d83a2eae168741c870795c57039880e06b9a0f0e2bd8969ea111d4d0f6360e8b85a1d074f43))
(k 3 5 0x7409f5db4c5072b)))))
(br 87
(br 139
(br 105
(k 7 11 0x2f016362e0b8340b192682e178682f90705271341860ff454d190d417e5b3858072041f75e26d8902260a0bf6821aedf62ff017411126a7ec1241fe2e5e1a020b9b425bd836da044bc5c34008027fd72bd836da008b828020be5be1246e82c5b7d8bfc533da36941c745b8be1c360be1c369d2d04c050d014f)
(k 7 10 0x1c07050744433fce24e26838a2088e8371d19d4413db9545cbc377c3f8697e0be420c3fda2360a00604017d112505651010f21638a78221a2e105e443b88457e56fbbe388277f2d0f2821ad8c7935a0a8a040427338040ad1f67fb31170789))
(br 147
(br 113
(k 8 12 0x6c1fea535e1014329a0ec2cc35fc382206ff3fd888ff418f0a0d8d083912169343b0b470c62e358e88706d86bc3fd2d110d09da67905b02039889c11844416d07d564d47050583707f86cbfe5fa0dc9c1393f47c1183fc7483fcbfe189dfa07e87f430858360c16d1d1fef22e2fb089214df292826980b8fa34141b066e07faaf47f81b025a1546c1f16f49e4c416879a218b68d80b0f732140dc3c9fa360ff27d925)
(k 7 10 0x15e1109c2c630dc9c1c1a13c341f09cb4760e168688d8285a1e4e07d8c310f878ea0798c19589d1f0623f062d4f25890d66e5284cc406e6ff2adb4eb36250501fec160cdc09f09b26ff26b590eb111071da1))
(br 143
(k 8 12 0x63360d2044e09cc4ec1cbf08ef81731015d418df8621ece07c2e8e7507fb7da583250e62255009c2239a844e10ca68396e5a8460412c1f84810b9d9880ffa04446d4b1d1d2813501d2c368bd044b8111c10d11eb627047411702e8f5b13b9d585e2591c1e4e7611c2201fe5e96838236a3c17a5888eef847ada38c61136eb71eda03ece4e1e1d0041df481c748883ec3bdd178125ad)
(k 7 11 0x7c0209f841c177082eab2d36474340086260ad85b023b360781fa0981f1d17ff08d652826cca3e94c786041e84368e932354f02202acef6475a08c7c2c64099a8da139b784740322ff6b6d12c9f041c0473e1c1733d580badec802da3a05e36224b004d70434157462a270b12c4b0b0d33e7))))
(br 79
(br 143
(k 7 11 0x8b6be9481c1fcc47a0edf23c62028020f020a4346d050ec8fdcf7d00a0fdda08076780e6ff051a4460dfc96240e808c082242da4a0a6080e9bf42f7c2109c009bffaeb721c10845e6d1d0d2903ad6128741af044a836e36a28fe417f9838a4e04e2ff258107ad)
(k 8 12 0x9a0e085440e00544fe1a20da60e0df627eedf7020dd1ffb271051d2500a4acf1d8fe170706d21251e4a20e031201cb436109785e7d0ce360230f565e822e0bc2ff350141baf85cbc2c035345fe0e4e19e05d0704440fe8108bff3d343b2f350d0d41a97868589a14674439a91534214117f882860e0203fe661302517111757e4df11746911085b258b69a87fc344d10fb7767d8b1356f90fb770ff839962a8666fdab0cd1a8a288145ebf350b1de7))
(k 7 11 0x7444071063ae209dfcc44d8ebe9280b27867fbe95928fbbe00a02a27f0416b012b07891dc772fc1d5fe0d9dcbf0737f8171b01a226fc88c743b84a360737f85f39e820d8371b0441c740101c741d2f3740e8042cdfe379e05a7edac029286435088697e1905c342df41705c743393f6822f0143e7)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch404 : ClosedState 0 238 (0x11050004000000000000000000000000000, 0x20081118940000000000000000000000000) :=
(br 119
(br 141
(br 143
(k 7 11 0x2f5b11eceb72101b6e17da18fa5323d6c9b213705e52430678f210cd0e5421a38111b5881b213f9187e088e46e1ca4364c2183956b5290ce08ca64c346c670b726372925486b5640f1c34595332981b6e06a2fb8f731b85e7d6751)
(br 113
(k 6 10 0x1d25a1a361783090868520636d605e5251971645e06de229d654373581b550506c521c8386d080e29942cfd219c1f261158f)
(br 108
(k 6 9 0x1b0db7338423381a08031b550ce5e6e219021090ce46c2d8bec2141b3978a8355300d9c03888681b8601c840d034159)
(k 8 13 0x5a7a6a30888183d519b0a20487f3431e0986aa6314302472362a24d0c9b039e9329b0f4fe0e22285a40883c99d2032748458838466611d584611a3162668f421ffa423030e47a421e3c76217f43bec178c39a32391d0c98daa86a218860e3f05e221ad0c2272370e1f817f2872425223f38d9180e2a82cd8a8680e21e28876a4782a8626154b46710a5c831e01d1fa531062fb29c2a1c9833754d8520a90866410aa8b397819c84cd1401998380434a67438ae7415995))))
(br 149
(br 113
(br 98
(k 8 11 0x1fca60891c25a3844a4841b72c3fa25896d62105022aaf17b0119d4417888ae08949fec2883b9c0721f52646adb620436e2e41906df91ac5f609d1cab1bf446dc54358186d83a103963e93590c98a11bf55423c988f3aa61ad2c07390fe52236e5b0e21c84037f0220203e70d7462124dfc47cd00107f8cbd949183909d4ca42b8a818296b088a329392107346570079de36682a0ff35014f)
(k 7 11 0x5a8f667e888c817ec39c5354f1540d672820be5ffd43df4a3c0be50665b6c6841c2abf830c088ab810f4faa3c30bf888392810b4829da03bab384e8085f6d201feeacec209c3fa055582a35c58d602d21ad0a9d01593503))
(br 93
(k 8 12 0x3f86901219e8294d83e4e459008359323ec350fe8738a1ff0d4bfa094cc1ea99641afdc05a4d455b19d5d0053a009a82b83333dc13a6b0fd2020ac186852258180078c37d4b199a1550507aaf7b0cc78c386a583dcb1ec3dfaf88091ea22925025e918a314b6bf510ce9018f13a027a6a32208ae0fd0437bc5132d234bd85f282121068cae43f40fd16bc62c6868d0714e40106627e82f9cf2133c06bccb05adf98761019e84986aa8c6566ea3c2963857f11)
(br 105
(k 7 11 0x1ec0ff692c8c8093c21a86042761cd42191c061fb10e8d2cbc0867f66d233dc6a0240aa9060124742aa96048022f431bfc533222588aa220a9548707f404d443029559311c5484110dbe26fd1543fb7b0123190d)
(k 8 12 0x408c6feaff002c7461a09ef7362b8afa236b3f434e43f95c7f11948683fb4eb869e376b08aea30d4f0303f918e4a41fe8c8c7d3f94888158313bee02011e35887fe36691c9bbec470155050da10a4320422a662e844471929cf0a424184448c3208ab80fe4fc8c2208c84937f01fef632521a063218312642aa560ffa6a05ffcf7b1025ffd7064ad54044997ec15f705d2615055df70608411d09624326efb550827e21010d0525))))
(br 113
(k 8 11 0x9703a0a04040704a032ed20065c0d0386b2e831e09c17110d0940be6a8cece98f9714430db914041f14951bc949e27b68951c86b4b110d290390d18496dc8a0e424789fe0a44459254b84f17dba8552545c504a950d2a81a034955d2ea64e0b6a19358aa84e5daaa0c345c6f0c222d4cab33620da10ded2309b8bb698f2514229930c652b21c27fb0baffc50aaae8a17b1a86ec22fb6911077f)
(br 109
(k 6 11 0x2274056403c280785832141a02e6ba30d016343034ced8ae8d22224d541403889060a020b34df2460a43896462326aa1a18a66591101b0a5505957f)
(k 8 12 0x2b06aaf8b104f4af2b0114d0e1fc453d844134804fe1a40df21223768256a2188acc501042114ba983ec29cc81b361fc5f24b87fcd58d0c014580e7a1d21fdce9d50a0e05c9d93550d7f02e319bfeec05750fc52068386b2e02560056400a89e885937f0cfc6110841f64b8340a07630027e07137c84838023397bb412b8f250031e01805a40147ac8174d4333a021098e2c19c840401044aff0be486540d4f2f3d08fd2f013db8697908029717b48369a83813c9c380735010d6343e7)))))
(br 113
(br 143
(br 95
(br 149
(k 7 11 0x964c4efe015341a10fa83e40292a4407790845b839be49c9309d5c0e0f947025213f9b41455351b412c1954020a290d15d848c7f40888ce2a8cfb27f51c550517052029cbf8ce07aa97fc4326108a90221016b)
(k 7 10 0x5d93bf83765e056417c81c23cb8df572f4111c11578117790d7262344f263715d9cbc234ced72619cb64aa9b5988dd643c09d1cfe5e6683446db828758d2dc461a9eb204bbace1491c4a4e02126aa0a0c44a0ada11edc1123a2838a45c840fe59c217906e4efe2049c6b308359c04359a8141a8389355054512e8e6b1fc461c3faa8a43597231769))
(br 99
(k 7 12 0x23c8f1723c1f2105642e1a8cfd31e0fd00b1a588681eae19f65d78c0fcf06aba00a721a05ebb261735871d42a8b85f266b529205f25df4c787f4911a372f18b6ab237f145fa4dfe521acc648c08de2f01c7200e762f92bf752d22d78b9e09775be1ad1c1c176e8dfbe1ad1c1f141ab9c88c7c8be5d31e0fd010193aa64059cb18d04967870d51)
(br 103
(k 6 9 0x28ba8511d0bc3d5c1bfc2208c38691aea52468938305d6e9a0423a265755a905c5707e80f5737f80f392bf1a381cc68348c132b9bfc0d112905)
(br 91
(k 8 13 0x23466c6d881b0708e36ae6a2c55cb107021a98d308292808c39482a5d01766a383c3b088e5b85e5511e0e4c149fedc5e1c9324d540876497276f520a2882252329a588aeb111b08dab10d63606c1fe8d21042361e2491b6e557f0500a360784e370e38c6ec55c108d83a381fee78441bb106c3fd2380e230e2ad9b6e0423fd051463fd7b668d91948691a350d66a0211b7ea42441fc6cf0140db74090ac80ec51080a38108d96423010d294f)
(br 87
(k 7 11 0xf65219c554414515341c07fe820f02e8ef26a05ef20bf24d458f411b4752c17a088ef96a2c51cd481002d6367947a588e77f89e2661db4bfe221a0d8371e18d1c15518306c27fc08271b16e3c3d9c5b08fa917497925)
(k 8 12 0x1878c04590d62f901350d41172d1c6aea30861473507df000e886a8aaa0a0762f914515ec6a11e8cf2c20e4a1281b2511e110d0477c491a6449485b425094143692a78e811211d77c23db5ac2f3d85f143589f151e421a5210784f20864c217907fa279bec10e7d3e5ac20b58fe51c8f0e91e4204584316b0216105f28e831e0fd23c14b58e8fe5b44787fc0fd238f3b2005af148f3580ff0d21270010ffe591414e6514d4014f6f074b))))))
(br 141
(br 155
(k 7 11 0x6b1b0036b9316c689906b67e9c8d86893270da6893169c89303109465636dc2c40305398d3708c826795ce595072da1ca568c415ff8deae07d2208839e1c6cf4703584e55c37ab81ad81ca655fa47493a38ea0d955106206952167)
(k 7 10 0xb6792894227479d201b9806aa5a1291b426efe142aa3a3396c032779007552d09cddfdbc03083d3422700672b10e435ac29818d65701ad60742019288758a385593036dc8c0141f60d556b392d1b28401d4cd44f676f234399091a46dba0e4dac1631b4282236dc58c6b996227fa641aa7d25a0efb058d377f59))
(br 145
(k 8 11 0x1ad52920ed3f603a3819441a81ac80c83e532119a932cf2e39899355309fe0188d3d9d65bc508384a05fe4fdd0838481741234c65c4684f6e552d06a4787036dc0161fa5545c118b03234420b8b1392bc6d0853270ba34d92ffc7fe46ad91ae606b2fe16805e1c351d240a816340bc388c340c028b42b1aa200c5c26834e4df0881a080d03e71624b11c6cb80d1725c11038d7fb7087170302d513901a2e0887fc0d04492884607ce07fe824903446065197672f)
(k 7 12 0xb8bec043eee64ca99aac8928b01c6bee1246e0e03b08d45f612635031733d32239a83aab481ab68062c4b594a8036739c06ada8e2a063619e54470319e5e2cbc9713fc4acc806a4cac18b46f1a0e52f8a1086b2953275901167a08466272154b405fb418696926abb20a06ad65a2729031b7f91))))
(br 115
(br 143
(br 141
(k 7 11 0x1a70dac5d87eda2face19eec55618bff670309cbc01ccd445d83a98e8a6178bed0c5400ca70cd239442525e00c1f62340cb7a2094bff03677d05a83a99484a0cd4ca4a22fb1d3709410ccf5c5f60f5a329330434729970777e1c7f2d8fa42437528c07da1810a292855255ff8378d07dbe81b92c684a4efe07260841c2125184972908421a507bb09421df19ba99a4f0359)
(br 145
(k 6 9 0x2f0fcce6f94725c03291f4948c3383fc054b87f40507f4979b015170c01928425214d0c1c641f20c54d6e00f1a62e613fc974f675901081c1829be5e1242517cee82dd7ed1f7cd1079717)
(k 8 11 0x31c98dc10dd83211037d0b875111048462e8838084b81be852019d65cbc070e96b35970110e0978a0fb291116402c60ea37339d9992fb1d51c33a3292f21df0014f178666c1984546198303fe7f2f9506a22008666c290660fb110cca838660e5ad8c5194888751bc68ccbf7c550560c14e19b8522fb0dc33830a3062fb02907110a466ee942499aa449297500fd0483fe0e038075527c8c8550503a08073f6301251d)))
(k 8 12 0x1f327fbe16c3c1b87ef848e819285fce90cbc8061f0a1bea6c2292c684741c02290cc99ef89933850f95074118266b2ef20070ace4690aceea350f4f254215246f2afe0eef84b8fa52ce9ef206fbe3a042ea3733023461d084a63419a887d2921679511a060de3447019859ddc006426f1a10b394a787978556fb48df411d09d4befb58326eb2431740841d45a49b017052da144c109fb492b7c15c4e149d69071d3d01))
(br 133
(br 103
(br 143
(k 7 12 0x3c24ec4b070872e7f1121407d8388a0ff92f5e22df0042207bba304436838fe237601c1f609a62b3078ba20b60f9210141f1e0cc85469725c1d0c020063c769712ece10c6849853fa32f13124ea1d8933f33b68181f1e1f40f21035925c0494469185e628890c17998bec6294d0a628890e4d5f30e3f89a8a1088afa4a06174cc49ecc691e2497b3ba82f110129)
(k 8 12 0x25d9c628b0350c1d4781fc84d07cad8985b07c8190873256f829e901f239f184867beb60679e295b04c2be81b9fad8373f857f39d7601b061fa9c9ad81249bfc2a181a039cd3462998660ea627b398ac8333f10e3419d48e81267e868fda300224c930ffa3f50cfdec1fd1822ba8c4cf3c113b210fc8d24ea5248d210fc0dfc4c01998008c9ca4716ce00ccc19d189223f50dec2400b3919f80d5ba1c6f393626887a355999261a7e1b88443c98436e871a034847d11c59ca210f67292f))
(br 105
(k 8 12 0x138438fb09a423f9030d432021a93422055340c6d0c4789f232630650c3327402b64796c2384c289b7c470854793431049c0d6401004d4c60aa6801118871e123d9c8c8d9f8920106b324e36a8d2c148a83c0548edd0e3402a8e863638836871a11a59c8458081a9c898250dcb46008863ff13f440898867212c720d27e84a3f422d6c9253caf6248877143413f06d10918466d10b3f47f21aa7ec1a91904272104b411b6d47032f)
(br 101
(k 8 12 0xda12c00b3baaccb86623b686d0f030022236a584cb3b6baa365cbc1251e378b2f00e022f1a44399b380307154d1b06a9e0723f9075325c04370314606c6332da67421aac44d4513a1a93fe64354b80ae94ac9f86a0d65c3f06b0e03970ffa08090243fe523a82f954801479f87fc009fe69acbb985e1989a521208eba66720080111468527f0e1abacbd191e1d63d04208ccdc4117cc8831e7e188bc091d65e3c3c08c3f408808684a3a56c3f929930b61e63d17d6d1a4079880d641342584974928c78359701072b)
(k 7 11 0x4582303ec350c259140c03818060797430060a9706e53428c427140502406620efe0451fc839881998838349a2609a0a8a0291819fac812916d20ada419350c0a5ad342e9688ce409894140dfc3d83872c61fc940e05f20eda00f2f93fa388ce4550560c9341030501d6d154d3f1b))))
(br 109
(k 8 14 0xbb6f8c441988e81891c9811e784846061ac3ef49ac8c24029181c9bf80a02339a30d43150e8d840878180281d29fc1a00c1a8d0595850830d39162720e7703c9a18a0c2e999bce898669506ef8e84d570e45402934b101437c8791c9aa80a24c3c0fe8ab260a4616c1fb470528e9a2a82847029cd1c38a8681749bf8feae007898fe41f203abdafd40aa4d4c935599014130d236d106550501e05230d391d1b3b4717b0360f6238a5c3406c87ee1a04d8c6b0d90d391261a06823581a8e999d1b5505013f)
(br 105
(k 8 11 0x920307ab60a8666e061e074a4071601a2a1e0a85edc4f8b4301a1345d1d6c118693c0c032121a1717434a6848e41c550c6c13bb86c4ae68f6170d2911e1247ca91e6ff09c13857708f09851b430cf19a08693c0d647b2642f03bdd880d84a549517dbd8c8850e5ec43730e272829e218df411d032d6360640fd37fa14871e1218d74320e6a09d1eb223cbc32360ba3c299ab18b14b146a6462bce30e150361ff533541430d01)
(k 7 11 0x214629795845335904c561592828c526692212641a025fbf1e04c140cc0abb3a4d2904c9a3a90e9a52560e524429b9482168ccd2493248dca77cbc7b2a8521a023a0a99325030460637fa14a4749bfc431e1ba4c74394dca4154310726119b90979be2b0cd4c3a81f25600f9131fcc290810899de150c2516bba09a1dd833be83fc373be903590f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch439 : ClosedState 0 238 (0x8010050004000000000000000000000000000, 0x21081118940000000000000000000000000) :=
(br 113
(br 97
(br 108
(k 7 11 0x234170d3925fa03567655c142c93fc169cc8918cf690d82fb576100a1aa92fc56c29207efc54ac9a48ff7108e7262034dcac8411364110ff45fbd102e0ff0888de3370d05184052b8b827e8b34ff3fea046c8c0c59224461155c1fa2bc28121f91143759058d15d1e15e2c712b83f624d4b70bec00edda57f1615817fcae8c620ddffb8562fb3703796351f610b)
(br 78
(br 202
(k 8 11 0xc3c5448f8a30e9b8623e5606e21ab1f2283e0f7e12a3a92b708ac271c688d51b7034038d552d05ac2a18b01a0e07fec20d891862ffc1892431a6ed21b64fd2ac585ff0849fa9d1f032ec5849fb6e0bac35609fa3e2eb0e597fc55859b6bb3a6e0188a23946c7641be84c4069fd3846fcf5d2d1b01a3506f427fb0708417ec7c210d37244b46c168868c1aa481a8e0b31890a337212848a5a798d59)
(br 160
(k 7 12 0x607187fec51cc4069fd00c2ba3d889a8bb23788931e1089e13937e7ae85b925bff06116dd3403508d46e38d749545838d01a8ea108c0d55a44a9c2915b24a386f42235140d64068197424c180649550c292035345d3)
(br 188
(k 6 9 0x59b745859b71660c0849dbfe6e1a184dc0b35530b26a2cdb92706109bc68d7451128d690849cdc4694d164c453d8d62d54449884e07bf03cacbb591f)
(br 167
(k 7 12 0x255354c8d255360c8d3705323f4a258c499640ff532711d2a891f09fa29c19be684db70f8452be62d541f37ab06e4d0fb0823eeac0d6139143c2d109235d51c8d0f926ab525b87c1f550b03e4f9288c97ec3b0791b426fd86e1f9104e1703bb23)
(br 195
(k 7 11 0x9311449a2aa6dd348d1268a9b06469b8033504e590bdba68f3060c2ba1a05e0e34df3408ebadff374682e9a2249c1b13c58f66e1755ab08db72a8b9065086a06ab26489ec0d8186a34dc8cb702f0618574326e072ba19376ff8680ea94d0930617fc49dbc19bc684e8b064dc2e0186b5326aa5fb)
(k 8 12 0x40ac8b33a930934163116924edf908b7e50ac9072606eb6b207c6a4fd93c7e85ff48ad8c492711f6e83936fcf18b1068d81bd58fdf83e9304fd370fdf81b47affc5cad8402f9dbb100c346c570426fb60851c172ab21b94c3f7f0a6da541654f6fa4531b91a018dc986eb2560b31a4db74583ff3727d31a442155274c5979010b8aab4b789224dd8633fd808859fec1c511b8314c9355212b1d))))))
(br 87
(k 7 12 0x2347b05f6c362228f6a1b108ca1b177faa80b49fa17e3cb3d8658b8bed8406f2edd44343108856c213e986a2c9561a3597fcbf40f03d1f132a0b87c35bf03737fa04ab396f0dc0d27f81b97123623c5c3e78817cb61832b1124e0d5263c6137d317d9968d156e2b10dd90b)
(k 8 12 0x17ec0320e570c24d3fa8aaa112db5201e69a8369c9186861b4964c461b49e2b32a619640c2b1142b61033b0c406692c81b8183f4c256da160d4343744d8824b0958594250a08339e71091ed123ba39420b448ee8e62285a41686914328ffcf1840d9b87c2c0c34a17978a058843c0f1245f20585f245893b2b6f2c444e79a8b10d51017cd2826c684b119645b2f36c70c1126f9671b10d61164c315e58d41dd2b085ed838328d0d73458e6e196258a3849a4ba88e329fd2c4078851d4246eff5597))))
(br 153
(k 8 12 0x110c8723855c2c8d10d5cd4610d4e4430caba6876050484d45166c4bf2c85abd08381841d4cd46b8b6241120ea79606d12520a6a38624890519391bc893901ff33ec0ff8bed8c511b1104416059bd58374c85a2451113b02f631102c289b9bf22208932891ffa149f21ff0bcb444ad9446f855c3434c14e4161851a0a299841cf0cdc37598d0b4503ea20b190a5a6098ec22de6181f65b02ceea15989044458f2b5795)
(br 160
(br 72
(k 7 11 0x132610b3431a0a01fa646ac82ab834966dcaa6a177de849a0e09f0608d3d54474a8aa79118d7506ce306e654c110478c17e5df653230269fb49ccaa88e24c3e54553c8aaea231a0a007faa94c8c148d14ab21b187a697fcbf54f341306e945397e91abe2bd54be64d4057417fcdbcc80ff871a8530f054d03)
(br 82
(k 7 11 0x43cd5934a7838b62115e641b2483757a2668ec1c1bf40a8e0474a07f94a086fd15c16bd54572489c6de68389a08ca5046d4c347aa64698f34cd3e24780fea47f0d7a180e8f0075de19905c8ca40ba356c16de5650d160be1c8f5d1da49ee13aab4a3cb80a0146e2c0d88b4e5fa2446d7c172f0a499570be471b052303)
(br 87
(k 6 9 0xd81ab20680cbf8c0bf947c610501b1fd89fc7c27b85e1bb70bc36ab561b0e0394239970a3c21b624688d059505305990323)
(k 8 15 0x269c8394d070243b750739b624ca348e5c08b784611950531230c6886b24388f4ce434438b2094f7500c0ff1aac4d1878d56bfd38c018d8f80e9b9b0e2c9340e3acbae82802ba87d1b2e0280a3e6103230591f166365ec40500f9a062820d387ca0f19678418ecd59c82ae80a036720a06ce4a6ac4eb0fdc3087f7ef0603ddf2315444fff7b70c3d3e55ba9e6c38104df2f6c26e5871c1a093734e6c446846afe6dc1feaa9bf459cd1308d410ddb80bc601556ac03dbfe53cd5939230d47))))
(br 167
(br 76
(k 7 12 0x6d04d3c0a721a07c390d470bc87993d9855c1f348079b923d342212f8d950537a88a193b2708374a9c98194caa834dc1aa98f8d85c140d8ee1c791a987855c0c190a1c51f750ec930f03d0c9c938d07fea11797)
(br 62
(k 7 12 0x341b0aa0c9b9c868286a447daea39c8aa0b8f85866540f7a8167602f641f4d364e46c1b1707e340c142ab64141da38766c8db781e8da1030ee0f2268414611438a3e172a2a8723b859b86ab8610b00337390d4f)
(br 55
(br 103
(k 6 11 0xc2a9058121d78e1c3904ae82d1c0193a246403450500b0fc50156ed71ff99eee17c2d163450e2a14a10f57)
(k 8 13 0x18580e9a3c80e9101e150cd4a107e4445bd61522867906c23fe150c4e0db18590f0a64f0af2039865569078e684df28e01886ae1c4ae190762183ba80ee28e06163ca4485433500c0b2cff030f4701eaa03e1abd08c330c9fa5530c03559311b86b21e078175b1b2b396b3d5220181b6347007d11655c0c0de58685b780b5706c64f51398c4f9147390142bd8cb822c2828b245b1072c4ee1b426e038494700a7739a10d89))
(k 8 14 0x770be8fb450b02c069ac2d1c0c125a246b685ca9321902d1c0c144c94238b791c2c0c0b448e305c3fa2fb470d116490b9557142ae3c88f420615e846ca39140dbc1c470dfe1af1b78332a1623fb71aa8ae1a635e7a6865c3cfa84d1cc280f428e509ba248500c3e5400ef3ebd26b448327795bb00b5599268d234ac6dc7f6075030503a395f8c1351c0c1a6342e551497079f51e51fa4d6066a1160fb6919871e4791e4ff60e225e684592f8a147f90f6e1524066541b03059109))))
(br 174
(k 7 12 0x3d0eec27d302c03c985cd6fc8d105245185d0d066b93064dd6403f6a47b26b4c9521dde28a1070f0d635a40b292699902c66542c8b3db1a2bba8640c2bd083acc95c8a16190307057a1b10c84ca4d48a469265251cd65cec0fca83e469a8181f26ab8cd58991ec5585ccaba36540ae6b261f270ae6a2e06236dcb23a8c9260a407322e21c066fd13ea5d4478d359723)
(br 83
(k 8 11 0x642186961794d1c2ba5700ac24d45a1070f6522342d143257950aa37d90653595fc99325fb08b31a6e0d9640de943efc9ca12184ddb276903122923162d541aa162c0b0d67fb42a4e985379592712af69134c8d59115125e1e2c8064e5083c29b88a21a865c45115d447199519a6a230c8aabf45039301c32038450717db09166a0188745958d0290587ec950fc88b4316935569c3)
(k 7 9 0x2700cd414c48764e1a018322ceb90827e958d6b24e3e03f43b4b8783fd22fc3c841095842b2a64a9a4d733e421e32297c69b88db711b2e2f9112325f903403069a93f446a3889475925c066b9a4c86a99034593)))))))
(br 119
(br 143
(br 97
(k 8 11 0xbb3181bc1e298cff620c838a299258c1c02fb8134cde0c4413948c8b21f63dd004524dfe2f760b8295593756901c636b8fc5f602ba862db9cc5c2982882163f760a6dd05491ba0a0b37d38f0ec161a4448263cf01622ae0c8a2209a42c441c933e95c196ebbfc4dcd08c93190d06433110b2907c2bb1a0cdc0ab9333295520cdc1fa1a4dfdc26ac8a6520372ffd59a73cae1651dd051b)
(k 7 11 0x936e453b04ee816e6024660e360438b2a0cc84160e02145c595290479996d1c5326314a4163e4d9ba366e221e02c398fa8cd83606cddee660455c08ab85808ab9b94ee8689224d4c3c49924ccbc1b87a387551199589))
(br 163
(br 121
(k 7 9 0xb27fee2a2c1c070620e18434cc9674690ae0ec615ced1e210764a57079d710550b250d371250709262d34115c0e109de545307ccc4955259d0501c02c1fa59e50d01a520fcdfee369828d329059441c94699d8cc0b079519)
(k 7 12 0xdf2462770c0d2d34dcfa419fa8326e0858cd27a6e8699a77fd27ba228b4c78381a1091838c2ab9a60a7a0282c499cc6e0fd0162ca42a828c27613f61415414dfe2aba83a486a4d09fa6ea2d2039b20d1486e0f3a034a43d07192686e3d0c634ce9999663d20a360ec34bf0b2b83f9d086fc1c1b94e744929df8a69a0a1a67449bf6fe8530b28887740b738f25))
(br 108
(k 7 11 0x301af2524d80d59790d8881a03048f41c950386e1b12035e41f26cdc3c0d444248b3d07850351625e2cb4d122c3eea0687e6c044d5c25a090b4f41c3c0142fb05b087e540798838b215c871147370d89c31a42e17969360c66421358b0247c348196878954703c1662068291305ca97c4816039080d11031b55)
(br 103
(br 173
(k 6 10 0x3afa8441e845144f1418e2d082e0bb492813a1128451309449a289e2ba9422e6612825c5750b9481e02f14338f19384228f0864990b87143d14692507)
(k 8 11 0xea1c50d20e315a4963c34838ee1468a22663b8388a538a1e3481a1f310bca434928381e0a4be8447d82f8f07d18e20e8a1900ed231253389274c52f011c5006222e8a0871426818b92b4826126d2193fd838d2139b11c1624c6210b4a2d08ee49a294e2878160765e0f471261e24c8413a12f4534c0f47193306969999086669187161f31a105c69d59985828450f01fa3be7978332fd3298955))
(br 98
(k 8 13 0x9a38d91b2502e4a083371b25d902e29c99066e4b360a0d9e42605953831b2557094a13f2843660cdc946ca40a4446410e5f953933516462479bfd4a2ee3c21371b25072741b7d09fae35b82ffe283f9410f1b956e4a196906c0c99c497829190654c351125233e206a4606a12fc84a0f4ffae312db80890bbf44da092d591214a08213daf35cd0efdab00786313527ec989d3314829cd352b82337e9ec5d06e5ffca18863861ac993f40d8a1e37b8799855d08d94e6a396825a10af6eb6491755)
(k 7 11 0xf4296f0ec443c098186c510f42e3e6c086fc99e947812228b42043b23d05f22911f50850fb371ba223759126ead237a746fbf0f7621bcaff0b6137a12fc331fef846105888a20bbb8f25))))))
(br 115
(br 143
(br 97
(k 8 12 0x184613fde1b198a0a68b5ec60e3ea0c820f965ae24a2add8f740bec098290a2111498320817d875af4124c188401e25274d8c7403df90a07831cd444903a1428cbee8b80e24c28aa432601a93a646819bb480a33c0e220a26ed26e8182c18348580a066f7e05f65fa8dbfa03989b84fd690141651891123e18a165ff2894cdf758c6c751a74c17d8d217a206e1a05f60e520b5305b9b8db3e41b8dd590d28237a5f4364a9388d02e1b1c992a3e22a6c471b08a16058d37030f)
(k 7 11 0x49144443fe93fe5f2a8a028c92a17c8761265415141c6eb186f7e1908ec60a68a6f7e034a61d37198c8381d81ee874446c0342f143600d1403731a43601a299838031b93801a29dee8030c8d49dcc66521e02c730ea8cd84961058689202677ba5e298785e3e87a381651199589))
(br 149
(br 153
(k 7 9 0xd434370326e5ff1654c2c41ce8190d0c494dd44390883d350c839c24b4a2741c5081c4b02ae18c370b109280d63a13f1061ad75e284fce131279420e5086ea21a0649fb0df84c402d7864fc054b0b13)
(br 163
(k 6 8 0x1680f0d5f03410869cc4803e9448a2033700d3c8b2c88cbf1bfa1e6e6795e242c94019d8cc0196805034398fa8bed6188cc57253707)
(k 8 12 0x11f2171bf485a1fdaac2d11664050b51637a40c094bff164e969086ed7f485c351563fd394231fd805131dd580a6b5fd20603f3db7e54e81e9d2d00e065b8d435e79ed7c9908ee07f64b6e01177d8296d5d0868b2a1006ee01929d9ca0d7344fd930b82825af03c25470324d4d5c12f2887e5170664c5304c10ec929bac9983ed78b25ff2509484250969f612c081a783d931282b929b97e2ca3e4326216128fc8463198625725a1066b213030785)))
(br 155
(k 7 11 0x32baf9bc68622e224845719858315f030660503098797fe9741a7745b1b5eef42aa26ca46eaa9080514bb8ee099492442ab132a0980c4214a24b237c30035f77310beee0791a0443c235f55e9032496a781a2f82312e224914321692b260bec5d548d37131d)
(br 134
(k 6 9 0x3c280e1b88714952704e2547f818784e1884927858b0e907853a49d65e4254a8030724c9e8ff284261249542ef8aaa09e4ba206cd85c1310ddc1e1415654254a5c4f503e9252769)
(br 152
(k 8 12 0x8d2349d5304293063a05222075f11b869e270fa1e2fa089d1fe06039c48d2fcb83bafa7a08be38c4938c619388e9881e3518446b71b868127442c96340f05dc4370b8181e11a17d239a1bb91a069e821b91b6e4e0e31ae610aa58b063ad21889c0619eee4a0c818391a0644c74710cc657c234bfeee016bf1a061f2a2349422234943d3c088380b93e4c64b6e01c9f2f703aae0c838c666dff0779930858ef631a6e044e2b10cab8fa1df364ccc1907530d85)
(k 7 10 0x20d3a0ffc4307dc98e87927031132a44938aa490edc474c44688d032ae848d490d550730f0a4940c8649270250884a0f06924e91ae662c1899c475a40b0270f02653aeaa61025457503a5f49058d950a646a48dc14531b9255c34218bfc8ff1a56e45770ec7a06114141d19130785))))))
(br 121
(br 143
(br 97
(k 8 12 0x167669828d30dd5924a41b03f76962ec360a110923c8f3f0a40f76e2825ba041be9aec6c5107c5f641248055b00a6a5549d35700a24b8838d35324c79fb186114c980156dbf6c2291f05ff8f03653260a61a6eb3a61e0db4c17d8368222729cab7cb00adfb0ff514570ff5642c868b20aa6c21b8c65b17d8120e409456108d7a09480d8ba082ff9bb4858631f00a366ea21852cae0054ffa297584167fb01ad2096222282b09fec171c54a2f90570b02b0a280a136f9070c4e97d914983)
(k 7 12 0x19a581783c1fa3147092b868ab57062cf90beacd213361ec18a3c682229288fcd806cec2c1b291d12414c3f4476c20ed5c2cc434e4025846a920c82e9ac996584290c51d24345da8cd83824b4a39a23ab08d3a68a058660b0dca56ca210ed33fe99a4824ccfa644124241fb1e8e5e026d6ae4981fa61699a6a65218aacab590b0f0d32fcd581a33490583e75511995))
(br 155
(br 103
(k 7 11 0x67a8c46d18ecffa03e8c760fb330621c9688a67461994a384733190ec4f616982e868280fa31d99f181274c5be3a31d99a280a32120ea8a16ccc492dbd8629e8f2235dec234f0146423eb9d47535dbf26fd1d73c57cc8143fea051f7a68aaa263a849cf0b01a9251887392d284c504468352405b09b8e816a155050affe92489355d315fec2521856c1d494f77)
(k 7 11 0x13c18c8833214b019499109e8eaa121a0491b95eaaee121b4200483ed551d221d9b0a41ba3e185a0b643a4a396c18617702fb33124c51cde4418525dc24bb9b8e83293284a1ab2d284521705b41472d1fd8ab370b11ba603ba62d5ffd7817764f49550d39))
(br 149
(k 7 13 0x9012b6135719f64fe82628d5bb9ccd89611c24aeaa03d1e84109b8aa079b8aa18864de7facf90212d55057d135f496c426e5fb05b221895c149b8c8ec194221027ea39995c09295393390d02a828693d2caf05831211388e0b294a5543416f841644214f3905ab6510d20d41cf0b7c262146b651054b0902c9e01fa20a4e689ba3fd9b483d10502c0ba5111d5725)
(br 140
(k 7 11 0x2d00b63d0654a14993b1e3a12b6007713bb0a84b4a11425b2aaa0c6e21ffa49380b73034ab26084530583b8806c6c18a93fda85540ffd430fb5377491d310073d4b284241c4fc63492527005aace81ff524160c9405b88241c748d11aaa2720b8864830428e0b55059569)
(k 7 13 0x29a0c74128ee6e0b2213a96422386e1a955b0964203d3c16a582adc8898923d92d841603ff7104928d110d1b6654298ee7230849283e24a9caf484a3907e553c033d2a6921154d84160f22298a6924e3c8a618524360c490167432120d12583612ac832754d242dc474c4038480b2a5b84e83dba493827cce816cec6b980e1dc1494770d831d69)))))
(br 109
(br 133
(br 149
(k 7 11 0x6e4a0a0e902621b92b68290d01d140d09ad60e8e00fd3702ce93447f8c6fc94248503fd3fd80b3abf250a44a46169a20b576340a6218a68d15d0706db100fd5d0fe4df8437014c4fc951ce447e91f607047d931e888a266c847fb76bfaffd250503)
(k 8 12 0x93459360c427140904c4a068ff1f01d053f0f217fa77141f75090fc3f01655dc4ee89d4261413427147e09a138a3b9f82826a284839880e37457f9d272620a7e0783587a283a5c229b874ec909281293e4df7429f486b53453103e8a5a0a8ff035903327fba813333f0261a978d07513951e447faf84c09a3fc133f3303450962655655d40300def3214cacd87617cc4951d0518e2cfc08e4c5f370d4b8371d958d772f))
(br 135
(k 7 10 0x1340d64331b063589b9c82f330150e3be598866068e10a8e5e5b8ab311b930baa8680cc161564c508f11ca614cc4cbe5402ac84d4908a660dc16749ab22604d5c6b8688d4906ff93551bcabb9786b314985e6e1354c0ada3b9c81f31a4c593705571b1d)
(k 7 11 0xc5468d23489b8d034195136143a088758d1a48e0a064a98c034a9a203833c82c28254660d830508848eac8623481837c318aa8968d4d82ac15dc1336ae3a5e1695641371ec0d8bf36dc3d8dd58025dfb56b7cd9339409c69799e1af3c24e9031b2d470c5292f3480cbf115a401f629c50813fda2b48490fd628c54521132f55950f)))
(br 129
(br 103
(k 8 11 0x19a386421ba9d2170ea0e4e62e23496c046356dd4750c9ba40c292dd9ba0f247445d859d988490a6905ab6697518a0fd3102c07c160c1e8a19bb132341268b1a22114cc1d04071fc880fe0c7fa03a08283c330a0620d243f5b00e8e249384ed2e2125a43301e53d2064fd1aa604fcb3a930a00b0641851063c22b612348c229058e84ec793fc498d06e6b17cba419cec79fc28982207007a2c696cb407864ff6d2aa079648d7d0327fb698503d3)
(br 99
(k 5 8 0x9c3a8783e0a548ea3f0541138b61f91fe0722b2079552d01223869e24b0c9b2d912f)
(k 8 13 0xdd1a078500d31492716c299321462923a04e3ff14c0dc9f28253059171002b898c889803a49e61426ae12216374dd24c40820fd493706fb07e83123efd6efa6141f86f1a9e11844747514c8ad8481186a78ea04b23a982989fc881ac83709b68110d0fc235e1357154290bec0dca41423b3061763fe90fe3c14228223c321123c22dfb4100d6d0b034a76407fb253d25b28d5ce9c21b8fe47de91387848375508d3c1b828370502d310537cec89bba0453fe4d2991031b)))
(br 133
(br 143
(k 7 10 0x1d4f67e520cdd4ab8d0cc06753f130d1851d4dfe538a03807c5a30cc0fa21319044af166ee8c006760a6288c1e88210f00cbc4c7509a7e06528a46926ea3ac782690b99246eb213714813f1f25)
(k 7 10 0x3124c33360a7440731029775b1884e2805f706e0199934c41c10eed4c5d96c4c12b74140c8423948270a6e7e39853051341cc47d10c754e94ad853053109c5590920fc3f242ee1d81b9f8286f1aee3a19a6c0ebb9f948660349ff36559247b08d3d1c212ecea928b1a11647860c914cc029564c9d371d3f132f))
(k 7 13 0x7757db48c2b68583358dc13f7768f20da524454e8664f4c34a28649a561245f2087d47f20ffc43d25e3480fb2b0b2261dc15a412585149a192b1d07021d35b0649a568f0093dc9aafb831d082ee4680fa4dc41dd0dc924e00b069213a6fd249270932e4d55d304227ccb934499089737dd832b6925))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch496 : ClosedState 0 238 (0x100010050004000000000000000000000000000, 0x8021081118940000000000000000000000000) :=
(br 72
(br 103
(br 90
(br 78
(k 7 11 0x1460682038ac14c1f3462041f242070fdb00c0300c9407d286e5e2642418b8689ba945f224ba839f8121098801dc47fa01d24ffb061f7508e4207031ce13210e23f907a591063ee1c504dc3feb940bc31f023035b0e2068e09835f)
(br 88
(k 6 11 0x12d2c888d57e80e0fd5f08801f3803a3df3f19e44bc0fc840c13fc1583a993e4698c2067f866e6980c20a7f41df39a6eafd55d294a032bf40fd00cac9f201bfe5cc128c4e7bba539ca52503670f)
(br 58
(k 6 9 0x6980383f57dc5043f14cef9914d003df2d43733c287684fc00f0cfe44bc2ee941f95e9d78275234fd54a0c41fa2b13431afc742528ec2313030f)
(k 7 10 0x2321a846e17c1e47061423fd71c1dd80ff4855248a49c62f8ff59e0dd43714fc74c459be11e3f703fd190de4208c851c09a10f5301ea614c3c77c81ea7ae621b94f4fc70c09918464d08c9b774a123ce5e5284c3c9a0603cdd064190d437678e98912f1074a130f0327f83e07c6e1e4d5304c37d304c0fc41f04467c87c182fc9b94a0383e30bc53698ef9030ff161c3cd))))
(br 106
(k 6 8 0x494ae12839f8061d83c880639cfd2202321dca4175714a7e0e0121fb608494fc31910305)
(br 114
(k 7 12 0xf807afbbece61f5fc84a9fd17f2094f04947d825759609fd735d1f0621cc1ff47ee0e71fee4abf90b72f5d19a5f92e9bb0817dc4c78417d18c4ec13fb5ae2133204ff17794dc3f56b3e68ad29a4836b843c5fe6f87e2160c42fa30f0dd4200c94fd04531b831ad0f03e24253f2107fea37b85a2584cc87c31375f05)
(br 154
(k 7 13 0x17898225f078180f13d7037c3c9f2c29ff0080f1fe85e620901e26469eea2f8ab4b0fb22ce6ce2888c33f339783381f88c303b0d184a00e65cf7c3c2c3aa7fc12aafc42c05d5e597601d71905f6177e8ffa1859f29317c219117c070ff40c5d406cf94ffc8b096c1882373bec020038abe4f91ac17d040714ffb864897c913096f281e0783816c0e460c1e424885b033f415305)
(br 170
(k 6 10 0x1ceac2c837504c83751e20232f6418078bfc94ba728389ff2075391cd830b6101e260447f60603c4d7f203c4c57ad01e26072aca57f200fbab295d0b99)
(k 8 11 0x9e012e8fa0c4129ff4f83015d19fadc3cdf5701e4a1be6e1e760e1607e829207c82d03b70081fa0a481f204a7e0481292be82020bf024f903c5f176f3ff11fe890ee03413f370ee7e1784a6fb1ff8afda32580eae87d5f10a7fe244ff83e4c60c1409878911115eb418b986217fb94af9013be3127c9b878580acec86b4a308c842380702620e1e0c784460941051222207e9e6189f20e6e1e28c189d894844098838784a024fcdc48f08266504250071da51fc83fcd5b0a30f410983056153))))))
(br 95
(br 108
(k 7 11 0x2b43385f8d1fe9d8d7470884b795a1100fa083efa1fb5f2505044473100a6e11022313bcb1f1bc19c3dbcdc38e6a3825cd116117c113c49f278afe5bc0e60ffed4708d6c69bead0e60990d7f2cf563b990b39c1bdb00f088e75a3fb00f131fd82686a95fcb38f207b781e6dad539923)
(br 158
(k 7 12 0x56abf410d68287d00912afb6c1507dd8419308ad5799671f42982a085f44ba91f208df42fbab9e1b1811a99cce717e270f5c647c10d7c09422f26e8d82eda084893e5cc7fd6302b8145e1886e60d902562fa050fdc5ff8863995eea9d69a85610c368ea13f1cc1be49486444303f79c323848251b085e4253f05db4d)
(br 88
(k 7 12 0x354c8de761ba646f47330c4db21821878bf2aecf3205dce122535024871b5a19c6d1222c8110dbe1bc8892f0c9f9383654f34bfba0854cc40e11d963e239af382388e979c11e0f34be4903d4cc3be15fb4a610fdbf6bf3641684ce440703c0f8d03c1dbc1383b5767991a82521084dfe438dad06e41a9b084a6a0dc3c3f258d892b)
(br 78
(k 7 11 0x33049f9128104ed80e3c81f6c07892701e07f2d18120e172b03e0c7654c7e2f210b61f979081e842f06a423ea9e681f9c428fa930610db8a13f371ee920bfdedcd424fba0c6e660de0dca3ebf2222f0c08c86dd17ee05e0c408891edc0ac1f3ee929a17e0425211bc68211b0c43c5181c3c42861880f02212b53ad)
(k 8 14 0x75309f1559579608a68c807659847cad2b57f31aea1bf1a39ce785ad15a444cad038ad57e97f31b4a03825845783fa2607f996f10adcc215377c8afdbf27f95a2b41ffce01f1256ad8d2940ff0bf907f9842437a3844b41f0cd4268de1e6d938381e5639d4246738231fd9cea74a614701e5f95f93fc09f387d07c85e7f438722679a6d922568c20e82489175a03fa0e14c1ddf263c25695c8c03e789644b09bec24d40789a3fb138380e0f2b15655e79dc6307fe1f23dcbc9fe3b83f77d703ff0f9c3a1913399)))))
(br 115
(k 8 12 0xf37e3081e663aad2b4220e9e230ba9d8583fb1a5df204afe4d53c1c8d3a8ea1588f86669fd2341114c1cd41d038accf3411038220ec841cd4a1339919c3f54867abc59911c3a6a14c74317495aa6b508e6a92760e079ea3f2706f4a310d8e8accc2f7c8d024472b0380ea439e566d8ac1ccc9fe9fd0c20e308a4d4078399e6849062e2aec22fd5a8fb099a81e5d5cc6e3a2b8d06e4e5286c74a55a8e29203cdeacaccc2c7b037f18d089a3f1062bee2c2162b6246111354f25)
(br 119
(k 8 13 0x96eb16b4026a0ce5e1667ce2b4040480800bdb3936b79c6420446bc160241ff61353addd354f01e1207f0a01a503c247f20dab4048280c0d08390203d6807531093810a6db842c5a088242a626b38080b5700d48f9c4d570941024c5570474109e75b0139c2e212779016324d0321a82a0804ae843b20a9a027e3c8070b491086647a9e98815309c846c57ad0240e570d4214d05012b25)
(br 135
(k 8 12 0x8b4698823fb87dc44907c04241f19c182866320582b04b08640e9883fd55958792c48368e8db224a1c2e2620c43c6c47076946d076946c263f91350b020f421980c6454f651619d4858662242c240b5d09e6a339130616e25e06b5ba50cc242c33058336d91a10f00e33914ddf00b332f0142701c742c054f00ab823e18041c2501c7414354f71026860a7370c235491c520a2390d3cd337c66a30f0c85819413d425474d0109e7)
(k 7 10 0x5086a268c94a31134241eb4078480488a485fbe18e04631d11ab60ff54c3d760aec2121fe9260c9624df04e6d210047494e11288e760e009c21a9d838da05a3aac24a39d8da3bbe0ce020b0065facfb09a020bdd2557ad2b))))))
(br 92
(br 36
(br 192
(k 6 10 0x8f0c739187fa55aff4342b0344ff09ff8615eeed8284d7b0f6851ef8cbe1990aff4151c2ff6dc660601be2460fc867e7ed0b)
(k 8 12 0x3b40a256ac27f807c461d5849f19a82d78ed010281cff4004d406cdc035e1a4ff0359c3fa0683b4b80f184d0253fb860dab0f127fa7f43b218683388fee20e1f3848070c43f61341dad1cec05ec3d848cc1a848723dcb92d780c4907eac1f0666aa7ae7b47055fe867ed044a49286e1a4ff1ce7625670fe85801918082c11808570fe8d42cdfa1f4020598644859383a02a66a05f53e305330822b87f42c349fe4f9))
(br 192
(k 8 12 0x663fdc3033c31fea38335d066ba0ff4335d214719c1fe91948680fc918ab13fc344b3aaaccc7fa0a2acc40bf64a1f900ffabcb1f068587bc309fe8e0cd741986642ba8e290d16e6a198393b36c957fa03494660349466428e0cd7fa07c600c623e17d1ceae3331fe8281f91ce7796175ff0466619e19561287466ba36c533f33230d04b2e25b2c4ffdb05094359707e3733d5837ed5bc48c34a401ff6f86f709d4c07c999020841fea63e065fd)
(br 24
(br 216
(k 7 12 0x3c48c86662993ff86062a62b41fe52249ef6e2278c234483fd4c0cd4d72bc07c6660a39c03b7a5ca42270c140c12908972e9480a069273b9fb80482818432ea66a0e89473094d010f63daff40ded8367e4ff3707e4b6e0fedc37531ec47862b81fc40441e18315330c056e1ff066a7e2860ddec27f83f25b7ab0820fc9fe42b7ab1fe8b7ab1b66fdf123290d)
(k 7 11 0x46661d47c9ffc302fe1848c414e557ccc3fe0a0472e17cfdb64a0a074dc3ec18836e375b0be0f9358dc5f27530d290ad07c922072557ccc3e0a067684a628befb8673751e2460853ff707c8a414342976a683a3b0a41d83f1807295d37e8230fe81187f4a408d7c1fdf70307c829a84b94fb80f91bbc434074d7b01))
(k 6 10 0x416cb0164a05e5815d47c5683f7337ea7fc053f15d3d929bf405344a8ff44ff09523c3432ac460a661b84b410826e520b1ec049fe588536e058f64a1f70ca646026fd0d))))
(br 97
(br 108
(br 82
(k 6 9 0x18af9381cdda5fb5a10352574bd6ee9580be71c409d4cbaf86da93641317fb88621f127e079ff6d96882bad07c49ae5185f3461e3116f)
(br 88
(k 7 10 0x443f2618298683276a42b55f26e46274fc3f203fc14bf623d2aa607ab4811bf59ae26e56a7471079b8e21c677354ea4369dc3fa1f9027f9b83f4fefbd481f9be18cf3ff70fe82c688d5f007b38277624ac0de357c3ee68141f132a19b3abe1b43fa0a2392a121e7e4497d7e2243fa223348c01d187f41f0dd4fc43c07ca8378d5f716f61)
(br 76
(k 7 13 0xfc88337f105f1f8bf6d0c5dfe3fb06d123fcd5357c83f7337eeb8f81093fc2ff8b9b837212fc8b60ff4860dec09558627e1faf8be891fca80d87c4823a2dec22f80f0307faab892b0035f00e0c141e7e03c7dcf1dc4877a2d96f0d)
(k 8 13 0x14ab40f3f234fa011e39a04f1a3b783101bde0de2078a4ae5fb0470f8303cbf6378a45f09f1cd0ac0f3f146226eabb7f1b08890fb08c33fd23404c487f1a0c4fd3a3ebfda901f20294767c8f8bfaa6089f75feb0a340292167ca99ef3abfd1fa902b8900cffdc3fa9ff05f030d0fdee53036033f378d1fe8a68d1391203e9606befa00c069ca7f5bb5a892b0347236ab87b5fe85f17ca98035f0d061535f1f093fe305))))
(br 88
(br 48
(br 135
(k 7 11 0x3e0db33d9530b667168d0c49137057ca9b89b206be1c54d84150455868d40e7a874cc4493c68e51b1c4dfa1a96aafd2d61f39e198ef1abe46b084fa6ba36d02c20e266be3895fac230aff4278d5304e664ff059d00c69b98366e3a18881039506dbcacdf189dce703910f)
(k 7 11 0xaf88927912341e0e8038d0bbe8719d275f2240931919500eab0140e2410b691a0a07ad2b00c2be90ac6d0203cadb4521741f98d1a8371dddb0838560ae35d21ff00e045f038744e2b1b336f2b4d302e0253670ccfa0894908d827e779db))
(br 60
(k 7 12 0x5687f56e65f570c453210c57c14ad1cc5194ced593a17fc7fd67f12740ff052fd856079f87fb617cfc05db8f22dee1ff67415b181eadf77303d5aa7126a075bc1cc6f3a3a7e00f03ec1fa1fb0e813ffa4433a5fbf106e47dafe43f4fe83f372fd82ca80f6f448216dad2b8d08c273f1742e0287fc3fa3d91b60fc143fe421fd185f440ddc5bc035f8d33)
(br 156
(k 6 11 0xe638aaccc0bf27fd230371ff55cbf613fc5683f5e36e6fd0fe86f565ba0c3f21a047e26fd0bf61f905f957611c41fdd599b381f92dce61fd8d)
(br 36
(br 192
(k 6 9 0x17601ab95e0ac21982b209a41c0322c066f92943f37d1b7ed5d87c47b82b6fdab815843f21dcfdb6308286a6107056a5bb0c27f3a308dfa673136c476f1b335d)
(k 8 12 0x11a03df856379991f200cdc8f9530826f861e124143f2378ce1aa49cc309bf4738dc34fd86e0bfea607b386a93ee731844ff0050f378dc317f83387afc35ad572fd87f4d918410c68ffdd04d94589fe6e158826615ab41f412fdb38313373364612347fee8207b6516ce8f90ac378feec070298a0afc07ad495d0ffa19a980f378d0be660c2a7466fd230576137ea343f2448da1a1b4343f01e3e0ec26fd01e7e38b7c687f43686836661841cd1309c4ccdfa17e5420af9f8e23b9d8ee0edf1aba4f9))
(k 7 10 0x2b83f070fc8be750505356050df3fe90fc97ec5187edaaf901fd01047e2a66fd0d03f207e3f3a7316a37ef8814dc3fa14c3f2055d8d0e26eab0d1952fd92be22aca40ffb89bf574cc0fc91a234dcbf61be6dd29b97eccc4a8eb5ed92fd8ad95f137e85fb16a571a738687e5741981ff5606867e20fc9180a07e40a5fb0687bb387e40b1a2346dd12fd92be266bb2ffe5)))))
(br 60
(br 78
(br 154
(k 6 10 0x1224277e8ffa0025fb09e34107ddd49f27f3a0e55fa33e43f8f449a9027d036820f2103c13afce8914aec812034b413f5fe8be210acfe354c03137fb3e4891ba99fc888256036cf94997ec1fe7583)
(br 114
(k 5 7 0x273f0f71a90d6958310333e4311042b0321f72b45f07c87f1e15c49aa98271580f91d3f37)
(br 186
(k 7 10 0x213f208890900f94ffb6c18158d83e46d8fc84bfd0745f7d1887e1b2107cc181fea7f4afd07fc66c92c7fa0f91b63ba0ecaff4dccc344855fa6883fc5f06dddf70feb341f225db7b24b36f463c17f41f246003d9219d8935)
(k 7 12 0x489ca5c840d9093fc2b1707cc18158bc182b8303fd3f27c83e4db07fa7e4ff37245b62b36cdc1d36d24894e8086890ed9b60fdb7353fe811d2a7e9209227ca0988925b7d06c841f3061f8213f27f9b80f207cbbf4fe740400a54fedc4eaff4dc914a8ac2b39047e92a82623a1d655f4260d848903e44793fc89491046ced8fc84209f93e457ec583e4042b10221013fb735f7))))
(k 7 10 0x8d16a564bc8815cb8ea1e432a6610897912b40c9156909a8564bc8801ecb448c532a663082b0f2465d5a6a158973f9125c1f2a66ff9cd3c4f17b174aec20afd9d123ea571eb2faee63eea3182bddad0ad221583e44b3a8d9093f8f0fcad7523973501))
(br 80
(br 48
(k 7 11 0x2f9395a0282624ac15d68cc52143c26210804ac1dbc10938422083821052701eb46c108d95ed8ee0380801e75fc89fb143ce2ff39ed6743107fa6e1f01f207d3fe07ca986e4ff9d050359d910d4065ca1308ac310b67fd9d910f245ba0482909c52465c25e85b60a3fd07c96e15a9829530d39c063c312446ce701474d3f)
(k 7 11 0x7e9a0a014f66e1a3d8f68e0209a3fd0503fa0fc869481f82a681f902868e3050699d081bbdb387e9a09fe83e307f6e5b9ff5341437e8214199f19421f919c833387e43727fc4615aaeb62100d3e5ec7133f10d17))
(br 76
(br 48
(k 8 13 0x1a5cb500e44a40303c242236f64db15c484737c9e4fca43403ed4ffb6d9580f3f01e7f8617e06fa2b03cfc9ff2225cfe5407fd13fccfd373380d9bbfec6fd530f3f01e07a20533f71415f850a09f87ec8699872c3e41fe019a90617f4835fc83e4345461f8ffcde1f24ff0d0bf9619ff4b761803e5b27e83ee1a1f0117fb20d167d8ff6e5b587c83fc05f22623b89f8a14fee89980183fd7f26a01b3f67c9b8104fd9f26f0f934428764dd3fa509040620e4c17504fcdf657f2af911c5fd3447e1cc1c3e41fc19057f20f90d5305)
(br 156
(k 6 8 0x3382b1beb8ffa0a3383b1fdbd8e26d88f39aef12fc7f6660bf26e01fd07cc18563f3777f9062ff96e027fd050d)
(k 8 12 0x51f0eb222547fa4ff508ba0a662988306298083f7387e1e6613fa1fd07e825f27f829b8682e9987c14831740527f9b81ff399b386f29422b4f66a0217cd4f65186a33213d9ca5c146d8fc06a1330064ff07f42720a5597fe2521a07e825f0ddec343f2f87e5f0d0301b9fa097c36847b3c40fe829ecd47b1484e09050d0127c94200cd4660a0182266097c6060a03fc556521bca5fd0346fd01b420dc340c9fe076ce01f3868a11f0dc9fe0bca5f9)))
(br 78
(br 48
(k 7 10 0x4d1b6722694ad81ba24e6bc26d583f390d472103fb74d46d084e0fcdd1272024e419e89dc851c1b874fe8452a61f83f67c9ff40fd7fa7fd03cfbed8693fe744d06db9b2af1a8474fea681fa3ece4afd0d53011127e0ccfc7b899501c9d3fdb61)
(k 7 12 0x890bf627f9b9c67b09fe750107fa4897ed251c2fdad4f6520dcfe84224fdb6127a8465c0feaac3327f9d4a43f1bd086e890ae5c3f1365c040e46f6c393fa11dd2e092967c97f47ba492e471368423a6a7f40ee92939fff1b0a98072f877412490a9c687e0ccdd1cf71bd093fc55836842b284be7f1a4f92fc8be086445f6113ca8538911eb4ac09c846c212bdbe5))
(k 7 11 0x8d07e3a93298a4d46d07ee233d594801dc4a7c4f187c95faa6661cc290a5ccbfaea1127e0fd93a3a03984072953cd35010b6334fc04246a335841bd9a8e612109f209fe47cb39e33b9a02f60e07e8e6e17e4f10fcdf3586346da586f6d2483f489cf2ff21e566a38da4ba101f87b3a34bf20fdffa0381fea99f87823a0a989d3f378dcd61330d)))))))
(br 82
(br 108
(br 99
(k 7 11 0x6d84f5aa63108e6ff3b05faf430907b8f0905691009d825afa184d7f182614c847b245b77435d24759fed18e31fdbdb99d807d697fd4db1f97c5f012b4be871e135223848b490817790e72983e5ccfc04ec29b64346d948c577430746968478457d5a86139a4897c2e068522f323981216a02e6275266a39f81bf42ff89f23fb73a97523)
(k 8 12 0x12f6c178e9f8239111b5a5e238023a733f391aef102fba2d1fd9321ff7c4bfb6e0da6fadf153184739185fe7094315a8661531125185c45bc0babd680f19861ff6743956b9c10e04df26e8b47ffb76e36cdf12410133f08ce9121fb2a79a1a6d8f2896f1b66f611bc1ffede68882ddb0448ede791b6a6621e0ec3b2fccc847e11d88269ed076e6f60ff0f6de09ede68563786f7fda3d13e2023c4250f8eb41c910762417c48da3b0bd5c1d39ad2b061cd05ce96e5e0f3fdf))
(br 60
(br 99
(k 7 11 0x13853913f2b6342b48ab49fe1bede5610c822b730571a1713bbe411b9827790927fd687e0482709ad27fc8cc8339102f909ad0502f9ad09c3fead4ad2276298a66216a7f2207f6679bf5d6b5cc8c8f6dab41cda63c8f433749d7cc51f58a0fd0359ff715d471ef8d28f5f3f73910901)
(k 8 12 0xe61d3f07e03b610c730b082a60a7e29ed999225697826518028e127e722b4e43927f92256b795a092af5a4ff15ddf2573201d572bad011bc0bc24ff9c179f8e4990bb330ade6602e73ad2b1fab85ef84991122247d53f62457d1f9c568dab849913307e8ae0b81789d90500bea2fcc99801f75b81e10d6a991ee97e2be2489910f39c0f570ad7fe5fad73073ad571985357244cc2c0203e5347cc483e3697fe5f53ad053103))
(br 88
(k 8 15 0x6178867320cdcee6ba2089fbdf00a384760957d87ff5aa6bf4905d4fd838912b50e640dcc1c9d8cc122bfdac5d07f51c789beba7609892b40620edf8bbe198668607324f903341df03fe71f04ede73904067ea73a04db81db78383f5d3301e63990373e52fc802b702fc83fb5a7fd2b635cc5c1d0140e3303047e96f1d21b6f07274079fb999ef96e430cc0c7304c063d43cba133a7e56866aff00aa61fd88e1fbb5dbe7cd)
(br 76
(br 98
(k 7 12 0x1139a0f904f9f706f5f27c8bf20ffb139b860201b0fdbcd0fe5cab0b8f7dd6197e4d9448ff379c1ff73403f211ff73404bf617f5dfe4ff0b82db801a5e64a40a00c3f410108794bf26da6429890de3f4487ec87e07816bc97e70326449bc54679e73f41cd53)
(k 7 11 0xfc91332442183feb43f012241d3f053907aa0d687a93feb4bf2ae331ce5fd15cbf2027283fa2085583ed9fa00abf397f414569480189052b4662382d78ad2915aa60a82008cfd01fe8f220dd6f3e68192217f4a4912b522820614e642fef285f93f0b8295a0e6bf227e0f80648a0a993e68993a8fc9f2244fcbf2012e67f9a170197))
(br 64
(br 48
(k 7 11 0x1d0682db7398e75e8610e443993fc3f69306a3803b9fb9560a521365c2d0d0b4661bf4afd0b434169ca5c1486bc739cb7cdf0c437651606a6a38039bf4459bf5334f927f814a54c18a980ee60e79c3f972243ff1bde5be0f5e6f89a410120ecf90820e8f9310ef933e54cb42682684b3e55fa07f83b9a38072d3dd3a37a98e948085214c046c95facb530d0761)
(k 7 11 0x1cca72e0d0e466198851c520a0384ff0515a1332025560a0106b3e46f244772e4b8072d0e93e4040fe829497f427f88239b48ad4727fcb8a62993e42d0b497e521af01d2e8e0a076bcc21a22420849ffb857e849c23b12f32125ff204408397fcb54c17c4ff07024fe5dcc1102512122afd0911af0b41240a9a392e18b5e760e6fd03fdf070a65a3b2bc265e649f2025f9))
(k 7 13 0x33210ce5c1a5b8f64d730100d3fe70b65c0343c1d844bd692f22658395ae71225b2e4ff234db0744e19ea36c1cb43a1a37c1d844bd692f220d47210129a1beb41c911f8622d4797010db2d0486800fa8495bb608ef35a73ce234b45691e62122fc1d1a5a489987fc2d479743cd))))))
(br 87
(br 108
(k 8 13 0x12bc23795bc262807527616019180e3dd3b566216803833b750ec1703956e656856766fa76acc42c2fe87937ab40c7f615a3fb032fc91ccb39122d05fb013b2a45fb092245a090516a03eb40cec12166d9ce7e8900e648c7c2b784761fd2b4298905006566f1f80e3b04c485c681e03c0c0361fd3b0b076f036a30f02e82f207db02b0f95056189d8583c4b0825d68134617e30110789022088fee8c11076f01117890223ade1fd610d)
(br 60
(k 8 11 0x7c6e91856e639ceb38034bd6a749fe0126c91d6cbd88561f97e54cc256653ace15a4f97312a133a3e02399ad97b101044cc848be3b2a384132a118275f97031095f9599530be0fe568c2fca83f4247d4b8bf2a623e0dc7fd1709909955f33050e75a3f1dc132a15a0ff091184e76060b9ccad4499fbe95312240911d68733b2b4277c3b8781f5b2b32ce2f8da1fafee8be9507ebfbe6203f142b007321ece3f731f37c1de702e7e5f95330b)
(br 88
(br 156
(k 7 12 0x159b873993fe8cb2ad06666e0dc0bcbf26e83491d3fe81f90366e66394dc0fcc19885fb418e131483325f90bfe0bc7f24127ca0f2cdc75bfe1a13207ff29b85fb03f2136e04f9cbed0560732e71a388dd85159782319ee856e622006e732231326fd0c72cef9abad67)
(br 36
(br 192
(k 7 13 0x15a0ff1fed01b6f0d6f83b2ac242827178ece86e271b036b407ca85f61df3104c9bfb87cce5ff00d992558424464c99f498a0fe3c0f569b89c5fea67fbd90f302048786f2f8acdc75040cc316137958b3b46f4484e0ff0ce621f99e5b08be188784e5fb9903)
(k 8 12 0x2b433d920800e2ff1d0f56a982f819780f6b01cfd4c17e55862f0cdc04ee85ff3108bdd3b04fb8cd9cad2b4ad313b0c3f1612fd5b32123c5845f99330bc99ad1d490ce8ded07756abf6540732e607e42f874349fe00676c208d843f206849579db087f4dfa067960bce26fe2c201f68179bca8950e82f0806761fd8d02f3fdf0fc613fd9045f1fa48ad5f8b950de3a2b4be83b24497d24345f0be12c22f87fcad15ae7ea61431121a459ce34bf607324f9))
(k 7 12 0x12a0ff7d2a2b47f60287f4c784120191856e58157c0fd7e74c51fb9d58e73f256648c7c9907e42097cdeac121a2b40d2a4a86fd1389bfc74131a0dfad10a408afefcc8fec374c919981f91466604694f1a33bcb32fb40c6540676090bea308afcdcce648d04829332b426641f0dcce1a6899d58061d048731fab07f92a991c53266472ffe5)))
(k 7 12 0x39984142272a67324a85fd0300ffa02ea4f9c37281fd08a6542fe81cc8f8cc1402a66b4330d1967bad25e644d0504434a44d15b2f325682a189906e7e0a3a2af2c4d051c20e9799ada1134df25c5a3e56a6f089a12230105b2bdf2b65c0e268289a1889a121c99ad866861a1b8142665ded9c3f4d0117b1))))
(br 108
(br 76
(k 7 10 0xf0312e0a504be0732a63345f9030d941977b17f29700fdb03dbf34be0732ce00d9c1f93a8cd95610dd18e6a98a99775d70398be6a65e647c3901837c356806315f9700f09cf0befa0487bd85f033b6f0d)
(k 8 12 0x5a313904664224e6bc37968251f8c1103b090881dbf8d8409ca8e402f332a26110fe8e12242444ad449cf1829c23b0de09974ad480fa341c30caeff08616725c7c278dd44a8e836761781b3b2180695cf3106c17cb98366332ce03cec0f3103b966583b992fce181d024c43cdbbfcd53002a38df32620603cc43f1d95f76105f21b0bc7e8f4c8e7b24ab480fdd39819d81f90e752afd30848f83f3983662764a8483f951d8d0b))
(br 88
(k 8 12 0x19b2a06cc417cca828760e8d838de0dfe55b9e6ca81b3b0700f9e0bc28e7ab73036cf3b31cb670a6622df343f22697de549517e4e0d989d83b08cb952541406f34ec1c6de884e7e3999a12afd1cf2f9c7c9501737339783cfc0fc889951cedf0f389fe694868178fe141f98939d86f0dcfc4e1a05e7da31887ca848e73f00fb3f951d8d1ce7e2f93212078db78de0e39d7cde0179f6c9c739f8e817df40c0f3fdf9133)
(br 80
(k 7 10 0x700e664ff25c0f32134e52e0a1bccc39290ce843426f088c043301e644d01134660a1f866621d0d17073be1181ff3397a90070d6f14207284cc46284148956948860e3fd0d3901a463307907a197eb407912d97cd)
(br 76
(k 7 12 0x848a1ada2ea4a91f0fc061b283424c8188300cdf649fd007b21f8097ec488fa0207339a7b9703fe507e3a2e3fb07fa5fd07f2a1a2d32e122b4ff6413907f8644ee81e6948682a4318be686665e4412e4e7fce00d2f224b9fd08cfa103c0db2276f0d33)
(k 8 13 0x4692f32017533437e683807b792a3b9a0e48e4203809d83116e29cefa1d097b0d28495038f32e12478950704f90ff86c12728e6da5584131d51a734262448be0fc8cb823d687814cca987dc51f91952d1427e448fc4486d08e52fc807891fe6b0ca8e8291a19c772f3205fd14a84cb808df09727fd0e6897a19991330919701d08a1314b9c8520bcb81e621781ffbb083f378d391d9505a9))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch567 : ClosedState 0 238 (0x10050004000000000000000000000000000, 0x108021081118940000000000000000000000000) :=
(br 157
(br 87
(br 119
(br 139
(k 6 8 0x160e0a2223f07851ec1a5f8588e5134c2f9c0b288393825410222fddc52b00e3ff0f2a28b410c65313339ccfc03b1904a21b8101)
(br 143
(k 6 8 0xd9352e4481b177d1352e7e3c9138a20be8ffdc940116c5e448fe5b4ad2d80937ca49445c078483ee84a21d6d1ca221c5f6ad0b12e4620848f23f250173)
(k 8 13 0x1c04942700ece0263161995a5a23f4c4138a826064df2ce5b010162a17e2a82620256c043fee60c48fd151853c44a0d685b41012b6e603460e6835a11494d309034af9012b66a4527f81b0ecb017b0bbc86ec08a89c0b0335aa10583eeac091020b25ad00ea24f6205c2cdd01670ad37cb058f79d1b815810b506dd4425010d1b0bc039881a07ad4101c034c54c2c03e4c54419e6c2c0907a1150f)))
(br 129
(k 7 12 0x2b49c0d16c9226632a0e807dc5c29f862853d12a7a1e65ce73d0df28612024fc953d85007d83f437cada1d681384d3494863c9e82621d6ca80f90559c11f353165127024fe5cc404062b609ad431b00fd1688b013de7035092708c1a1d4d424065c19068ce2d118a1750997ad2f)
(br 121
(k 7 13 0x4081cc74c5f988781d31428629d31809f8150ee983ff6eb38661d6b0742485df8df4b0da08731054c7949bf037d92e2d6a383f412a99443fd8095a1cd4ca26fb14c02f200914fd1cd915b6e1b16e6e5ff0b2888202da3f90f28e3984a821b4943edc008e9bef237c75ad14173e8dad8c53edf839d7f716b4510f271041b1cd0ed3c5126b63b7e1bfa13532886d255b0f092b)
(k 8 12 0x314bc10654bc54431d00f0a03b7c04128083acb9283ec1bf48298705527a6a61e5607b47be5e01e141e83ec04de5ce1404dd0a83d07011b3944921805ecbf9c0701c5e1781c6c543a124542f01d35140684fc39809025e4a8732d4300e87a605f726670cef66d0919c4e62339697878df4119c3cdf3c8ce1e5b8172a16c3fe45df73ab08b2a972300084dadb514747486cdfb712e2af28209d2fba0736717f9626fb47dfc50e803b0db82ba63085b610b670f252bad))))
(br 82
(br 119
(br 93
(k 7 11 0x9307b26561e83256ba4346c3d2b01a360f44caebc042d008158bf6afb6d0238a13094f02157d80d5dc5a522c2495842986c2993958a83d2b010d2362b1f0b1a4020622fb690f0d73a12a08d80fb07a5fd0f89fa82398795a8869150691597204099be4691597e12d08715973317e17fb2e66f9c522c3c188a9170a01810904256013d43)
(k 7 12 0x9e19958780106a79f8986992c840f41f2d301015fa83e5a603520b3f05250a909278234708c1225a9ad75024220e612561e259b0f226084ac34ebcac0494fe5c28c361406cb434049b774e6162a02c24e625d1cb6b4288d9cc8b289e9383c92ad820849287a1fb98cb4896c51f8986ddd06cb46d3d0d01e7))
(br 99
(k 8 11 0x865e0df094107e8f421b4b9808261697801fa56a2120ad24a267bf2209c0d0fc1f671035dc1be4fc4cc41f918f41f83ec3f37c89843231eb881547f9162fb086468222cfc1f612d2020ce44511f1225a3d02a865109b70960fb0996e622d00fb14436dcf404bd7c5f0a4421e238e631a97905b01090a4025a0798978072d0a9163a9c20e2a2f02a31e1063c20e04a580af8a975001a973091d51a5b228611ae63aebf48eb6e13f6261d5cd1c1739948be41c6bc842101252bad)
(k 8 12 0x520706d330f038484a5f839be037644a1e005da37d80a9682499443c1c2624251486d25071520fe815b476b4850f2960212c079cf405c581271011b4123605e52e2198c20e120dfe5271808d21d616ddf26c1a0adb40c80848393a4597ef8279db65c43195b680b249593a02124b12176740f405a4369a004f4665e09405c44286c0d08e2cbd0c07ec3e5e163981ed18c83ec7342ce8a9b1014343dc540f907eb4a0806e2af81a823d2f0109e73f)))
(br 92
(br 119
(k 8 11 0x947c1f9284a8e1a098eb5a004fc965c008d82188db7c404435b42f745108a029556a382dcc13514043b07fcf64e7bce10c5445011e22a160ad44158c40f733b0ac942c7c0dc03c6a2218157fcbc4059dec1112c7625144f6bc128a84aa3e21a0e01c9cd31521c0a9be99581ee5255147907e4a56921121f2a428e01f26567389507ffdde20e2a860d6d22b950944e2b1c6454795050dc34369ff20ff8bec450dfabadf9155133)
(br 103
(k 8 14 0x112665e69a455a56c3922ad152b0be2a0ac947a0e22cbf2158a89a2b1e838be3f4582f3f3de7f1010f61207244cc050a802672fd804b9c0415677b22c2a67ee1270e15334d0ff87b01125265f9005143382774621d198af8a1916699081a07c7fa0b5ff0cc937b17fa4d19c381f5fe8286273011ec338707c1794bf2198670e1ef9c040ff4cc15145b94cac2b0cf4c8426c59a656020492266862a8e0ac1c17878ac7ce503c54342c0247b8a89c0f9315f1e80802891095833892f51)
(k 8 12 0x1b49434ca4940a43495360e120741d4d290746d239283d6802008279cf40dfee238bb814040a8581509011b0661a0ad2c47368266c1c028a4160a809592c484a1d04725690117803575049b0a0ba2a863605816920aa19783989b2f96938c38d21041fa7385790109e73f03d39808024a7e09c33912f034188bc548c0a944c494057c15896861ecace50ce862a628e0af449652463c83c1f2b25ad97)))
(br 97
(br 119
(k 8 12 0x56159081631869f84e2749c56159e908160495804d1a3f49d210c21282020f5049cfc142889a4195330474d0502e96016846ca21a12068ccc6055f8442f9c0107b010956bc95a17c8249b0cc9ff9a15012ea0226b74ad3afb8295cb8a1138ce03162c5c2d91cebaad117ee234b0202ab49c005a6755a13fd768212362097e4e0610537ca08483351972b09c56788081aa21a6e266162294a006069fa6f9014164549014163897f8be2188164fd37cb613d07)
(br 135
(k 7 10 0x120fde70e282bef20f77161410493134f8b1807610280f9b14d8b0c624a68a80982a680842188a8784d4eef8095300988ee983d2047a0b3a00a684d5f05fe107dc0685b402bee02be0a401815f17c16749a12360481eda024370f82a58dac61b412a61f1204802497518433a922897290148a120fb4d0b737d30f952b)
(k 7 12 0x752fdbc4310f48862be7d0164e6983e2401ee21331d35f01e63232a00fd09293680e07d862bbbf03153671087ca847bf02a66051196e160ff6a6510f951042d8bec17daad9c2d9be98784c48da00511216d1856201585141d2cb116f1a670fbacbd69590a4a92b0a10867977931013d)))
(br 119
(k 6 10 0x7f69f360bc3c098782ca83e1eb3800adb98b47a26365a7562733e701091d6a195a0980bc83adb8a87cb813025043c4b3f1b52e094300400802a7327b9b03ce741953d07)
(k 8 11 0x178861e1981cedd0c8eb6443492cda79310672d014312c0550d9cb433049897af8623a9389731104b4bc270c45e1f124580696dfa197e622f919501a5e2580806a09a410a98cf1662032e7a1e8c40e8f41dc41d39cf674c62f90c6217e2c867b2e1079c1eb898c33978b09c3c498fe46fa49ea2c023ba639d42059d318d89d1548809954289f74df03684c400f380be7953d2f3f))))))
(br 167
(br 87
(br 129
(br 158
(k 8 14 0x5b18cfc716f04ee21309c34bc224ce06957d0ce06118265cbc33f48714281f7d2aa3a47fe4e4bb58ce11f2bff2dcbfe1241f64f971633f8b1bce90edacbd44269f80e033b942e2035c58c5e196f07f420d14246132ef225c7fe08c1f6ee708241c17338472e0483a56850c06c280ff2c95c47fe23f412b8a241f626ee9d88902e161ade0ffe5ddc3c9290453208281a324d0701385a0b88350d02e1a165e0d4365c0d4ddf3d)
(k 8 13 0xb4953e8775b278b37c53610942c38b6d08132a014160d716f1d25dbe11aab38d081899a1df03a5c45f6553ddf270b1bc74770ec0182e140fb776f02ca3be1a50b7c50a3fdbea20f016e188e2b8a1e875a5e2d8345e0541d8311d3494fce90343aa3808f947efab7eccfd475b2dcbc0c550c0a818150309c3b573a2182c0601944861a5e558240605868c817e906aeaaa16dd454ab000f75ad5fe770e027cb0b37e10dad6f1b))
(br 121
(br 156
(k 6 9 0x13d1060a249ac23edc3bf8a13eed698a85bf2b01d83143c21581a08282a1d087cb128195df8255b04b020608e0683b66fad1b)
(br 93
(k 6 10 0x811af14278d68ae6c65683d7341790107e02408240c7c009f819c7fe4101630064f7e7a5f807b61f1602d42013f3781213c7c6e228089e92c207f34a390b2b1d)
(br 174
(k 6 10 0x1642816030f2b37c3ff28d5a19790100c7c6f9595a020246b372b00895491a8cf4c1ff0ac350137f4cdfa16a11d)
(k 8 12 0xf8b005e40f17fd261518481031f18c04ac2b018031f810068500c543401e668e0656fa36024ff60247f25b6b02a166f80958127e6f1d03d1b2d0c2032b1f00d6fec393d421bf2359b95858ef2836612483bf88c8575a024ad08c2a1e57b05f2129dd84923b80a840745f2de04e063603f0c77050266cb50be435e76ce1384df160d9dc770d6fbc9e82f95681fef846c940eb8ef9587fc0042cac013d092012b1ef08360cf023e0111df4ac0c1d6f001db1ddbc3400edcd86f7d0379a341))))
(br 113
(br 143
(k 7 11 0x409023ff2077407ff143ca08d78a0211d0fa26b09f845c6d07fc6d451ddf11c2dce717843718d1c94391d07072d61adcd0c3c3091846ce2d496760f80b4767016726f563a51c05f283f96e8b9b92e581b544dfe23efd588e1c0790d1c6e92b68371ca6ece6b0f2706d615b218633ca0b146b0f4739e11b)
(k 7 10 0xab3811c2c959c0b0186ea21b9658840b79d86c380173036862f8100e026f178e81d68423f08380b783619e8404a32ddb01b118a80d9951f70ce2a19ead47a4bd05e445ca8992383a180af0838d826d096ed84109a36efba104eb71badacf2aa219c541ba3432f0f))
(k 8 12 0x1281f4c8500e0a193f1b04f017305f202dccec364a2dc0436168150d1b0ee82020a02f90480868c8877e0ef2de0149a1a7d01a0a32d9c1a320e3981a0d9380495e451a782f37c8983d1b00e2c1c3f6c38808667b0928c06f5118581b055f838f3b61790a0e017051141d8e2c077901003b1b89374c03829346c5e3a7e6285eaa3598a1789ca8098da1838a8048385571099fa574c5b1b06e55e52f1d0fa1))))
(br 92
(br 99
(k 7 10 0x1e80e56028344a7a8668e009e83bcb78f2070e2a1838a87ed82886978477109b7479128f484051ec1a12ee048a28b3d07015f042ea0725421235f047e201cd40c07d80267214779007154309c0193bcb4867752f0f067e9088e0e02004841e4602137c924051c1f033b2bad)
(br 93
(br 95
(k 7 11 0x8a0a8860fdede11d87607f409c32545140f0824bf60a449bc2b410a713024a9de58f88aad4d1bc054ac043f1243814240a3ee1fd053d3502b05e30a3154b14b6a2245f2969fd09625f08ff415141d7d56a356f0bef543958733)
(k 8 13 0x2247a1eb7bc8226044525cb53254de09c533c54ac9517cf62c0a92d37b60aa6dbc3d19ca8150541f37b60f66dbc3fe860021508657b21ade0d6361bb60a848b3bd80ca92a7185686254057dbc1ac346c950fdbf101bf51ac6e563d6f06b0d1b218f76c3fea21f87e0767e02571212d69c206c541e8dec814343b97fa360ac6d44020ac07848b49256f17c1d80c8caa39b621ca86f1b06c1facf2500537250d3225f951f07ade1eed8db3d25350b))
(br 78
(k 8 13 0x2b454340e6b434db0be020f91bcdc5f3d25511120562434e444917ca5f906e1e5f511121e07d183ebe3fd05f230feb9465f3345950fa425f056c31fe856468a7b0717d2b33007fd18a9443415be857223e4a8e07a1fd250be2fd88cdbe91b4dc9436c8802bf2a3e1616a0ff0f2b4ec44878ad0f210ff8fa072375a1f466d0362a8b01fe02be037a22315458da7181febe02089210ff913461e06eb5b4891562a36beaa568d1236183fce24495a99a85f9517e44cca30fc8410d6b68246adbf2c32f00846691b5f1f03)
(k 6 10 0x4b4482a0748765bc344c6d868085bdb6361a8e4a2f9b69106a1c1a2ce1aba098269ff2445517c5441dc89121e5f4795244095b645125f9503))))
(br 99
(k 7 13 0x56adec42f9e8093f2335275960b95b176e159a845dd80a9b6e2f8be7a0cfd1bf6ecfc04a0ba919a808ad2b3ca4d481e3a879770ffc0e3cabe78d6e020ac8d6e3c80257c60078d7fa7d0566654bae590801de5dc140ac855403bcaebaa4a385606a7a0fb5f03c7532ec4aeb5b6a20f2073f010ce0175ada1)
(br 93
(br 88
(k 7 11 0x891c4715f01fb0eb8c49f8295840ffe8959b8cb6100ad2ea345e7651c5295c4b7833e58ce6e37b606f6db08feedc00387e2c28a2f94adedb3505d1692458bedb3783ec3886ac602a7967a30845b08feedc923b83a912fb8e580a0f4595)
(br 109
(k 5 7 0xa02fb8ea05014251de41506e658151c05c4fc028090574fa90a55371bdb)
(br 74
(br 72
(k 7 10 0x45a447156e598aa278ac46a4d5332c2d0f15b5fb629d62d3fe3c4cc6a36ccc6f24baa7fc549e0b517ee1f05b6e370fa880fe83a8bc3f74911c1256a55c54c145f03a04cfffdc3e0a005715f3f6db1ab4954d01)
(k 7 11 0x5d9245f9124cc341be34344a8e81fe0d1129fb569582f1801891e9a92a35008d10f83fc1fbf1a20ff2b0506e3a1e83fd1ea98d9a6930a8086e58723b078040b868ba6e14c3403e227fd9bef9645801cb3d07a1b06007340a6e0295a02db57c80ff4154415b8e6fbf19962fe9734d6c40ac7b9696090012b89354f))
(k 7 10 0x22415aea49148931ab6c4ad350dee31ad88b1010cc6b868a01f22f9bb7b6cdb3d0ff92a451340436c927aba0ef34f10fc8d6c4347f6a2008718097ccb6f059b1bc662485402ea34de5165fc9a39649ab40d093bf182ae81f8bf2a0ae2268499600555ec7133754547))))
(br 78
(br 129
(k 7 10 0xeade0ffd427ee21f90a7a06378fd42508483fa103112de01f6f27eee820fc8a069a08dbc013d0a61e4d8b04ee209215bc0b0480f913951dd305455ab08c340906e8a9be522aff0b7220dd9033f074135a81a061b87ce555ab9d6f1b)
(br 75
(k 5 10 0x469220b7150d488746cfe842446c3a0d878364883e484aeb423436425606e0cc6413f6f)
(k 8 14 0x1b61251c42e590a6f9118020f96f79488170db7958021b0076c00f4c49e8108d849832b890428e1bdb00db66dbd9b66d8fe4db391e81b7706c0dbc842b173b7d33c0989009a30258417129195184a230bd8108dc491247e86c0ff90484ae8dbc74159c95a10442368b890303a8bad22e26543c00fb77418b0774c0f805042e5600bb895c19081277416f18c477900a869087fc03a31ba10cf699085c2de846c3454410b938420bb18a1794101db3f)))
(br 108
(k 6 9 0x3c87b125f6356808df7e274d40495a6adec21e8c6ad5fb78581fd3082cad23031b00e9db18db7ede0fd8c1042cdc3e246f24442da1c8ecda3a0fad2b)
(br 90
(k 8 13 0xbada03c0e24ac9111c61b1afdbcaed40f0561e8a15809e6a281aa5540f0c37d2b9115951c41feb0837bf7bf1814df5ef7e1f55f21fc646108db2d793947d0b72c846c16bc82a371d3843706f3bcb9651f1aac6d841688de411c3f6533f1ba13c41b370db9d1b67515d0d06c39585bcac1597fc47ce983fdb042a56f10443b6373aba1bc1d894169b887e225f4ac5f1b0f0d437b6f0d14491a91574449a276fa1d04312a10fabbf0b)
(k 6 9 0x91016a21e2562c0937a54774c0be7e058161adf3aba1f4343d5a360fc0d0ec2dbd8c1b656441d24df6243c0d8784e473b06c1e216dad2b))))))))
(br 97
(br 172
(br 143
(br 153
(k 8 12 0x410828a457d8f41c450aa52ea0521ff57d838883ec0a72c1c170cc85557507a0fa60a1a54a0e038ba0b2975118301c17bb01155937501129751f81c05043f108549c817da7fca60c3fd07c845d32a87529831101f2df3d636f1d437b7c6307013f0cc15c1f622068bee940bec5526eb061bca46f0701ff0a73dbc449334c186d3fe84529e502dcc1bdbf60fb428df5e0ec7a712258896f3b225b4229088a97d8421ff3b1d4239e409c912da0a07fc8a08c0ab830c0e595c33d852db431c09c8760883081f78a1ff1dc4abec89636f07ad)
(br 159
(k 7 10 0x4210f4b75a4108428e2281609751179db1d46fa38f5e4670b83f3fee982e020aa0b9e31873f707d948232eead2de3680241a1fada20dd5cc748bfc865644209cdd40e6168c4899b990a2e01645b40c670189)
(k 7 11 0x426f20c2fb00fb3f00fd830bec1f28e207dc44541f8c6ad6d8107e3ce28a8633f04f907dddb3e041c6340a085fb076324b8675d549a4b86f074b8feda2931527fd26ab9ab980819cb805a94d69014bf0b0029b521e81622f3b603fd07c8f5e406c198b7ed2de00b8381110178b7f1200fd693c8f3bb020341caf8a03e407c8377425f77441adfd21ad17)))
(br 145
(k 7 11 0x19067dc7d83067c4190fa3f69830014519f10db276903404d3055a60c7b1988d03b7b6c37c4df234a047320ed8309556c04fcd315437cbf612de02fbee8e2f8017d01aaa094baded888060774c13cd4eae6170380b783a2d8078b8502c224fdf015f02e2127085415701a3ffe701db3d)
(k 7 12 0xb606fa449e82fc0fb55273dd312201f60cadd78117a56c0dc57df401f63884d54cec712154677d07daf9e80c585d86fa6caad9f82e0bb78f72a96c4813cffb3ad2df3f3d0109c5b09b78ad5502bee04b75aae1396e55be24752b81c02d4c688d8501b1bbebe012d2575ff8698357dc49e8254144eec1ffa8412b603ed3a0c87fd0583693fd31d)))
(br 143
(br 113
(k 8 10 0xa29300e6e1cf498c8413d9cc2b6028e96757038598627e81907bb01caecea23e2b86e0888e2707eab8588a970ce16aea22dc9c2707e997ba422e0f86ea608da6ae1b9c876518281dbc2c571c8c2bb0bfe17056f511d0de0a082de0a3a0d694474b07fb5dc09c962610be4cf1a41fa3608eafb69014c3121ff6f0701c35730b157cf188e8aceae06654b11ec651c91087c435a9239701)
(br 115
(k 8 13 0x785c3a09eb6510f1e45c288a506223a308151d14c7c6fad8b94eb8bec21051691137f817073c87696ec0f85d6c01554b7831721750774c0f8fc0b288ef285c3dc3e8c5a9980f4fd8281f4a393b07b4a0f5ee9fb0506fee3aaa49fe7d33cf211263a1b85c37530b0d29fb2d47b4a420881f207fc0f5ffb3cdd441c6c0341c642115f60e345a65c4ba94842382407ee8829ba27c8572c1c641f60ff407b500e2fb5a9a806b3e437b521b7630842207fd4a36cea0a120edf4101)
(k 8 11 0x2d21d0ea3e1e14652122ece517d8f92e3f25c733f07d80cac888a751f80494c9e98eabb7d0bb0bed854c5fd280aeab65280a6975511f020d5e94445f603dd8b8bb070aebb1107d847110fce58c0941018916c055105f6bb172edf4103a60ec641010115b108b8dd11017902137fdd8028fa8ba81fca080b4863118dca46313506631fcc0820949f841005e410a0f49483f51c0a775d20fd2ecf23f9092ec413f07e02216321fa0bfde4411fcfb9c816213d1bdb)))
(br 119
(k 8 12 0x23f482031600f13167a16b4c2a8281a789be45bf7471cd2e034a52e01fe4b0d054106a0a0fc15ce1ac6462d8880bc805a100e7249b64a48441338178105c1edb99cb5043614213a45704232521a1368407ef484819292b80291948681ce5040728c08a822070a107e8b805b79b81651110781ad082ae022839609291041c39c247f203b7b48210bbe81737810152923044ae290b1d20fd0847e3f9f5410d011b)
(br 135
(k 7 11 0x4e0b62bca05b98e8637300fb31a3f4be1a5ddbe831600f95b136fbc8089d01005bc45a103ab6a10371d9d07e69222db48b64f488f8de31d08ed1f28009c87a13ce3dc2ff1dd1fe73428206805cf390036a015dc7b9ede420191be6d44dbc4f004144719095f1b)
(k 7 12 0xbe2583eb45f87ca822c0644bf2afa2d9ee8b0100761add30ae01405f46d7cad0f707571b10a1fbf34938448fdf83e00f9450fdfa0e795a1b575b0f032021b037f3c050413004255d6cdf0dbea38fa024b74c13011f46c8de5bc42c59e48b0ec4916378ee980e0b43cbff571b3d)))))
(br 153
(k 7 10 0x755857113b4b2b12c4e054041578944ac1dbc14e9802b7d797e42b1589057558895a6838c49c8d22f3d017122f0093d3526809ff38560097f269c19222b4d106224cc9b8656a21ff056a211415a7c8bec895501f122427570b95)
(br 139
(k 6 10 0x83b6c004bf2510d05e4e1166a0393e4bf2032e19d16032abe0095c2b7d016012fc86c482f45aa806909793816448167e7fd2a8133527c8823d86a6fd18c9fe4f92fc916d7082d1097b4501e7)
(br 90
(k 6 9 0x2a9b62fb151224a8914b03892b7d34e2c10ed92a09c1f6f9c0541d7f2b225f430fcf20db2a032b890357c1128f2a564339c6b958b912f)
(br 83
(k 8 14 0x448fe645b42f08e0a6a17e40a1abe5697d12224a49573a3c28449773c8bd80a80bca2c348a9220afab5879ad4711602069a454450c1c429787397c8c5801892b2b42feb9c0f2215ebb07d808bd7d0c1f41f247448451fa19cbc1101410547d1a834057c62854041c00c491dede70c0d49ad2860fa2a73bd82a0ed22688ef602f2e65681350d1fb2b220bbce5f12449164315c8b684495809a46d83f4569a8ad07efab59b622860e0ce8602be17912288ce872be21e4892b010bf2a875e297bdd)
(k 6 9 0x2b7d05f60aa6a182b011b6f22b7d4592237e82bad44d192af6698565f928b69785604ea24b89c55a45508f2e6a4d0179733b))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed3 : ClosedState 0 238 (0x10050004000000000000000000000000000, 0x81118140000000000000000000000000) :=
(br 107
branch249
(br 137
(br 119
branch312
branch339)
(br 132
branch404
(br 147
branch439
(br 152
branch496
branch567)))))

set_option maxHeartbeats 2000000 in
private theorem freeCell : ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,false),(121,true),(134,true),(128,true),(137,false)],
      [(111,true),(120,false),(117,true),(133,false),(121,true),(134,false),(128,false)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,true),(102,false),(107,false),(147,false)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False := by
  intro c hr hb b0 b1 b2 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, false), (121, true), (134, true), (128, true), (137, false)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, false), (121, true), (134, false), (128, false)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, false), (147, false)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, true)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  exact freeCell c hr hb b0 b1 b2 b4 hc

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := OMA.Board238.result

import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H4_R9

/-! Lane-parallel branching certificate for a deep `Green14.W(3,15)` cell-cube leaf.
The checker framework is adapted from the merged `Green14` lane-parallel certificate by
Michael Siebert; the branching certificate and bridge for this reduction leaf are generated
from a complete finite propagation tree. -/

namespace OMA.CellHier2d46c9a1

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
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
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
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
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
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
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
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
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 216 g r0 r1 r2 r3 h c s = true) : ClosedState 216 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 216 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 216 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 216 s :=
  branch p h1 h2

lemma k (g r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 216 g 3 2 2 r3 h c s = true := by as_aux_lemma => decide +kernel) : ClosedState 216 s :=
  reject3_sound (by decide) hk


def rootR : Nat := 0x8000102001000000000000000000000
def rootB : Nat := 0x228240200048000000000000000000

lemma r_bits : ∀ x : Fin 216, Bit rootR x.val → x.val = 104 ∨ x.val = 123 ∨ x.val = 97 ∨ x.val = 84 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 216, Bit rootB x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 117 ∨ x.val = 105 ∨ x.val = 93 ∨ x.val = 111 ∨ x.val = 78 ∨ x.val = 75 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell : ClosedState 216 (rootR, rootB) :=
(br 106
(br 125
(br 63
(br 138
(br 65
(k 7 5 11 0x1e285222526be525119c9139ac6c858c91fb0520a93ab882a16fda483a9330b26f0565864c5c6d20afd2b6233126e53e964359624c5cada50626eda493f3b4225daa588ca40f15bd3e2e135a7c5c88a2e24cda76e3c8a4153914a9f13e79133479b8a197b9fd94215334716f13426172d15f4f8e643ec657d3f2c71729e3fab99643c52a445f0c7a5d3d6f3b)
(k 8 5 12 0x10a4d08726a4ec5029a456e3b4414a6ef11f96853289353e890446daef2e8ef39443a249a0a633c9233ca8ca5ded73686d20b1f213033aa6c1477791142d9e9b3683be526d1d41d652cb789293960aad15a414da4f4ed13656cb4b08d7216e5a4c9c24e9b438499dc9d9494edca9b9bdb4d235c5b9ae1dd3f2d196ad8482f9124d9b449826d0536755c9e41e24d4354a434348dee526ed74285c90352a2444c8fb2ca6915b8850ee1ae4d428939398fbbc849126d936c62f112450ee444489dcc625285444a7374f8518f19d9722e478ced5b370a7cfd9632ca7cfd5a2b4fd5cc2d266509914a9f06976875a4a4c145314c8654997c268857889924c36bc67ecb3b893264499b4424ea4cb2d5ac9))
(br 152
(br 126
(k 7 5 10 0x9f12a5ca4c368cb196b733d2a6f12a20a9336a0c658e55b8be43d9e20a9320acb41a344689fb84ca6793f44e1643d1f979341cb5f21c26add2a12c898f5879352fb5c3d489a7e76774685ba3457d05bc905b6a142824d46b05073d09b4389b4fc4aaae637a91f8283189367a54679366f23642d0560a0e7a75)
(k 8 5 14 0x17b47c64913112a211b0c741c5eeb51aa83d8f442bc5099a87882c99e94a1613350db8b90988c16da226ab9139dc244ed0621db71119689b96ba8d1d24459e32dca20c8bb960aad10f9d92f2bf130cf48c2d9628e64c5c6490f78a143262e45c87b2d0a8d7a8658a8a559241b960a09ac919627ed74aa3443cc94a8cb134506ba8946b6c858abcecb743cadae917384ad9ca0e233d0a3c3c9da7ef524ef18589b2167715a21c43d05ca4d087a0a242953e11b528f44d96ee118e55d377141bd62e2dc72c7d438283912a8d13443a7221424d5a6f26dc26d04d46a16db28e28ee185a0c4a91a235b642d073d077b5c9f3789a3851a1df0f147abb5cda2ae4d28e4dcdc3bf070b41a26232d13794a362349f9a4cb19228d96129289dc9bc59042e5139d88d1925f65d7c34a1e32ec625a89276a59b8469646f64a0dcb0d))
(br 150
(br 103
(k 7 5 11 0x2b42af1b37a6c32a7c4f89f39a1f8f089994ee43549222956b8298da6f2768490d948da65568d727e6f4d8770ee79113318538d9953f372226b8df0b2ae44d5a4dcad298ce4de1e3b46b97d112830f3c93b4349a9da35cbf132aa76c3d1a87)
(br 159
(k 8 5 14 0x1b652448ad3889a9b0e93690e5320a27c449c33988df44488939442a7ca21b4216ad36a6c368ba897090b216e582d9c3689f449970f20a6389f4491113243ab44fa241c55a7b9d89f07b14d2a19c5344a8e1e2642eb944c8f53da8c224ba3c5ca872f9e44383694d2a32c27cd79da1e534486d27c369ea4fcecee1cc3969265a24708e597a4c44972872fa343d87ab5d4a1ed0a2b51a0f667252d7448d7295110c30515a3db84428be0a66f21b47b3865c367729498770ba3c66e3d546894f99445e8e6d8a397eae414de21621367bdca5054984d0e9848f29f4483f0572f1e286a6429e49a593d978b6926872914b4dc5d4a83)
(k 7 5 12 0x16124c9f434858d727e52f51ea3d489a5eed0d74a9366d949bc9b9418686d0a26506fa7ca5ea1442692a9b3b6228329e22f411bde2868565cb055c88ba9e8335c308965eca23a49a9f7a89ccbc9da0a9f848d71061bd1a9f08d20dcb051ae4f907097084ed3f0908d41b8622222d71e2e51ca394beb722242513446763c47aa362e9f14f8b9178d9114ed174fa0d4b5b)))
(br 148
(k 8 5 14 0x4f43d8899ae0646dea16f133d51141bb41b47aa0dda40dcb0d049a15e2444da141528cb3b8689cc7c4dc448885cd051144d0f9da0dda2273b26e770ed4350f9bdb444c4fcdcee4ed1141a941bc9376ae444d0f1a67609f76ae63e3b8e51dec639488a8c938590d3b493217490b976c7c4f8b99cc466f9346b04498835b5b61e36d9e96d10543cde24cca7b568cb0e13d89143de33d13b32de335048c2dcb050f13d947296daf5468428c94ec46cd63f0f07a9ed1b11768afcdc5ca821125f089298beb9468776492f4453b41bb43d85c937a8d6448c9e069d996e586cfc86882ab50d49886b5c911da82ab42ba7189884d2e6e44c1ee6f114dd9c3b4e22b61686d450f378ed4340c25318e6e9f21e8190331a1d1acf)
(k 8 5 14 0x4ed8264c7c608ed4d98aa38224cac10f2cf4f9932f0db9385766ecf39636224e58f92f21e4ee5f5d0d720e76a588881bb44453bae8851daa572cbe1b41020d4ae5978c91ca22467b865f1b0e144c9c1ca7e9c69260c7e0a0c90e15bc6c6dc3eba3d4cf7ecbc8994a43dfa3d50f60c7e233d1c22165332c8bd8c8b9ce4e3b5178f84db85173d99e1367b217272b633dfb2f84889234ad8876299efd1ea8593b3d5494393767bb4439c252cf47085cb3ddb1b1de5ac7a9db3b45c5247a9b6ca9eb867e3f6b71f888cf0eaf545c67c4440ddb2719252ca5cfc889bd7244506112b90be4ca76a572cbe1b390957089dbd4e18884abf4650f54aa362e12784a350d11a709278488bbd61b3f4481a50649e128d4354a1c29f1e41c442b85fa0794fb86231b1131e2714fc5d9f35)))))
(br 67
(br 138
(br 65
(k 6 5 7 0x26cb431cd63c8f6ad0de1ecd7278a1398379daa116ea48ed9db1e5275192768db08e61348339a4a7913114d87693d266d)
(k 8 5 14 0xa78ced725219e7225a86a2496ae5ae4923e988cee51ca3ba8c04933b5cda40cea9b0c5218fd0eaed10acf0ed519b4ee43462a1a6d086926824b5058197512910d61acba0bb2d6790547d11136cf09b4c4829a4929336882a4ceaad1126b84d07b27ced3645c4fcecee26d0f10f51b5c44a7cc6112932830f729e44f42e91786b94518a3a889d947490eb29b69291ec36c3522ed3b8ed12976c4c8f8ea165414da6f49cdd5ac90f1525ae568f13be4e3b49b9dead9493921a43ddb291e4434be18b111e65a3be4e4347594954889e21de51d9349938ed24ead9485d15aed9a9a6da42c64cf4fd14176894ab4e911217467bc486ed1dcdc19e6bb8a523c41ad0a3aca54176c4c358c55691f7e84b62693ca54176bbd2213d43d172e9a44d905446da2691f10b117ebbe62a1))
(br 152
(br 54
(k 7 5 11 0x24488ca4611b6751d23a622174ee891e2184134ce89888979844d9d5fa23e7515d88b5c4ac3dea1dc9512aad82a1a6f1b6968db3a8493b90b4a46da1b177a90d09f1349849cb424c923d984aea1b292ba869413a65a8988a0c8884982a1ac9)
(k 8 5 15 0x1d443d1378a14e51171932f7283dce443e72db889743d913679054e43bc7b9ea25461649f912d719e6919e6320a44d119e8958e0f550c3c87a26cf21282844672591358e3d4f12e61e6b4286d95ba7c442273b8484fba62335ae90572a348488311f3db6e0a19f110b24465335ae9caad10633d1a33ca23bd0f1416b8638bca133c44829421dd461bc51a1ea110788b5cce5d448db41482824b5e226f2124152217c6ba25468d30884c2c6d88978c5cab90fc193d56c449b2d0c927683193174e4112a39dcbdcb0d10b8992f8f885c4c4692a4bc9b1f3084310a469ca670ce419ca930534191a61083469ec878decf9e88fcbc7a89b8f88372cf4eafd))
(br 103
(k 7 5 11 0x4ed0f21ea104d7e8918589db5dda21617cda26c92d72b4369e46b89f63a86222646b93e506f6ed20e4a9ce1f2d09113b63c3442a5b0f7684d8e2a0896ab5224912d48a1b5120e88c3cde44421e9176d049dc354329)
(br 131
(k 8 5 12 0x3b5412830f105a090f06170bf66b1f2822b50d1dafd9ac9c8690d0b33f418a09249fa82953784252a3193ef620a414d6ad3b450c35223248fd0434d54324e68f95b3516d143519dc361f290de41a3e4fca3d3ca7ca424cdead04f28e9fa9f11bd830cfce683368ed47dfa26a40e5f550c28d12aa12aa6d8aabc61686ca43b6aa2e51a50c7d22254298534f86d1ed0661142506ae28edbb999c4a4fd0719fa6b096d8419c4a79619da8741769ce1f2d)
(br 159
(k 8 5 12 0x1bc8315d1070d21286c9d1fa88a39da4c12277518671d5361dd1a50d27086a26ed3ba8d924bc7525a30a443b686244ed21f4396d3d062f25213cee1dc1d6db2928813cee930ea9b3787aca4639849b0f594a4c338c22db4394d3d064923e8290518e771099ac441ea84cd6237d46847ca148c14878db9c88374c467a2ab3b283390a64fc7c87a83297691f43c4d9ae3c506491e2e51e2416b24144a69eed5c9c341046a8d3e729131eb1741ba4368532e85d5086d41a465a4a481855419429186a245091a4358a43512245410ef649122b47ab26731120b0913950876b258a22f393abf63e0db56a8436869508bc3b83ba45422354b419844892a39441b1d0f4683bd22a12ea265a20c7790f41a343b472a8c86c3d1a891ea8490d8186d6d89dc3d0d769d6527b)
(k 6 5 9 0x979cb1723f41093cd51b09067979391b67911f8491f9ca354620d41141aece51f36c441be4e2849cd065f0d1ca27d177a848b86123b437a458a21a88d3cef0ee9114f88922d73691722ec71cd072d))))))
(br 79
(br 65
(k 8 5 10 0x4a48d97c42838986224c5ea0a26196c1c3091b4ec8a86183944a64a5da7312397a0e1d636234611eac51313d5b675288f50a1b1a34389ea756092325a91c1c96a2a9195398c6c96911989ae512820c28d1ea7598b04e6fd1159d88998863768ad15b0722aacba542115769543f6925bcc488a5a8695976a250a14c5ba141192d9d91121a96ca4a307222446722148b9d662c12523c88d45c88bb5d22351732a25eac7)
(br 68
(k 7 5 10 0x5321486994768768bb2d9ba8445c62cde5a2e4949c33727a769c6221e24b1adeb0f1da0a1919d47a87abb50b29378551e43c99d3625af53c478ca4175d3111ea564ba3a51a3d4a4c44f2ed3187112978a842f8aa76bd4d6c702f19c7ac34d624c2c85f308aaf54691120a8acf4359059b9ea25f3b3d5e32d2228abb4f2a3)
(k 8 5 13 0x7119e41cd720e33e5e673b9947a865389d4a30c6768f13d50d26e76a6cea1ccc933c8a84518d9e1379494c768f5898609bced9b98ceaa187835cca6492d84c548ba465151941454a4a824d24c388f2262f5509d4a4949848f51bc731b69b3a944318ee0ef399dccacf7ea143598e0d6c78399e1bc306527520e7a87497cc27322245de26b0f53786f0be75318ef399312633544cef35c3c708ef46c3a86777d8cf598bf5424dc83bd424c67a626b27867093d249a7332bf572304ef2127a99c2e8ed26993413ba342e48ad25fa142730e24dcce7796821aa39d9dd4a214771314b51577bf4154ee8d0ea3b96335a859e91)))
(br 73
(br 103
(k 7 5 11 0x1051af150ca3c41ec8c4d97289bb4de9115a3c89b20aad379b4918f24e5dafd20a0751e8e44d95a41c736b9a6478f0ee2b4ca262ad35cde43484ab45f1da2692a6b8e1104778f669569bcda2133b11a1d4c2a107e4151556915227299699432c413b92d0cb949a4d7329bd23370ea2b50d246fd3b8f22453512244c93230eda8ca4de26a7ec8c169232917c79399291222b50d369237e994979e4ce71)
(br 107
(k 8 5 13 0x4a53f10684a22db10b1c529a58790fd394ca3c879a49c41faf532a54865248890932bd5467722a19436b241b6230b97843399464a50b26e4dd4f59ca394c449b92315a194db29afc54ceef22219c9ba8e52147132169d93b9bc46623b49ba8e4651c41cde2a134a11cced2524b64641ce620c83aee42994926d22672bf43b4ee1a49b975423d48536c91a649688986ca4ca1b4e124636ca51aa39f8446ae215fa1d6f6430ee7e87794a123243d4ee6586a8e5e5f0a62482494f83994a79de20d4b151f86d11277c0c11dde730db838e59790c10c8abbc8ad3e5a1b69241cef818fd224a50945436a47031fa4f5e2505234343f4f5b8cc43b523292490c42e4e40e4621691949ccea424ef1df310fd7ac1dc26f)
(k 8 5 12 0x85ca496c44ac90b27729789fa1b438a7637c7e0a324830a5968926d88cfc41503338c9216e124889bb48984cbc6172d2da1ce863967a50e5b05488aec14aaa2252821a86270b519394441073b889c5fb23106829050db1164848cf441899415232d85cc476a0649c36a623b5224921898ce4a7ab546132a353c968ea4f6733185c543a8429b6ce1ca43a98c11924a475a988912372a14758197e5e1ca1b6061cb035197e3e5449dcb41c4db1106d50d3da8841b965b05192fd12325b0b3384b60a913f4468c94a9b48639482c2d473120a4a54f28f3185c55deb7)))
(br 81
(br 55
(k 6 5 9 0x6497cad0f21b55a951963b48286d9481b60b373dbbcee910e1248493b52214a8aa14ef5b905085afa0b311dea382162b13a7ca58e6b036915a0a460ac5)
(k 8 5 12 0x779428d1de222ef1dedb46a243f53226a6b26aa146831899454f2469ad0a25a889ea46cb21eb1148c86936124fc6b9aa35125f1236b92a1927b0f2285928513b6b931648789933150a34d6282f110f48c6b46b5d12142910f6182a1469ac22e8d1b67213946ca5de3c51122ef587a24cec706497c913d90f32472992791ca4c59210f7a99d428d1923694a0d28a9e44c52ac92fa14d61e2ef244508a13d450cbc978a185bbe72216ef1da869e2a1226f58799d12b706d449922b445592ed8f889133490d2286368490964a542890a3d4d24c91b0d24cbd442b265e5f6b91f20a650e51ca4a55b23828a4a4705113298a8ad88cdc394294ca913482498b2d4cc2dde77))
(br 77
(k 7 5 11 0x6f0a533c2c3f4ce752360e241cbc1432948e2a14b1197bbcce20c750ef134ba890913593cded714215a76a443f532793b8379b4444f242b5c44cd225a509ec3bc6cde9127b3c4d4711dd9e4487aa13390ef9199cea21a488869ae44954912e9d5423b49dbbc258e99193b76889a2a5f779d506c7)
(k 8 5 12 0x64bf4648823851733c3c7aa624c42d19e1e751960eb311de33c3d428d11a388fd14d4222ecb1c4ea911079488793c7621ee123e91c1463ca4de32d1f0be278ecea9507abb4ce21a429d58e0b1c14ba6f4884abd465ac645dea6787a241150a252ef25a97aaf4f1de22f632fbf46d888ca58222e3798c3d1a22b0f10522a441ec37d6dfa20afd1057ed6e623f49ed5d828d30845dea4b48bcc5966d21a768eda7a5e3b5b6911b6434aa9eaed10b76cb6d245d2960865876cd6c6296174f8a90d0f165a34234a5779ac3691a88b6e630f44846c5c8dbb44a63691907038ca488a52f52f72d8dbb69e6f1ea9aa5244438a772913d2b24d3d5132d76c3c9694b1c652193310e24b5e28aca6262447ea8426a2458e766591bbd8e83)))))))
(br 135
(br 101
(br 63
(k 8 5 14 0x3cd5f36cba950ef0e74b14c309052a6d1ca57c8b968da890da22d5a0bb3d44bc44c8b736872cb46d44a0c143829e65d4a8f1568ad2f8868b256a64888ef1df511d60a7aa54dac91fe1ac83789416d9057781d5b6b71e2a70b2ad3d864a1a545fea70c23255db28c9948ad44c89cee6a8b2f9051de828aecdde34114f25bcd128d24a0f64f12cf24bd353cd1a48490bd51311239479569372434339511272f546c94b2116ad27a8907aa54da2f8ad2cb24448a0d3d6e831122693727b113d4a6112f19a9e64dcaecd477c449d9de4ee22e5112f53f4b28d989093f422444a3677118f88d324b0ced2f3ce1b3f094bc6262443fde29944c4c92d82bbe860d6488ad45905449bc368f15688b77a0e62132c920ab92463e137a0cec64a272986c544150d9b88b1e49f9168d72851cdde2cf)
(br 103
(k 6 5 9 0x3c44292539886cccce3c93f37839a25e2a323650de62845095c7284c4d2a1789be6e20a4c50996bce0e1c438cdc8d25e3fc7b3482e9be6ea13961a8b)
(br 83
(k 6 5 10 0xfd59d0706f98b9412a6d2533f64a643981bceb0d41cf136a444a50728cf1378f150a143c5424b46d19cde8922e1b4de9f81126d378f6632361a6671721a78cfc1126f31c1cce8d)
(k 8 5 12 0x11230a344683aa34da216a14494c778de45542489a414198a34d61b496a344fe16534499c1b5330ad98b952a4c44a6628d3388b872ab6529113344cce8d308a10788db29a852249498b952a4f0d2673a8a1077ccd1333a35127b0f552898cd456c44969517aa3446c4c3c51a1a4e3338387129489c54999099d838ca533aac1c41905484f546cc4c21c44c4869c60e51072cc4f54a8e27b3a83d6624d2227acb5128b25e2532f1ea88bbd060d28b14285096bbd06a5059568a11bcba4a50a7b095419b6624ec44676ef83877a0c6da646d8ef4193d107173be969110d9d85d5089dc865e8b8a86910741a54106e52530d3da4415a7b20c729be6220b3b8393b43486cbc9492986a462a8b308a121b2f10d949a429a444a53b77c1c45883a2cde10a7b508ef0da951ea8b41cc4eaaf))))
(br 65
(br 122
(br 61
(k 6 5 9 0x70cd4670fd3aabc76a9c26b714693504f89c8dc21d491cc49ea6248e728d2721be62fd778ef4dc435478da473976d2c3a886cfd2d7688886b76a669513f76a358f3b)
(br 69
(k 7 5 10 0xaf01ad6e953b6daef09bcbe163fc4ccde36222ef0d74acde763853b3be465f2763c498cec3be626bcb45665f0d2685c53b9fce5da891fe09ad725a891feed8d885cb50d1fd3218d35264319de3f1214b49691b3177adc77a7c0859e95e36565854de5ed79da94445c2828e18989a91ae12664624a989332311a96c1470cd6364c52d25e31a7c2966a1725732ade7707)
(k 8 5 11 0xd728eef45c8bd0c6bcbc3866b1304f899ae0eb431394c4cab777c8c29e6221c9235c7e18287a1863b5e5e12d3fc4c988a53b4e6ef5b89f246a709f91cd463a132d83cec60a7e4d62e3bc6b888a9ddf3d9183f9232cbbc46a843698243b5e4a35d6913977c8c3be7250cfe5a2ba96cdc48c1435d27cbef6d709529e464687891aa79e93d4cd3f15f432c21ace6b796bbe630b0991bdae0ea9f053c850aa17689db5e462869dbb41fd3f3735d4a4b49ba472127670cd49693748e423b50d25470a266a3b83853a353d2769a92d25a9f9bb841d53b63b5e631b)))
(br 131
(br 109
(k 7 5 10 0x54c9f0fd5b86b4286b986372d08ba994f4dd23968ae8919865a8d8283acc5faa1094a2c455db61a9c44282446aa711119a8fd988a59692d22355223311424466a3f249cd6e08d98c442352d829faa14f84d0eaa11093592d4549a09194d542bcc4d22b52d509cd0f3b)
(k 8 5 16 0x4aab479cb457a45150af3a8b91db11449c40eaafa38ed89cdc4a95a48caec451a2ef6954c468e229d0e1de87b4d7411a538cd41aec45da4c5fa087a7ca452a233117994d4e2a4245392aed11a0e3112358eef968a514110e8d29e52ed868ad3b44687698d5e424ed22de430a22710e6879a83bcc23aa843a94e1db2926e8d22a9bc450ac7088cb463ab50d949318a887445da5388a9e4ea1ac22a1c3aa84c2af3d8769a4429ac7686330abc3b4ea1e2b895d3f370b921a76ca4ea3b47521a9f449c5173b15a4144d49acc6baa116e9aced1a0894296446a843abf5c224a7505748a6a0e34f0e229c2cabcdb5594cec3888d0a746a84451ae7194cb5db1b))
(br 134
(k 7 5 10 0x1373cca113752abc608f622e6e21460a349bca5da4a494c4c4a66e2bf2989b955f4b14a13ef322f3196c6c2353f262892a646b066a27d4a35c116f33fcdcb7728d7161908be2854e484439ee6ec11ae44cf73f27250ce5122afa092f50c55db3b)
(br 137
(k 8 5 12 0xed070d0686abc8c9197c768f13b50a4f55ea515e2bcd63b512711db371fa4ddfe4544abf6462353d94876c54890ef33a1c4a62a8b08d4396515b159b9ed4207b9492328e91ca67af11e22526b1ed5ae50a0a1e4a51e52ed57d2c4a67a7e9292433d3f5421ff3d3b55e038d05daa596c6c2bc5b898ade36586473d788576628d09f529c32d848ad48d43246a1b94ab8dae18a87b21c50646717e93d2b2087579eef648c4294a3f9215bc551743137509290af4f70b2152c6c96a42484a55b87f799233cc52add160d6af3dd85db3b)
(br 119
(br 157
(k 7 5 10 0x710b22565b2130496888cb4e229c7b41463cb446a66432325a486863d8ed1db2160cdc3d8a717c4a9ecd229c7b4c84cc8d2122252ce594a426b24288b5d820f616686ed25a214fe282b709e7b17c454b3d0ab90a4849b3d7889f10a60adc9189f57cb742d0e0a20a576528d10e4590a22c850f6c744cb4a7ab205e8daecf62218e872c72310a91b15fb31)
(k 8 5 12 0x1c4988a5a18e3232624a5da564929ad31508828ed41702af0ce63c7b228e31191d2c4a51a454ad22a2b34390bb55e27eed1218292392a354211343454ac9154de4a8726f2988821e8e9bd665a4442965230494a955e14f814a6234f15721e224a494c44b3599e814bbdc44db5d053a36233d28e2a21175f37d0e0a50c2ba1e232d98c2ca791542c35e7b2337894a5b4f428ed0f68d4dd422a6870f660d3c4fd0e1ecc1a79a40fd4222c3da1cd3598887ec8c969237ea849e90e9ba462b2fd4549eca4c798a19d123f49a87a5c4662db))
(k 8 5 11 0x29426f7b10f5d8890910e9d887bdc466a8d2221e2854443962a88dec9b3d1fe29e8b3846da1e224d48db6d4222c8d21c8acd443b6e76fd236456769191b2664566e2248ba1c2c9091245cedc213b88c6c85a1db72d2462bcda48d822bcf612248ddaaf4b6363ccc11432314317858f32827295f60c6c76860a8450c5c4f0ba791515953cc484b1439482a7d16234871da8b8589f6dc443da3618a5f1da8b85abc798a72be161dac18d93122a98a7d164c5b6a19b8ed1434590e22dc26f21691c242350e22a52c2d164548748db71121645516384454d2ed2888d60a85af25))))))
(br 83
(br 61
(k 8 5 12 0x11b0f33686d7a8699e9094c4799a652950672ea247695e265eaf112320a3c6468aa1a551e3311fa36bd5323b483a62731da4c5e66d123444da48ddaf54ab24298a320e29aa31f123104d64eca7311ea1a4ed132d614e771f25276c349e91f6396d3d5db230d6769294cd8f070530fe593a86b44d1f226164d629cee533142a34428414e5354dcce4a44490b15518fd0d63f4f13186777c1c17dc277a873f998ed2521d4e6950f58885951a14768c233a364621a3bdda851fa769e63b61a1eb1f299cc428ef234d626276a347aa162667a589ca15231da0ce5d968673fd1a1cd2a6315ea1c5e361c24c5de2a307aca143b62a9f931386be4fd1f44e66a327e4fc758f8697793f21a3b67f072990d1c31545c7e9daefa19ce76a1)
(br 141
(k 7 5 9 0x1fc7a87a9b5124f4f520b0d23e8692d0a6f0f11e26f1e27ab5e4b2310a18d1a10a8d1d853e5b1f28652224851ea8d78c1c468469bca610b4f0fe39cec60bf5e61592990d44a343aa5285728ad11a578e610a9f1dd5c9e93d46bd5e331)
(k 8 5 13 0x57ca50f1510a3d51a122c98a8f521a57887435eac9252439ea8d989b43f52a3b5e21bc7a9d477a1d42c11321469936a2a4346912f2f8f51df1136cc43bc848ef9884d3b6525139c1d0e4b4ef2bc769b5221da3b58213f0739a1c1dec1438ed1dac13aa15423952f11742a8c3a9b49986d42947231fa4a61a7a90a1fa7aa158f0746cec45672277054564296891911609126f1128d9e8af2228d1da0de8d226462262aa192887224494de3f542c114b468469ac4cb5e7b237a8ad0f53684b4daf54a922c91ae2148926e79a1e5a21479a1dfaa1122175120a28522456d2e8615af15b93718343518f52449e92d4892d51a147a285e66f0d61fd121ac96a767887894c97a9e6b7a97c9d90a2a32d7a9b47a79a36630b)))
(br 53
(br 143
(k 8 5 11 0x3043bc50b0652a30f57795f231824158e22248a855e5055f1df05142e15b83f542c143ccc5060a5c622544fd9891518e31d0e50a6329898238955babc469da9f91d2c3f860a82955786312ac7518894f88aa1c3f8ef31d074387f2955331d4695648af1da872669f18ea313d4e5fa111aec1dda9526276bbd42105a08da5d0fe6396e50463cc50e3cc7f0bea34fc4c304fe3cd3eb9063a6341438530a67f4fbbd1b3b20a848b9426a645424a7c988b99c8edb09fe760ed9ac1d151da1c55f23095508b720e2f46cece61222454223446a2331439ec4c622236124c56b2d72d82ade66db)
(br 131
(k 8 5 14 0x70cd457c8c57d8c31e5208aa13b50e12550a1d5f332ae5455779a8612589a1c7ea1497843c4ddaaf4468208750abc46bd44a541aec46663f4f110eed1e75744470bd66a1ea1e48d4288991b299abb41be9e48bce5a3bc78a127112d32ada3f48d3868e9abd44b6864b470bd66b1312242499389232624451ae111a42c15eb33bda2c2b51145896a6292a853e21c27e52a0a6aa126b11a9b6c648c994888a544ce26215de8d278ad0956386525296c45de8512210aef509ed5e28486a247a9de89a353e1db13111a0bbc3b6264a488a15dec91116da524d45091a28652db4a846a15de734388493227dea791ea24442bbc4a4c31343a8450913226ad0f398a82954388544cb6a12957aa35173b)
(br 119
(k 8 5 12 0x7ac841eb1746c947aa2231d1b2d22257ca442d1396a523d44fc5c85ca51b770a1768db22276a851a44c28e1743908888469a542ed22242d1b3d94b04415294452d378369db3910b96b94f24b4a0842bb6531350c54216a31124a4e134905386223c5ea8b5b8a5c146088b89a8476bd53e24482a2c3a8e6950855b8c1a1830a44f6a157c8c22d6e4f93d122ed5783dadc368f6af42895234af27c9eca45093d46c858218ac910a4f9294851111196a43431f8f68d52cec449112be08945d0e472d12d91bf47abc4de0a1c15112ea2c37a1c4450a22c459bc88a165a21cdac564851c146709f10ec988934428f46da22214f591a76fd5085f0955bc8c5087537a66db0914584465b472471f0b045c8dea21e234b0fd26836a1c45adc6096ea1428c90fd446828763ced1b31)
(k 8 5 12 0x22a8514338542cf14210b579493350450ca5e21eaa170adc3fa1c33c9aa1d4230666af10e1e3571929f060b1e9e875093548c877a88acc43dca4918ad94cf44fb944d64a256524fbb55f4b13d4a8a153d1a1da48a855e53c3cabcfe3b44d08abb542af2c2a5d4c79b1d0e4f8851fc2424565a4d3f8ed14a8d14258642cf2fd4c2947aa24792b83c91ae12fb1c44a7d473b0895b8e51da472767297d5e1c3212ae0fea39d97c899885ca3457b2478bd54a21c43a842b5e27f17221d42690915790a24542ed8aa2c0c9b6c3433d0b130a54a8a55de267fa98790f25051a5f63831c4ad2c99b6e62c91b68992286911a0a350e4cc4393b6dcc4999334365e4cc99cc6222e451cd67669051cee2a8693352d0b19246cee628510b4c92f11a959d93b2672598bd516d7))))
(br 107
(k 8 5 13 0x899fd2a036c466e385ea8d448912146793133cce8d1dc6c4c8ad1131133864ca45c94cfedb11a4dc531fa1ccba245da5750828c8e63276998892628a97d46231155191526a9dc1c9dcc58a3a8ec42529088a2682c11fb07a98ed24aa1a58a1234839d47f07e91a611fe62a39d94db68719e20ead438a541d1a23497a5265129769fa41e12951c4235722346f29499c1ccf4ac444692111a3cc45354a8c938cecd21da86b3c4560e3aae44860e67a5422a4d444424a241c9b2d379e2894287910b1933bb988d1bd4a4453b2360e9527a969e2897a8aedcc99bd485a7643bf499a2625e6f0de6943a76c51fe3b66e263378589a9a67644ca19da5728c544a6664a67611c6fa1a4a282ed0df2914176cd52189c1c8a83be165d9689b97444e624d9ea248a93b4dde23b60e2165d3b43c6366f92b3d428b)
(br 119
(br 69
(k 8 5 10 0x294acca53110782a5a0ed83a8653330a1a084691576a8653130ea3847088d32662f54a84a9e4529da7357c8c5295e16f230f64458a448b52a07350ca42360eb70f22943cc1ce6af768224b3313fcec3b4e2468750ae69328750ca509a43886950bb4a20309e55eed0858891530a84f6285123b0ada79295294f1d857a536b046ca54a28f25159b5ca60f7399898b14ed12a28f07b9abe4614a1fc3b98d5c23495226627b2622343491aed9486127c4fa165b079d8a14cc9fc8c5751550929999239c8af1fa76a86836b2623f830abc42cc4f61da7a98b2d1fb3183cee265f)
(k 8 5 12 0x3b428fe091388f24694d0e18a98a1c3c9fcac81be8705988e14c4c58887f1bc44a344c86f9691a657a94d470b07f21c5297d4610a5650ea31187695e245311d4444a176a250e731124c53e13144c44ce0ed5094188a250ea31d89f2bc1fe2257d5424646135131f107278489131f11127e5a4a49faac1ce6244ff3b25a4451a2350710e4ed4b3fc4448cdefd4a846c45133129b6c9490e32427bd446a1cea1ea8d1b6a33f83fa1c21cea265153f9a423e533c8fe48abd5a11a8725a5293b4e5daf50db51a15120fd4891a750e63d626892522151f919236d88d214a09ce763b0acd0e22282ed1397ed4c0ce5fa0a34ea22639a3488891a0bb512234c287276308752fabd427b))
(br 131
(k 8 5 12 0x85112631da7c4290edb1b62549e1924fe66a189899579ec4fa36172e17e8509e2c51e2cf3482859f1b143330ad3c86967cedda48c56bc4709da2bd254b66621c69629e49d8951a4c28d1d9292847a925789b7231423d5da24a9f1c4ca25a2b58a790f530a36db330e221d5a4c5721e47aa36da0f2850f2878aceee62349a90ee10af2b2a194837b14a1a0bb6268b1424a8c928491123929728d0ce894f8216226710a469cc5c88914246a54b93985cc84fda9a1db62272523450a2450850ceec69508d2c6a13a82848d4acec4ab6ce6870488c33b19f1b31abcf653)
(k 7 5 10 0x318cf11f3c9fc3d6a6891123b518671bc4f662850ce21546890674492d3f1b070d4c44cedea2350a1433b678c914232653530616494176ced0e33c33dda752655e7b032662954389887976a2462a1d0a43491b15ea3c43dc8c9d92aed5788946c8dbb44ec9d9ed1576abc7091576a1d428b))))))))
(br 145
(br 65
(br 126
(k 8 5 12 0x19cc11b73150c9093e19c22d5f3d2449dd05927086b0759cabdcb132222731714759c4ac84d3119d89f5bd177a911222f5064c862e286a0c5ed33b9e8c110ab7085c29ec9b2b29e83a8f6c9a0917136959cd2c2de22284794fdea2fa2e263149d91650c4ca68ac916669092d1944293326cea457284dccec70598bbc06b4cd059204f9ad332d2820cb31a3d351a4b5312634d2630526a97b84c24edda15546ccd412366d8db2fcc4eb07)
(br 54
(k 8 5 14 0x74a4ced1c32d1b642dd22366dd4deb4d26e11af5aac1438a6e7a8c93b62613d8a1eaed74844d1a4d93daf3f0de21624c7ac6c469ad4e3fa69c229e0a1d5552d2235b70711a11aa7288ea70b5c9e35c8d93d8f2f0e98d876ba4821c46b9d31b4d9133a4899d34942939216d709e750d30549829e36a6ce49295749636d77abfc468f61ed36184a73484a98446a2444a9c44a6e2235c98c1474936444d6415112949f0b14e0ed3d93d8f3b4989322226c476d0c25b9ec2791a4493935d36a77a88d1840b28d1f9ac1ae676d8f63248bc451aa71ae8893320b2f358452949e13e7693328499dc42d1a0eaf51c51518a98c165ea71cc828f6c725bbc4ee22252f525246e769176883ab435835a1616286750d291a5bbe0aaf)
(br 118
(k 7 5 9 0x3a4c71fe2962a1174389c847a8ff90c6c92834c8692485ea242f58d9d452452b5e2a46e0e35ca52462644c0ce8b89c8448c55934d292528db3be2236e0e485077a89b09596a4627290a731c639ec458f7130b2538c963c1dde26f1106929516297473d87b9ac4c22c509ee6648855653678d8c124c2855a7b9ac1d5f3b)
(br 70
(k 8 5 12 0xad93b8896785b5c5393f3721645c1c19c89539295b8f549453a160e1cb4b16e538b735a160aef09fa38ef10577add1628497a9c8890942b5c9e251d297845cfc45bfe2641c5120e932266b14d83b6c3a94d89845d360ee94f86b15550e5e4f0377f9ed4e44c9dc441d46d99cb2a71111274d85a76e914e30932999eddf2116e27642dae9352a4424d073843b92a3feb6e920a52e22ef3d813f079092f88ba636c7)
(k 8 5 14 0x1ae992942bde24fc736b8a7295934314a5787ab5dff1b13e8b9254861627e23330f14d9150ea2fba636c70ca42e6644e7a1af133d53d9490945d8a214931a43494483a364a9ed424c60a3842273f6b8d744dcaf11e22662612b297a88da1662c913b26c4dc250b6b85bbc5de0d261839254c492c4488c1c93331117794d12b292660e4fd072523a4a2a16b834a946b94e992762967b112630964c84455de25f1b136f16b91b64b1c9b2d04f4d93e414d2508e510735bc55e28472abc3a54288896661df05276f11e274cc43ab864226c1d662f109dcde2a96a62e9638c53a4748f157c1c4c92a34c4c7889b8283ca6c78c244b332121c2e977837bc4308eae9838578ac41cf24aa2e272123626c74d6ceac72f95b13c27926af0e256cce31427984839ad5e9115e44434cedde74b1cf6ad)))))
(br 70
(br 83
(br 61
(k 6 5 8 0x1213b4fd1d309109535fe5bd11779da671de1dcce2b656caa776393706144c7a9351ab48987abb63e3b498bd5fe0967699c99c1c94c45dec9)
(k 8 5 14 0x8287719c9b8edaaa726faf9114165e7f858dff25242e91fb2d1d31126e28c4f9bc77adbd4971b1133a9131dea33385f24ec79b42f819cc4e97787e97c48bbd4d9799c3689117c489d26d27a4c928be4d4c79b8c97f95b52ddea19112c86d244779da677492cee24a7493c4886d3394c6b8c244874d543be9b391ea94b5cda4b37c2c2153e1b44f04350931524ad34c14dedb1fa2883b82c9d50aef47cda3bd41098bd5b63be768fd360e2223d50a3be5e11164d063e6da590b41d4152c83c24858da911ae23e164eb2f1de7ab5cda859992904fa69d46d8ed212757e97c5105d0424b4283bbfe12252859984f1ea8bbfc35d0b3d50aefa59b4ce10777d5450b244c89f8b917779c36306d325eb4b107778554fcec5360e4a494c1eaa484f52644ca265f9ca14569fa24b4d489bc864250b25355222444888ecbed71bd466b))
(br 107
(k 7 5 9 0x1fe494cf3fe12674ec9385d2840f47e7763831dde7f92c1b4757f885245de6b33c2c46c8fa225c9ace606b7886b4259e734891b63a7c5349927c4fc6ce633c44b6cce272f524b13444678e119f352f8cf1ea894fc24818f123f114fcecd6a3)
(br 119
(br 53
(k 7 5 12 0x42d22671cc649327483f41d22123077ea2c42885ce49ea0e829250c32d2e496a733185a444ee0efd458a1142225ca5f12142d426f51b3c445725352f7a8859d333484485eafd1ea7ece4ea1fa7b1ea956491f20b3172adc828839dca11bc50ba64227b2119eed243052761be5b074889cbd5462634d22d412aa9d87767a45fa9f)
(k 8 5 13 0x8385314a4f3796e2842e9dd8e1644c4eec7258b717d470b122142730fd3a8a144923050a12260b114fb6c378ce222e90ea379655a25a40e42cf508f52429dab43a8de952393b2424c5fb0744d051d21bd42610595c89f50b3cbe1daa15541c3499cba4484b278a0e3a90520a2a93d2cc84328b29c92d7292d98c2d9e911054c89183bf4ee8b20a1667a19440cb2a10da9594820a9190a4c9da0a2aaf501d9664264d6cbea1308489317e91c255fa653a87ace512126750623aab444672896382cc8498a0efd20a17476966427e8649cb3f18e89a23390da414b225c86d60ca51cb2431da4f286c79da4cee7b))
(k 8 5 12 0xad14656b94db1255260a88a123d53b1ea9d9265f10926a76ad519227ea7c324f61acfd4f9dc8f88bce464bc5fe19c508dea3678c9142285fa244ed458cf1ea8951d9c7e9471f4f93f5ecfd21485a4c6490b6386906f56c850b67a8c28c51bb4d69f14276a2cbe33c8599f4b0c9132fd149489fa4335a7c8b3bc4c8189110a5f8f91f0ed3d87bb191f64b1c04f48891568ee36cf49888ab41a485c9492964ee29b21149256426b2422a8ed2c92535a468ecf4595b3b46d94d74c84c7172fd0fd158fd1134d6d94caa9d27709e509da1b75d0ef4d908ed4ec92a85227e9ad3f07))))
(br 100
(br 69
(k 7 5 10 0xc5142ed1da0a176c8450bf4f6af0ad394a1bb55e284993b53e6b06924250bb41d4b25d3d9dc56531358471312e9ac2b69a7b82862cb42ec14ed4886293d2e9dcad056d0c98d34f705096cecf711292858910912b929579ee26ed9083b9ec0779e9a677111321dc3b9e43d97eb67692134c4dfaef)
(br 61
(k 8 5 12 0x18a7717448532ad0beed0123673582b6437b2f93c50c50ca52215af14c9dd5f131460e26b12222691769dc63899565fa5f579315bc7c5787a9b47a9d5da094c450951c7c899feed4a836cc4f50da41cfd7ab6d32a71ea2788199ebe048a427e9d68e439d83f58f3bced8e1b43590556a644f4ee912855e0826d0912165a194329849ca82757ea8489a556e0da524d247deb051db3b1ea3d62289a54368551eab69d86d9892d4c5e27a8f57ea654eef)
(k 8 5 12 0x35a8424e7550c1c42c52814bd4da6b4c9dc262778969c4909fadb839cd8a9f0ee1dc22b3b3bc7cd6a314653877a847f93b7790750a9ce60ea1d4da579470b3b8ed5247ea92ef28c3982ea3f058383b9b532242fd07e8e63e6d3aa9c25b0583896bbced3ba7cd69105ba766b8f89d84c9e5ae6b1dcbe1b420eef349cc98a762853b8883a9adea22721226909d5da7753a5435e5e122ed8f877528ad41d0320e455ae9f0fd728519dddb1f06125305998a7908af8f8d742bbe761331327217c996b8828d67783cbc31d4eaf20a1ea3d53921569da1b4a128636a9c91968488f54ca967aef8581583d652ed4fc1e3693)))
(br 80
(br 126
(k 6 5 9 0x22eef2268f853b6d211c341838899df213da442166241c77cc64222c194779458a857aa7c708db46e6250d13136aecc61625483c6e4275)
(br 86
(k 7 5 11 0xef242ed1db1514626d9e6f1cc898e19286b9486122677c865a184691fe5d8a9ec6ba0e0b233a6c709154882c90ca377c2c4d88abbcd3213b882a2aa308993e77211de44c1a652ef90adcf613c85d743bcd3213aa4c8988990c6f489590949bc86164f6919b89190876d5c912531305f909ed5e1e4acc853e8b)
(k 8 5 13 0xf145498c842073345521748c72173725ee133ce478a3e19c1a4ae28c6937b3d364151553a440d6e953882b6e3e8991b11b82a233322a3c60a919b91390a7c6d8511230b7487757c8ac7e761214d9471b13649ba59e2bb11455c2d7136242e94f83aa168aa4c88a2a891361cd3e4849f37a15ae4d10a206e185877c4451bd47a18477bc44d86d9bd0a2bcf64148ab86161d34790975220d6f141426c7933905378d78f13183911aac8421642f54f8730ee7aa54909432aa454bae185a4c499213b92939a7c26c8ac2dc226d9e27c49c2c94b6c44a6c9a6f6bcb446e424a50a33d364cc90889c8652f54f81dd4642d2669242127119d851a5652f56b91515e15e7b908579ec909d6833b06b44d2d9283ac951313645cde2a22aef1371390b3c2ca7a4dccf0a322d9e6f1ed2a121579ec1ae0f333aca522ed)))
(br 120
(br 55
(k 8 5 11 0xef20eed0ef4d875988d6ad15e19e62a6e6e3142260a67cf5de3143b9ec768ada69ae0e912ae2bc9ea9a9f2889312610d226b16e3ba2cea2bc35a7c568754886b4f9dc3a8d61da1ae5a9145b3e0e122a352c289ec485311ad3d3ac2c4f94619f2d488a32455a8b77d1c4564a9b92d4153113f40e7a56a45de22ca1876a96ce9313e1dc85519442d2ed489d626e5129489ea5348d9d50a0da890d6212db1ff1ba6a154e498511097a8ad1133d819d46793d36d7)
(k 8 5 11 0x33e0e33e8e26442a9c3ba06ae8e69da4dae6d0e28593e2bc35b3c3498a7707a22c6b48a7e0e216a313e8904cc2c34a4cef137287a9dc891224ca9c42857244ee9f19e13f253989f9da4daf2d15e02590b359dd4e99488d723646e6e41c48bbe16770d709e5f999d45b8a7779467b49898c1c7792983a44a345ab43bc67a2d123b4769ac2eba53e12dacbbc4b5de2872d2b29f89a8dca0d6af09f51a2d5a46c63a241e86b3b90944a8c264ee109289d4ce2126744a6c49513368cf9d8ff06734c544f99f094da4dae79))
(k 8 5 11 0x3f47e9ac7aa6c4f5fa3f488996aaef20e5663e2429522ddead25a8886b13656a8e9216e27d47498fb9463849bbdfa41c6b1367e89b5267b1f36c4c5faef488244d70713d48c7c83b6c136774891f49bbd5a47c6d107908ef98bf47789091f98bbdfa9f116136ef22c91819434f4acb6c47dc23150390bbc7a10748c849893148522db36ab6aa28c93ca451cdc3865a88d0c449164bcd74909b5365a27b2d7ecc41fa3d708389dc1c4ad489fa6ba58a34dc7dca6f))))))
(br 100
(br 65
(br 131
(k 8 5 13 0x13558d331e625a9f2be666b15e79b2c90899099a4cea1aea26d538d7035d44daa7339152528d2444c86936a9ce6454484eaef25288a4c1db5136a455f0b097a9cce08d3f65ea72aa948d729e629b9119789fa9e1667b186b8ad508eb3f39b6c359ae4b4ad828912bc499dde214aa0ccc97c2453d59978c76bcb61a1df2d0a6c26622343cced9498494861779ae5b7b1da8481eaef949da4f46cce261b684835a9427ce6db96ca62210e24cee6d0d6989313bab41eeda2830d2c67b48bb4446622629f39b6e2b3b12d6389899c50d4196bb44351a9b8a0cb5da4b60a5749535c31ece7abb6534f378ad0f67e83a9852621a6d48bb55e11af11ae236aa988e6db3b53f1b)
(br 138
(k 6 5 9 0x3c45290b2d0db42d262bf0b969b49ca362736d07e538c79ba46761d4a505552a45cb0d2624fcc796849cc422e62751e55a25b0b3fcda21494a45ca48419e43495b4094d2e770d36a45db13)
(br 82
(k 7 5 11 0x44427e50e632d7888592f4dc16b16772d035cec9a42c3dcee433d88bbc6b88d9e8c52d29e91b3518aff8d89eabad78891132e2ef509f0d28dabc924867a4449f0ce93468a5b5caf36c4c4a66625222d3f339789f1b43293e7f8d89312625e714fccc459118d9fdca1dc126763b9fde70d)
(k 8 5 12 0x4842723167e7f88905436420eacb8bcec868ad8893f4df064f52d0b28db48ef21aff90c2c10b5742c561ac3599d171322256862bfd0d9092d12d20a350d21b3735cfe63c6c6d92d127054a6168886b98a94c4462c5dea0c53f64296c2e2624279c2ccb86852ddf131b62be27090d6798c53be162870b1e7138486da1c99b16232d11a3c62e11149c6eba35d5131477aa262c5e5af525a277211114992a21c6f62cb5df052523a93b42d2606946cec8779c36626d04a8ff3b61b2111b119989babc434c7a790d9bbd41b5fe3ce1b318d8450da4946c3787aaddff5b10e29dfe29de6691261450a10a0aa8762cb67eed098d2ca14393c4347abb6521b5222b46d98abe267b))))
(br 155
(br 138
(k 8 5 11 0xaf32c49c2c1fe69a1c4c22e5a988519ee3e252439d4a32528f9fe1ae501aa2e2624c6d2720a4da91868486269d9ee3eed051b5db60ff3110edb4c88487f989ae1ae876d9b46ba3e908d7196db9887f849d5261db1307f49b5d16ad045c84d24a48b21a23e753b9ed22a11da4ecda196590daed4983b9b42f85917c4a1ae676da4cea0df0709aa8e631f43848c6c4cc2c9885d48b2cfe47ca1105368329b5b676a4c6d8af1b73136a64f6a7)
(br 61
(k 8 5 13 0x263050ea84857d3c98cb47989317cafa9ab60b0718a1053b4dea71daaf83c6c0efacbb436e52f58183bcd32d2d6438f33b834a8d4e4b5eb3f2a232c51b6c5454e62bce5a12a56d44248778ee6d96b169b3182a131f12125af315e98ca5e207746a9dca0a762bc41d46d5784acb63e142af83ca52176c4c3d54e4b66221e0e4fc948c28d7283165b033d41b5b73105790e6d31e5a25ac52aceddf1113b4386128c9921d4e116cb3f8519dc5184ecfe8d98a9dca574aec6c5363f391261d5072067a9433f43ca4799598fc85db0d)
(br 131
(k 7 5 10 0x1dd2246c430b267469bc2fa1c25a76a44de43abc11a5f76a7c4a52215ecb0659dd2236c67469bd4e10aed0cedb4f882c850e5318e48855ddf29158679989f21aed8d819e626f048ca61633bbd964a4569218dc1490c45b693)
(k 8 5 15 0x15dac96652ef28c24e5a4b5daa712a88843c45ae0be37d65112228fbd54edb2221dc96a3e6f539212231f434fecb18a444d718b139d896c45b643496c44436536906753b1c3b8fe89a8e1622c3c58a8518e6b9fc4990b3f9d63611b6b9fc1968598f0525b1177909253116ba4c8710d6b8c71269fb2cfe43ab49490925af5a88cb10d65a442c8be4a849cdf056da4cea1e688c6c2552d7a879a768d86c2c21b5379b2cfe2af1f25b1143a9c12f21a4c4b4f1a58413bd265792e162273b093829bcf3213510694a9320833b265264d21a4362675659dcdb310fe22c27b0b2171127b1b7a92127b0b06545c45de7f4a849849ca5df0b21607e236527f88a268b14621a914591149b2ceea5))))
(br 55
(br 131
(k 8 5 12 0x27c3cd358f96d9790c81abc1eb294aa0a3cc47de735088a54a28288d79cb6b67b0491da6b4884f15e1ce5a9114353cc68d538492921ce863f22a24642456623d50d949d4b1a4e15a754a456834ab64296985df0549c2c9492709536ca421cbcea25e510859fc15434f86717c910ce4a9eca18671eb0b3aa354e29c53c845692b292232726b1f11f4fe530350d0edb12a8292d578979dc869b4488da9511f7993f33a354e10c4c67e89833c2db6a749b2c4695e0c6489853e2b4508ed3ac4ccb499430f5369d421a75194da911ea50c1ea6398d3e1618e3a9234176863922ed94a354e0b4cb65263bd42cf2d29ec714e9194bb52b1b)
(br 137
(k 7 5 12 0x1475f14f271e72d1e6cb14d1ca1dde33d23685cb50a1e32110f3f46d161263fd96f11e63cca1c2c31de49a62cb4235970d36cc424d1a27c931965f3b92128c2ea544a9e6c545a94508cb0cb539b4ea10ca127caf8a17686b28652a34284c55a728d78586d769d5264d428ca50e1dcff0a33cab4518ff2eb94244855092956bb517150ed508485db4d0d6539095186d98ca52a0655098516235e67b)
(k 8 5 13 0x234be3ccdb0b22a3ce631b10d0e64a486cbcdb318590d12a4b4c71dab7318dbd45292f88823449911239b54f318d852ca452a373125e45bce1acb12985a3649c45d6d158690d22222e2adb1434b51112fa1c55b727115a484865e79a548ad251617c798932365e4b6866d53c2c0bf492229545836a444446936a354f1b98b5c93a061b498b6c29e632740e2220a3d652933141dc7ab5c8b94a943aa0a14ea5cf65288cc616ef2b64bc77ca54a7994b14409377d365b0515977877d6697291312354ef33d84a9eb532233106d48c548887ebd53ed78d84a5094a94421dea24e0a296f50b3cb6530909136c154f3f139888a307b252a3a6a9c1354f4b8495152e0b310ada1d5a1053d8ea9327a1d4da9153c55b629488cc449bbc988a5cc60a122147314ad3498a872d84898a4c96a462adb08698bcd971f)))
(br 165
(br 25
(k 7 5 10 0x36ccb11332d2677084b5ccb56893216ef10e49c4c57b2cef3122627ce204b38c34cb0316629ecee22ef13e6389f49c4ceea510e3c54e03fd3e76a714ecb8681dddb6529e4a45d72836a45daaf262ff1164b5292534735a7e2715)
(k 8 5 15 0x8fb6c770991227324e1623f436da9c5391149b2c848936587f08784b5d2a12a256aa4b511a184a5ea990828d299fc2c8a2ab9cc875381264953c2d1112643c4c829096bc7cd614caf0a7a9cef85a228f94d436266b2a2cb3bcc4126a77889d9caa732e1a26496d248d8489fdb635a9c498fecb8f89f0ea32c6d3ba44658ed2bcda931499689f94a1e2715088bbcfe1fd2a23e4bdde899ac2529157b2ceea50adbd63640d9677877046a9e62ff1292554eef25a768933687728522af8981daff9c86da9cef5447794eb794d344b60b310992462a5516e21b593d41133290e76fd31d4e44c9dbf4c73bcfe3e7b))
(br 35
(br 185
(k 7 5 12 0xd744c72c7c889137891347de66d2224463e15e7789a948f91f13d8e1473ba455e445330ed57a450f07048c1d5e3fa123b452a4d8e44e3f1521228c4993b11a439b622d71260561a5466d438a311aa09b451a66953fc7e624ec9884c9fd471f8a8730e68783b6c8384cddf075b8899d51553828f3b9483aca606775786d2343bc35153fb2c9da261970d1ae0ee3fceddf111df135289db5c76c4e2a8b)
(k 8 5 15 0x10577c847ac6c488917f836cb53d1e6fd436b23fc81ca5ea4e436ca6131f242255e647c7abbe531303fc7e1246c45b5c48b2e1a116d7030c8493459de26a526607f51c7c04d36a8e3f092120ff53c243faaf058fccc828a38bd0db61e71f0a78fc2435c79cbd4f0d9d8a1a767725e47e765f2668f9ec8fa1a7892f0a38fcecbe7f16e5788f9ed4e49c82c7cea04aa8e0b1f434fe6d658f518e8ba870d1ea86b2e3612622d0e5f0ee435ca12669339ec65a5a4b612869b6273111b396760ff1ba1829e77316b93b46c91212a18d74243fa8e7624636a78f88fbb41e5271b1fe29dca7b1ae245da8b89c5448832e42ef9488fc0ccb0732fb6c22ab73992d45439a947b63cec2798f1b4982987b186f73b1cd0f07))
(k 0 0 0 0x0))))))
(br 120
(br 65
(br 54
(br 150
(k 7 5 14 0x1122251a36c890eec507721c52b1489b8d0e5f0928e6d8d79dc546d8db5391577c5c658799ac49b5d2146c1c9489dca5ae0c553d41929bc4d9fde71314b3b84c53b779dd8a3bd2f1277f1ea79a34d70b0d7262f31e6893788589ef5978629d3370d7468cb25e4bcf3529dd174dd3cff1b)
(br 146
(k 7 5 11 0x239fc7fbd41af2f1af3b8a86bd2e263fe369312624d6ecb2128983fc4e968d88da4c1272f84b5dea21355212f32668da4c48add964b0fe1fc29b5c3f7a894c142f8ef504b2504eb471b641e76d7498a3add968d024c9f13a58f34d852cff2f3cd961da45d374f28ea6a621e67fa0bfe360fea51154dbb47783d93d8e4bc8aa0acb3fa4e7677)
(k 8 5 13 0x36d1b0ee3f89b126a50918389b07e9352d344ee0f4197c54488ef44d3618a83d343fced4d8c548d250a35c349d4899b685a1c85a0f05499051ac564d27f6583fa6f1514a82bbc468a52b4ee1a41e761a698aa53fc4e7641deb2122a556161433f91528e6b428a3964ef4f28e6b86ba962aef8984bd0a6b2931b10a5b51a18e933bcee0e1acd710b7794f3f883c6cee44cdb20f1ba39af4d7aca47a865d6d05568cb24c948691de76d7236f5ae8aa9e63bcff7b04d89a693a814a51859dd8b210d7779337fc4c7f9477795531446cecd22664b51dea2c6a53fcef170be96f07a7a5e7fc6e9b31)))
(br 131
(k 7 5 11 0x14f29112908e97988b6b93451cf64a6366592112f5bca449a370520a1273b97c56a61224c45f3a9bc3d8ce933bab49d92246c4ed2315a98d71128b22a8d9ecc73bbb46b876a1cd7279432772597925215de46d2513e21e161429f8d93c4a1ac338d67b0d624cf6ed4891316e26aa109e9392cec7b6389914af311b0f52cd8d2632c7b35ca451e363a6161eab72895b3d9d6428d)
(br 137
(br 118
(k 7 5 9 0x4fc9fbcc5794d31676a50ad3fa822868b13ba1b5e43152e679857d2e8e10e9328eafa081ec9f3f0912cabc50cee1655e9f9fe772511622d5e142225177b0ff4ba4816435adcff4f18222e2aaf9dca40fe91449252dc62bcd4a2bcf62245787f44a449fa426297794a968607f9fbce172d)
(k 8 5 15 0xc10ff3124272c2c2f912ff242989211474ccc5fe236c12af31396528507598879579374a494c242669b9fceb312f8a126679c8462835abcaa913dab43b8594980a3bbe975735a145be968da4cb786b24e530909a3fc19c9aa5b988509aa579c869a035d3653477a8f345c3d637290c75b94b3b07f3ce76294f345dcc7a91627cf552889295e651c94a962f4b2763fd2149d064a1ec8dade4eddf310ef988964c4fe8db044c68f0b24a908f54cbfe7a8d0d635d1209156ade2a2969d9ac4ee861bedad75284a4f6ad026cfe33935caa58b84ce625f14a8a87f33a86e58586f13e0f48b9344691726cfc453fa95e72d))
(k 8 5 13 0x2943cd4132c7ad35122354b250909dd0a728f5484914692556cc41439f89bad9ee4a2251b170f33d8650ca2447a45dde7b568cb26e799ec9d9fe2b5b717112609eb1b46c14978ee294f314a77268315fe7b5687b1fe4cd82d71fe3d5169dcdd1a36c999b73113546d0e2f0924218b211824b54b29778c51330ef44d5e5b477a84f41669aef29b17a38892434d79a34ad28e999470b7a3c5ddf2d98c2c98889295ca25f1b6b84c5165110a9935c988ef52b94fe35d8e3fc3965e35d413acc67a0fe7909b9fe62750f226e459d6625118e1ad227b5691b1ca294529cb7bb4835ed27f8dceddb15))))
(br 155
(br 138
(k 8 5 15 0x1fdae5c44f9dcbb2d0ee5391b19f3b498276896da4dae6d14e4887506b997093a9fd164bc7f1133b94f310fe41e624715e3f848a2e5ee92521d5b61d47f9db5d26ad1da31476d8d3e22c98a4c77cb44c62642d1ba49314a49f969de8e14e9101d5db4d14b298991d3127a2453197ba5ca314533b498cb49888b0ee7b48abc4a6ca239652534798931237714bdd29356822db69b2529e897cc5436da4c769b6458db53a15ae0913a83aa45134726244d314f4bae52a625291b29092386d1d662ad659bc4edae35c82a8c4f95a276d7349feda27cd71ae35c9da0a32d468b1cab6127926231c3f4f9ae1047f9a4898ff6b8d71fa467a2529eb5c9a4147f83d9752371020a8cca3aca55a08722dae69135b491394a45daa1)
(br 137
(k 7 5 12 0x5268e1466f27de70909b4fdda9ec846b8b2a941dd4a83a7c57cde9d8cb1a49f0dea30f6529fd174d7993128443b1452b94518225428722e7e4fc26d4b313fbce172d15a0f535d3184849cc4b35f2ba1ed2652a9e653f849ab41227b76a855e20e8b0d74599498916a14f8f535c51e067a8f51e61167b15ea57291e86225af4d21657d1627ca7bcc56d75430728e35ede52d5d72cc4df29)
(br 141
(k 6 5 9 0x14d1db212762a226d4a7f79c947ac2c32d9e36e9a305eb05033a44de059524cb48a2d9e09337ab4568ea1432d76a455e142851bc569429312796bb53f07)
(k 8 5 12 0x489fc2b4ee8b15a8d08d67867cf5227a845abaf30774ed26ad839644cc99d75e624d5b31085839352772d79849c1d5aa1029e7724c866f14e3babc14a6f57a2e0e2b4a499624c4a5228b839036bd347494315ac52244f8d767a8c32dd27f4581751646a44e99dcb6132719e3cd4e27c9acfc35dfe56881bfceb4d25e4bc94ab43fcb26bd36066f4d8694a4969bc29c53a5a6f4892d1334d9b4fef30933a8773dab5963bccf15f5b1de33d26244ad57cec24531252cf3ba664cd4e2529157b2c76a5a32de62b4ed1da871da4ed425d818f32d7290a14699f4799a2e0f252623cd2d6792d23606126ad0cf50ca4f31292534727cf39692940cf356a2c79848ab49695aa194b2e0f21))))
(br 55
(br 137
(br 148
(k 8 5 12 0x13d59ca0c9c12db3c2ddf431966ba7a29a651edeb470911468d659ea2b490b2cf527a79cb4d63cd3d51d2d50d3c42c42c8ba1b942fd1d5e1578587ad65174314245d1dde1cb2d1eb1b1167a9644f6166b25a51e2aa1a7e1c8a8a1c1d0e504f54f850c0c90a068b2ae1dcea40c59e9af52c95d455431b1591d444a469a98b2e8e0f6ac98552d0c52492d5d2707faba935d4687f1368756cc5ca22444a45af5f1da42853d22ed1313a8a7a1c9899522ad2190908598cf442bb4424f53fa351212d81b5c495da6b0c722d0a771ca9b52844a4456944a7bccf61df4729ef335cdb4b)
(k 8 5 11 0x5135ebf3d2825041fd1245944245ca63afc94ae88b9e8e5319473a845c854ba6cc45269a35e821167546c50d1652b5e420eae507545a36a5d1c23643abe8e0a5a5a4daf41928a32bcc508387752e868bafb5e5aed107afa9a9e83fa1e5a21d4d1233d22a3bc9c596be4854ba6cc68e048d2e9b2d72c2c1d469af93f1da1b49a2be539350a65d36421366d1ec8952ca5a84a1921a088928f3113644cfcfecb928a71dc769a4224cb288a726c57dda774fcd3250ca0ff4328852bb4c5348cb246968b062942a7af84da843ba2e7f0b1127686bbb64a1127720f4f18b3f45d065af3))
(br 131
(k 8 5 10 0x949ec4bd5b928a3cbe428b0f6089969c4286d7250cfa1ad692c8516f30246428b97821a9de6cb14d90896a241b6628d21c8b7992d08b49d5f5911a1174932e5f315693129329454ed2424feae2346b22e9259c6b4c5974d14757853b146b939590a7629a6632d48c2c4c53e2629f449261d46b91a35d5b29908a715a93368751b423a24ad15a55dda2247691277969c451cee2628b14ebf2524a3a692968674485798e9ea725a536620a167a34ad94b2d231b)
(k 8 5 12 0xf34a428eb6294c71b68d15aa3a1879a9c65d0c6d982d7a58f31df039094d122ad51c2b662e51433bec60974b6bb6e2b2f2064254b2068ad3e4a42482a9e45686db5392f25f430a1a2ef69693525f316dc245064b036b8a48a6b5e5b1525252c0ddf27052a7b4f49d318a8513cc369e6a71e6cb909ea32c48cf44b68f310a54fc67cf69e292772840dac5968a1b3e7a9198c849688d091a19ac1ad1b4f728a4c555956ca5df0b10b67a6225a8b151819fc5560a286534b928a325a25a8b92a44499ea7fa1856d5496bcc96c9c1234394c54488a1394ad11291a4bfca493d85872c2e2ae90fef55381fe2b2915a11d22ff12542d9e4be2ae93d48a8adaa92f72cc5960ea9ecc5251122251a4c444a6cdaf525214b2548a4224aff4a537031224c50a495319687fcc49aa534ba4c55af1b)))
(br 165
(br 137
(br 35
(k 6 5 10 0x9ecc4a69ca968439ac508a14388d729eca388d285228b94bbc3b4a54889172abc4688a9dcea21c52889153a6a95175f116ed3fdae262a714a770ff98b2de67f)
(k 8 5 13 0x1233d53435cfe50bb5092827294d28e35e82877689f07f3da1de72518a10f256b84fcfed79d83fa1c43a86e5858a713e62a962e0ed3f9eca579cb4286f231d3f1df47858ff1429f0ee35a1de7312621655a40dae50e9e16ea7778339266b4f85ba9c29522af09311a9135a7c658569ec823d42bd3ea5359fcca3bc76a44358874fa244f58ec1087489ed432909153435cfe50bb62a14135d1c1fd121167752bcc13f6b9fcaf9da8e5b48da0bb64a1e443b5c6bcec62850a462a29c489dc579adcb0b11317048bb5120ee9f52bce5a454af29b47142ff10e7f8ff07745994fe1123fd426b4fbce622b4d753c96885afa7c4f8a509689a094eef08d3591624c52a455e1acf30938aab4afb5cfe044a4e9a8d2b53e651de09143ab448bb62a12543bb53d60a865233))
(k 8 5 12 0x25b090c75083f8eadb53c5422c96a9ccb12da6d0c2251b17848a712298b2e2ae904d87553bfdaef518e424fe4f89133c4399f4f508a69eb1b0a18b9436dc549a9b63cc799fc1ee6b5b46c254e33c3fa76143298d8aed3c45b6e5f15087a3867a366a33c5259e91136539b496887369465e57481ab43066645a3653096b9051120da933b894a459e2b4f3091470ad48b965f1565c9453676245b614a56852cb448b94ad0fca6161172f045cbdae4b66235cf2db0ad9494798c2e2aef))
(br 35
(br 185
(k 8 5 11 0xfe76c4c3d5123ce12a514676c54252ef998a111aef0e250abd230721235c4a543478381da3f3bc1de62bf292bef389dec175121e6873485f33cea454f5182999e6424f3a1c943fcfe25a7f79c4cf29b08acc55a455aedb26651e26242f336925678798ea1d5228b0ef0e2cf99a4e0e0ffa3c4c29b473965f438ab2c65877adc659fc528eb211db158992d1d443ab43a916ed8383b60e870cb84b3c262cb8484dd34486635f899fde6079cc4ef45c4c83845c1cbe89c55af3b)
(k 8 5 14 0x14281d241ca872a8e53488a8f68750c947a8ff1e6cf1fe1e669424f53f9e64b431e6998f33d49b8d88ac6c1da898d9151b70996c9686a71432064d860b6e87330ff278481168797cee2ad713133e660d79db3e068b92f8abbc849093bc7fa0a8da13256790542662cb06d242ad4693b488cb0679cd2235d8f3b0ed32d231b498244ef39ced0e21ca9d34a48f396c951522aef12f4a55aa39e66bc85170710345d1a578819db3b4383fa3465bfd260fe8d0aa98bfced45876a843ba128d4887b09ba1b0476c548bcb425a1fca5a6a36872925a10e1fe93a69651b31728234b2234fe295da19dfe8b6b853663211368ba764ec52c8452cb4ee11731659fde713))
(br 137
(k 7 5 11 0x1ea3fd4f3310e24c4c5fea799c2c4cd4ecb094a2444bcd3f1b053252cb56877798c50e534cc4539964f4e54dcfe660be4da7e364f11b90922af1fe5b8ed4f94a27c13ccaa5142894892d2dc27de7312628a944a590a2c4cdfe4593115b2d85849ab4449ac94a2e1209372cb50a27c1de7e8b798f50ad85c2445bcc568693a5ca304609a5e69b3c92d1ac949162b6170914e45bcd1a7f)
(k 8 5 13 0x771ca713d4278770d2e52b4ff2512d4283f95b1592d3c7f876a4279c959e17c2f8f31d59f25a7a84554c1999361fc46a25436d844a34f585a9c678db1b6458f229d1b330772e92629db72f12fad88dbf93398c9e1224a48411769bec965f3b8ab5c9884db3cad998af28252a2e064c4ad14a56ca61625a21e630b15adb8b86b25e52a630b8abbc5b848ca51b1e7094490b42490bbc499039083ba455f256790542c829473ce168d98b2c8184b4d27313e63c567624f2d12296a1c4c6420a73293d222355a93858f30ee0e6cf9da4d96196911224a6421228d122ed9aa7e360cb949152ecb4ad196a10aa40d1b4c64a05533b3d968d0ea246aa569ae9387522aa198c851707)))))))
(br 130
(br 65
(br 131
(k 8 5 11 0x5bb2c3b91a4a58e2b52d88cec284593083aa148b468670ce8d0ce85498574b24851b5522aacab4df0b24a888a1446b611b2526236c56760db3724b590af9d92199a4e162847e8fd50a7c1433737ab636e10309443b9b61665889a78cb2b41ce16659b44590b9fcb6b2f31265096e4849da9b69444fd0de1fa48d063604293ef67590a36aa4c4186521a6429683083d184d3211b6b224296cfc458a19fd4cb1d0e626f5692d13139898a36ab2111598bf53edb)
(k 8 5 12 0x13e3f8da8904d8ee6da88369fd7196cc42bb55089659fd1a1fe46cf7215683fa4c4c4decb14d9887334d3c34cfc888ff5386592d1137ab4dadb1122b44251b3b9b42b4f632c7725b1b36d64de46c4851aa1112cb7fbcc4b48946921242db24294a626daabd4609418885bca57216e1268557dec226232d98857cdc894893726e26e7f330ca46b0446a24fe27e449fc0db2106d909466227f2d13796a251bac9bc658cb90bfde70d2622b62a1fcb497cb727e4a5824f6c63048972c467613d4da633b1ea9888929a3950b519dadc928c14b6963067611b6398b6e2e18b211ca893042455a70c549e84be9a6daacc61609b65c2c4c536285319495524a13755989b4469ee429324a448c724285216a19f96d143596091710a63a545790ac198ade66ef))
(br 55
(br 121
(k 8 5 13 0x9bc8498cb41d6422523b9c6061219fcdd312534f96a6c988a88fe8b08ba8cc66e979374c652cb11b968f633ca33687f206147039b9ec3688b045cde16c596b3cd233ca310b44cb41165aad5085510b629b426d4f1ec36a24ef2d12798a854e22c4bc7512198a3442e128936a9c48551212899788d40c67a2e6e7f65c944fd2213f29a444f3b92f089235426324e735392f10f0b35844d64f623498855979b596125524ee194092a1a4dac526d66b96a446784c65a7732ed32145c1cc0848cb68228e521232dbe860a9c1dd8228e7e9b938a714da8a249b890ae682c17f844cb42254e7b0c12a296a254f1b0fe4fcf6609129b1124db2eb22fb510a308d909475153834aa6a490c60a8cd60d631a7ea34dd6c1cc484e75353b2e631f)
(br 114
(k 7 5 10 0x2b6eb151824a6928ac0ca48911228d091678d75994c2c609118d840c91939418d974819d536286236a39bb3d3165c3428c3fb8426d12504ff129b1d2cf69181856cf5412824a572c10a74885ba451156c56371f)
(br 86
(k 8 5 11 0xeecf29c67c6c13730d34f61de371f03d1b64a27e59061489ae42243378dc1c4852d3d831443a9cd33f03aa9d2642d7106749a6d0f3136836cfc9fa4e55e632d087ab8a748c545667e98931a8d563e21c1968b252931e89f142870d293b1c84398671d42fa1d266d0a735a460edb129858709ee3e2453f19f0315732d9e23f5932cf624c8fa44db431b6136cf1263b9b523639088d41c9498b0b11f30b8483c9e5a1232909190d8c8f893b1c9e2aef)
(k 7 5 10 0x10a7b06b4960f0b2424f616ef08d3587f4481d6434d26cda23449a3e6d77862d344fd313abf60edb0da25e6b1431b8384ad348acf41b4ee4dc6e3e6d84299e26e2b3d2424564efd77d8c53937284a70ce51bbe4e224306867f25a3051b5728c98850b048946d563e14d90a3493bf442a9a57d17438391f126509fa3f51faa94c3f4b23f54211a7ec1eaaa708946890c7c4b3b936454a09fb07b8b86369f))))
(br 70
(br 155
(k 8 5 13 0x48a1c0cedb48a7c6d8db4f97c45a16103569ec9363861224284c244dac72c4448b6d0e1422fa2c224f24c448c84eadb4fbbccb21627db63182b4d22b546db4389314683c6ccb1fe2153edb33833a4ce51b6445ca79c7c3ce4a36a42ff3da9c29c83a3e77a4cff48865bbc8dd5453bce4242c8586d2ea9c48a7cce44479a9c6787b77a4d8e0ff67bcc67a0e91459dc46c226b23d6364b13b215ca799ed4e2441dd9e8b1112b32156911729edde242cf0d244662e519e4848b7fbcd967f)
(k 8 5 12 0x9342c84b6c799b6891160bf0b18f1b499e629c908a742a7db707116242939d842c85b625263c855a45dcaef11709367c35ca3fde6cb19e8392177898c7d0723e1860e5d23e50d3390bbcac851a5b1f9886983b6d5a07fbbb2cef1126087b2dc5bcee631f728a319e3fc846587f98916ff79883cec1471f6d8b709190a2c488ea878399ead16e8f88b43b943f88b439fef3b991c2b5114393e2627ea1dca3b8f30da36cf33fa24799fe36ce58f9433fc72c7c3963f4d239ed4e23f49182448899489f15a7b13e4b8fd649883694c6b9486b285498b8394a1239ec6b8fadcb1889a491f98b6c112db4f9cb1177872a247988972cc449b3d974b))
(br 80
(k 8 5 13 0xd6cf41cdb2363f5de4f498bf5b69f25a839076d8c709b49b3c1369334c55dead01dd3725116cb678c14f93f243257fbcc8691f1df077e8438f70720e77b3c32d9e4c5b72111f6d8ef678db83cb51511647d0e21c659b7211166dcb60e21d9e22e2b7356843c7c4d90ecf21a4d916ff7991c969b64b55a36cad1b65ba563e1b69f11b4f9fef3538f36593322a4c53efd04450f2d6786916e918aab5df4b1b622446d129f24a32c771fb3c50d9f6b7989b122db9e93f1129f08d9ee42cf24248516ff8687506dc7e6236e53751221845d19e439a436e6275bac846d833d366917445994ee41cf20f2a30af308ba910f3838916791cf72d13688a1693c555b37)
(k 8 5 12 0xc1182690ba9332cf503a99f2199a76455ca31c45c855aef0aca2d5a0fda083ba4cf590964569fa6b4fc1c45890a2d6e20f216d91504da1cba22515a4c7dca24a9b22c29ea1a6e4aff798994ec8aa2c9d834a1e0edb1159391545a76277418fb948389b21e3ef3b991c174774f8f3659ea18b2d4548ac448b9117eb943b8fd35a7dde5249f9321fcc74d86da6d0ead0b98a8c1136873f5ca478fd2c445ca33de64cc8a93b27f498fb947287f798db3949fbce3f2d2e90914632ccf4dd640ef4d92bfcda0d27f0cb90a5a13f3dc7c975929a47e42ff13ba4b94a48117433dc86b24f445c5622ef08b8a89b4f890a2a7543b6d5b37)))))
(br 155
(br 138
(k 7 5 11 0x1af430d7a196d9493421e0631c21e076d34ab44198e09ad0d16d72b62219ec720885996a70ba1dc7b67ab522e9126428c726d3e0dec741a7a29c9789ba3a444c4a713137a4e164fd5d4db5c42d0e518a726c7b4883ab5c91122af31cf4bae10a4a2c43ab445833a6ceb21348a091667823a2d0e10f410d2a0d0cf65d2524a61a8513e50421ca53626c4ed0f070a6af3d9d522ed)
(br 134
(k 8 5 11 0x13e9b282446528310794bd44fcf619f1b4f88508522eb2cfa3c842529d9ee0e90a44998f621c8b31d0642c3a911439ee7e09f44875418c727d1b1b13b246aa8b276486227b8391b0aa771ec9f0aa7567ba429c838d93612d48c2c9b9f88b26d3b085b1cdf2d988c709131b2c4fa2e0e13137ca44289f28cee41c6c44a6d822367732c37a6c1ff311fe693b82d6ff909a4de8b6784d6b35b26c7f85d34a6610a6f51a9c32d161a48551b3cf6f3)
(k 8 5 12 0x13d2444fe061334589151845b5e7acf85c944189398857d1c63a7e0e2172d0ff89841cb6173f028d132d85cc49088b4189f63c1d1af526620e42c1ed1b48c1c7b511e72d928910dba8c1c378ad57856abc41a7d1613733608999ed9f1394879c0c27c3d9d4f36089f1267b26c8dabd9f1390bb42264a0c2dbb6846ccdda1b73d08399bb6ea116d72ab3d07b226cf495db5918241d1af5908a3085cfdea28d5b384cf8dcf67235c43bbc99d6499946e10e9438d7709135648995ae13dcfc27683aa92131eb30709b26837b5c8da7d120cb0b18f3b7781ecc2872761850ec56dcc4998794382fd5c0fe667918a909bdae26c4cdc2794fb3e5b11)))
(br 65
(k 8 5 13 0x21b1709b8989b99c444a93b7e88d2149f0b0673486706f28a158a45cf3544c216e77ccc7487ed2e7279c4c15c749850e4f9f9ec1bd0b1297a922ed2170d428979e70d13f110ce2691b2b6b72ab1d1a890e18595a3b4229ed220d61be36452b58f1525e1fb31242a785846ab31b4bd0b037c2d16d7222565da7adc4c64cc4f9ac3991a4346b1ccde3b66b0b13f39b6d0e2171323686a26912166d93376a1b591da35e1613ed78d8616dbd652244931228d048a35da27f337a9d288cd4749da16e6b46898cce2285094d54d6c79d89f10a2693f51e62a79bc90ba49292548bb5e707)
(br 55
(k 8 5 14 0x29c42d4ee12224a6264c51123616ef0ef0a757b84ba1c30b32e8e43515384f629c651157090e38430bbe165d44844c6c81cbc76c2c6d92f4fc8985a1c255db292361de8b0edacc2d0f478390b3a48d883c6e8eed67a44638914d9297a8f59c845c1db62275f222e14c43b6f31514176848bb653078da7c83890a2c8733c9099e31d0e697788711143cbdd2445c2ad2168888dbd48d91b31d13119886110e9126c9492910a639229f26c8b1b0e1898429132eb858e3b5230b8a8932531b2524994343b6c859da46d2f2422634385d7cc61232f12b4344d0e10eed3d6528b83822e4b0b1d21371b76a4489a163b49b8dc859ed720624a9176853c2c4394ec7869313d8a0c8426c3c8d6a389bb48d89b136a3899970d6794112548bb497887a38cb9f88ba789fa8f0b98c360ef3)
(br 165
(k 7 5 11 0x10d4444458b251da868ef10e913cdfb3f10e3b499c450d4f9337783b53ec50f8ed434778674db1e7e4344ccef4fc46628925e21476a1d3e5690b1a443984859ddae1d2ad1d23bca770974ed4888511f4f9aea4a258f1512f1de6b8ef2444989143b5cbae18a848c54216521e66b43a671376877a7d3309f2b62677b1e22cf)
(k 8 5 13 0xad35c88a3e6ba1c8fa243c826c92d71169143c54488db18e7aced26244f33d5160be47db6d72b41545d45a450f0706731cf20d751a6d0ecf09b858b7468b74385ba7d0a3b48b0b74fa14569ae6397e2a24c6d996539cc3bd167703bc4e6a8705b9ad8e1b69f428d70d69f458b743944568936b9310e6d77e827cd68d6397e0e0ba76a4451bccd71ae5f2162171544daeef11320ec73591609176c1c45c4e369f44886ca486bcc41d138aa1a4351b35115485d20899de42f38697422b2f7492186a4c838918a8f326e2649479c4e36ed67879bf50d1de26e363b443974819de7b4885f47cef5684d50e8b6bc54568c73d4909eb29498d74587b0ba3da2c45b5c94a6aad43c1c26b217991b838122872eb862a2b4f3868f30918aa6c1de2626d231b76b3c8f5f)))))))))))
(br 118
(br 141
(br 65
(br 122
(br 135
(k 8 5 13 0x4f94f3910d909f61fe63a7850c8e8b02d18d12a50aa8d29e11b4f9cbfc46846cd626a7599354945288d25a4351b3b1c94f3983adc436262768b6b9f622c3499c1fcc73a93c57a72ff26a96846c86bf855989da4a2ccffa1b5e4613526a8d2794f5108d15c9e2350d53ce60e850822cc29db28524311829c2278a510a3ca855e28ec7a34a99539a92d14f399dc1d8e7b1352aa28c367213c2795c50924828893187da7cea3eb1e42c1)
(br 144
(k 6 5 10 0x13d29c748a5142e957cdc13ee94441d55ec19b89e91b130f73709aabe26c17395d91d1c57c86cddce5bd4f166e111b0d7dce497a6e7f824b85f6d7)
(br 99
(k 7 5 10 0x4344b496abf3b9c9552fe2cebf3594c1c9c87b35d2a1675342c547f8216728912621673154466ee718241cb308559ca5924a44f9f48daac1451e7a4165a1d43ada464aa6b8c55119c84faa29cc1c2bd2b15948b315e2dc851d2894fc1e6afb)
(k 8 5 14 0xe90ce4e54eb712639833d4c9da5a6da9c27b04539ecdf4f14a4b44a8de88ce492304b71264a926a60ea930c73786abc193395bbfc535ae14f4f20aa6c349e53442cdc3a65a9289329c95949255f7b135aa8fb07524d66e1a8a2214a891f664a1652164c15c8c919260accae44c45672a3bec235663fc46a9e0a11315252b97dd3c276a3cde2a28e9a925f6e90ea444e7414dac1b49fc7f84b52324cbc94bfdae26ee715394b2464ce473a0ac114254dfe18489a1a91a4c215264112342ac4927b5784154a3fd0559a141d29373b04fe13991929528893fa14c14fccc2165241c94c8c1f56e44dd32d508236730d092284eb3509f2be0f297d8710ee41ce32916e1531f54b5142a7e0ad9))))
(br 82
(br 87
(k 8 5 12 0x114788596cc9c3c48c96978c868e24b2187c4c4f44fc3c48ab73990bec1f63b0b26d2085958820f05368ea93279ec3a84f22a6926e9c9b526c10591f877258493181bc319fc4989ef148d8c1fe32063869fde347bd8b39d21d56648ebe4465319137246c7059993726e24c4f78a4486a264949dc35e256d232274d8cd1c3ed25a0923536333990888911599297dd043f8fb26c647d8fa39cb5050b3466be9d9374860b0d494898fb2ccff39cf61e85)
(br 63
(k 8 5 12 0x15c9da4ac10ea73ba4389723ccf110b1910a215e22e6230d3bd3ca18b9879d24148548448c669e53ce929e5cc662217241521a7c965ab322222cce435e2445d249487c445992579cb496a4a8691943c934b42b5c3cd36304712161e042ca566464f190c95b2114ae9ca79d3e22243412420932187cec7f90d72d345363212424c3e427573859c3c18cfa57d66a5a14215832764524bce5b132da609111c57204d17d0ab33992d29e93414908898898c31a7c5fd0a44494cb626b324bec36511248913891115c88c55d2223412e24bd4739d11222b3bdc5487d2d0a43ce720a1bc28a6e828ac458337)
(k 8 5 12 0x1cc4f10f42a2c29a673ee5e0e990c4dfe770ee15d362222ba6ce248429b3d8cbfc42d079d9114ed4b37c3d16091a6a1489bcc97a1f1121e4a54d7fb64ced704b48cd4c92a5adba78fe1e7f8db1bc4b56611c4a6a63f6dc3e0e25b073fc839bd1643c928bf4f0d9a78be4b5e62254f87c4c43e2273becceb7085278f390827c4e1e41489882d9ce24f4847dc3e2209f2525282cf46b8464ead72787d9d4e74b2ddb29f)))
(br 131
(br 150
(k 7 5 10 0x7b29f0f0a1878b71ecb1578b74fcd4488fa2464a3a463c94aa15492c3e0a8d15e3d88792917c5c9f75da7b1c2f8c61a4fb63abd6e950da325fa2358e1aec709e24b3963d9c6397e9e1f6c7142c9163475787ea4c63a253e18e53a361e85)
(br 108
(k 7 5 10 0x21f0d24e1c47d37c642ceda0fa4f3d89f22ce3290235f73986a14216522147b8ca54789722e4389195cca6664667215ef19d90f1c47b13b78a1e8586c9446a8249c39af6b92347e9f56e4cc6f24aa6929a9d3c5369e87cecf622c4f93c4893e7d38850adc3b9129f28246c3d0b05)
(k 8 5 12 0x1554cd0d12a0adaa954ea56493d060b190879d61b39246a39390eb4186c941dea229b7744ce1a18c91e34d155acc14565fae1a98649d51912587b868f351422459258450d5438b6c735388521a1826daac14214dac9093828a09a485648ad8e192a7129649b6539cc254714988d428931826982b1c6d846b258e5fa7848cdc8a8499d682284509f4f62855a49d0ac92524a494ab43da46c622d672bb4f0eea9d06ab05112f15789c8af2847194856ca52b55042c3522304712ba38d3e53050fd508a13e87b4a8ad1428520a5871e451c6a6284714dcc20c73dde53746cd61f3b)))
(br 138
(k 8 5 12 0x27289a5454d277da267d26e899c2e907d27874b84599f4fe49ca6967132322ce27710b38c9197d87f2be27531b635c9e226b33fded221f6416a74f63a140ff47505f615aaf2be7f9b9471f43948b3488b3e895214691827d2b9fca386da99473a4448fe8531a4626e726e2524e529a9d3df7110fe2deaf139869d35f5384293964c369e25e4369e856b8af1163c55e9112a3b9167f1d2888aec3682c79b864d3c8b08978abc2b85c5374f789fe273b)
(br 96
(k 7 5 12 0x8510b0513713d9793c36c9e0b111053f8e510b0510f82b1e9e5452110a3693c9c8631424fa7c3d4e20a87a42af1e2234c67f242214932360ac79bcec90a4673ba472810a7fa183690a93a0a42e72429b937142ada7c460afb0fd10a2855e29c9f3b8785091b0f0fa4690f50ca5ce1cf0f053b9e52889fdcb1309f2a8a121442d04d24dc5389e4a49363d3c3f6aa0d29b789fc639422a81cceaa134abe7725)
(br 89
(k 8 5 13 0xe90e13092609e87c343ec644997c4d5fe553a89305523a444134ab41d420a4cbe284c620a2452178d352334a1422c3da443d87145b94fa0d25c8e9499fc579ec22e1e6dadcea24c2443d99e9e0eb196b87b1a58e1a54f0f02c9a52231c3498f4f499fd0ad902f926c71fa8c95b92882bf4a09e63ce0b25a792589add1a2347b155050f634b94fa14d579ec459a58a232af0fe29c55349cc82a329e90f21e5592b1c535fa39436a34468898295479a0a699291913da0c15f74f0453f87f5b83f98c4993c5b88baf97c931342cb415d160e62fadd1a0fa7dbf55a0b739a343ce821cd1a7d72834a2d8a0f67d16229d1a0fee5499a50b11)
(k 8 5 11 0x54c5f1ce86cbc73bfc4f0959b8bb8618ca6cbe53ce71379dc365e12ad9495fec718e928693a89ca147586827a4cc50c33748abcaf848a166e12ab722279122e589857c4c1b3253aae5e250479c8448b6479cb45c92258c360a31458a140ccaa8d05f869f63b9cc4f9137089f6c878d1d6e39dd28b028a15cec7091a684f98e5b954ea444fb70abeb6891fa6b86cc14c57f83ab5cbe39c284ee62a9cf60af8295a505fb270fd2b464a6e09a852b66a4957b85f61b23e9d53b26ae17490f27c508af9da9c9dcdc3861e7f8ff74b5e4b23)))))))
(br 70
(br 83
(k 7 5 12 0x551e628cb9259b436946f10fe0f3429fc1fd6eb912617c9791cf6c7a5877042cbeb22fb1c639723c4f67f9b8b906d639ee1eb328640c9aa3f1956828525a0c66c621a8c943a7b1eaa3c486b1d92206155eb0d217199c8c70ad192c79d8158c6c7af9bc318d9299929f9b8b918c3d47aa7cce19c63378ec2a8d97898e7b87c1c3fc7fd7d8e4a4b18385094497b5c2735f6cbfe3243cff4ee4a2735b2e5eb23)
(br 89
(k 8 5 12 0x3fd4787bd491a4c3a87ac3cfa1ea755c89486d7ac3c43e53130f587887ca626473d84708992c3ce6b70857e8852ae4293d9e4b46114723f333d4ea85638690d27512544cb6bec765c93c898ad21486cf4987308587b3d165f1ca569721fa8b6b92323e568c6fb07e19f3748e4a1d4be7b639dc7fa264d53744c48c950a49472c4c2f8f7378181ae5f42c4ca0c965a08581bec44632ad35c9a91faf8a51d24d1822949a35d1f4297c562246797cf73708e17c6da5890c7d2d9b831a147717c2fcb63325638f540c771ea43cfb20a14244d71c2ad21a8191e9617c42cb429890b6c9b1f3d61f250ea23ec107ee9072904be851582fa1481d1cf7373989c9f67511f39c3c415258fb05727f)
(br 59
(k 7 5 10 0xb2e942c608489cdf60cf4325acf83ce43fa4291899cdd9e2460ead39444de6364f61056ca16b69188567842885378d92466ecf83a2c9183650a41d23378687a86cc1e6e7dc34ce21a3ce260d99bdfcce3b788fd1faad1827f1ea675c8853d485d2c7a8cf6bc8c4d60f371ea908909224dad94b9bbece69f)
(br 107
(k 7 5 10 0x5c98c2e4a5224c6c70fb679fc215b23646cc8c7e87ac8d0a8f97e0e0f33eb6485679cc284f5338c75299e1c25f252a50be18c5f4fc1df624a97b1c2f99e33d3e7391a8c4a9722331f04a8edeb0f838e528c851e642cdd9e8b)
(k 8 5 15 0x13f330ea67cd44991643d3f2921e3256e1d53e1ca9327d9f0d0ff5b8fe25ae50faa5a988b15a64adc1d5269f1dbc44d48951856632731ea919359ba267d21e78a247eae53e10a819ec9da069321e9ba2c2145699c76c71534987b37adc94a7226ee924aa090f9a8a13666e53ab9395045cc3e3e0d33522487a843eae65a4a52547dc289874cb431e6a31e6e2161f510e91f8c744973397aa7cbf0706f1827f5c87f518c133c28d130708596bc46099e364c10facf9b9cc4a52d1d60a7aae53e2548907f0c937b1d2aa307512a4f37833d5a3aa54e61229bab46cce57293238b90fd509ec448fe12b0f3258ea31ca39546242f1a982ea54649cb0339972931467882963e4d2423a4c2d91d2f53988fa5b0720ef56386726e10ad99198273508879b3350f19aa8c154c620ee97ab1d1211163b04fd5ca7cbefb)))))
(br 80
(br 74
(k 7 5 11 0x2bc4595e2bc777d87f91fa99cc2e8639b90d4e910a73ecf63ec3da9d463d50ac908545946d715e07fc94da910f53db254e21ea36bc8c28d4e1ed226b851b2443d16d72b81ed9248a9c87946d739c1c498459dd227989b874c84104ae8537a2daecf)
(br 66
(br 83
(k 7 5 9 0x26e7b1bc3da461139e9ed670f1b29f16641c9f1e67b789070b3879ec5d39d646c88aa42756b9070ea4f4a3214461ef504f398671cd3e0892cc766708921e279b476733a85d12536c8c7ec5483b6cde91)
(br 79
(k 8 5 11 0x1eb23247191827e8a0c8c9eb06424f5b2fb1823386cbee0e4351f4d8cf1f7110fb48c55ae3ed232b2cf10791ccc33cfa41d337092490923998f5297599a8fb9e8accd682d92fd6c48ece3b8af43e3e22b4b12267c8dae48c8792248c771c2cfa3891c2e825383c947092d1f72148a0e4cc484c70f608c93f4a58af4a512918a8490d73145b2167c4c19df619d363c5b222c923d448c16461b2fb1b2505f649db6531de0e15f210c70f6084346c922574d90c3ea2d9e33c67db5130ee2ae672bd121dcab99d3686a462b37)
(k 8 5 12 0x2b41744152341cbf0f44887ab6244e78ac4caeaf21e1464910c28c4f8795e262cd031667089b22caf0f928770ee1dd121dcaeaf0b387a2e6ecf1136490559adc299037d8ad90f92bd56636c67c9427c4c709fa5f1b2739f6b70f53984f1f65f5b99eb33d870848c9e7ba3abcee23e770ee35c6b98caecf1ea48c449eaff6b99d367503249181cdd0f19248c1c87913568f51f7076497c224569ee8e77578f30ee6d95ccf5184566f13324384a2799dc708fd8a8f543e0e4dc2d67b5d166f)))
(br 58
(k 8 5 12 0x1154fc4c3f4572e99c43cf63689b27c4d9b4862dc9aa42e921ee11d28a9f4ce43c5992587abc7aa9ce689266368569a4f52783f49e692669f7f8909a5e213e12160a7e86a73ece6930f1436aa2967dacc44d9e19d662cca782bcc6d8f707ba82ce26232671cd4eb78a91916386cd427c9a44c4fcdcae4dc086571ee6f3570c55d226c4982be833559a4313282908731dd66a77e8a7087150e6b306d1cd4e3f6463a5038a89367893598ec9191513e5d33a6c87899c3e7a27a532467757819c8e5d0ee4f679ee4a91)
(k 8 5 11 0x7eadc51b3c4546a0d6aa772b28b1372b8af33e4a0c23b0e65d3f60a20a5d8aa44678a336836a9ce619c35e0e6797516244894f8c92b489105579216783b90367c94da913db1415d361ec8cb3c33cae9b226ea1667b1279b8670f65789b3c3a4860baaf3d8b751a2474a6e5a10d67bcc67ab42cc43e6f074597e0a27c73a2c2429f749822768b2fcdc5b8e1339074f993137a874cdc4d5665066f132a21a65217c89ca4ae44c28e269b67ab451937458cf37b5c4dd1626ee9489137ea7e2a7d))))
(br 100
(k 8 5 15 0x911fc6ba2c4582fa9a8583a7c0ae0df07899ed5e3ec7d9579a889d343ed132f9c335a091f48c1d3e35d167d15783a2a22a532264edae18e7b8f97d4628d1535d1641c8a89f83cdc83a2b1349ab415f133d86613c40ceac730a1ca7b9b9fce210aaf0f523959578f519d0a07533c3c1d47893e1e13d5e333ec4c7e8d71450a5f04f898756b8fe714585721a214411fb1c33a3e4d442bd40d285af97d5f130ac9c27f5695f2441a55e4158f5942cdd26b315a0be166b70a2ad279a49c98ef53a82cce6c51fa2e88f8ed667548a9c28d6e485134644d672f5538d71ce7aa9e460fe519eaa715a51b5c3f851cff397abee2a47c8f97c0f65787847d8e7b2f91f37a8c43d8a1be3ea71f631cfb8f8c737a4e0e95)
(br 60
(br 125
(k 7 5 10 0xb725e728ce631ec6b9e256a14389ae4155a1ec7297d6e15a9192c568ea7357a54678cf96a0609ecf1ea34a067f5c8851b44155a9190f679a43f4da7563a6c2e4ea1fc3fbc5ca9311f1d47a91f20b1cf14d87a92167d44ee146728c71d2f53aa2444935678f591a14be9f)
(br 135
(k 7 5 12 0x27c5193ecf04a90a3b10acf5191f1132b9f43d4c689a253e2c444e5a41677370711c2854fbd5160cea329c1c4a889a25620429be5b3b0d242b3d16d720e2cf2506f6386f56c1d4635cf515b074a8579d40eac73da1492c8c42a4a2bde23d6730744a9c35c9fa192d3d437b5e4a4d485494446ce0d2851ed8f1f18e31d0af5608b93fc88cdc88b5c5cc4d9e9b)
(k 8 5 13 0x26ee5116ad24a11359243259ba7c2bc37c7d2a2bd1647c5566a7d1ea56912504c723ea342d6c47cad2aa7d1d9dd3f0723e222a88fdaa9a52a2428fa547f972897991123f1972896c940ed07a1a225912712160d666f1f4fa9c499439287f27e3e7a875222ad5c91110aaac942426960c7c2147d9ba3e9f63a6c51885498a324c28e2b2d4d8692425ca249327c57c6fa79fe2b4799a456ae4fe4fa6e4a116ad02fcb5469f83840d3b4d90745516ad25a4ee4af31193fb94454fa9f899150ee9b05f34a8c4593e3ccd242cb44bccf459373b6bbc4748c718e455eae94d8c550c455ea5c87f1fe7ac854e759c8a71193a6264563e9509bc56268b1e2678752e4fe1058e9b568499dc3062615a49c4cae305727f07f33e26455138fa8dcae7)))
(br 55
(br 125
(k 8 5 13 0x1d4cf2067f19e368a54fae4308af13e777488287767abd5a1b52909b369d4cf2962628c67b9d721f48385bc1e0a7b09ecf146a538a44244a326cb91054f85cca448b3e721fc94bc5ca71528709ec5ca6ecf12948dca1fd2333cabc1e0a71568608e24313938ae4278e6ad13e2e4fe9b3aa4c27c67ce4c113eb73e89307ae90beb7528f524c49b041eba4ea1cc399f46d58878a2a5560a729f43a5b249936579d4ba8915e1ca5f519291fd3e126c133c3ad6c67c4c499054fcdcd75683b4e50f44c9315e4147a9d4e19b9158980eac7accdd132ea7c43d5e4989bc3c1d55ec74f97cd74483aa443aa7c21962a33ba141d4ad0ea7aa4ea62b45f15a758183fa4cb7122a35c84a59e0becf428857a92c2b50f3dadc4a48656a8d8e95)
(br 120
(br 107
(k 6 5 11 0x8b0ea365161b2754489b07f4d9c54af3116ad10f36d2229d0744c53cdd3d14189cb44366ad94f887cec2266ad9458891b644e6e435b29f0896ca2e9685)
(k 8 5 12 0x7767cecc12b46794119f595c8e5294ad73d0c2e4fe3b83acde066cd3c1d43a9c5b21c47d5193721e9bb9d5b1929a2067f9b849ae4cfa18751723a922ad2c94f364a7890cdd9f3b86c944889317cea42881d04456bf37048ab55e96d0c1b2935c86d489664a0f648ab4449d451869488513964eaca161aa70a727d122b52615c6cc34879414fa243b887a255e214751654e9110a1b30d4f89156a4c7615e3890d929dc29d0a44c3c48926ad3d88921442ab4154754895a7745c1c15f073a8a5878717285b9d443d1639472a44f6ad045cec8992d9cb21dcf3394a09227290a89045d1e6e5067715077504ea818579dc3b8f34d9b676a58683da4418d5e9f0f6a32770f25a4b62ae504ed36a5a6bccfb13))
(br 115
(k 7 5 12 0xb910c7289db9716246b68b1159d916a30e5498d943c87ab51628c45d1c2451650d46e53bc4c2b5165c8ad19ee91b233d73752087f045b3d221ea8b0715299e7f3aba43f85145ab4459131c54a44c67ba445c7d2aa32b90f0cee9089a3e914a8775ca8cda9b0e6434db428c18790d091baa55ca45436e3e2be332912a1474d429443f9828ac155a11249ae42bc9b18293b48c187bd457873214e936a44eaa7)
(br 77
(k 7 5 11 0x97a6e5926a9199f43075a1bf44dcaf1107b4a8ea1ec752c8cf4dcfad929a5466e305232bf3b4b6860ee306763a94a57252b92cc945c9165393ef512611737799b23d4d98792228c55222ad15a755c90f1dd25072ad90f92d3c528ad458cf0f6713fcdcae0ce3b36c345182e95a8b4f85293f0f13f370c23f64a711125290336a544494a28cc1afae4ff1f)
(k 8 5 11 0x26e4deaaad127428c110b2557891224b890c969f12a5190d12d42abd1617247eb7414f89321e85157a8b84accdc2148f90e533b5683dabc4a9470f10d498672bd124350a26e49cae87a14948d9a0a1e893ea7ca6085a19298fab44a93b9b946146c7389350e329568af4fd54ef0707a99c731b647cda910fd8f8c13f6aa3f5ca933a87e9d447e0e915689bc94399118cd0c3d70a81848b9457c6da6bcdff1f4a88aa7d03206ff089af89136891305ca4849a9470787c350aa7)))))
(k 8 5 12 0x3952a7f07f3884956a4c428e54a95a8b24e1ea714586ca141c5fe93172a37295922ca35683650a3048f8ff4d49894c7d46e514d7291651ab6267715a2bc72a8d1217c8515e1c4b9939d438b9451ab5264a43bab4519412e4fee54abec3d95a87851a1442b945c9ea754987b43c7a8e675448879ec8fa32879a4f50feff4aa9c629f68683b8c94145489c85d215f63a148b1b21c54a22ac71fc6d7a90d1542ac650a759c8cf23e0f7292a8a1a731942b1d5a33c3183d52a7b2466763d0c63c7e1e9b)))))))
(br 125
(br 99
(br 65
(k 8 5 13 0x42a869d93b9089da732160c342bc7b9d8f54ec9f608288f73b74c54608c1b684aa24f64ee2a54c46962779ec4fdea4ee2b439094396c449690a5698214b579eb1522aad252c19c89fcb5fa11a1ea7b25b154aa1c8a92b29888ad3047e9298889b4a58252e2a7b12d2462ab79dc3c27dea88aa24442893ef58a8952b29f0854fd7e6e58c17d3f539f891122b79d9150e26c911a9cfca4cd6321cd3b96c1c2160e5bc57c54b089bc46c67b15a48c1e7723)
(br 157
(k 8 5 13 0x10f1ec1e41e4d26b56a5483992324f69103a9f442bbc5f4685288eef48888bbc3c894b24a20f2693ac3c649de2fc7d2a254c91926b3fadc48d0a33d5a5b82a9033b8fd3e9d47eb2477ab4f6454918de34bf41462ae935c6785521ecf468772526b28ab48aa722726b5bb252a10f4e4f68d2dc8aba522870d64884a9dc524ee41ce22f648890c91f9ac87878910c2950c27715a1350a22a1c60f29252c94a834c54829ec4e52aa5489acde214b921e9190f90886a1f3546b5c269354a5394ab24bea322a1398ab3d5a17c2784f2c9053c55a1df233a9ecf29b)
(br 145
(k 5 5 6 0x232851294fc1c2146d43c448389cc55074288527e236d)
(br 148
(k 7 5 11 0x30442982304acc7e064b4d91371834f37abe1e28cd715e3066f4f8ace456857a2422a9f9b852a261e8516e569ae953793713f6d16621ec12790f3d9b4449af4946c443d93e47d3748829f1f5b9ed2a2b41d5b2969c4b915e1cd4a35a24888f554e7e27e9fa4826d4c29a7e6e8515a5b830d0d46953794309e10ac93bacc48aeea315a4492d47c8fcd44de72f51ca7d1b07)
(k 8 5 13 0x4e44399e1b257d3e730f2922bd9e9fc1c52935304a5ac8953d44469e255931518267cf42dd2b35878ef1934926a0f54fb047aa8e72254cf88c3e7e41421b5f13eaf9c8af8789b82b0481ba427c5690e95378cf27c9512aaf3c90546c466f2110e12285415079f8428d777c466e0f69ca94b594967cfc88cde1e2233710ecf26e505198391946a44d722a22b6b9a89b2562214715c1c3e9e0749be8f1511a23446add0f0f7acb4294878c83262b39af856a1e224f49127ac98288d21e64d2409583b269381139236b6919a883c6443c4411afd599538389cc3d0e27efd11b073acd4234c113e326d73f7e89f8885f4b60f05ac89cc447493983cd5eb1f)))))
(br 92
(br 81
(k 7 5 12 0x72a1c255ca7f0878d2a51ae953f90f1ae0e707446524fd039c819e73031076bc44c6a50638fa7d12bf09cc4491c644a9cb2dab84fc14f1a09390fed708891121a1cfa6723e9f13e43ab62a790da1b62a4a54a2b52622ae520e0d27d8aab50e3f4454ff0b0fead4a87d255151b5226f)
(k 8 5 13 0x244891153d4d94492247c4454b4b364913f51a9f2328980e3078c89ca16ad8a9d4de6c8ad0ad82a35221e4a48b38c87313d2a8d7ea4c3a9ea3943e91a677e8911e443c91838949d5668d5b9390939cbf4466ae3f527070fd919134be3220a9194b3c1a475499398f89588893a6cf31556a1c3687583887568468ea9f6089f2b44fb04e61ce24526ad1667d12224dfa7aa346b90f1ea895ba94ce832325065a4a6c22250b10b96a52f59c9132972d12249cbc88a356646482ca55a11182b3c4991ab37e89bd04f541482a1b2725e43d4988a731f10f24c87c7d115290d1665172834a347582ca582136948fa0f5418b37291f9ca4ceac122240d121d489418f5444de4a51317f3b0934eea74f968bf3f64e1ea632247913b359be3eb7222349292731f3a849d36693c87541ab62a7f))
(br 120
(k 8 5 13 0x33c0eaaf4887b0a9c4d122768541a462a1ac21ebfa095e8907f9695357a0d4a2144a494c56db232424ee46073a9c56527b568518a391c5413b9ba0c3fa8e2b2960d0c9d8a0a461a12186d6c9490f9da0d4a4a53b48d5a2929dca58221d291834911993a422430d9dd6d472f127085bd8a33d88348cbe3210f9d9bc6c92621e714884ee1e6f52d56520609f485a48cf21e10aaf21e8348d4ca4cfe772913f9d86b93e27cfaa3a4c9e2a4dc62b5c51851d249ba94c5249bc91d8420cd79d923629c44f88cd652224c9fcec22b4fa4a1dae859683250a932c2388598eb57157a495757dec524b327ebe949cd0b0f15e08ab250b370c52150e499927121850a1c629c48c894a865a0779ba1e768539a44448969c50e2843d8732174931a246b93e873e8734683798c771129f24635c8ab26765f42a8e6b07)
(br 134
(br 57
(k 7 5 12 0x9f9ec46b3c1ea9f908106379fe6f3b94b0449929818839d8939fc2f89f418a546c85821eb151039fca4235933b051649c54739060a34518de468a37aa147aaba71182879034882846f42a45b3370856c8d915a879da0e5228c1c49ed90711b50e2b48335cde4fa464f0713f15b3b13935e8218aad3dcde422769bdb42f871569ee5311)
(br 36
(br 65
(k 7 5 11 0x252a50894fd2cad13b908b19fe52c10a115e91286bd893a8bd44f8f642b665249c1ecea42a4ed98cc1c1ec4f90a52d2e5235e43112424f82155e913642153f11122adb18d91119bca6973906d499214884f314a084f53d437b1589493ba09699ca947aaccad139b4c449d93ba0b06972f)
(k 8 5 13 0xad10f90a26bf0f644dca569bc8a94a44d7e9f06f19e7b8793ea10a14f982284518f550ca49bce62a09bda673211425f91351ca4f6142487027d0fe57a0ea5a0a244286d0f6c906bc1e529d87597907214a76d3887a993292761bc9f94a8d1189841cea429a435d0af50dea59ba4c3e94626f398382948989adc52a26a30f60f72910b5b298216524a672af9bc1cde28c4a62aad242c521542911465687acbc7d28c8aab43a90f2b62a071489d47d9cc1d9241c8aab42b4718390744a4445626a3378a310f83c544a4fa82ab448a2228a154287))
(k 8 5 13 0x89112c10f645686ad25e4552f56b242b65ed70af5b8f558d3e2b44f498671065bbd51a504439ec49eb7030a2468eb370828c8950b3907b2cc9da0d0a20c419d421c83469ec2342369f193d67221c9309e9f94a160ed9252224837a894c1ec6183414641ea8560cbd420854fc1d131662b48583982831ea174305077b1f99d1b0f28210687a1421d06719488349c2be534324e90cbd6e4a47ac3d824a521126d78884294a13c58d067b7aa346c937818a558a4e726d050cecb1a0662a1cf620c8188d9ca1d662429c90c97c0d6e26f390ce24c86174894394112921d441d48543c0c10cea42b666e6f10a3649f9ba346c8d925210b518290eafb1a0e0e9110e72844cd4c94f846a7c27e53118984fb24e235c53d5f9dce4528a53693f218e527d0b291ea27f3b83cd4448850ce894388918ac9192a1a0cbcbea3)))
(br 148
(k 8 5 11 0xcf24f150ee143538acec4287d2249da0c51a862ac11539b8ad15a758f828ab43be8681a8e2a0899a8953be2aa387ce42352aa491921f492936b2990f338c10b38793eda13b42cdc4a89f42afc4ee862554650ca35f8b6d0cc141a962a36c4292a2bd4b0f2b4f71105f9d52a20d821bc46b5c428ce11ac981afc4297e1f4de1f43ed051a9f5189511a43d044a9c42cd4a8293927a142fc21d2b393a9edb22228d0755fa2464a542357e528d74aa8cad11f568c94a88920d4a7122a4ed92455422fc38a1c52dce8e2b36b4ee5a858787d2b481b243661e8d09f5092d4688d569341b50a710429bc42a850e950ad43a0d2307)
(k 8 5 13 0x9a93570ac6ac90f179a9c5677212ca24d4f8ace48f89da4e7f8a88d27ca089381ce642c112324448dc33990a162c45524427e8ef51260ea6f4388720cda28e513f81d6a2a148dc41e66acf1211f55a2aaaf418a148cee2ae90d9938918a84193e4e5231509f9aa770f96c1c6b8c135cda4edb24ece11c285272ad1c2384a69f8f842b8470a0c508a13eab436e2a7099e59836e2b3b1b62348f6b43c3c918891e4ad49b5c5060a7099e9f9090f19ed71c233d3ee90a5879ec8299f4f15574cee5b11))))))
(br 120
(br 131
(br 69
(k 8 5 12 0x92cfc465255292542885a4ccc4cc9a99e21f49799ec578c52965a918c89117e17f493dccc5694942859d2450dcde70f94d645794a4de9a166a6a9652051a15ae4fde6a505fccd4351b165a21f491726cd1c2930f2fed643cbfa3ccca39473dcfe4a24492842cde52a112950af64a547491232d8ac4c56c9e678d75f8bf20b412495b50456ab685c55462b48a9074d0ad57925314aa941929560769038d565b3548c9c6c9254555a2fc38b65064fc27a6e9fa1c35b3de627ea5315294345f94124f4923c95156b90d1371c60b292a69f93797c561e041c155b292aa3d8a1086a33e87d1d55b150d7a486faa915a6a6f25b48cf1aebf17e7b19e2fdaea30f61ae75498949f62a9110a21494a2a7da4a6e19f2338c3e6b3b)
(br 61
(k 8 5 14 0x11b4910a4dd231940d4f15e3250f112bf94a0618c7512587a1c5f92587a246a24b0f46c4c53a064cd064b5032be6e09150cb420d4333ac83ce832d0f3378a15fc952389d6c15a5f8a8f310b298982be5b1312214291438cf49c566e414828be779190d07d2b44397c7182850ab6ab290a13e8a15688797c544dc438c95197d0a38cd61e2bc44de664a8c3a95e10af351a257e20649b3c51cef2325e678cf498a115a5f15a245427757cdc79afe4a10d42a8431e66770c756a34528ea638890eb690f2c7b1cdd073b)
(br 133
(k 8 5 12 0x5545c95541d9d0d14aa490d2966e091ac98a316e3379f8c50ad41d5667190b9569222469e07757a44ad96928eab3b9782467f3b19227c42afd474993c5411aa74de5e22428e2629e4e2d37844a8d7e18a6924c34a359211a7d28c448869992351c4c3e94a2156751c9d3e4dc3ea3429ce66f0af899ad222944fcaf52adc488499b54a71122998fa8541cb42866e2467e2455e122518919b89141c669e9d886a0cad814ce26f20eaa2bcd6910de5fa8e4f35)
(k 7 5 12 0x103099b5d4649d12bf19e539272c32d293354fc8c1a51a07d279154224af348db20f342a365a83042a8d8a8a92d91b2448d0620c89a7d12324ad48abc528ad0de6b95b25468cf125679bd222b44bd8ed74990319e9190d0e454a518e8d24e71126ad4193512f21a44414be4686f48a8c46922969130ef159f91597a4d92364a9c3c2150656a4c43d0aa510396a6a0ba8756a455f3b))))
(br 146
(br 157
(k 8 5 12 0x1212830d18e2147536c639ed5b150c79787f79a461e7218194b484a5d061a39472a8ca79724bd8e174753fab62a9b06f3d87b41933454628f73f438912e69a4cca32674f0a33b8910f9fca19ec5b9b251b0628c456beb90ee4195cfe8ba3848abc1469b1515e48cae7b15e20cfec10c53786f57cfea37287720c5193f45836cfd0e6f0b4d7d4a116c59f9fde71310a24d724bc86126b92f8fe4852748d46107611474186828e2a7f1e73f14628d4a8b89b5c3f9134551622a8b41915728690d28511621a8552b5d462430d0a542c0c4861a2d3218988514a7f81a6c868286429b899ede6bf)
(br 137
(k 8 5 13 0xa320c79a7c20ca3318a379d9491a06af2ae27ed64fe8e2cc499449fb049f93f8cd1c87857c3d8341af8abd1cb70a2ada68a52b45295a1f94891122365728929a1fceeb325aa579d2c149879a50a528750a250923230e22a923295686310a394d24894b2921f23519512832d283270ef4379a6c1bd261e483578af598872cc40caa48d72513383aae442a0c878d9a38d95c922484a0b650a8917248506a515a2b69a51c57948a09ad0eb35b8851431a50b1514743cdea50a1da50f235194b10b4d077a18a4a0d4d9f87f21cb9a5acc9fa5296a95e68b09194891918bf1222bd0f23037d5d2329728a4accaf2d78301a5433f14257dc50f2314959ca61e4fc5f8a23b94318b4f2c33f34cb4a4ca45193f3bd05e628453516bf051912bfab88b9fd6c6c8285e6d99fd2e8e7b)
(br 107
(k 6 5 9 0x2148790d4a51ab308531c59a462a13651136a187c8c2fc0d2a14d94b0f998a118e6dc3e46a329290a1af3)
(k 8 5 12 0x4349f83f598599436917e1fd91598fcf6142b34dc3c0af44852a34feb30fe9b87b6c50848a155a1663d8574d9a4a38ead98694714a4d97ed909b6083d11b6d348b748a861f332664bc2fde741a592f2cca5a5f373d83fbcca8a9b330df2f4d92f90c0c27db640c4485cd0e2adb5390540c8299e81a2d7e2b4a1942f325e6c8609a451a6a5750c34a1c541e73756cde5fc0d372708d0d285a48b31e6489a54229e0624648d668d15a50837c0d4e91034acd4283b291540d5e31c57cdc2b646a72fc52542285518c8a4a0cbf99848ab6464dc53c8e075b3d8a1afc43e66206e5149949555a2d73f0ff434dde6b345933394598a199c3c488b3879211430f9995748606ad1169986942867a2d422cc59d245997f4d81bcd36ff))))
(br 137
(br 121
(k 8 5 12 0x2b6eaab8bf43c4598a429fe92b301ee975742d366f1904ee9a7b142488439173f3d95b2168b4dd67654294d2bad92da3b89b2dc48a147b083a6924ff3b52c842356618238af33b52890a6c3dd2c3d9cb49a6ca42dd1a5f8493f8912827d4487f0aa34afc5f9f4f60bf1227f59936ca1126b122122493facc3fa34585122444191a7f599f5ca0f74d07b3883da2e9b492849d8bf244924591207b249fd6614245d24a6d0e7e856282257e2b33f41c2c27ca3236ae6b11211237924fe7b2524a57e0f6bf1466f0afa6d7e54cc5379a69a50c8d9f8ad4b2d)
(k 8 5 12 0xa315f214a443cce37835a2c873c9491e573150fe55c3ec550e21ce221ea139c3fa4cceb321e91923454ea2bc5786f24cee8b0fa75a6845abc1fc45abd8a0d6c98ac867655c73d342469ae50a23e92315949ec2428910e968bf17f4b94acc51e322ce5b654289124e326524a4a348a149da4e24652ad8a822d0b1513b90c3d4a2449d93b24527869d413328ab49f20883126b34b51508b4196747348b30fe4a47f98e968348a141438ac9c1226d86c8420d5e81ca68ea5a6adc7284fa844393ba4a830f13ea3143a489f51c9e2a14a8aa7b4b15a0d228f493ea862a3967a7b0698aa6c7289da0e2b4314b41d3652c1))
(br 140
(k 8 5 12 0xcf14b0f11a3950f42a9c679156d88591b5c6b9721462a5646dd3c8aa47373d8e51cab91263cc544dd422450606741a45260a3650fee546acc87839d0733a7894a45fe7ba1ab4a78a26d8f62944a4f61c54b435f90b2170f0b99988d10b7185d3cff1474294a5fd3566b726e26e8308b1d5361373742d074d6c88b26c4cd374da5abf0fa08b9ba174d6ca0d0a2fc7fa2c0a4a2e6eff25b4d2e8d938a6d9e2fd4f046a166b0f0fe0fe5fd2c5f8ff4f85850d6421692ff45cdd662140ff3759853a15424d442a969f0f055d0ab39a8a79794b29a2ceae8519ea19bbfcf6f3)
(k 7 5 11 0x5ba44a11826b83b9639bb05073b0759995ba38a789da2d7e8329c4dee645676ada1824d155693787a6c28e16a710626ead9db5e5e2b7370ad9b93f3a82e9ed0aa11ae2243ba86a5418a59bcede7211038597e4dc52da5820eaad55426e062beb6a715a908a39db5e5e29b211515f860ab44555aa34dcee8727)))))
(br 134
(br 65
(br 157
(br 61
(k 8 5 12 0x1f4629b49b9074888520f37a9d8c42842c3d2243cc906d1fcdea65910f4164239dd20c2910c2899b9549987d0773a888d8c5fcdd0b07031cde0aa5948d9394729dc5fccd3992937414829d2611d29bd4ca6a6677909245ee9e53e1e39c22b4343c3e26504bdaa30514246c3c1dd5182abe0e3648522292a2683a357e4f25e539294fe0e25290cbe6e22b377388ac1c2b62a90cdd924dc3d5829b2433d055538859ba361ec7)
(k 8 5 13 0x48592b744c79afc21de6544c71727a9fd6e6b17e8290597857d6c485cf2f7484860a710aa21f3916a15e648487c4c486162e69abf5ba2482826f2197b9dd2414a5a1e1cc94c3d1a4a47f82a15e643c082b9124fe52e16bf5ba94909555f89cb9e5e2e49ba165f5690f192a19fc535925cc4ca09ce2151345afd6f152421cb7b2430b4dc798f3a78a7bcc799de5e9b8294329c0f3a7dec9e26f2f63a6e1ec12825f9924552515849d0a631dc5060a648ed5e2673f3986d053d54b6c46f648836b1c8888593abc6615ab1a3452a449f95f27a8c142a8ad9c8ad8ab2418d5e15b05308c121ca7468af15a618ac3cd64147ac3c87ab442a851707))
(br 121
(k 6 5 10 0xc11f460a4a6d3142cd22564a2855cc948c717fa7a27699b9299f831e9f199c84dd7f13908bf09b3f89b1130b5fd3e6711)
(br 133
(k 7 5 11 0x1c8aac9c1ccdb25acba460907456e7414447a87aa969a1b46cc1ca603b92a6ad911652845b64eb4d5b8acc944464b4b27e49e0e8d20e4e6234142afc5687a942b71154be42ad3ab242dcd24bee6284a210ad9142215b2518385650ae941c62848cf50b4d08d5b857a455a486b28726607f8aab55e6c9d56625ed75348396eaf4454b19099c1e4a2c751a0815ca548adc48933578916cc1e322b456b264305)
(k 8 5 13 0x15a8cb243d50e2458e13c9183c149491923288c16da41529489297a8e90c95bca44fd357e2fdaf4b25e0eaaf7f9053a5ea0b17aa145f9d2754486bba4b7528f515b052844be0b5b83a2c2850a1fc3f9f58221442a9431cfec1158e905f5f8f5465d2a507f828f587b04ce3a4829d2a5141aaa1ec197a6ca88adc1426e5f19b28a397cbf41db2296bf2531910b058892532497a4b054a5fe20b2127283ca5ea7b0672e64a45490ab59221e511ce87d04a10c1728c187d0d362fce915ead2826c88d568e77499c2e61e6495a39c505ce510eac98aadd161cf0f1cf5b25217f250c97aa232924d2cf713))))
(br 70
(br 131
(k 8 5 12 0x232732066c919639bc21c24c859ccd652326b69288fce54f3b13326629673110b94de9ed98c9553245fcd64e4464b0b15a4cc8e545e63644ccbe9ba1e321b2395f8d93d42166f3b878bf19e4fcdc5f88e370852f8e99bb642b4f382a44ac9ea4de770f398bf1ea79c3c3e8ce2455a475ca2c53922465b21926d2466e26f330c9519b33b5f89b94f3b0859d94ed93d61e4ed192b64de062fcc94dd1f9d97c5faa325399250f564cec888c97a9519dcdc4dc544aaa79dc3d8e7b)
(br 61
(k 8 5 13 0x9fc4c4d473cde276b1555f91f73937608bf67cec43e8e3959e33c73d45259488547de643c770cf9094387c4c7484297d46bf9d8bf20a7393b3243bbce6e3726e9105f5fa8eea410c903aa864b0f898a71663d54f3723ee7ad8679ce499dc73a1ea711349546bf9d9b47a8be678b324b132266cb3e1e4442ac943d66e446276b22633d473b5fccc4de423685f0893f99f371eb0f9993308fcccea798a7cce233714216733a58a19dc957e7310f9292539caca77370da92a4cee21f3311243c77149032f91156eb337103a895917e6e87c956652d3f192f521e0ab3b7a9b54ec7)
(k 8 5 16 0x232398305e63050e51904de4cc8f888bd6665f13e2b456ccd661b494ccd7e2cd1f87c9443d668995a16733125a0c3d822fd1179ae42334f998576528cae52597a1e3a4f36b843de640d0f42acd4e3d54f2330515a64c0e3ec7a5890c9423ae4a71ca2e4a726a538e539a8e7e2832567afc9cb245183063e875c851d0e2653c3e766b2424854e25e50ace321cc2ce3292b1c539276482e65e2e69eb38c87e96146c91e68914ad744cde3a452b5c3cd12a7105266a18c94f0ffa8a864a35cacb94f388ace6e12136a9c6c879ccd4a9f1334f86d79ae57f0b113226873e84743c2388587a1c5bafcd62b53315a879ea43daf2f2f83bc7c94cf43b96705146e75285517e671aef30876ba8d9e2dc1d5d2568f51d2bfa185fa1f255bacc26e9dafe6679b3ce64443d63e1a47991f879ad66b72b5728b)))
(br 80
(br 66
(k 8 5 11 0x82c2c83b644d91141cfb330a32ce821074fd04fa25e83cec899f6b30f17e5989b8b390d04fa14667c949bd745990f33cf7212427dacbcc908a79f8f35992583887a6f21979250a37993f97c8515a0a444599e51859a535d16721798a18679ee6f211462cc2b9ee42f3073458f333d072bc3eb22767b4f5ea5109b84da0c84538d643cda2dcf73f2167487b1dde6b316674c548795e0ef373dc1d2242c1d321739151333dc1e6f4725e83c3dea75)
(k 8 5 11 0x7359c14378a8ca55a1d3134f8cf19ead2226d10728d165f82843b04365d29f325ea7d1e692851a0e8c976ba3cc79cdc33de64ee0f5d0cf799351615a458f70748912224dac514e4ee6e067439f485a456e2427d15190a45e609e7d0b319d1343c3c4d862c3e260734ecf7599bc855a22a7d26e4549bc868ef506d1ee6e917481ede73726f330678ac3c83890ab66e930ee7486d1e737858e9455363cd3702ba1e6e773da464a75))
(br 100
(k 7 5 11 0x107055878da7b0b728c1bd4739454da26f2147cb75988acec6286d3154e8a9ae0e1471f18b0306f8fb9418b035993b83cdc62a2b133da44123150be8f9ce6d21647c5f39e96b30711ee7624e7185c1cea13322b21349d55a930e50aecdc8e871cf3f13f79c4cee2dd7e2263fe667123e899f43aab21d626ad0ee0fe7fcde06f3598569d62a8b)
(br 95
(br 66
(k 8 5 13 0x1293cc8387b53cec26c4dca54e22c459ce4b4b03d9554e41c74cf5160f7114dcdc799254d8a31669b2984d9463b3684fa8c449b4de494495473b20e27f21ac92552c2c9e9333cd467b1493d112a303bb95467b2668b0a36b8b3798f3222671690f166f33d90f16644d9ef3ae8cf9ca2a9b28d048592750c2773f94a4e99c45ca5052912983cee1e2767b1375113e4dcdca8a424a55183a9de7050d927a8b266445e69b9b91f41c83c2d4f19)
(k 8 5 12 0x1d2799b43d5d23ce067514ab91113388ad06267d09b3a814b2599a6c538a79b8a58889b9d5b30b3387f1053e9374cc9bc8606672164d9b5e63653b1e6538a53653f0b5b94145488a7c819038591f2aad79d95d3a67aa55183fc444a6962bcd97fccc51d6e4fe223667a43cf3a0c4c282a32a8579ccea3e890a1f412224866e92c154b3b3da241ca7b2a8729241ee764720e0724974cdc24a83130895bae4fa4944564244d664ed1324a536777d998392172583adc6ca664547d20ef59bba4ea8b))
(k 8 5 12 0xa59ec5693b729e68b1223a94a58c48946f3ad95b819ac444d6458d91172549e162b428cb9ae9b33f042d76530f0459dc1dd5a5f0a6439c653519dc1c1127b798850ba395267ba588541c1dde687926175127b9d83ce9f514652185a9c8f87f1b58239490b04cf5683b9c4879232514ab95188b1475b4442b7219ba5f030a3ad9514869b3b13ba888fd0d37116ff4ee427779a6c0f69128d16244cf1128b29687d0626105499127b538e512233c390db413aba43fa2a67ab4294e233d4189972a34d9372428b1219b851d3e5ea710a215164bc97a94ea4bca356a6c3fa1e1ca90cdc3a95b293d87495b374f5163a50fa0c4c1b428285729dd4614656ebe899dd1624ea0ba48a85c9d672ad4dceca2e7))))))
(br 127
(br 146
(br 80
(k 8 5 12 0x3cca092740c5f88939bce43050b379c643388aacd49568914153f23137599194de8e2441dd5f3756899abc5bafc4fe46a78789b8eaaf33c4150691867abe6ead51c538e6f3ad9ec879ea0e6ad304d2544608ce2b4b220c629cf06692461ad121dcaf1cd66913a8912cc24566e914e29e6ec131c2c62843e667b678850cf3d92156cccae1220da91919d44fa247a88935c44a7e668195cce9b1372e9ea2cc931e6cf166499cd1a1ece919ef34a921564468ba3da455a8b)
(br 95
(k 8 5 11 0x22a57a242431f799238c8a781a345995e14a850a533a345395e897489f20c99d356f0b1065ec7986d23f052bccd0a0d685218891050d25736905455fa8533a6c48e3e45446b3c396ae2af0f679a50a0de33cd28533833ac4d718ccf1ae67a34338926b9237a9d5d210f999cc8fa871527287a256e8b28247c4945834bf6464150f998fd4cccf51c7eb949984d643058fbceb62862bdfb0f1fae521e468b33bbcef67b)
(k 8 5 13 0xd63cc3cc866b53d6ca8a1e81890c7c90c0de69b1e6242459e76b35856a544dde67b5387ea14a4a42ad112f34d8728af44a9c2243d52a25489399d46098d4f0b1ea2dc85448be15a856ba2c5398a6b98e525ea9b879e4538a737859d26321825255a73272a71829f91853c3c8294953c8c0daa79b85f29e475b3d82dcb959c4c2e567051667ac3c2f872a159f234587ac3c55d6629c1feae7aace1e5249c8a722e925191d7e168d0c722e463d462c16660f61ed8a1cc8b5981a566ad1ed1357c644d88b598b3429eb05ad9492462dc69599437a856acd3757c3c454b306959ade922949093759ab4b757c661683)))
(br 140
(br 121
(k 7 5 10 0x58c429429b1068f8b7429428b0d91fd3611b6b52c46b641f66e4aa8516cf0839785bb66962145fded36214215ae4e63e26e6716685aba344de968345a945981b259cd61e50cabca6277b4d8508959cc7c285366f04929e3e0e72150cdc83ad88b29e967b)
(br 133
(k 6 5 9 0x18f23454454935cce49090f2bb2f0fb3959890a0d5d5c62a75242289154bd674d09ab64ea2888d56450ab291598bf15d6c8e22be5e1dc31b64ce8352ba4a48a141891b885129449acc6cafe9ab7)
(k 8 5 14 0xe71ceb315ecf29a20c8d5990f5259f3709b52c28a2e929a94994c546ca964546494b4b948489ec9aa7e8b0c9aba6b4ba6adc29b4b39c11aa56b841a94c639cea8b9b8b727ea69eca5875235b2cf9aba433e8e2ae41a2e7efd166214534433aa448d648752548d9c862a9c5fa0c8f8c53aa7e961d4598fa0fa858ace4468af3a90520c829f50ac9458851d41d50a1d507394d81f4366b683a6ce44292227ea69f441a160a314a714eaf19ceac93d89b1574283b87742d954b3912a529ae294a34d1364989b6bb3c136bf1b2835288fa7d8a0a148dc66a75748951424bc27d933924c842be7a2e672fd0b333cd29109f649422e45cce5fa234a148d2c24e9a27f057e8a72558e53494a85227b27220d8e3f4c7bd94918ee72186f4e450a4441b1e969b07d2e8ee45626192755988988359b2642414b97e92948a2d5b23)))
(br 143
(k 8 5 14 0x1fb1522a5f8b71fa9164d349985fade822543e9fae52b2ada4c14a1ca4192bf29a79c4e4228459a46c916632626bf9494d17eb94a41cf3359d2459b2459a42fd13759a46ad26ef3828ad09548b2489b9ca4a862a8b22a12315648608a156c564612339a06a70f35fa469f8283cd7e9bc84a089ac8e722445bafc48b269b151851e7335f8f39b879afd151fa4696eaccd69217eb712153bce83053d835d7e2beb364c84649ce1932139d6e48dfb1504fd2666525ce193497e8738df4956c15175b1e6908ad112f3a4845d6cde20a4e62aad738e548ce93cd7e0ad82ccc799214288a9bd5a8b50a6c0a5728e560d060a49c72b042de0b49292122c981ce62a2872307b5f889afcc9a6adc73889d751a50b06534b)
(k 8 5 14 0x364ea4d6722867b2311622d6617e674d9392fe9a17e8b9b94d0cf2385c8497a1626c5fa8e757488794991c54828f620a50cdd372160bd433e821930f03d9370f50b0433d2243d83418a89b28ee743c4588a90a8b6b8d77489b08b6bba4498c1998504a31545bf4ce21e8b5bd7c2fd0f3db3c6b96e26cc17387b0ea19c8ad052342a2c2d27b36add934d1166c90f56e7e1669b0b3b5a2e6ef39087b234a49499b9931515a455924544cd1645696c9a6adc1ec690853d9367d4d5421ed1ac111a3244699285a48cf6c8d950bce5313))))
(br 99
(br 65
(k 8 5 13 0x85048d3d66246330f25e12221e32ad1de7ab061e1d28d88ccc4960e26b1924a3652f8c8f51b31983c16675b057d8e461239297c4955f079992f15a4286ca464a7a9830f1d251caf9bc4409159848acdb30f9283ba1f4f8cbcc59e2274874c45df23a59ec10b253d61e44492aaac1828e903dc464a0b32582b86469b2860f642cb5fa07d4db05ea1832f24648dfa97bbc5b9e61df29aac960a29c6cd54e10b71eeaa2dc7b1832f7ac3c799251233d9294fe5eef1b337aac162243c6b857622854dcbcb70c92870f7aa4a43d1149497ba66e7b8a823495aa88d1c66b2912a48c54256222151b2d056da52a244e6c915e56aa2254969b52614f7b10b2d4687148c144a86c9bc4f4687132446a475511a91d44e9999392aa255115e61f2915587c8c4fe0b25b19ee0f3b)
(br 70
(br 133
(k 7 5 10 0x890b3230e622464a4c7629c5ba4cb221ca33e93910b1122487a9424a8787b04d6ef085528ad91b5c214ad17142c446095a57e5e29d1187c96b222287addeab3096a5e2c9bc59cde4a4bc932923092f414de2cc59ab66f598c9494448894992ce4538936bd8e4707)
(k 8 5 12 0x8c92583a061e6b33bc2b5667e82b60ab399c64a08ef6093e29d11465e70f0c1828b33061e2b4c981c7e962930723e8381bec70756892c1de7050c1779112463e25250693071231f5188f837a8cc70753c3e766b24648c4e54991bbca7923adacc96a6e91c7e063bc59c9447dce8184866f25ac894bbca48d71f9dab424a999de32f3828f51eaa72b459bce2216e445253d50f6b4ec445463d6664b48510a879dbbc77a3e47c9dd0e46a72224de3e5264a39e9e7aace1e49423c3c94859c9683232324666e17ca791d6c929259b83f14eef9185f12a215deb72c69b9556c8319adeaa787cee0e7b))
(br 100
(k 8 5 12 0x42d0f22a87cbc8ab5cb70fd8793340c526770f3d8a1cecfd91bbc43d33a59332674f21e4990f3ce9f4b3d849d661719103a590f40d231ce91d6c828958195a7ed2cf62432f07749bf4a192253c3c7088e2b49353c54238a33f61e43c24546478a9ae771f085256721272fbb8d71ae28cef2f9d83e8519dd0b598c89cb86460a397c6425ef512a9ac64df0b0de0ad3b9bc0bf0f34842c5442ca4dea34a8712bc37a8d2212b1f16e42c55273b3583597c3f4859181de46759da4c9b923214ee2dc4de5b6b1de5bcecfa912329ba4643c94c8ed650c5394387c8c4e4ae9c6531f0d65052f10b0fa1a3f159da54f707)
(k 8 5 13 0x91c952a7b122591e63d6763cc910c179a16b66b10b2deaa147559293748d0b0f73b56843cec96bf4216172587bbc14e75498b90eeaf2aaa33e89ba4af31224983ba44b22546ca44fb3b3d89fc94a49ea3d52d9fc2c568751f46115b514a9262ab15283251de496c72948cecd70723e0d669428a8c0c3588fd25217eced2a44434c844466691c6442c9448582446471f4d8a3126a72166b26e99a469b4f91907d5192d4ac1de604b6827d5193b070c951259538a76bc2c678cf25b074a8a30ea9f1219ddb5126b0a71072b6766b428ef23e5f1431667679a9c75448ef23f3b13b7786b1d60eb70699d8eaa74a9ec3d4fa50c92d2c4bd113dcec1acf6494cf334299e4e5112234922221daf251338887b9dc7e469b879e4146ad3d8f5599230f58a9d48c9394563ead02933956c7e770f1119c88fc451956923879e536e7))))
(br 92
(br 140
(k 8 5 14 0x15aa317efd1de4fcab9cabfa1c4c51b5c5197c106955b841ab45fa8cee3f47e86928675569bc255fa35cbe8349c544d89b5f892c4c3960b0b3784a6234b25b0b29a88bbc2353e4961e45507135ba9421c1c57e8b3e835a1d1a11b1314306982c44f250dce9b56b3c11a5f90c6c92228d2a6f3e8ad6b849a0c4690c122d943cfa245ae6f6d84aafc1dd5a1dcea529bc8883aafca58983aafc8d219f45694a1d4861c446ab4ded745c1c42c45adc08a9a516489f424b136c9d56f4b41894c4c39cea4346acc26d7e20a8d22d6e21e8d5985fc160e9185bd54ad1118795a37b9c838ad8a9e44160e29c8721eacacd6e8d6dc7c829ae10733b388f867469dc834588d048c4d1a870f249d2a9b0ea234ce8b6788fa2c9b0a34aafc4584e6ae6b5ba345761e19db2835282964a52e9e296230f12534835a1c772ea3566f3)
(br 146
(br 95
(k 6 5 10 0x43d4a36443d3ef31034ed4aa344888bcc88adc3d56f29469ac448fe14a28e2a8914a8d358716bc2c4a8419a5e60d2950fea551a6c3485518c695b8b7468535b240e0e23ef58aadcea8b)
(k 8 5 12 0x26f5719e910b336b0483bf452e5226f1f3fa5a20e348694f8b379d25fa4b4a4bf4f224c3f687490fe50c9b9fe16244fd91d9c0f4756088d3f4969fb7191a9c6d8fd45c1c459b622c6da9e6e28c919e76712d91d25371f3792d48c6c8fd91d54a08be6091a16ed9529641d5826b12faa82de669fd54b24fde6b341c1436e0e2447ac2d4e4b4338a53f8cfa49a4294ced94d84abf44a94337adca7895a49592565b11089add4a4a8b31170711345859d06865a49fd06a2b73ab645258211345adca559bd50625a9505ba565a116870ad1d50eb3a6caccde3e6913e4abd4f21138fa5a47c8896e8b07fa0aa2db9f8c1089acd6e8b1faf3a49a485bd51b0f))
(br 138
(k 8 5 12 0x8f96e11f349f5474123e091a8d5b1f9dd244455a2b45b983410ad6dc4686a488727c6da4e0e05b9f5b62dc4da8dcb4109f518136a33bced5b498f9bc50522830a5448a30fe35a1cfa48c45c1d2d349493d47ac4c9d9eb2f0aa9f6232d27227713a48609d42dd167d4de831f3c82c8d744cec1173b6d88b4b626692864e65a48c3aa9582f541c3c45955085c46869512a6d20e1fe067d03ec4d161ea8b9dca5270d627637b94394c67d21e819d5171f5b86f23e6b90b44d07136505399dc7d12a50ce6b9b42266345888a7e163946f9d9f546bf)
(br 130
(k 8 5 12 0x96c3c568a394c8c60a465255a4ec6dcb450d0e53c8e1f1125288860c8c9991b114f8919494ac452d87bd459e82364286d94fd04a6c8c50c38a1e7d37ca40de9bcee1f2d6d8a091194964ad13b49e22f312aa0838b653b9487a9be5b0f45c1c9d9fa5b87e9374f9689dadc1bd26266933ab068214ab707f1d4dec194860a6d3e28c6ca7b41095ae93b1079dd76824dc609469b9e9745649b7ecb61e41c4a5668d4884ecbf3edd4469fb490ee469361f54fad8aea7e879dd042fd361822444da8cdf279dca5e65244ecf291a93112861feea06b9da466f72ca55b1f)
(k 8 5 11 0x43ce513e2961e44c8589ca96770f5b845a3ebf11a9dc3e0e2cc35e1644e1e21e519ca55fb2d18228cf35f85192d47deabf838c10cf4db9ca6851a560e1c54d79afe2615a799831f045add7e9c8e71168d56a546baaa136719693916689addb22fe3ea50b31131f798e723f5560b961f291fa1174d20c5189b8fbcd7e23ead7393b4a46ba872308d438a396c1c9da4610f238fd561e4ec41d06a691f9c885adc6ba8c519de5f96afce727646838c8c2de772d778359366d8fc3d4a2fc9189e830794e61e951ce87a35eb11)))))
(br 148
(br 57
(br 109
(k 8 5 11 0x95122ad0ea0d3114ad54aa9f44a8b28f83aa7cfa25488885879f4a70739c485de81842ab460a7c4ab5e22384f514b87a4628d1160bbcd710f3a91242ace4a1eaa31273a8854aa1c1d4f5428f591a7c2b4754f8489d4952150e6b246b383a844f8f51f5de6b8ef35cce494528a5a7aa629676ef5b86089156a1c215b29f0a18789f6c887a82a1b08d948d4c489057a88abd4fa06cc1523550ea2455aa143cee0e83)
(br 157
(k 8 5 13 0x6b42afcb716f11083206a1538235cb1126ea1943155fc949c830647434960a4e4c12dc828fead0f6e58883d83da96aa4dd431187bbc568f32948d5f92526ef35087b182ad14ef30a3728bf295e6772429286f79a460a384a512a79a849aa729187c7c3bc8e3be462dc4a9de87878af10a4cc77c3cd22b522873d5420ea892068d5f850c3c910c23889542bbc2dc9550cfd0611abf12238bbc2f97e2bc8717c542b5422dd1a28442bbd0f0f648f317e43ccc2866e2850f0f1422866633c8d87cd4106bf7aadc4689111aac9230510a509230f4388aa8448c3c578af87cd66ead10a419c5160bc7795e7d0ea21cf34485f56887adcfa8d25a5384ac3d0314f3f29a84578af2987115f23778590eaa153b24528a142837a9de647c50cfc48e8ef50ae22e8f373a81bd42a72348564afcf707)
(br 165
(k 7 5 11 0x11a394895fd0ca19eab3112830bf5982ceb2bf928a57788face06b721e43eb24564ead1aef30694194255d1a49ca4b5d1f5698212325182ef09192c3c4969e4954f13f575fc4666182ef1831f818bf43c5f90f52c65e66b0af1e6a1818f5143038f93f5f91140c1f51a38d65de2929fc44a71113d646efa18acc0c25b3788911a7c6488bd42f8af21c8929d421ca46a7f115fc95667b)
(k 8 5 11 0x5b91c67cdc838859b8cf59848c9de7191b247d2756c8cac87d0875690ae1839af0f0fa3cc5660f0f428a8c14598acd5e0e41e1e854555aa116e3cdaec921e2bd330cf99d0c9e2545666625af5a38a148e1e858393f49c2cc71838e192ccd6ebf08991842b3d230a70f838ad1237aa9c918af87c1d9223e4955f23085579034a8b72fc1c91a1ea75083260e9281f61f07b68fc838852bbd412a3aa2e0e5095908d64c1d6641c565cb11a1ccd7e7b))))
(br 65
(k 8 5 12 0x2ce6714a3bcbf3d8c1182f33f8c12b47f1113e94abf0fe2957f6710f60bbccf331198390f4dd07a991113f2713ef5918a506f33c8c92c3c43e4610f1943ccf07b1b6c7981d4c143b6e0e1ce24333509dc2227d222a1838a19f87d1642ca4b3377a1c39482a88d94dafcf63cc87b6cff3b082c1c43e0e77ccc738b364c4c466a6db10f14aef908e7455eb3b5b8e72949d8a5899137989bcee0f4116e226b726f0787c550a1d489b9c4f97c73acd5a8b)
(br 95
(k 8 5 11 0x11383adc50e4a7aa4632464a8626a3077a4a3d20e7d99892c3c51b96268902169ac94ce26193131caa5226f551a54295461df0f26a1f5ca9511f4a9fc4281dcdd4aaf22649483a261fc6d70a55e624ae125489a95caa33dcec919136c94a1ca7f4a9131cf231b28990c9cc0c4e68640c9fab81a64acf24a49686a5278e512b673dccd0a0a54484ce86e54298c1a48fa95cb0351828d0b1340c899ec3892a1a64a28e26cf11f44cfa2067f3aacde69b)
(br 100
(k 6 5 9 0x4547f1df07146838a37ac8c8f844eb2a12de0f0f26e0b357d0cf321e958992344cb7779151de40d675922b2709551bd48f9152cd6e79c4ed68b)
(br 80
(br 66
(k 7 5 11 0x1153d487982919038a88aa6f0f26ecf3dc942de1e20b3b3b95d4b6461ec7d60c7c1ee6a73a1ebb90f04f2c8f31dd3e9b1ce4961e3cc7995e779b9ed9e4b4f52a3259187d29e7ac9445946123194dd5b438ac4c22e261ec3eb0511a38339373dd3d5a4949dc461eef09f15a3a8d6876d8f521e514588b2dc48856a2cbe445de870ef58e76229ea6f0a30a387cd50f231de338f545cdcf707)
(k 8 5 10 0x43c96a2b110ce4f922b70ce47e0af30ce137138ab0422b0f4396e1ede62dc8a9377a89ec3d37489ee4a1f41f4f63bc4f6da1d827503d63e3ccde8b5184961eb706d92a444fc1b52228e26cf9dbccf695075828759285793e7d4947a2427d07d59a443e9221d4b38c88b1ee6f070e73d94392c4eea0f70720e67ae8ef0fa48946d70fa48869244a19f53621e7d45c4c13d3f06a933492222c57a1e22d0e21c9b22e6f133ecee2aad))
(k 7 5 9 0x4dc56bbc8193750de612777c0ca1c8ef69b18208560a7dde1ea7511642ab4219f60e4dc57a5b4341c41cfaf591b6c928909dc909e692a463e2448b27e51917518387f2443f88545c3c48e865d4aaa927188b95df3b0a323e8b3b856a2d6643c33a8c8f93987ab5361058f8ad28d167712a1ca9551867d0c91c7c1de871356a6cdee7))))))
(br 61
(k 8 5 12 0x1cb1909142c849191f90c9490b0453bcc92879c1482d8e3e4e5470a157acc648f350a9cdb90c0c2cd4228422d7ef591921142f56095b56c543d62a4cc798c996a440fb2d48d66322fd2d25a5fb145facc4b5e63cc6a2fd1aa192c1c5665a33d251cb05569152cd076d853c65e70f25a22dde48440de74b538e5738799cf2115a4a94f0f3c825472a250eef0e53facd1a4847aa5b0f06296725acb94728a77ac8cf35f8db20a8aab45f85fcb5211834b53bcd431115e43cbe32487a848f90787883c3c82a1ea1c7c4863e41e1e3b37d4c2bcda3f8c93ce430353853d6c4486d4854f530c990a1e8b5f860c7c43e3f1110f88cb456a5a40dcb250a18899287c85df3b)
(br 109
(k 6 5 9 0x9f14c4591a4b542d713e8311ab308523566488116d7879e4838aab45093e4948d59906c11423645915aa14186294291778832161e127429f4792341ea93a14a6a10856ca0d3f07)
(br 133
(k 8 5 12 0x4fc9c4555a60bbc349274989162a9c4f89f2f8ad286e5778a714e53dae4ed5b15879e48ca2a456724cc37a54538ad3b915464b29324e29e76918390779b243a4ad12224ed9a4a6a7d4f83ba14609f410f4f8cba5de13f236b80be858ca4a7f15b0f02f8aeae8390f17e4b4f59a346b95a6084555b0f338c13a42b5665460a444af222a58cd6492cee8630449e82465d333282465d2d91164edde918386cc152d087b666b2514b1979a0c938f3968ac95929d0b2d888e92444891187acc2451141d674f8c836a5b070dac11de569e7030b374841dea48d450b3592842d441a437b5c774f15b3b1ae3848327e709d5d26d13b56c3c1b4539d5d23a53b45a462aa1)
(k 7 5 13 0x1ea4fa1e27ccf6b89f99f5924327067cceb35b21f3ba08d72726ba772143e2a35d590ba910ef938839dc555a48449d3e5688733daf11083489217aa0624448d567715749254b492bd52724f231117492d40d222235324b03ac9254548883a94442a3673237ad6c25a836c892bbccf488489c61f3b83846b3c67b5c4fa0de68b))))))))))))
(br 130
(br 86
(br 119
(br 148
(br 157
(k 7 5 10 0x1494bca4c3c29f591cb4988a4a7b292729035b8aaa926910f593da4a1b47b0caaf061b4a423d9cc1b48596a421ccdb1ca7ba8a56872307f468b927c4d9dc65a363e26cc713e752227f7d909184abc3d42c114224de2203430fa63d665a177b48489de17550d296c3ea307)
(br 132
(k 7 5 10 0x50d3d23e50a6c21e862da39a4d92fb1069694b818717d9ec40efa0c2a3a19270c3378888d2061b69693a1e6f9e84190e6d13e439d4286ea8dacb040fb65a4e6e1267f55e861968588595e6f5534c541f7371579bd54de14b85c947d933446ab373287da4d1acf)
(br 147
(k 7 5 12 0xa34a851cde228390712188d0eb3231438a828a851183dac1473740e229b1424de46143374b60e1828aa7c8714229d0b2320c889424995128546255166fa1b6c19e59a18cf99865267070a1a1c543fb3e6e4cd1528699b0506cb0b2454a14b4de324750da4b491308eb23398612a2509b546136c197bec60848b6e2a244a115148cb6463265e22c509b6234b)
(k 8 5 12 0x143330579ba3ec127e306962433f19e90cddf6146e51f72d26f2191c4428666267692677560c94c3850d44a8c8c2448b50831e92a196c2e6e2841a4fa20d430b9f8a12aecb1376596485b1e6707090c44a1919118387f20f0b0f68d0d2a1488fb2427b14246b3c5092188c8c8588d45c1cee33c0ef0b678c183dd4486223d1111f54baa9b42a2a3918679de16e5378a317291a463f4325a8a837ae6423046154c4b4419165cc8687076d95328621db6c1097b2d26cf1531925ba159707998f155c21d42c112214246a464224445a8437a8c1a4da51df6a3070cb26c286a290a44decf12620ea19f8b7a18a115eb72869345c5616444a8b0448488cdd26cf1229b8c1979c5f74f))))
(br 99
(k 8 5 12 0x26eaa7b0a14dcbc42897c652164ccc25b119bbec97a6e4d95b0d24952f50a6e664bc64cdc9294997a861630454e3f3f27a2435588cddf70919e1d525b591fad87d418692848f943254d84b4f31f23448984349d41d63e418a320cee50a6e46046a8e0e7d0918392d92a861627b1f4849683acfc3acf63efd0c248cb79ec45f7592421dca1929f62dd062232f4d9234949788d30c44908fa0ea692aa47e9b094ab2496a928386188c3cf73b)
(br 92
(k 8 5 12 0x524808a32d07f9f89f10a930ba7f96bec43843d2353a02872e89505f1b6a751a1c5388acdcfe21c7f7da6cd20db34c5434a14ea7913e19d0753827cec328b28b0d2852128f91f809cd2621285213191170f143564b229cd3213a825a229f1f665890cdcfb49b3cfe8d2021d430507a6875a4cbc918fb378c937277011d6422232f49c26e766dc7c93b3c22e1e3f47210b0f3f54e48c8e7a2229524253e92750fb9b90b9794d4864e698a8650cae514f0f11f3297c4a94f34c54878fb071f632cfb80b3e5a6f)
(br 120
(k 7 5 11 0x369d44ee4b1718aac88b1d4fb2118a316e28787d0c93bb1642137270a162c84628a22652284c94db3f10992b042b297ccc116773787d3ac2e4224448cee4b071261fcfa16e24ec72f84899244509434f65e4f4eb098587d1163e923436dc5418b3d9794d838914b428a2e865341e516c52867d18a919d8c51f4a48c596c1c1de76394de4ec6f90d0eb323)
(k 8 5 13 0x20c24df6770ee8c95f909592165b0709f6db043ed26cf1ca929119686f9084958b2110e389a4579f69e126cf2ae24cde3063f5f222444c18f8e58cd4c2664272c8eb223419ecb99887a1d7cac861316222233d3165a192858cd4e12125316428724a2363e235827f9d9eca499e31480c8c4b5f6cf9092308d85b3e4a464509b721276316b32d83a447d8511a542889111f72320e88b6e4e1a4a10a1a9c461315022cfe1f5472788909aa8386e264c443ec64324ea47e2b09a68e146422cfe2860ec92332319e848cf20f0196897a9b098a91f196a18ca4ea242442a131921f2d25a62943196694461315a48c539483932534ea1964ce0ea11831fba86172c6448d4da8c94b291141d493090762cb6b265)))))
(br 112
(br 141
(k 7 5 12 0x4dc044595e39d371f083378752424d52da183abf67afb57c8c3e827ea2a1929592032d04aabc9f9bcd437cf5f6cf050a3f33a88831d4bf885878cf51a9b519a88d20c57c3c126a4cdcee4190a0d26187d4415e9524c8317d9ba144192b0fa89d6430713d8191f498329ec9aa0c4186549903459d55e07b4890740d2696a841dc9e1dce68d67823483b19d4feb3)
(k 8 5 11 0x26658cdb2347c43e0f352462ce172521e267234d6a2287230f74d80b94939228f9575350b92c240e5f68790fac887d0ccf0fb8f986a233e032d19e9389f133574b64248e021667b8f8e515b96bec96cf49d8599edcb018889193f3da9c1b50991a0c47d09484ea42cfeb3928cf4d49dc9c859576dc94446b6184419d5f60d27527db721839cc1a4ea25e75136e712f9d9be3e2b253cf4751219b8a70877e8a7879be3e5f918919bc9683a9be42fb6781a4931bc833ac860eb9))
(br 115
(br 125
(k 8 5 13 0x6f06f49906c108d9a4aca62cb499462529893c5565262a44930d1264c81b4ce4548ab6d5f37ab823294b3ce280a4c59a0d2212d469bc8a8da9351994989464b4439369167ae4989170a14392936cdc3b91a4548acdd06618888d1374db3e36c7262678c18d9152c7313050632c36d4c446c613f38a4ea72922a306b22350b1b22a22b032233f0d28549846c24469f432ebe69518931826911f60ceeb3373293720c94a6e60c6c4fe1220c991991f5bc458e2524fcbaca66e932328d93111b29afb3d727f)
(br 143
(k 8 5 15 0x519669d8a39487f042ceceea321e4fc9f9dd470d0a8a7e779dca4ca197a4dadfe1d44ca5eb325f3b639ec50d0e2862462a652e54edb16e1733328d2624d0f15160a2aa337893127533fb2c28de614484a54b3a18910431f4f640522578686dd2dfe1fd2f5c98e9b0fe315226d95163846a8c28d7210acb2e6b2936089b28c9aa6e14f3ba4a462b1b1093b8614888da4450acd31248f3048c56375b11b8aa6c869fe1ec6f9bb2c99accae15b519ec8dc540eb093f9098ab2c4be665baccca8b)
(br 134
(k 7 5 10 0x49c5184dc9e5b1126226c5a65b11a7cbc88a7e978750fe87a9e9618496cbc1ecc33f083989fd3621eb345bcc9788bcc45367e6f3688b92d9a851ca4de9b1294b4d210f0f2861bcdaa398a9cf73b10f979171363499c98a5b0f0eea98f60db2726d9e7f21e1b4a8d659ea3a185196387cc676cb0c79b8accde765449b8a8d0d37aca4c18f373da6d9f1b)
(k 8 5 13 0x454979e6123436dca4c71fe455b6a70b9798cf2e4ffa1a6c33c33e867f9395928655e9e6795e664bd33266cf0de24f533f99f430a39394f33e67315c893d0dfecb0db94841b6d722069b03fb3e66cb1733d2b24ce7a6172865ccc4f6c64f66649eea610699887ba185ca4e6675848f30f6cb15edb1963cc8b32eb21a50a650c24db1ea22446dc0e2b3705a686b960863cdc2e5262e51acb1264dc9d9e142cb29b378ac6c8893b8a8f322b3b4d91533d96276f11e2a7222678db8acdd8a3c48cbfc3fcd26d8ff1d43f9468d658770feb91ab0449c96936b965b3e8650c4991652653331e227b437fc9d6701))))
(br 109
(br 83
(k 7 5 10 0x1192930714320f4f80cb44664f1518a41e9247d259881a58b0780875085379073b8acdc65a4e1ae0e80906287074ec2656e3ac9e2b2912923527028e9e8729e57dfe073192bc492935908fd0d3259f848602692462a0dea59e44866e7b0ea0db43378369941b4ca993dabc909fa3f5219299e62ff16e51834c96424b440642215465f9184293b519a4758a81d4ce35171498a334cc437c7e0eb9)
(br 87
(k 7 5 11 0x12536c8cabcc49128612b5350cdeff12543901464399e4654c865488870653da64ea0da889e252e364840cb598f9b66ec949acc6090f40c59a2a754c8794a83ab0421e653aa64f64843ec543790f1be2a43cc21f4eb3145b2c498e6908932468624c90a2a1843091e4612460dd6635712d0754acc6ae489966efb)
(k 8 5 12 0xc588bec87accab8a13aa0c83834c1d1f358a10a66f3a84ac1c98c7c8f8714991c87842c947b2fa8413c739f839c1e1e19d36832bca410a2ea6c53e073192bc4339f60925f83869418930ce60841d5e0f7520e85041a4e0e53603153a8fb05110cdf1f35ae440cfa4c5e2142819f419c8b65a073112555e62439488520c455968b5c8910fd0f70137898a561e8b131878fb12a94cc4de41d4283308509047505f41a644286f4953165bc447cbe0518fa2e2ab935adc55d4222b1b6285145967182b908560bfc60842b05fe0699dc062b374d865286ff2af510de2866f7f8931e5729b8f8b91fa651119b97315146486227eb05f62e4949724f0c596875879fa6526e1a6464fc6522224cdf15a9cc4185162e465455467ecec4966232642284379a61e6b1420d2619689910a509451624c5090a96ca41f5431b27a0e0e9f)))
(br 125
(k 7 5 10 0x1ec9f0f6af2348a8a24390d579bc338405670d182b9a584f8da0c9888a945062461a4bca3949ac3b8514189f0ee834c5fa0e67b4898427b279789ac553d8d9155c93727b1b0d21a67ac12a2b380832e2a215822cd0624c59a4439329a460883598c146ce68d9492f1664bd970d182b90e6accde627f)
(br 143
(k 8 5 12 0x9f28c4ecbe329fc519373fcbe136349fd667d0d222265a9ce64dc17d37737fcc422c87288524fe9b0ff3fcdc8734ae40c19dca4d626f2326eb345886d449d923299f87d4c49f12998a9d46146650888827f598f67d0c2196f394cc42ce0291399351672908b9b94da5cc5497fa343d87b308498918ac6c1ce767b5382e62a8b1723f5fe246074b0574a94e488a6c061a0a760ca450e2b495ccecd614ea308d9fc5f5c9229325243e023d94617280b04fe694d887ae454d731508d93c94ae582292b98acec8894b948b75ccc5966f)
(br 134
(k 8 5 11 0x39265010fe2a22f9fe6e4454b808429ac52c5191199cdd0f989ed4e126cf14ea314653853cc56f0f0f35983d994f3af8859b92d14359ade1e7f65a34245260f667c044eccf80d3c518cf1ecff37348932147b10fa588d28c9115f0f9dcc54e1118d94b2e652c114321e51cdd9f5925e4bd4387cc5966f0b31e63929b0108219c299fc732932860b2cc23cc879227b4c85963242cc465c3ca22bc5793f113fc359ff0f08586535abd669113619582222f3599fcd283)
(k 8 5 13 0x29f4917c3d85fa7a0c98848c2e9e2168339a9c2f91113fa7c2c4be9f4941acc454b397a4e1fcabb3eb210a1dcd28323662cb0a3174d617c2f8de5d4d9151312f86f2e9fd96b92669a8cf29267acc3049f18232d9e6fa1df433e8727166bed3e520b397a934f8a90352c4f996a49bc60a5e3e87f59a0e7b1b14e27cc232c2ea9d461944dae499115a19a4fe2af592233507b32cc36d05f3f8cf659cd1a2229aabc57a9c989822228d599fd060a28b0d29b206cb123578cb6791bbed0c1dd4e11b3165964679f4df371299d8c153846b04349733b6583fc547b13e53e7629f3b3b8a388a6c26d9ecb3e8a726c8d91bb19495466e4bc9ba469a2be473b0b1cf57206546b2c1e4453fa6cd2c10ee1dcf24a4932368d65b3e8643c2be46083359f623332931b0693f8ff091578fe694189accc9ba6a7f46c9d6701))))))))
(br 70
(br 101
(br 135
(k 8 5 11 0x22f3b29adc08f1b21a535b8e53bd7e11bab8a6b71ca215debf96a0c7888dbd45c88929cc477afd06237075399c37853ced1b728e54362e26729779b6a30c23d861528952763665e25e837aa943297246e4221b2d46deb0712f3a83d4bc1f9d5cab35b9292e49ba1ae51373d666256764a496ceddf075f8e52e4a1cd49286f3f4378e6494ca5d34d6486bfd9e8b1316d8b5d0dde29f1b262a7b6d6622cc121a25b1f6daccca42c7892d9b92988bbc495e2db33c98842a0e8223f4114342c35cab3398ef24267a2c2cacd727f)
(br 114
(k 8 5 12 0xb313b779f70b1f6167338c8fb96d641f51f88982116774059e08e8b3f41d4d28f93554c897d9fd671b11f88845bbeb233db2304464decf51860cec1744767863599a49a8b3889f4ff3729e8f8772ce222151196832d0c3aacc67a763e9670117e304b33fbec1fd665054b1f8d82cd9e770fabf0cf45b6444a8c2a73b5188cd45111d5667f9b9cc608b78dbc4858a733e6230529076888f367cc45f99e3cd4a0bacf988dc7226e49b3db20d6bf129117376799442a9d46166b70f626473590b31c9a44b441c45667d0a31e73339cc4ff0d)
(br 121
(k 6 5 9 0x26233e6e5cc6445c7c8f931869b4a194314f1f0f70d9d88b3c444ae445c36632116e47c67a6f273285bd0d0d789fc2766f839111bcd223f035b919267071fc4a537142ff8cb3d16d9)
(br 128
(k 8 5 13 0x99c8460b9c8f92f23f2d6c8a6a2f4390873116bf1dc6c99ca99fe66b90a6d0c20cf73390bc47da662664233c679167a4465a20c4b5734129e9a29c609fc3e92d839826f6dc6c1732124317a18b49332124a88ae4495df29998a70da6f0a1c95667f14e96932d98dbd45c87f182cfa1a221d4b725a453293516f4129c2dec711236996c89348430666b90fe49bc5df27112bca424c9820b952cbd170a7909731fa68a714f1f23e29e366f6d92f20c45a9a46e226f096ae60e43445ae69abf21aa76c860c8453642b903dd3642f17790d3d478839c6c789f4b9a6a241cc39d5c6534972c13fcec8fa4e49c6724e8fd44fe4bc36d3433cab3d14a4d59e2972f22f35a6d0db211fa58cea714106da6abb43929430fb358f9fdb6ff)
(k 6 5 9 0x1127f1736923206d0ce898dadcde2a22ce327a8a8a169f1b3fb6c8c883c6c8b378fe117072e47aa1a775fb6452e6e30460cdccaef)))))
(br 121
(k 8 5 12 0x7559c6c304de88949aecdc5293725267c6d7e732762234d8d87f43d662fc306222518242c3c46d0a46e22215379d9fc2c50a7fcbd062cc5b9fe910ee3fd0a28c3dcce233153c349d8892ce36224b37f88927c3facc3d9161d48b24476779b92d16eff08951afc1ed16774a88da444de762dd517fcc54f1f1370a71dc771f23f278d9292330113132c7c7887294c3441966a50bf4494e1851f2430d50a1f113d8851ec3fa0c87901788b733ccab345b9c4294e2943da9e0225427cdeff13e44ae444a9c0e69f8d8ff3d8a53fd16778f9333c4889ec889062542ea3349b5a2c5766e296530b0853c5065c87d9bc9c9396e26f0f968b714a21edb4f266524dc41a6e732aa96b1cb988cee0ed9)
(br 141
(br 89
(k 7 5 9 0x8f9067523e3fe02a70d243d0aa786513c41a450149832a4c42869a7c3e3e7f0db3a9320ff1126602e10c10cab7888bf8f91f133010a74c90a754883ed1f1f692757e94310b0d16e53c7e1e24c96c346090f8890640c772f88fb04216be7b9b9cc708fd5b91f6083eeb23ee5b2942994fee5)
(br 65
(k 8 5 13 0x4dc32ac47a8617f8d93ea1abf0751f5fe4f26ec721e6c8435b311073c34f588d356e8913e1faa10ce3fe33436c84c94d88d9c535b2f54646c83db66327d5f8c70c7498c73a8a750a145f8a74f98e999b8b70f56ca7df72309e21a895f8e73ed6e27a498e558c34588b93fbed0aa5122529190de651227b0c7a4addfa21e5bb1d322dc48a4c4fbec5fd3416e91aabf424e330d4283eafc3d875429bc4fa4dc21426cc648b0d933a9c398a1428594ca7db7072227d89309f39a85b618e72bedcec1)
(br 83
(k 7 5 10 0xd98fbd4acb947aaaa445ca23eaa94380ae423ed980bd69a8921e1fe9f8c84ca9b370ee3dd0e0240433867a1a7db7230de5b94d11f969eb490934288563d553e2645cd36020de63121639ee1e3641d5fa9f0d26cc0480ae5b707)
(br 95
(k 8 5 12 0x47c4a9725659f4327a25a7b8fc048ba8c22444dc4de88a7c5cb9ca68a39b9721fc50a6ea3b187f19e3f434a160e41cacb3c3f8994ad26868b8791125a28c772269b1f1464349bcf45cd34ba889be021423a9dc1d49e1194069b5b7f97c3e8be308859182f9cd6e1f45f37c1c9a88549cbacf0de51a253ed911950d9e0d2a34348ca3efd091bed0d2fa16c63ec1cd4689042d26468c97c88c048a2245b88951a54504b228c891b23b9ee3f0113380c369a5648fa66a307b33e1a33cb132a166ee5)
(k 7 5 12 0x1fe7510aa51ca39e9a39582931321b28537a7c428d9458b78090d23e86a24465b224630a8cd27d4f8d92dca09232464f7a9c29fad90124c1fa6f498184d27d0c1aca8451a25b636cbbc8c7e9bc3d4672fa848925ab96ca7ca61227b2028b03aa14769f2a2808934fb84ef072c670850a8e6e24d7228c51b860228c528be4aaddca1fa49c1c42b3c528c124c609d4ee44b94b19461cca1429074cb653efb)))))
(br 131
(br 109
(k 6 5 9 0x4048304a9a66220d42ef2770f0c1508a1364fa9f088b65013783ea1f5d07d80cb53e651261a6024b429f1196c04856c9274b46ca15221b2429d61eb9)
(br 108
(k 8 5 11 0x10d54cbf21a31d534185bd24a73d61e7b20254e1e214937a91f23f5510a214d30faca2c12d87d24a6a5b5b21ea6bd4f629a912ab5b21e196aa69149a183dbc69af545c8c52a6e16e8586919232464fa86d349485fa166e4dd0d41d55224844cca49f8b948c344b64626478c8c9ef508539a6e21b4d5cc9d3f0b13721a8720c9b9067ed55222142168673052cfe524fd37968732e64e9123e5c9372e64f414fbec94841d461a4a424e1a9129288d053e4a42fd0b37252a70a114e524a6d29f10a9188594a0eaa10b0d3c4429cc4190ac710a2db49788e620c7aa9d8e7b1fa184be0994f97e5e0e6994aa2e1e47c4ccb45cc46033b)
(k 8 5 13 0x15931c5258e80a1e9694910f7898ef5090bd6035b999ec3c5061eb011eb0fb595d2522e55d8895543dea2035b96d0c4057225b0178d345cad68c95d9b842c3d0178d26468b085398910df010de42abb0f78888a149114f0f638c73f4219253c667010c71cd2b0f3d821d0b290734c9727889bcb52301075429374a52b0f45cec4ed0a9b9221cc908a344bc498a5aaacdc9da5b294fc2c87ab658df64ec91beea24069a1d4909013d9beba0fb42c8c80d34ca2157220d0f23e8891f2bb49adc8c2c64a8892220e1f3b2b612675546766b0c24949ba42934fc2d8ee1)))
(br 125
(k 8 5 12 0x266472d12642ae472c348089372844a1d0127c6d5192d43472adc1ca59ca56e8524659a02993288520242b9d732f0aad766e1fd722429ec05ce08932a8dca0b9406433b07f5cb6c498ca24d46e5080c866e4dcca09e83242419fd72e7a184bdcf2131d3713b908a7c866f01396aec116622e7f31cbe26e7f31d82485235b8c71b34b3b84cb645296610f3b919712ce6f2d808c718e6c97cc1172126b96d8896cd044dd82709b625b3725adb5198e654fc441069f6c88c91967b6572fd)
(br 126
(k 6 5 10 0x7b48cb321e91c7c0a4c3cd73b8fb644ee4612d5b8f73b87bbc10f52443ccf33359173d779232771f6cae427e3e1674929b317290f29db6ff)
(br 96
(k 8 5 13 0xf131d0b0cedb1261a53343d035c81fdfe957293b13e9ba1a4ecfee53bc7c87a02202f117280a1e870b741943809fdb648d0b2248590c3ac3c4c4f6859fdcab310a508a12867512117269444d6278f7011113f9e2e54386b2530320689285461dc30a84285e221e3fd2d726b0ee1dd125081a666b93c4d74124a172db8f94224aa10a5cecfe87ae450ca4d6654f86dcdc6527643d42f116e91888a1e6b9db1d06ef)
(br 136
(br 109
(k 6 5 9 0x1424496641a1c3e9069f21e80880a9db2651662ce1e2248fb642261e47db36f5bae4878539664994d6c9ee02ff)
(k 8 5 13 0x6c89690199b656e20c42b961a0835bc040e6b799906e57f8779b30f21e29db2e51011ff0f5393e24eef21eb339a6416673728b34b477a5a731b2b991ade96146c713e29c31d4e5cc3e3e43602d9101214b73997216f0f63bbc21ce6364429315bccca09015f94ea386b96766b0ef4f8265df3b878b10caa3728e5242ef0d94ccdc394d99b9948788fb656eb99185b9ca3bccc5896e835285924ce10874c8731956e25f290b2b1878fee559a2c6ca1a1b29bced8e47c5f92d44b8431d4ed90e698883639371cc41b1e76ef8783ebfcef3844ddde70cb4a685b8fb4d7fb66020feb323e22e1e2fc8796d40e76a7518b317cad966e13fcdc77a5a162a30b343c3c599fe6e730b39b9374c85ba0cbf9988fd348fa1c51cde770d2861f56622c5bd6e1a0bfaba95318f9299b9370bd9fe6eb381bfdca7b))
(br 91
(br 146
(k 6 5 7 0xa521642c85a4e127321e43cf62032f459019dbc44c46b5093148caaced06c70ea4050321e851de87a85e2db)
(br 166
(k 7 5 12 0x246f522e91c0422f4f80bc480bfc485b24ee0226693cc5cb0d2028c901459010ea85202f16d82ec35cab3080c8db24041ee324ce02d9395fe2033b1434ce4280b6442a4ee586afc216424043d5124860317101a4a7a20321b38f5396864cce598c8de263bbc4b5411b691b590104d54b39c8cd60f6bf48e02d90a0a9731329311fd2ae57f90112280b641956652b961a27d8f1f)
(k 8 5 10 0x394364909cf0daa898c35cb5b17263a02818ff1ce12733a7c35cab305f59a7648c63899809adb22cc59a46ff14f59c35cb1f14a969ea25a932157224d014c44c53ea178841cf4485075563bbc3956639c4f63ed95c850bbde22e45ca9cb31669386886d5447d0d44a7c78a1ae5ba87ab64254d9879b473acd3221ef113d53bbc1d566b906d8588b1ed7e246932c5de1fd0f1621fd4ee5599945c9fe9189ebc5de4345fcc4a50f153acdca6b0fe0b2d95f8918c88599452a464f65ef1778e50ce9386a0d0b43)))
(k 8 5 12 0xc712d31d2998d643a858cdcca26277103459ac3da9de243d8f230fe2e8b1919231632d3287743d8ee10a73286b1fc87acca77889f29dfedb0f67792324701116b31b209e91598ff0f7238088693d3787a9c47c3abbe469f328832cc9f43d8f2f1018698e0df0d72878a770121a9bc3ca6a624c65278894ced3186b954e06d37c2c58e1242e5b37109499010d6693e90145942f1216c77793b10b87b1c43e6e09599c3d8e524f5285e2133809e224cf114291d7480bd65265458589125313f29112949cc2961ec785bbc448a732893284a778b6e4aa3))))))))))
(br 126
(br 127
(k 6 5 9 0x29de72f143034a0d0b3d4fc8c5b8de4bde64f4a5a7e471f15e3053e19620d6727648b34cc9f92b6c04d9d57f3d08dcf57e254de910eab3a48a5a460a73aa157e37a6e62e5)
(br 92
(k 7 5 10 0x464b708328d0e1a51723116b3069988695245b88343c667a0d30f098c7c8349addc20a391937312449ea120decb12334a6e630f778bf1e69e879b3e92889bc799061e6cf889a5b29517e2470f33dde48c87b862a21e3ed9e43e0e6f1ca123075bafc7d9078c9a5b285)
(br 99
(k 7 5 12 0x16e3ea842864a0fa9f839237d9bc8b91941e4a466468323648c7b53858c948d8509d5921d53e5f13b87a9c46cee83838a4a370f14e64c8e3ee12961374b879237d89ec45231370f2424f692c99dbbc1318acee0e26c4967e46e9e7b6c89ea4b3b296446772377858e768dc1c918bb1f1418389da8307a7b6426e9620c8f9ac3aa6e76ef879e695)
(br 112
(k 6 5 9 0x4b44d4ea49d2403b3aace931f292588ad8a1a497c588ea8383872a925f8fa4a850cf9e91f7291f41e1e95)
(br 114
(k 6 5 9 0x1332929794319f4193b645659e9784beb6b3a09d45990632e4e91893b6493b2ce73d25e20ccb9e8659d43f9620fed93e84be9ed93aace8257c3fcb46ca5f4fa4bec6083b3e89e93d8cacd231f)
(k 8 5 15 0x48c93887c444f89fb1d663e445494dafc91a8446622466468307fb1859a3e5060f5913d5b83f994ba0bb3da795349cfb05d59c968249523282b78ca4483a3e14469398cf2830793a7d7e29c2ea4eb71275bc1d2350923277071274ee0ea112283c7c41d3e20e9fb1becde48c49488927275989f4f64719246fb0934ce321dd53a0c1d068507dc46462146f8391f0dea0c1e1e1171f20ccf799350fb6792d839744586f3a92327a6f34c64509f63ecba9ad052295143246af2961fd074f42848c57aceb34310a99d3d4e20d152559627a8318269929274ec752540c948a84dea71410a6a124e836c8a7232838a8a162a7e0edb))))))
(br 134
(br 114
(br 66
(br 65
(k 7 5 12 0xcb14a4a44451b2fcb4d2444b27f0b7979e644a445366ed90c14be521a4f32cb2f988f31272f2252246459ca5b38b0f61d512183290f644d64de29ad9245260f6d98894c859315050b598af43c5ee767f608411b23f944878b33fd04879b27b658a89fe2dccb98ccc6c951998cbb1c9e9a2633b23333075082a55c9fc5ba465e1ec59d04529226cc66373d)
(k 8 5 12 0x51a9451912fb0f687acc1c516518773fb2c132d913b9fa8caa27ea310f0f98a9c578b13b89343c7da8cbe4a5962232d07b4c9232914650e1f31538fb146cb132a72626c9744c54f110d93488dacd22146a798a4ca6651229f848ca54110e775c8c127e608b728e632f1831b7d8911ec4dcf73f05d87b04878a1a8d0f0ea6b9dcc54e21ea5304a69430ef3767d644a54622e1f31659bc50e52294fb29a96c6e9e444fb16ecb98832e633712d98cec9f93b6cc448fd3429d3653676365974306ccde9b1bc582f87b53d3449d9e28d4a4cc6b1273b9469acb163a087b26637d059f1b9e879a370f2448cb644888db3d466f09b6c92951c44a6bf))
(br 62
(k 8 5 11 0x22c404dea313164936cb094b3c4f5ce65a9487378a51ed06711b21599bbcea233cc916e2cd92910599d56e33d967194824566b71a4a193b7992752d96c90912cca39789f2e5e60fe9b65976637510e2532f1964ec79b9cfe83528244d6330d99789bc3c3bc9d966506b245e68359a6432cb34587b4c8cb099659ac528b332e6e7f6489ba2c9b9554db2d7e1ec87112196389fcae9b3787b1ac59b645994a7f0a57987b3093b2cdb2294b33fcb50711)
(k 8 5 13 0xee8b14689116265f67f0710e232cba6b1fd6624430974eec926e223011e6332e8f3237014887b0f7111463cd113f97512bf07b2025fa445a47c47e02658cb85a4c4450132d368b07b2b84d9fd267124479a24ba6f0cb979122bccb998932445a831062a922504504ca91599194a4835295924441a9481ace3624448d345f845b9d06a529e938d923e93a188cb243d916e71ce83978a0c0cd98dacc59840d4e40d665d9792722f33a6cc56e17ea513f949dc9b848cdd338c8ac8df372fe53031318c8b794b9c294919485b9feb3a0c7de6264265672916633d364bc7f4994c17f419d8bf5c8832b28b87871564b93fcf4192591bcfe174a6cf5161fd372674d4dcc59675)))
(k 8 5 12 0x12146ca889f9ee4248444c6de28503fa0d324fc25acba1cc50b0f059c048dc3d3226c26e5b0f2444de5a0bb354de360e24ca44459fe3f5914d3d8acd05133b0fe1ed3b53a5e87cc5e6c525a10ab19dcbf8d86d3886f1724be422de4efb0996592d9784dc869b3b80823eb98da6c4288b3786f1ec8b97b2e1e1ec9da028b1228088b224f6b3022477378d93b404f6bf2620df2f1670f45b2c1d4ce448493f8991c8cb1121b4fe6f3da6de60de930b197c8497c3c43d96a684da6422d62cb97cec5b865933019790188bec3f87f0728b97bcc368484ea8512f36a7b69aa84488b3fcdc9bcede625ecb87c6d06a51295b8b73fd3e2661e4cc83ca49a824d6735a8a431b1fe1ff212884f21642cef2983a7c46d07ac8b1a8897cfd07bdc3d0a085c960e41d32910872e8da2fd67010de545074cc3d8ad9))
(br 62
(br 101
(br 114
(k 8 5 12 0x8915e4509b3487f2cd32790fe1fd665287f2965a832520fecf8d89b449bc5ca360a594a2eaf6c88a9ac89518b306f4282e9bd2a1cd33153fbec379494492f49e2a49c1be5e93c55e206f9d9930f0732bd0643ca337c2c85a4f152b21bd4acf94844c44378a388b3c296528885186f3fd565e4464f159bbbc9d8b3a08bf1126f4d8b35c822547150b3a0c9e6e26ec926a93afc51966449fc3bd466f21817ea52ce831b0b3a0ae42e4c93f851a957e4a4a33790e7a14b29192296528507f8da645fc9e5b1f27697a2e26a28cdf15428a3888b31922e8bf1dc219bd463c4b3324fe859e95932451c465b31)
(k 8 5 12 0x1ec222db9887b1293dc55de107111bc1bc719492999bbcdb83c3c3d9076cbcc1d42de0f2977b2422c5cc8437c3e3e28cff8090f0be830731ac196b280a2d92af6d899c3c8b111484656483995c5887b2babe1f3712a32837c86020aeaf15e20c735f8de95878af0ee8b64ca5de1362bc57c7e1e2bc9b809bc4588b838490929557a0db2a524236cb3296363c46d236a51fd3636c8bb9c77888a2cd24c9e46da521fde2137693c44c87f6dc6e5a831b24ed1146d366f80903266752228b222599fc8b8a510796a651194bbd9225eb30a39dc1c46e2250d1b90dec789773c6f73d1327383fcecd99bcb61ef5))
(br 131
(br 109
(k 7 5 10 0x11683264459227508b80a3228d2b1b10621e8b4aae409ec92154219d0620d72870a3808c90733890a835283650b23050c8c809bdea531b20e27552a0e360e2835c8648835288312d32a8deb350e628dea6f14241886484a544a166e9f)
(br 108
(k 8 5 15 0x1292929389994db40d6af4c9e72d3ec3cd2d0eb234aa84a68b724e8cd36c62643d2ee710e65bbd53e0d29f073389ac4c92a7b17217cca214f54aa2e1ebf0f649c5194a2dc713dca6761229f0a54fd55f61473721e958d8799ec42889aabec93949b1851a55e70b11f26f27a086b10e28de69594ceeba216506361a50a9f10a0bb4148d8c5063646d119dc044a8873b890b1cd64ecf6f3a684de771112a48bcc3ccf61a5418d84f9a45793f679dc065a6f15ead8afa989f9489f8c86f4452a14f4595ca7ae4f11175331c27d4a78d0c2bc429329594cec429323789952cdeba2bd5b172950de2bd4b194469a4884cc6c63a7f3b13e528f563c043789f52bce5a83)
(k 8 5 12 0x30a8c4190f45885116bf39c6c10a8b87ae4428f60d66f06b9dc3d0151b1c1ee4243c4ccd63609f9ba67216391b4444d63f51a6bd40b4b257e8ca1f6b3d841a1e85458a3111316b2535ea3d51118f2dad9ec20c7a99652444b180878d0c215e25c9a45ca561e8b918f54cd232e4911ea4dd061bc8acdc78a0e9b5518e4de3215f4f9489f0c2832537f96b26160952158e3154d78cc51103590b0fa8842a7c22e6f0f10b2f18e264ea10664a146f07187b1cd695aeca43598e3c43d90c244d66f8081bcd69510b370e242ae4c787cb676ef)))
(br 121
(k 8 5 13 0x1370519ed7f3319e59c9c2872f0739b87b99afd4b211ce2e559ab8a7c6c46e9ebf678835984f9d459ae40b9ab9d427d7e615296667cdedae506f19e20ccfa7c6c26e6f5299eff4d8aeca4509073714241c9d66d9093d746794b37378b31213f8c0d3622a5418a52cc1bde29b73c044a91b5c89b27e2fd8a7b2cc90832c666e5ca96ba137310fe8b4a4528a593c6e5a22c45acca107ba685ca567e0826b0929b529bdb20b949e322fc7726652a508b6cacc4da363664e98cb5cb1f)
(br 141
(br 65
(k 7 5 10 0x738e536632bf2bc6ca322228b7a84f91696bd57e0ff11091aab9c38b95f6b726e13f19528fb2cc454d99b85713c7dc5d36252fb96a94fe13c8aa6ec74b4365ea8b58a146ca3227cc79b89f7d8809fcc78a87521e43c9e8cafcf61ea3d4af170feb72fd4a2c48c9cc34a32bf31d6699)
(k 8 5 14 0xa34f9bc4fb8451b9c4286f4f844ced46e50858a867d049f6c848a6a0f74337adc379720d28b3fa8c3fa15ca36470d8cc92a6b19c228c519bdcb150a372a94459b210a94b954a710e18a94ab98f89522c2542152ad991c3c1ceb652a7deabf22ab1848a8c4fbd5c20999ed8c4c949518a337c046791250842a94de9f6c89114a7f0893f8919bdb29f034a14fe27c5f8854f975121fd32a372bec53dca0dee58f89f7a90f27c91a846f9b8851bc738279ec4ca95eb0f0695190a3c89bc44dee54a8f514a4922c33875248f439d9e79049519bce243c1fde2a318e31d327980a6c4583fa2c798084491939abc489fdb643c3d61ebf285b20fefb0853fb245b889878fe790493ec3a8d91d5363d38afdcab3))
(br 136
(br 155
(k 7 5 12 0x6db249f166b914a64845b249f1929991bbc6d93e1fc6295e7b29254ca3aaa7ca5c3ddf150cf4fa32d91336c891d24891467377b9443d0a33c85398a50c283106405327f06dced3e36d72a31b70f8acf4519065260224e6f0ffbac05b34d08522a566770f2a628eca0f73bacb95de19e652767b4a6032d)
(k 8 5 14 0x9d9dc339429b1b650acc738acccd1f72afc1fdca4c426c7b38cee1e508a52069b13b52a7cde48c87a1c50e468b246254f6db64bbc6d91622d6636445646ef529330d91252a4f3d86f14352a2c7794a59c065a8309f04fd2cfe99778132afbbbbc8e13efb1f6459c427e76ef1de72992475f89f0f6ef508a53646c9cabf10f90992ef378a521f3d14a59c04fb419cc3ed06265de12377b24266668facd2d729ea65202107016c883106b347dca8186f07b80a6c3facdb6ff16e3bc3fa8ccf879061f66f16e83106e720227c8b2bbbd4ab9))
(br 91
(k 8 5 11 0x1011b27f192951324fc6c9cdcb3d2462cc9913b779f6a57291f23eb31672380cb45987f43c9520d4a22c41a95b22cc42e1e43cde41a950ab902fd4a39d665d8f848c7c8cb6646ff0ea3bd4a1cac94286b27c834c8285eab3087858853d8a314a6f2768335bbd8e0fee50891fc837db9c59b641bcba20d4a2cca53f912855c8912248b39473931364d71f7fcbc3d56648c232379ed2ac91154b52a83779010ef11f9dc06de27eb2a55c88fc045fb65ff4d)
(k 7 5 12 0x2770f048cee6f80bc414ab93788b4ec9b245ce2633706f35ae5cb1f09f528859183c516e51ea22a8511687728611ad3f233c942244b10be27de26b18a72c0c48891b18a4a52789adcb0b37bbc3950a52898c7c1b25d72a166e2632312d214ba8904fa026b37a9572fb0e74187f0837aa6c4f8c927cd6294c93f89f0d6294fe8324bbde21f62466b77a8c7d85f3c4f6af0752fa7cca3248320264a958e99)))))))
(br 54
(br 98
(k 7 5 9 0x12a6f10e21ddec90af8d84ac05fe8310129d2a2bd224b464bc50e1b68da541be4a1bcdba6a44f70706f809f643e16244ca2168724a917887129c53c6db6a307b276731371b8f847cde47dff4d136137273790711052a0c52c7e3649d071c66f2d14e388a50f64d9bde21747f8dc95b2f3)
(br 82
(br 65
(k 7 5 12 0x1534dcfb10adb222358ef32d26650fe49bc460877ca622398c178842ca44bdf711649e64dc733c4918cb4a6be42de6d9929dc4bcaf498fe32c91398809254c5e67f2449ba0e937892549c6cc44658f56c9dc35a45fe1d4930e7579361829b3f91c3f922b38dd34798b38884296e6b364e606b3eddf11a791140459bcc3f9ce6e24cb726235bcde210149accfb8dcb43598248865c04db11180b65ff3d)
(k 8 5 12 0x3f87f35afc799dc518f33b8579ac3586b77b2443d0a1ddcebf3d8c9038bcdcebf3fa647d8a8a5a653887dafd322fc6b878bf3cc659ed6e07a9947ac3dde202bf739fc359f648430bcdce7751a540e2e75f8d90de39d7e7b5786f20646dcebf115a69de7711b50d7ecf1255f9ad461b27717e7b59a444c9293891b28cde1ac4de76fb1e34d0be39ccb1cf1f3ecee6f808691fc47cca6389798e389de0e1ac264639ee76778884a9cd96ef64a4c47cfe798405034a4d72511b79b9d7e4947f9e34d1e2ef0413fc3c47c473fbccde9b))
(br 74
(br 121
(k 5 5 8 0x379cc9685bcb5231f034a0e2213b3d9a4a104ed4e73a6c7cde47dfed9)
(br 100
(k 8 5 11 0x1fc3ecfe4854d839cc2131113b8894b2dcd74d8f91511535d360ec7115509117d824e3f15a68fb29a8fafe7b1b21242501a686b2a27b7f87d9cc1bce7074391f3d531196ff1c21cccb37c6cfedb2620be9320249ceb07126cb3982badc1ce7a1f73dae9ea49cf591a63110d61ac5086f49885359ce5b07949312469884748e9ab7101969312630b1ae530720626303a5883098d2c9890f0f949ae762475d7dc458eef)
(br 128
(k 7 5 11 0x3bc20cf66dd343bc6f34a8c4385366eefa58753791b0feff4d8ff46c31dde48cc7246d93bc9434869778c70ded93b8ef88d345354648d4d4ccb63e18e419d4d6f517e9288710693a694d0fb8dd76221948f8ca1957f1b2a2c74c846cdf433ed46e1)
(k 8 5 12 0x85bec58982424c17dcdc34869304366226db2e6e730e6222d90fedbb6c6c8d937888690de7b6c81ecee2de672516998c8c84909a6909588499ecd31177b1c31d6e36e3624f1b18eb712383b648db6e9a2dc7dc6c8d9a48d8b78488fb1dde6cc942de366c8b709b379435fc6e3e364578b78f8836c9b71b83d36c69124677a0e2434326e91bbc4a5de46e8725043b66768d8ef46d5e1ec446766b63c1ef636c63bbc378eb07077a6e5731c8e1ff235f943252e91f2770720e4c5964ee2232c99445b241c98985b73724a88925444d647dce4449dc1db2c706f36e9e132d97ac6e5a46c98bfca1a371f23e47c41a14cb3484dc8d32d92a688a361a4419ccff1ff0992b6c2dcde4951123e20e23293991f2771163bbe7b0f))))
(k 7 5 10 0x18ea11fc9e8484fed92373dbda4c248b253863bbc7f499a48d93d31c90827bc67b1bbd9233b9d46c9114bc8dc1c449ff23bd85bceccb1971b06f638a1c8de2ef16e9f9430f159d2646d99e86f39c37a265b0f0a38f88fc6d570feff18eabbbe7a246992361e29977cf4ea42483cb497a1225e91adc264d70796bbe52c9))))
(br 46
(br 150
(br 82
(k 8 5 12 0x37b64928f312ac7379b7070db43cca395e22dc2dc89a6b9442c3d7221e65192729dc4257e648d4395e20ff0f5c91e8641c654943b96e48c919bdca50d112161eb921ec735bbc378f332d7e36c565970f1276cbccca26c9e8abb2e62e51b642865a6cef2fc3d723258e3cc1dc8797cded90f36c95f2fdcb4f19639527278dc7cb4af26483b972ef1729b238909ca6f2fc73b1c5b953a1ae63e4bc90ccc17f33518692dcfeb919279b1cd624d6916632d26d924646e3e1bd53a1a8c2fdca799fe4e32c3f9dcc91de146e73787b1bd6e2e4ef3f91c4d89b41cb7779155f837936a31e25b9fd726b9dc045b9b66c91b4c5ca4dc90c6c9b83fae65e484e58d97c63a36b70b74cc9c5ccee02fb)
(k 8 5 13 0x1234922331013f7b8dd647db86923ce62892622e45cb2c7dc6d133d27627711779b653d6b445ca2fc7722c91808d9131858a110f98cecf6a319e8b1013d9227f7987f1ca37bec4ee0e649e6a13993b262cb043cc646b7112838e75bc044d8b75f85ba1c67a6c2fa8cdf0f5c8a1222839ac1ae22c91f7011f6e721e285e67d883bce76d96386d8a34dc046cc1c3957e648d45060ea12226491f798991075f8fb37b6603271465f9072e4fb378509be1e285e614f076d8cf1131f112fb72d3e3695))
(br 158
(br 114
(k 8 5 12 0x29cb3052cee3ecb12250c2be8691183317790f10f28cf7231129142bc4246bf122123494586ba5c7d6eff0a58590f35824e1629c9b429e41fe761471f48d3612719859bd820e248ddf0b085379ad6e1fd1f08ccc52a2ccef43099acd272f0a3428a310f37b052a0ff1f0fe1fd66791bd27410bf4286b608459885b9e44291226e62bf8b844afc81cc63f5765ae4166b96586936465a6d7e1a49332c29e7665d0c2fcae24cea593784d8e765b0442817d0abf4d885122a7399643790a0decf2fd96215b22143ab3dcf430fe0fecb648855face321c3772647097228d0a790a599afcb59966f17e17f536586f2a6bf39837b04b35c8d993c64538e14489b0e6a78a8bf172791127fa1567498f87b28c5fa44a78c9b19fdf71b)
(k 8 5 13 0x3bd8eb746c678b95b86cbee363ed422e47fadc398856cc6d7f632367d92336cc746c304ef5c9ff4314649dde639fe6b2223663646d8efb37c044d8b946d25658cb508cb1728dc7ca1132246853fcf6bf6c8a1a371f73891a66b922249428db71117937659bddf0f1111325bc7d8e1fe3607f53bfc53c6db61113db1ddec90cb6497e32d1121f092164ee1e47ca3af9bd7214649d7cc96388b07f59c6db643c1726b4f8cb87c7c12b1b63bedb24549395c8b9378aafc2e432cae5c9be3f0f73a948a9de3641fdb31b0e73c911649cd323ecdb3645f8db87c946dc6c42d0f77bc546c5))
(br 98
(k 7 5 12 0x8aa643d9168d87b9d87b379117391b1cf15b69a43c53b458e75f845a2b3b37a9415e8b83878a2c365e2a337877364ae9e21a5596ca2d7e9f08da9e0641d113c5dec9021e4af18387b5388b1338f887a19ccf1137ac88b224ac94b5d8fc6dcef3)
(br 74
(br 100
(k 6 5 8 0x5bbbc48d4b5bb94838ff729dc3fb2c26f1b4885bb1c8d8a763de435a37077083fa9c53c6c53cddb7151b646c1fe5e2767f9bc55c301)
(br 95
(k 7 5 10 0x3fc2c71f8ac6c8a9158db842387b46e3ed912398888cc66e224730f6ff030a2dfeb72a293a6207399cc572cb09db64bca9315a08a5386231b8fb9426e365449b9373862b232225b9119b973332be1cdc26cc6e3f010a58fa124c49fd0dcaf3)
(k 8 5 12 0x1221ca7b3f996471e6848799fd960cb4993c48a8c8b091299fc8f1f065196b93f931455462367f0c73f98452a3628d731f799448391239d09428db0db8dc7c9da6e6dc1e2a26c8fa0e6bb187f28c6d9c31b0dbae9c2b90db60bfc26cfe1dd4f518bc5c890ae676384d99188d8a34dae43f9460c31b70d0eba3bc9115d8d98ee18a91c6d98e1219dc7c9187f9dd75726b808918a78dcdc9191153d0c919ac5cbbc6096e0ea9b8d8b746c529227514f51b645e28c8db845b89b8da462a1b2a5236e188c7c9193b244a38fcc5ca0cb2b87fae91c1feba1964dae6431f14e8387314eff10eb98fb646c8a58892798b95e66f)))
(k 8 5 13 0x29205fc6c6b59913493287b2cc9980a4447d66b90b732d72172b791824592609942dc5ba2e663cd22ff136b98fcc42464e8d849ae5121fc29c49ace92912222448db86922e41fc53a8cf645cde62893282e49198288cc5126577a14224a58b748e766b07f9dc05de1dc7f1163fa3ef308979851b2e0265738728db3c4d66382f9b7713facc1ac9f0fe78a2dde77648af146579ec5794679a2c6c8e55c9ac3588911677246639ac8dc7e4b070194d6a37889363851c2c855c9010d6b90b735bc512ef0b9809de4dc79c95b222c64a1546cb101779410ff0139c8487f77844cc5cab9236908c177bc6aa92a6cde146cb13b8acdc98ae488888cce9e2448d8ee7f9dc042166e4883ba8c7f4263e07b8fced3380b9c19c3b8cb93ae4809015cc451224b3b24e3255598a4b331caa342850e6f113fbbd7ea5)))))
(br 66
(k 7 5 11 0x9511163bbc3254398b943f888b1cd70f0d6494be1e26b0e53c4f6bf2a83cd418f9f6e71e672bc4a246c8d9730f1728db95c289222798e187893870c3deb1f166fb8d859c3ce163ac415cc99ea0e325ea42d2f0c988d9c51885cf54a48ca564d0c91bd49d887d3d92325b7073588dcf437bbc79cfd0713e84a0f238f832a8df729)
(br 98
(k 6 5 9 0x3cc79c7c116f38f8db3661e992123bcdb3cc6da7eda36cf3acc442464a324e21c434c95461c444c95e6f11124c8912643fc3d7e26c80a6480bcd0623f0f738991667f14e41a7db71b)
(br 74
(k 8 5 12 0x57e666dc9479a026cc4432e3e3cc98d3622b114a8887dc1c8fa1ea5a88f398a641ac5286a61a193220e7d8fb9bc44798d952a64cb2920e0ee379843d61e65528294fedb648612446a0de308caa51b69109183880a8d4b271b61c5923661ef58f89949c19532e57dc6c1ac6f8786124a65394194fe494df0f51888a1e72a2c36c8fc3cca7f10139cca835b81be230f28ae44c8fb3784c995063ec5369e87c7dce107359c48892338cf483925444d70f146324fba7c05dec7)
(k 8 5 14 0x32492ae546324519bd162029b17e47c5f1ac8091187a6d72a31f60af015fa64fe18e93132bf13b4d89320245bcde22658e413d9a4308d92fe4a1842ac95464c8bf3cc9297ea335a442cd164dc7d8ef012023ccee8b5183664a770bf3fadd223ccbf2764ddb2799dd32651e61013dafc1ee02f52021466b405de65a68bf394379f71b20239c6f87ae43be028d8f3599012b2d92024ee1eef9b996221e28f9bc4ecf632cde2830178bbe4a890f19286f1ac1fcd6b72223bc77c961e495e6670ef9295512059c6cae9924af32e4d23ec12d6e5ca22265f7011b2848d946c6ccde224cc3c24ab36cbccca83)))))))))))
(br 134
(br 100
(br 114
(br 101
(k 8 5 13 0xaf15e770ee8b11622e494894d3cd7e6b14637a4c3186b3d83fa26f326e2f92921ef335cc487a951611c9143cb71fd327d0fe87a5e79897d2c2641365e91bad86521231508babe5ea52c331a0859cce7222a7b22a7f23e46d2f3fa4c45e9a1bc16d34ee1dc19a9aa093c732bd661dc3e8e6473da44a622c4c9cc4bc3fd847145c3c3f8a53f47f498af14a6f48c2c24c53a44e7179e9d445eb2534a6cce7229d0b45d413f41fe634d268939fc9913153a165051923219d4f317988cbcdfa4c479cce223b2621be162662220c7b799ceca28287acc858f6fd3a88f8f69907b5fccc52a8c53c3c1ecb3399fe528d)
(br 61
(k 8 5 11 0x29c43c87cec9232cbc4692914e48a1f3111a48ceceab7032a9e52a327250e5247d0f328910918fccd6e08da6c7dfaff1133e91622d2f3488b43c599062354f312524c4d3137387f91b3fcdc23662a78183fce5138f883262a70a329e3e899dd03046a8e62236c5a6cde76f3055458a327f39155324a45d5287307f98bcc7e873999845187717f3b998e613b9bdd498bd4cab1131328a73f8a727e9899547294688710e6b13227f2d30bf4fb11)
(k 8 5 12 0x34a2246ed28d11153a8ca68a0a726517532122a71168307f2fa64eb1511f9787f1e32f3b87f41858c6c4ed133b87f0ee9941a2de617c23e998a89d935238b2733d122bf51a9421cfa1ff4148893126750fb113387ac2c999068b266910ea1ce754191f1d5227d236266694390b3a842c53ccccb1194a356e3ec20d16ff2870b24e47dfefd46c29652628c57ec444185d4586b0ee5d14e418d675083359f49242d6f53448ca457a227385f0e2777da6e430d61acab1f32cbd3240c8d11a0bf1332d339ad227711a1ad1b48a0ca5a3e87a1c20d6e0969a61e13e5e7121f1343a2c788830b746d3e1642cd61d4653fc8da5a830ee20cce21ce337459fde6b3)))
(br 115
(br 82
(k 7 5 11 0x1b41fe420febf3d9164ec20e768b0da90bee5e2bc7f1133e97cbf0595fa0e369907f18a910ce998d88d314389194852f4c9d56623e0c2911fe6e899dc588fe1fd328345bcc3f83da46763cc9d9e7134583fcec4ecfe655fa8c1d5263e86d1d43aa2d0612224632835f89922217c4f97a4c0dd16499392663224c186768b97c842794d4e479a766d3086d3aa44489321a6762766f45a8ceecb)
(k 8 5 12 0xf6831963fa2c3d86d3fa648791b96851bec9ca5acb0a37d8758d87565cc4da272fb1f69916e22e1ecb598610a75b9e26d18e44c3fc3d9619547390da1949ca5255538fe9909fbec51c4e53113da34213194e4c22ce5225287865c3d667d09336850d970f25e65c9ebb311191179c9b67e4244e43dca51ac759d54ea4bc87acc638a34590f53851ca41fe524052951c24ca31c4698e553a9ee6a4649a9370c73acd67229ccb31c1d4cb499b69b090a732e769c8639d637318aab40eaad3ccda1ed0e071599067b4888723e2ce1ead038a1c97c3d66f34587322a8312f9091b8abec898ca0ff1b1072f8a890cbc88c4c3bbcd668b0bf3a8899d52225e75909ed32c5))
(k 7 5 11 0x1f516445074684387d9066d49c1ce23145387f36a6b3129e97ca44a50b97bfc2db359c91f9bc453217e8d92f11b5b7da6e6529d46f50ea2128b1d5662cc8b1134588783cd43b8438feb34689bc0d167556848a1c5f43bce44ee3731489b58a40442d22750713592d469fc3691a234fea313b0e2699693b88a0c8f83b9765a0969f483339a444e721d53244cba771ca2d4af3)))
(br 70
(br 136
(br 114
(k 8 5 10 0x9f45c98a2e4d13e3b36442937988b3216772789b9fcf72926e4dd8227f29598b34c87b30485cfd0653085a9e524cc7b6c84d0b385a0ce6871961fc899ed4e59853bd43f9b33f2cd321cc45a36d941b9c3d6722374f29a3f6274b98931197030f7139f86cc6c1ee377b13fbdca434946f39b88f9259fd543d86cc6e63379d88911665ca432e53692367314d3d88dbcd66fd0fe44869a6b65062cd3114acb0c2186320f5329ccfe7b03dbce6e0f7379f87b598e666bf)
(k 7 5 10 0x11b10629d9c59a2c998834ec3f87c567eafc3f5062166e4fc428c73bce5f6f50b2cb6b24edea2cc96cf479a96320836bccc9e9fc9b8833fc84aabd57ee92b29883da0c20cf6bf1723da62fb42b640fec7419010b32fc5c5bbcc45d261e75d5a4fe44c5fc6c3fbce4283529290fb948a3449b49910e32c99a38871fc4fdf629d3243c843fa36c79ca0deae7))
(br 115
(br 154
(k 8 5 13 0x3cc43e761dde71f13b0fef33bc6c79cb40fe77428589de5a21e638fe399c87f1f41973987acc575f0f6f10853f83fa161e83166428fe2147313b46dd21ed55276e92631b42b1d0618c6394665ca41f69dadc44c6d8e839c8834bc98c6c78b2c5399646ccb41ce61ef50a35390f31c32d6450e7e1474d4e4b3291191fd4e2baf8c709fca4fecb2081d50a32e7f0f0eac74193f43c8fb1c46c8db1d0b312f8328ee9308b3ac3c2f8fb4195b3eceac75982ce1e51c4c28d271b0b363bec43ca32b35132b2d9ead)
(br 148
(k 7 5 11 0x97acca3bcc818d943c569fccb1309ed36260fe3ce63130997291387ace968b19e3cc8994e1228579887b9453cfccf569bc7a820deb399fadcf73b07f26f3f18ecf5689097d3128c20d6e990b348946ad9792f31c31d5a51cfccf9cbec1dd6622e1e33c67994fe4ed4623eb308567969399fc679662ce5f0f276a3728b3032afcf67f28deacb)
(k 8 5 12 0xa8b941dc87a0d0b1910a10aa597c849d88cc3d9633c32e770f146e597889a2ccb79cc446c856389da164212f59a161e16629d461472f137baa1e1dd9f1b42cc45b8a751ce5ca2e43fb9465c3c4291b74a0c7d88b1dd96cf08b65877488854e5ca46cb11215887344ce49cba5073b0ce32e5e0f6f58d891748b39cc5d4b5904996ed928dca0fe1d672f50a3209eae54c8498613dc843da8c246363d9fd3d1133b8be1661fd6e44e12f3ae851ce5cb5f116394be19ef359bc41dc79946bf8d877227593d86517c19d2677659b444c58a164225f1b242b13688b0bf2450b1b3fa0d4b4d)))
(br 114
(br 148
(k 7 5 11 0x870c16b94e4b66f0b26e4dca785d0c33c52acd1fa7bcc3d9139d9034ee4a206ff5b9331ec29ec628c7f3dcede6bf1fe9da4a2cd1347c19e6f2962653cede70f2c64bc997a8f51b339398a50ad3facc51b0616fb1eaa69823d47a853a6afce61821bce67f27e1fe8719858a394abf28e6094a1fd670f798a521e99cc46c88b1be1e3cc6f2fce67b28249862d46413790f24c28e4a8ca1e6fac9959ecb)
(k 8 5 13 0x79d44979e621f2f097a0e1ef342cc49c844e62d924b0f7f92d0f598c6c988f6d911b429316c946fb12f96a4b0f1124190e20d7e738b867c65390a32fc465d2830bf41b2ce71752d6432e721a69607f52ce49bcc5e67f8fd0b73dc5ca62268bcc5e34d236588a72947216e5fc6c1dcbe2dd06fb1823ecee29c35adca73b2771f2b239b2c5e47c39bed0e47ccf0ea47d47359fa47e1e12247c72653facc40d660feb365881a36b35bcc4658c133c7519647d836b3796f3b7987519f3758c58e728725a9d8ea8bbc43a8c18bbee162671f43dff41))
(br 108
(k 7 5 10 0x2621658c9f5313aac47d90f7f89113187bfcf621f3167cd426662172bfa689bb5c899aa2635c106bf5b9b45b9322dc49a0c9e4cc5bce4d732c1e523ec7893f4c5f627b3f08365cc57f47165989510acc6ca88b27b42cc66b0f8b835d3798afc50e6244c44cf6cb9ac3dfef5)
(br 107
(k 7 5 12 0x91a6846e9f378188540d7e1b49c899989943a8ff3553529099329d3373edeb0b23e24433c0e324a50f7abfc1333aca44294f358c859c951f283197e8a31519ac7c162831fd0a06d809ad473b27626e9dc04da2a31b9abc422c7f9b89ba2e3f190699a93b94cb54af3)
(k 8 5 16 0x286bf17f6d29c495e313125a38a71412ab2d3d4899a94a8399d6c9a91fa68a5ad8ada0dea2b44968ef1899ec419e2106f55f8ada0d413c42150616e8314ce6bf35cec59856922b37892d052cd5eb695fc6c3f467c9e322aaf55f88ca0d1f0eacf036d1dea1fb4d8cafce6cb26a10afd09152c0e3219efd26b330a59cc0d7eff02b6a2a39a87aa9621c43cfc9f41d8c7a94a45e8229e4cd45419ad1de24d419c8ba1506818cf65a9632504ac99ecb083658a324606a527252ca31fe6a10b518bbd57f0b00e66f514666a10a7f137a8c64a897e4dc9bafe3e65892ac4db4d0f1a88bf1ccd54af3))))))
(br 82
(br 115
(br 65
(k 8 5 11 0x1bc87897c869a5450f8bac42fe2e1be1e7525a17d5b087dee867f4d8e92223f94fadadd17131962de5e32cea0ff390e6cb8b9211cc888e67f4cbec7d8459fe7222d27a685b9fdd217ea6961879a5960e94d9fc74abc2c596395219ba2e5f3b26a19d7e378a18b184c3e322269b089a6f2d72cecfe2cf2117e3fc5efa1fc1bd9626f219da2e5ef3032c3d622458a4ed172e474994fe3ec8a99479da4429f69110b0f9a92d484c58887d3a4978fe990992466e1f65f90d04799394893987cd4722dc850e51f682b90ce4c917398b93eda44ee825069b2114165941266270f9e88787f9ccec588e20e63f9de6ef326243e7a5a67317126246760493fc4d373a83b9c62f4127279c44799173ccfe2bc506269b9fd2f4989348d34db1b)
(br 101
(k 7 5 9 0x43c8b86f679b433a5f2d0a3328bf3da643d833945361dc729bd468525e3a8e51d4ee28cca39436b3c4d9d4de9306d378750dea322e979fe37a4cca9107517d3606997bcca33b83b1465729a10f9db3cae3aa6cde1feb34244899ea30cf59c3cca8b)
(k 8 5 13 0x1260da750ff13264a33b83cd124b0e6af08ab94f33f889488f30e6851da8d7f1b122145268892f101599cc7289132a4d322fd6e1bc729fc1fd323940ff4136ce676772b21dc993f912bf51bec22451d041dd463f9d9e643c3f946fb2cc89911808ea9310f20946993281b4ea992440ef1b9bc640f389a0317449fd7e7b08519ca23e85186548d6c4e6b628e033b1321ca7680bcc4c8ce40539908e94886502d9d9bd461fde7133b89cc4c3bbcc89c3c979e68491387995668b0f13a8fa1f6323949da8c7a9731b3ccfe1e67f1981fc6da6a82e92820fe6d0db4d748ad87f38ba445a8c1649ed362a990e22e4ea6d33ce444d4608b898c78fd06370f042d34ea22cee3a438924fef3288146762368b67a8c3f8da28c3f94672e90da448fe224404da7f3d8551e31374bccde9b)))
(br 65
(br 116
(k 7 5 12 0x4852f26af513e9b94172821547369fcef3b090a4c639dabc728af0d6369fd662832589c5c4f9ca2433f06d92cbceef3222445e624af30f1909d5322370b2168d93799c44ce46c772bc26a998dbd43a8ae26ca212c574c96e1ea998dc5c3bbcc06515a249b113fafc242ff0ce5666e4d858ff25e2c667175790948491132242ff0ff90cf68e2b31772848afde64d659273949ecce2319)
(k 8 5 14 0x10afb2524ee829b3fb041fe764f4988fef514b7ad0d397dadc3f8a09fe1e0e6264fef57d87f0f53fa157f1b10f3595e29a915fb2c9d96e97a7258c9d96eb91ce8228652e5f4148899244b49334d01f4fe99304734178899cbc5babc4bd1b488289fd33598cc2c9797eff2524a6aa0a337535e20399fc78cbc9b592762cef609b3fd3e320fe7d1357f29968bf1d596f3015d0a9b3f84dc85d3de67f0e224e663dca6331125e1332f46e3222b3d15996a65070fefb7a9fe215551293687f32bec8da66267298cb96220fa44c443f86b1fe229904996a144c8510ef2d42df44589142827a15722143f9332109bbdcbcee097a44316367f268979c4db5996bc458a720915f87d3fa6424a143e46c8b29f3388c65e6d7))
(br 95
(k 8 5 14 0x103053606a342b2c53435ae4915b8489eb4d2864d89b7a9fe364649b29a9165c5c3dbfc20665967310fe59cb48c8431645198a73371373fa0696a7239ac93123681bc69a4e4378a28509b145399b92d1ccce52f311246cb73f95e112851ec5886946537330f615c7b449370f6574d9ff1711051d050a147374489ba3692d652216677141339ca9b7f94d8893f4dc44a8c6588937a6de646d33146146f34c95948cdc26ca3428579326b48b2e322833326626e76754442069b3a9221e2850e6a69b5e7251ea3a922226221943dacde7373fba424448bce168d91126e88ba423e349ad22f33f88fa4499a153e1fee909292c444ca4a3d50188c6c44867429030969364a493fbcd362067490310a772ba7f8d8771726b0d62442e9211f9acee18cfe6d9dbcc266361ac8927646e6ee9c58e99ec4546d7)
(k 7 5 11 0x4a51b20f15099498499b622651724ecafa096e13b9481f673298ad7d462dc57b2d22e512224f13a58b30af4893f479b9250fe4712557ace2e4943fc0de626e8b1173514d3fc0c3f8774f93726e3945cedae2bc7726c3b93b49e274725e44e9a4dd2d09b9bd3716e513626c8b6b884c4c45b5d0a31c488db1b06d6bc94a6a03213b8d71374edae9b818215160e24f4d98b5996bccdef1))))
(br 136
(br 114
(k 8 5 13 0x43d9443acc499ec3f834acd8a99099236857a865936cf29a659367b348678ca5d3e8b314b97a2c9b25a0a2874585d2534711f5988798d2cf71326247e9a26d9f1b6c89b1f41ec9b4295c8f8d99f8cb67a6546e70ba1ecaa1ec89364449b3590a629e326c91223653464d9224bf31116b10d98d93e4a44c6521b23ba69ec89a36cf4d92919e9f067cdcbe41a6c1ee262374d2f93e12933e6e5f0f6834d87f1620cd90cf8d9b29f13644c8dcdd9ea3299a50a0c215d9e066d959a6c5ba2c418cf22c7b9bd949687f2ca32ccc4c6668cbcc506633b9b974fabf)
(k 8 5 12 0x2fc8b9354643d99f555f86f13932a64b283d9a66a837db642c57e2c537121589124e66afb6b8a6a429ca0dce132bf0ca58a6e13e4f2c4949622c532657db5c2723ee5eb31b44c8da7f41b9cfaf504b4caa1748519a44b652850519f65a2ccd33573ab420c9ca5a26e6e83a1420e6e893d57e27a51272657d94d272a5853927b2cc6324ed4b4491926ed7349691066507f20ed220c8b32cdc8387b2a859a0c339eccb2d4cafc4490e2153e06b9960e554c87b08359cd44056620ed7accb4d2fb6c890a8421d5a0926f10f2d10ed929b21338b1144f50a220d0a690289b4ba4288b99e9fcc5e6493fa6c2e9ea1a65a1fc7b194154f7010b37d8a6afe36836c85350a59a0e429915a43843a1501202690b33291b41a65b22642662633e373990a2dcec5))
(br 88
(k 8 5 12 0x3fc4190b45afc22d7e3fc7dd547fc6506d92626ba2e2528345cd77d89a9949aba47fb5c43dfe8b5f845cecfb12144c6c9d9f69a91318e77a69553ad1c14f099ac3dce45c4a5068b9076bbec4b62e7f92d26dd225296a0c74a6daebf1662648a9d4c72362ce5b21a392d1973187b9cfaf52160891032825d349fd36bf79887a2c3fe4287890d6636991599688b224458574d974fe2634787bcdcec50fd4be961ec9b8b93b26246d6e9da15e60f344cee4bc89c3d662dc3fbcd068b1e69b11342a6221487cc6b256467c3c53a8e831b7387f1fe2ce523aa2c895f899262b704f21d32d92628d912a30659c8a316e7594915a0c2c4c65a262b794841cc45b9d682174753982de1e99131564baa332c5df6e5)
(br 76
(br 95
(k 7 5 10 0x1351d42ce2e7f92d0fb419aba49ab644b4f1418418fe87c5c1fe8ee75b86bd349a8d994995fe4e4e735d352628b9179abc43f4ea1ae759a8750eb3939c83b5e52653ebd44d6627f851cd49b9fc42c1de621696826eb385c6ccb356c959115a0d1c3fbcdcec5)
(br 65
(k 8 5 13 0x358fe2f8f560adc489f621cf52f8c121c9e1ea851d4fe930499edca1fdea32e32e90cb166c59a91b1472dd0b4d7887898b357db649a87f0b39ab668e0ca93569651d421442c54755b9331232f115428ea7f49d35ca0b71ccfe07f3aa4c3fade82e5065498b39ab65f63145656e56427a4526e58cc2c629d22cc9694f94982b772bcc1edb265a32ff16e44c3fbee2a3fc3fcfa48c5424d9624df6b37292d0a27f7a9151f49b8f632d66752427fb16821fc5ed362dd17130bf3b0752f8c70bf3797c6e9ae7)
(k 8 5 11 0x10b658f3599265d137244a675059a462a29e2f4d057a462a122af122938bab47289f9a8e514f358bbd4315631c4978adcee5b0b728cf31449b5e6a1aed91ea809153a82dd667585b9652fb0ff1b2b303d62a73658ff3da9dca22c7f9ec988b74669b155682e9e67f07f4dc3c7f95b4d6287d0a1cbe1e7508b87b147f8cb564679f6fa1f665acc32d233f3a8cb12265a4c7b21e8b5680f73f72a8deb2915a24c5b92644d66e522d221ed8e11b1ed4ee551d34cae7)))
(k 8 5 12 0xf60be5198831df6b318f3741863cd50e2621dbec438b96588ac24ca7f4988343c8792f3fd8ea110f072c7a3850b1dfe514d884b2c7b10e465670f45b9c214cb7d8cb41c45a0e2e450d2d6e855f9ae169a6a5f470da2e6761fc97acdf73922a1450acb73bd48c853cedce4cc45bd44cd16b35f86520c7aa629f245f61ec4ecf62069b20d66bf04d8de57a396ee7798650fe931361fc3fc6526831227a87f245e6bf13fa387b4591513d261c459a2e1e48b9d96e5)))))))
(br 126
(br 127
(br 100
(k 7 5 10 0x23e47d1647c8b42acc4bd324be9221f339cbd4142c553893d0cc515e1d43aa34fe85598429a4106d742a462a2932f22b397ab6c97a8229d1f4bcf648c1d48d27c4593e8508b3a962af91c4c14f132ccb88579ee9b237ac7e72e5)
(br 70
(br 145
(k 7 5 11 0x566635747c506ca2b7653d67a27e4a2449a9ae3f63044cbef5ad8cfb287d0fa99d968222e930adc94a28558ce41a64a2c6624953907b9aa9b317a8833d4678b4d6d4d7acc4a08f54bd6325598f549531162498997ace6265349a899a6ce63ee523e98965588a6c6498b968220d3d4c456e624c517254f6f52868d95b7aa9c45a1e1ed061ec3d672774cc4c8b9392fc7e6ad9)
(k 8 5 14 0x50d1b44c728e9396731f0d78db3c1d4e93669a02f9d4cf2866f7287533daf1b1ca6c8771ae67b64cb139a8b188cc41ca674588519cea27335098b6636e508b678d9292215667598b5dd21d44a94785b662619683236e52268db5e4b41127a6a4235d661b6b358853b6c44dd20fe39a0db6b342867bcc898d93d91179e152a236d727adb212b192c6410ae5106304b34c8d967cd6360db59d96325954106c9ee9639467b663611622c5b3165cd62619717135a491b08b8da65aeb30286b314ed9af859b5d33358dcc5ea0ea1cd32b30609a692a0856636f558b946581d5967f59b6e4b0f))
(br 88
(k 7 5 10 0xcb1664dc94598f55382fa1516262f54db94144137353ab96625049ab962612acb0f22be82e59288b25432cf7470f65950ad90cb2f96653b6e32831ea216834c9235042ce47199c842e463d4f64e541465168513150632956c87511f599314959e26a1e662f5083989a4ea8b0afa0a55cabf)
(k 8 5 11 0x46462859c65b6a116646c85a2c6ba55b223e7d1362cd164acc5cabf0d712a6d9ed0612a62c2ccf0cf62c648b9311166512aa16bbd61e32c8ca14465ae505cb4d29a878c55b5410c50f2a098d3731729ec254856b8b3cc5ca21450662e52193339516cf5f9a4678a77a8a72ce8288892acdb633c53acc4dd5d116b93122b491aef5065988a73db6498a2a166e5262d7ab9136cd044a98a166d77ac442cc98a4dd236e92059b14a1c550adba684287b2cd8adb88c6506495190912aea0a148fc66469f26246cafa0a33470999ad0a4f8f31e66b19d360eb1b18a670f53aacd0609e679d49545b5c9cad227d0f888458cf429966a22c4197c27e364c5aee91ae5c58a22d4748e1713a0b657e99))))
(br 92
(k 8 5 12 0xa7246f51168708740536214fea4bec4292abf2322fc48cfb2fa0eaa24c87afc36a0d2ad922a1b47db3c4188353cf43ed9f654550a33c67a2b0f0a36cbed2ad7026d7f3d778fb6c88706d37b641aed92f9014dafd2a5d08b8c8c10fb3f90143d4e6d7789da0c2fcc68525459eaa47e7e215f66d03ee2e83b28fb14443835cec87539b6ab236ca3449892c04ca214675388f9f46b915378839156e950d71f62a85026d0e6d24b078089526237a162a830a741c96b3e028d8787d0f5216919bd4620c2e9fc1ea6f91a2d6e95091c9429e46f533a34908d747e5a0d785883919be2a855f88d25af5020e5a873eb9485a3e35e4205d49ce485a3f313089333e02951ae3966208d90a5acfb2a15f6e1)
(br 99
(br 70
(br 145
(k 7 5 11 0xfafb22653a7c56cbe15a7b53c7cad96627c42acdf6cf067132a303ad056e837d8750fb3b0a694d21d075598c44f6ef13b2871713b56cf71f0256735785c1eaa4e55d0f659d9c53849a568214e8547c97a0eb6b12363dcf64ae1051a328f95983ce4be21d0f4a8988a33ece50f8990f0f6990f7175391313efb09f7d8fa9ac5d06d9)
(k 8 5 12 0x59c5d1126283cec6cbcc38470a22b39e9316cc6c5992624b3d709356cc2c598b38ba36132b3898b314e7b11e3e23f391553ac860e44d1f11f8992f85897a0e36b327246e17076b93b11f7a9eddec91b221cd9889250f6d979885131a0b6405f41cc5b3118dc640879aacd0a8894125a7b778870ea4ed4e4ee8242ca336cc4cf23e8dc1c2160e4182e8ea85539edc2504839f46ba55131e61ec89cee7e83a0c4c6762227b79a2ea76cc3c42456a42c1085418b14c83d9ae9543cc5de0874182f8f6874acc5b21461ea6727c4fa8e5ad98581fd06851427d0832ce6af510643c51cfa5f20cf667b662efb))
(br 100
(k 6 5 9 0x20c9f232139485553ac8ddead22a24e92126b32924bd0715889137988dc1c4ee3f650ee26b1f9188324277839d49c91f44cd628cee0ef072431341c55c20a14bdeb3f0699dc8dde85)
(k 8 5 14 0x951633b059a144ca5622d713626258c4c4c8ea9b21691a0e2c4f6a7428a30d7859cc5393b519ac1d4be9b14e3d4ea7b4ab849284a9ede624a4b107a0a54ef588265ae22a9977a141633b778996ba562226c4f86bc6ca3c4d1548c9645622851ea46e0e4453245425ac50a0579dc1cf695708933cc779263cd2ab1035e3691b64b11663be47654283bd36694ac4632832367a88510a9b4edde13616f1541c3c989358a841adcea42e46950de3588899ca748e2a22b5309b85c8cea8570a8420cea8a8d942d154a93113e6509d90a65acc5c42859a1506d99a83a50651a141c50e1d6160f7351eae941a556222a7f14643a544862a1626791458c24588834399e23f318a9a52a1fccf106b129f1510e4c883142878a84ca0d633142bbc518de2649a88bcd67e919a50606d43a0c578d7378851ec3da1d06694ab6622fb)))
(br 100
(k 8 5 11 0x25b1322629c99afdeb1111a1febe43c97a9c7f9a88987f1d63285799332344cb144c9f622b31f64463323286a791548ccb099578af48d222bd23acace323151132c97850d332357839a34feb37a846935509bc50833984fa5249abd4a4cecbe1bd4e214a11f4289cd069f83b6c4f841a7db6285350fe850835091f9a87542bcc194754293529d32f5599114ec20d0a9111620cfb5250af58ab5c083d255a931162b63e0ca22dea7da4986f20bf91d345993b5247f3ecb6021caa0acc3d57f231067288d07523446d5d7e7b7a9ce7a47c89d062ae1)
(br 112
(br 95
(k 8 5 13 0x10f4d8fe4512da39af4d083246579eb94918b3809620b13bcb51f445ca1bc1d28329ac5170f61ecff117a92319e3d92d7aa4b0132a3421f2d0e941c948d1314961e72a2d6244488cc4a6d062a8514792a6224292ccc928fa50cf4418f572cc646484214ff4912280abe8228301262a0a9b153293119f17083ab8617ac8c4c62a3eccf1ee7b1139a54484acc94ac925a5cf62e262f51950f85921050ace7b491314550aafa094324b31484a10779292aaf0e913639d0e4a15bb4b94ae97da1c96621068d0faa3a2c951321bd2a0fa674d95e7af5919d4488cf4f826a6c67a7c1e5321ed36f53e8cf48d412832110651c1d2a33c285ea7521e4192ab1283154288b47c5085ba2eb635cbe22c5bacd067d0693c9153d5428506f1d4f250a54e6045a646f42b3c3d53e6b92a611226b9111ae7f42c5491867a7dca8a9d4cb35)
(k 8 5 12 0x49424e4ab310720eaf91a847a88d36d352f852c7b9abd4c226aa11ea830f250a6cea16e831ea9b58a4617942c4c459364c52a12a8b46b5d9e07591bd450a83251ea4a94215eb107b7a985073583c3c405222b526246e53d536508b3072a4d0ab11ea48c6bc84a2166e5a09d50624628e839684fa0c8f93e8d9ebd491b94a08e5446620be7b2867a9515a4a898a7c3aacd062644fa0c953c87a9667550cd4e62ea9197548ceb314b44c95a17ccf4f85f2cc599fc25692cf12a61bccd4cafb))
(br 70
(br 57
(k 8 5 12 0xe567c8c8c87d8790b1175f8b3989ddca07f87c2c7492d496471741872b3c1e73172afc6c9e719a6ac4255d227db61254fc8e161b70f19f1765896ba458ea6d912572817d65d317262f35f8d912d17a43177d821f4f3fb6c49616e55986786da15670f0de60bcdaf410c183a3e0d3078782f8db59c3cfe3ec21e756dc1d3e3a44fbec6c9d27b122b33cd7e09fac89f2e8757d8b124f2d4ee46e9048c5d7e27df6d9678678f559c3c4c59ef30b387b6daf350b33e85fd35ea14126932b35890f21e7f0de8795543cfecb6d9592b27dc8c5059627c4fa65f627ce55fcc5b243c7da1ef51f6599eb011e66110b2fb65af11)
(k 8 5 12 0x67c046dcc51910f6d90f36e92748f333cdb1077a867afd23acba4729f60be7f33e1f311ea3ce6219e79cc6e21d31707b59b3eb261bc81da9cdb0995f9b65f28617e9d97e632308b11677488d72467714622e16bf98b3db3350127076da466a3a519182fb7284edaef33a90745c8999ef31e63ce3254cf336c79c66aa262e90a38bbee6b6304c88b2fb5e622935583c2db233c72d36034107fa686dd54fa2474d7a85b97e7b1e629c6d9fe1e7dd8c4ed170b1caaac8db311))
(br 136
(k 8 5 14 0x8512a2561e6507d4fa2e43ca0c053233c96d3442e630f4a9591354ccc49399e29e629f42afc5550a26b4121e654c95917f5322e4cc8c8cd343d95e95027ef65929ac58c89f7da14d25546512ab1057aca6412a7b10ab18cd34fa8312a598f55094f3d4a6839b15331941b6c4c84dd8cd27a96629d624c4a7ac44fa9e304df011e62cd3319418a692a2deb38ce4fd349562cc44ce5a8b84599438a7d8a7d13133d0a3d52ab10f526280d36461eb170d90a332a3e89b150a226c52c52b4d3d849e2e9b10a9f12738a2d9e695fb944a8e54d9494583ccaab3d7e7da14117193ed9e7d4f88521f3b1535fd34214428fe41cee1e7d9b418d367db05152c67d89b05f42a7c24e7172a2d7ecf34885314136cf349ea9e8f514eb30fec141c3c418c57abec314d94290108b32b659e1b28559afd32d7)
(k 8 5 13 0x2cd8adb1ae48c3aacd0ae513da49076dcd43962e2b73518a728cf10b499a87113f3551c5ccafb11542891ced8a0b392b65150d235cca9522a48c6b8e6dbb190f59b16fa18262c94acbec60a630b16e304b387bccea35ca7cb69a2cc4f9940eac1a49076d93136dae1b7311ec27b3142acdb30f9aa0c2596622e4b6468512d62995d20cf13731bac2c92925329232cd0b176c885901262d713191b143ba2ef59692d45c4dc8caed9a68d70e9969313ca14a0a62505ae9522a3a874a14756b88322e15b85cc485a4682856c9966abf13632cb3125a08a726e627db94f211629e4683d042ce6a798b7728956dcc4254e6fb25e2dde7194193542c92c5c3d62e0739a89b92c5d06e913624b5912559cc5162cc4dcc5e62474104ac8dea9b8bb957eb1))))))))
(br 122
(br 70
(br 136
(br 99
(k 7 5 10 0x8790f8588fba5f6b721647df639d4aa314d7393743e7623ee77d9ec738877d883bed3e3849dd1e1f2103597e9a32453a0eef0fee794810e6d35d2d0f1f6e75b8c939cfb1f673c4d460beb31dc225f6830d639ceee125287bbcf739)
(br 92
(k 6 5 9 0x1233ecceb7167948bf65ccc1965f2ddce7d9fc3bd129ec3c738ef94873a0c3edce7f1cf0f5bc24418fb2930f8b9231499dc3c4e5f6e71127393b91b6d6e166e72770f0b373bfd9721)
(br 127
(k 6 5 9 0xa73944588b74afc7286b9b47f2fd320fe1fcf6e514abfa6cdc9087f9e865cfc89996b3948b34d4227573fb969ae71310d626acd162147b29e2f0f)
(br 57
(k 8 5 12 0x9f13e32d7f3309512aef649b40f6ef32d927d8fb529335f9fc1b4a62fce73ecfe3bce7242fb2428b4c94b08b99b9c5f8bf3fb959677133a58999fd7e0fe1ed7ecb7396d1df4b919f74723eb691f999464f4898787da1f6d1b628dae333f95b0fe39eaa48e8e8343c6d94a9f90841841c5c515f87d47dce7f196265670f72c6c5f99627e4211287368395128727cfe4cc659fc839074c87f2c4991f6cb32db4438fe5f9214fba473a1e2c57e1fc43d1250a1dde7ba38e90cee513f0b32c2c5064fc84499b42fdd227df639525659fcef37)
(k 8 5 12 0x42cbf14d64d2c52df63ed7e2273320d16e735c26b072fe76739f60954597f679191f2ea610cb3f8859fd0abf10b2339e9b390a35f87f598a31468b91913196e70b216713738a391a2c8987b5194b1472399afe9ae50f65189f087ac4f6ef9d8aaa7e7f1de1df55bda8e521964ccf73f267237285fa0f29246e5112838e19192317e45ad36794ce6da1fca32f6779ec459de58a1474861649ae6d0fe3bd4636c661af530936d9b4214f67f07e42a8cbe4a48545ce4658f64588b32c458be7b3f86922411c5f3f9ed46e5a6cdc3391617f2317e44d4e7b0d7338f6895185fa1eb310f59db439e3e1457e2ccd34d3f8b3287231cf350a36bc04338fe0fee748d4687a2424e3e196bf1cf333f95b1cecb1cebf1cf1351d36731b)))))
(br 148
(br 101
(k 6 5 8 0xe71cf2f3bc729cebf045acdcf211121cd7e0e717779cea314e3fc394738b9ec41c1d7ed90b708b329ee2611225626e77f8c90a6dd5ca891e27dace167f)
(br 131
(k 7 5 11 0x11b96a8ca38992149d8859c885969ecdaef1239d8fb9086b21c933688db258e22c730615f8bf399b48db1cf611b64b1d46e10f10ee41b650a13e4f2de9ace44fe721b2595cafcf1a689f9328316e4de72525329f06f1cd46638509b5062ae7d1ad3e0d62dce66d10ac764bbc39b5e5b0b)
(br 81
(k 7 5 11 0x1130ca8b2261395fc251373cec44ebe7381ee9b2d07b729ce655fc6c26f671ad4a08972bc5de1ac648e5788f54e4e4d95fc2c3d861369de3bcd9139308a1ce6763dafe5a1ae9f216ef7889f0de4fc4ca724a1ad16ef1434f85f9c92d4e5ce6c86b72afcd732c8c48e3650827db31b1e3314fd322067b20635d3e65212424f653d6d32cfe72fb)
(k 8 5 12 0xe71060fe7ba6c4c3f8c748ca54fbec293312864f907236c8febf19252841bc5feb31ce3fce53c4e7988d991966a717e3fc8b78864c5c4c5930b064a9cda458a76c99481853bc616ff978bf0d7192bf539b4538d7989fc2fdfe1b47da7e620a4cb4cabf0fb2f87341a7c6ba9e46d98da6407b1328e918f7170e62ae856482fcd74d9cc2cda0c936ce58e216b322c7308329f0b59bc43d8e6bf7288f8bf22e470923ea1c6c9c91622d6659cb318e31e731b22e9b1373829e471f08fcc47288b81c8dfe0ff91a7ca7ce616bf07fce647136c92331c9c96713395f6b7))))
(br 127
(k 8 5 13 0x1512ac9443e4224648e1ee52476d92d641961fcb38a754e36674ca2f3d98b242ce1e788f143d961aeb34290f24b13296e9226cb292395d24c43f8d3494293927321b6c6c46dd21fd9607f59a14d263af91b32c394729ee862844c5b2bf2ce360a734c3d96850419671b7891b1b2e591ba62e1e232e1f1b1b22929eb66b68588f9ccd6226d945c8c106d95f874a36f112f6cc8c98c3d4e7b0a741925486462361d516d787acd3335272728979b5961b3230d991ce447c35c8cb39c9b5321334b293390c9a8c7c3396e24655d6ee53d9b665c5c3258e1b20eae73b9b6be053906854cb664606bc8db28572c6e6242c6d1014cc8c2896e3690a0e58d9a66a117694cbc64b4d)
(br 141
(br 166
(k 8 5 13 0x1dd3f490db83844b946dc1e864714a8389941d3e20eaa1c2c7648e7366727d07f6d8e16490b72acc41e6b1f0fe1fd621b3234c8b122491a9e0614fa4ac48983b5c42c85ac5c22fc588d772d264645de3251e2708e58b8bdafe463849c89f162d7968e12fcda6cc8e0e1aed92fcf12723c5b60feb1265ae651e26ba9e1731106318f6598f13692d077324f6bf4bdc22fca197f258b87b286990bf29cdea30d9538e114ea3379b64701)
(br 154
(k 7 5 11 0x1170db8391759d446dac4919b655429e470f8bc8429e1e1ccadb1cf16b8b16c8a711763a0cf19ecc44c62e545ae485233c5b725166839ce41db641ebe21ecb44c6dc1e7619643e268936edb3914a395513c478cf6162fc0a541acc909cb313f8e55f93d27b310be41a2490a953efb8bba422dae07d33ac546525316c86bc3c35e1eb11fc7da160ee9f91b64e62173d27a988a73db65e299)
(k 8 5 14 0x12149497a4b6d11f20f235b8e765cb420e658cb59cb6166320e20c226730f7388317eb70eecb18e173b1b22a26ccc67a4f5d236e4b17123908afc8e4a486da2cc5991774d541322dd07177d966e509985b5c8b8d79282693c6b99d330f0fb3f87f4c8fb3a6aa1f71742dca2dc598d98b9ce7f8784cc2dae7316643e2e4c50f73b1e5ab10fe738a71330b45d019e91728458a0c2a2cb9d841b9d8f3912342e7a4f4733fa665ac90d78786bc3e9243e4241c919330f21e9090fa8c945986bc064739b68a30b12661e2c4991624c9961629e93162bf8bcc46b820c7b87ac57f231ae4cace5a1f65f9ec4f91f3fa643fa3e35d0b3789363ba67ae1)))
(br 99
(k 7 5 10 0x48464c1c96c3c43e0e32483c3d4613996c3cf73b13b4185bb263e4bc9dce61e14a3a5399abee26e714e43e4a44d6e26a9da26832769f0b79688510a1ec7f9fa0c4b5129f9abedd31724a0d989ce487c947d8ef329ac64a1ea7519071924e61e10f0f92bbd6f0b)
(br 120
(k 8 5 12 0x20f2d3a48b9ae839072cd4345c80c4d6e27c74c2d070fe112b777c5e6213e50e0317928839ae45db20ff1380cb456e2f250ef25a9f85877d1e2f314cd34266464bc5b8ef83d3436d464ed6f17988359330b1139e883d6483a9d3228c5b8ef24cf659d4f01a6c8c3594f97c5e5ac91469984f8896b95b53a8e461ca870e543ba496a64539cb4d8590b1d2226175b242404e93facc4c8e5748990cae94184193f729fc2fa7ce6fb8b82ce86b732c9e99645cf650d66994961e2647542e0f35)
(k 8 5 11 0x107091d283b848f827e43076dcd49c925242e9818e71464aba6120853dbbc45afc6ca7e0f2327235ca1928cb48c3bd1228d426bc96ae0d94fc8dd30b1629c9314c9c20e93f9019db9c3867272c2e2636484a7225a9cc05b6a310370ba63e364368e9999cb4d085849b3350851126dace6d05fada164ca8e9b399189194b593946b9632d1ae4cdca27ce90da3fb5d7f4d272db2460da9985a1e4e60ee192994023ced6ed99c8cb10f9dce642928d908fb9cfe6cadc44dcecba688fc95c2b9)))))))
(br 62
(br 100
(br 150
(k 8 5 12 0x1fc6d41c398f10b3c2e7f293fa643688b8786d3fb2c4cd9636e0e36d17398991fde20e141b5c1bd066d0b1385170f132599fe362dd076386d1fc41e16730cb3fbc4878c536841a64878dacb52a0f1b2268387f5bb1f064f13e43d622cc989670f3f89bc2c9893e4a53b4c4ff1b4c90b46d3122635a166d13212473c0516b35b89f1e26b13e13f2977c2c4384aa1c92db838b70952b9137890b26f0f3fa648990f31a2d975716646e3e246db83870a474d0d729898cb2530722636d5f1b99848e26f10c31b16e36e0e21cc32936858c6e1e2558e7b)
(br 166
(k 7 5 12 0x11f2969bd448bbc432e2e4dc3fbc6373d27258de22dd078f8db2f670c0c3abfe360ef1d532f18bcc48f84a9fc20c9f3fa663640c358196966b3698f1306b8991377d456e38470c6c438dadb8388b2bc599fd972912324647ce73fac63621c629ec629de6b0efa58c2628ef1c2255de7bab9b46b8e79a86170ccc459969d935166e126ed78d9fe7311)
(k 8 5 12 0x9910f4cc8c8390f132b726636d8a78c1e460868b03fadd2a2cccb45924628ff4edce70a144d5961fcea1fce762a66373124635d627fc448d8f1979390ff1b948294d79cc6e222264de17392229488b59845d970f98c6c26e7f948cb56c4c8e1adacc8791137cc636731134bc98c6d32f11ce4c441acd6ec7ab859ca48bc441ccd63f8db2387f41a6443d6617f3122dceb721e0bf313f8af1318da227f6db2dfe0c33b21e266023fc91ce6221ace7226ef3c6526d23e8db1cf73d)))
(br 136
(k 8 5 11 0xd72fc44b84ff0ff8086d418d73fc4a54b395fd3448e4248c8b7394d0e7a6a946b887a0dce0f71732c9f5f95e37550af1327f2f96620c42a2dce4c46d19689132305af3d8789f06ba2546b1264519322025fa8e9b3739842a02e721f172c46b8837389f1b4b313f6bcf61e997f9e43f93e4edae2943be5226ed762a667204cca445cdd071511b386ab397389cb9c28dae2c57f3b14635e1e990a5738e71ae20cd758c3d32ffae99420d6e7f8c136eba27cef35835d13aea25c2a1)
(br 148
(k 8 5 12 0x832724fccb3ab9c4583fcd94fadc52b2caebf098c6c8d9b23fa0d32f12721467b70a843aa2632c779962de464f09b709ecae35dfe0d28327c4f834a2c65c5e8e22c7526672ef106d7329131d4898fe265061d4999c995ce22a45536cb037c0442dde37cbd460ca3b86b51a7e0ea50fe4f9ae32c24c04249d4ca1ae4bcd6490ead922a6b880c6d4a7f41a65e34d13e454fe1cce71aea10de39afd4619445b9c4fa843f91545afc4f8639a4d622cfe835b92326c9188531e2a83d1c38c0451b5d62226831134f9ae248dea30ef37907070653786cabc730655b9fd06fb1965843fc6dca27cd785afd4a15e491ae4fa8cd9196588d76cbece71ce3653e6bafc398d73ec6bafc9212465254d717e3ee0e5b99c4f9cdb2394fb1172fe363ed6ea53fa0d332d)
(br 112
(k 8 5 13 0x22ae913e2c489519e43a4eaa10e95353e65026cc27b9c8e774889249214c44f86f27c9987cd42261e39dd207f87cd532573c9314d49c9d5423ec890eaa11d27389f1ce993c86d5095e7a123a9c548ab9e9a146e51466f1f687b5c80844a8df62856621eb141adc3950f1e8d20ae7b4d898c3d62bf2268782c56e37c557e35d0f908b10de891ca9c86f5fc550a7f1061fe2a28487995129f96c6c7793e27c8aa0cd642c37c543793574a7c759b89f10b31272429e49a92f8aa84378a107b359bd463bc3da0d6f2d8780ff1374a6c26e1e329ec8a9159c91f87c6dcec7)
(br 88
(k 7 5 10 0x992626509799532099879fe7990d64809b62dc3c8599970f98a15ce74cd4aa9178a88fc047488348e92404f31573d34405ce43e160d742a8c878e780a64ca39c991375510b41a76d7132265ae4ec8ba9489dedcf0f0b33f8e7aa9498785fcedaf352aa6b95573d363643c41daf0b2021071b87b9d8f2d)
(br 76
(k 8 5 11 0x8311341c8426f2f879946b9e235c35e1739328d910f8d95c6c99435cae365e24f21622e3c6171b2b9fc3f9cd072d1463a8d78d9157f91312da4c5431451c6e2a1e5ff390f228cca1e5ff017386b9176c93739c6cc8e032d1de838e92cf0708374c5e8f3103a64769a389188710e4928e5e15341cbcff7980c55e34d035e1ec58d8e95f8e518a879cc26e1eff3c8a335c1af3751bec48e02405af0f3295d2366dc846b87b418fe28e162d2ff87cf441e46a6c05e335)
(k 8 5 13 0x43c74a470b087c5d0663cf46098e78c840e26f2fd0f858d720f0b10620dae738fe76042b9636bf0fb26e36838bcb4608b0c3e766d90f638609d5fe43c60d56623a427cfe8343cca1cae930460c8c838ff74c85e244c738f70f16932e1e214e95fc5c74bfc43dcec79e8789010be63c3dce41db73b10f7391b78c5e5b3523635dfe4c4acce48f92d194d30173885917a88d70d751c6d07accb43a89f45e8e2163be2e9f20845a0c10741b650a9f34cc419c3f9053e54d07106c10dea334c55e34d)))))))
(br 54
(br 100
(br 166
(k 8 5 13 0x5b92d0b34cc8de2222997f81d50a8316e10e5bbbe46f19d88abc4ff11f42887265df110bf4c8c718eef4aade966b23e31d1313b9b94f2f518830ea955b8ff2873f2522bd2991d9c4192ab7888bf09e830fe0d71509d9462b1f63852d6e5194a55c2296950b74ac7c4a5035b895252590ea314ca8583c8c18f1f9d862ce64711779ec3fd6623eff5383fa548aa52629299ca9d4620c35ce2454921ec5124739b3a5428e7614e95316733712aff8888318aa710607539a550e53ca60edb1ce8993188828e5f15789392548bcc5fecb07f3888f9fc35d66854c883889cf489c44b283196b315e26e8373a95261cecb1c2bf1fe3fdb6a71265f8a30fe51b9d4f1f1061b67b539373783dc7c3db6c5f996a18e78f9fd464714e26e7f51b5d2b1b)
(br 150
(k 7 5 10 0x132236996ba5435c6ba9d2b2908312691b5c20e72e107151859b2c27d65264d1668394217eb34c835afd4729429146b9e232c78a64185473b73849c6e4647ccb1e31b8b818e6b35e7646ccb8ba4c1463f8ee2178a66b21666bc6c42cef0707f6ba8e52a5)
(br 158
(k 8 5 13 0x3c463a464fd1327f0b9488510a4391f99b1e5ea30ff8f939918f13fe5e44e524bdde42c9891fb3b1c94bfd2ab710b989379f842e6f3f0f7239c94b48c8b8fb5967f0910b1af0994899ce64737398948d78a914989292dc2b9ec3796e4d1f731b2a541af3b4986ba8d2aa5638994a426f0b4cb5c4a85f4cb6dff1112f12a97b6dfe455e2cb1261668aa4d0a24d0628c418b36da4cc522836d2b3906ba0e62948b349a1435d2a993a824e22952768ba0c59891acd5edb14641b5d4b1b)
(k 7 5 14 0x18f2f1472325e42c3aa5ee142a931525e316465b9961961378a8b38dcbd23b8a4c8714628eea1473b0e7659d66e31c859b739b2a54924eccb0871b1461d636d7564144933ab850a50d07036ee3079bc2cff1b6788a5b6dff2f25e7fc7c978db42e6e0ef0b7fc8c3f83fb6ce18a84997c9529c5392ceb1b4ccc44cc7da1c87bfeca4284c846e76d78acc54b11))))
(br 82
(k 8 5 11 0x35c6ba4c6b87b4c87f3643fb5e532d0936b9311d33d1af2d0856bc446bca6166f1072643bb5d262026ba4c6b8c111cfe9b37bc44c845d367f8787f195178892f1fcc50513c62a3c66226c3a4cb4d94672751264c83da549b37c069ae70e98590f8b90f39c35e5a4852d789fd321af2d1ce6bcf478a2e754292349478cc43148a9d5cf3924a264cb73c0426c4c9fe3626dfed7a68b74043fb5e52bf27622ee78d883cb5e21d3314b4304feb94d8d717245dfe9b12648ce6212755c9237f8c54c636e70e9304ee21677338b31aec111785ba4fe1aec10ee38ba536f1a683fd36d727a46daefb2366296e1f89ec6e2ee78890735c83936f1057c1cb796bee5283)
(k 8 5 12 0x1ce39d42b711546dce36ca790b5b92c7711b41d1de248c41912f10e79fa848995cbf07f9b72390891d1de31b9ea1428487b290a31424d06628f47903eceed74aa867a1e44d8794a98a83a6c448087f26cfb6b85fcb652203293647fb5c98896c7e02e7a690f25239e9a6512d9c896ce426dfed7a6afd0a99083889393d9d216e751e8750d2b90de444f673b1cf235c88c545f841b1d6e7550891adc9918e1f6d75192339d32790c79c8b7419aea19e937236b70998fc045b8b73fafe9a35c16ec70ee8a8b798c6ceaa10a122a44c3c5086f5fb5c4d86f44a0c8a20c4c906455aebfa6cb50ae1)))
(br 150
(br 38
(br 82
(k 8 5 13 0x5fd35290d7a6a52650c98b8c94952a1bd1618cfe6921e92a249aa521acb339d163eca6b9d12b70c93b84069ae744b2c7d9ae35cfb11fa691f3ee5ee7448b73f9c41924f17e38bc46b994ee10178afc6489b739c4fe9921e2b26ba52fb1f687b9cde237170d6534c72927c77c3cd75f8931fc8f9ae710fe770a38386f22651926520df07639ad92850e726a674c9963ec32b2ce645c85a021ae2b2f0d9326170710b45d013948a9cafb3f889d4db2b77893122a4c84cb666a72c2c98885534fe326263153187b9c406426c8a7b5cfedb262314b3ad859c3e9e21439ac5357dc5e360f13fb6c729324f465b950a36c4f50a2ddcb0ba19ac4492f17e694c87f05b9fe16e542acc2789ac2d074cb5c265b210a2492b1b29e125cab73fbee5283)
(k 8 5 13 0x39ce51ce3ee0e87b2c0bf1b41a1e106e763adc20dce36e6a404d708383cd6361ac3fbec83c042fe0ed794a6420d8e42d464d4f2c90db8385f8a3a6a2e3628d9239c87cd497a0c326b2404d739c38b269a166833266b1b4cb146d89ac5dd24a45b8ae2168b37c6c2fe37330897da8dca18f3b2fdae0dea30892cdce6bcd61e16ef104f319241f7298a9fc28cca9f1e246e16d726a39e370f4c8a188d9fe3ee51d26b84f9aea316e7f8aafc8d8a3147299185b8df573a512fb0d797822d624dcc6361f653adca227c459f6b70d791c6d130f708cb197151436586b0e2db83832e2a28e0e6b2cce72910610cee12666263153f84f0d78a9667f4992341c6594d35cd71551bc4107152cd6e24cd783b1c13e37a8e0e06f8fa4c47cd78a9fd2a35c6bb1c4c8d70d78aaaf313f8d76397d060be9359c6d9285))
(br 82
(k 7 5 10 0xa68d7948d73bafc3bb2c1acfeb7272404b1a68d70d79cbee526529a2b243dde4a59757288fb21e0d651338fb65a0e2e1469ace48f91f808518994628d974d73a246d8193173ba4c918de1dd9273a2d460d6195068b5b9a44d8ac865d35ce51448bf1ce89085cde622ba0c39d12c7588bf09b5fc7c2ddca2fc8391283324926b0db3dbee5285)
(k 8 5 14 0x9ac6c32818dcf0f35ce245cd7748b71fc329ec729ae71948d71cb171ca1168980b9e9a950d78f9318788bba54d1f67f1d34703ed271798b94a6b5c7386b95eb30f8d92336c5f8a37db96521f6d71f62ce1ee763a1431d4e07f7dc6c74a2d0623e47d7f1311772cfc90a3617e7b51c8e5227c4fadc8fb9c518de1fcca5cbec26e8dcd6b30f44b8453483883c7cf61af07639c52a40c8f82fd471324d343582fe267b51c8c1de666dc1c1dc49b2e6645cfe48d07077899ed46f10e241e1e2ccfe13f350492f946b11667fab836d665f17e2fca31fcbe953dc6c255621270794b1d0ac9)))
(k 8 5 13 0xc943c2cc59b2e52649fc90850d317fd1de21214557e671235f95c48c90b5ce710b6bc3dfe7917e4a489b648a98212cae7f4184c45997f357fc6dae107311b2b387bc532444cb13e8313eff1fe879472314627cc70cb3fa8cee0ae991312b944c741c547887f1cec749acd928519660842b5cfb43c23ee73f9295cda4a2454728fb6bb848a8d78094d222d77fa64f21cc3eca788b1c5bbfc7d96e11f3f95d322649342c6c29e3643dfe1468572c8c1cc47cbe214e67f8d85b9fdfe21c7f28c8563c5592950579d5ce0d25c9fd7e2dc32d290e945c6c7e32c893395d0613e1ce1e83090ca62e2431b6b87f74afc1cee99890b3fe9a1963fafe53692883bb5c39a6663a4c7d91318f1549c6c41877c2c1fdaf1b2ba6417f1b17e733f839d8f153ba8c1ce36878e722a8551b2d92a5)))))
(br 114
(br 70
(br 120
(br 146
(k 7 5 11 0x41c5c81bfc80a448b91b7f94906998b2e1f351667f85b8f73b0a33da9e2e524a8b2e1f41113a69ae2267f598ff44cb18d7a6b3ca7834aea1eeae81c6dfe19452de74d89acd2235cafacd0f0b3458b9bfde71314d15f7fa82b38dd5ca59898d94b25e55dff4d56c0c89cec1eeba8990f67b2e6329)
(br 150
(k 7 5 9 0x10145c464d69dc2c32e9a49993130f62dd6610e7b2ccd642d4e3bd190cb77c2c2471b4cc059e910d6246461e64542c7799674b3cfa1e63be2f31538e944a8c40dce7987d8e944c0c4cc06364644d6b64c63646c9a914cafb8b8cb1f4b30de32cfa50e76ef16639bee163cc13452acd0a2cd5b290f659996267f)
(k 8 5 13 0x21633dcf192022371923713738b30cf44d17590ee3f9f59614a434bcf30cb196673ea8c7da263ee168d91b0d67dc2cde0a5a79ff13799fd822cc5989b9fe16cb2266594e5519632c65accfe7d2320f35bb2e1e4eccb46cf389cc55b29103149a18cba7a2f01065d0c5906f35d3e16ef15a304cb18265cc46e11653acc3a9ed2246ccb0d645d4e851ae35a2d46182244a71e62b8d931245964d0d648832e625f2cab46088b3d8de0857fc6e6223657cf359a14d248994ff1394d34265f64dc60a87230997dc5e021f76d1824a50b490fb8b92985a4c6087b2cd0ae70750c1216cf35d3cca216cf26b2e3335)))
(br 127
(k 8 5 12 0x5bc7ca69fc8d91679832cc48b0d71f5b8b30cb4b1624a5668b1b9372668d9123dd35b2bf05bd35b2266661fc1fe9a4d43fd34f65f1664c8bdd36ae8b89b9d0f11ba0887ace2239e521b247d672315a6094339d2c6091139c1dd6645d6f23ad9ec7399e2b49c93256ace468b9a88dadc245291668b89b9ca4839c7c3bb054a2b456a6456ca52220c4aa65b323a6c04888f60f73748885d350108f859c0d3351a691b1164bcf71f80a464601a666b3458b385c461f25)
(br 57
(br 141
(k 8 5 12 0x45c246172314a43de64990f6790b1973323f0f3090f3a8f329f0b1d20eecf6bcd5b224abf08b85b5c28dcefb0859fcee96a0c60a1667b2c43d4f858ad29f2514acb67ace53190d9428a314d6ca7e4638470cb61e182d72cc182d72ccfe4f1315f9ec989314d6664b4f341b66321069f25b2326220e5a20ca31fc20d12f39b966bf7494915b350a373a1e2fd0f59d7422cee36451d249bccd7f4d8fc4432c30692d76787090f88a8ec64b4e1083888e192d8c8a26449646e10a596c466e13ed7222a78e18f9aebfa68a510f4cc8c244bae105bafcfe87c456701)
(br 155
(k 8 5 11 0x10b12760891246ad7092587c04569d220de616703207313d822de70f658c115ab30fe771353fb2c818cf59c941667f0eecf65ba4659ae295d21dcd7031b2cfeb342d3e1719051bbc4cd2791ba4609120bed90fec14fb5c53cfe10a7f21e1eb3858e91318f8e95fac43ce62295630f13391874a0d4ad945851b9c20d12bf1d23e9196092543d667f6585f962a30b3a38b343c3c799296592d9d861528b3709fcf711)
(k 8 5 13 0x65ab52d0a7add6633d5a19e45ab4ee96c2c1ed7e0c1294d74f07b56cc596f314f0eed72bea7ace1619f0b216b36595981c947d873ceca38f8a514ac114a450c15295b6319e8face86385034ee4a38517a693953487b3c9ca9a93c5d970106c9dc51afc8597e4628c739fd8216ebf1967f16e5fc3d661258cafcd943c24ab75f9258791f6c899366d68b21e305ae4650f59c2c77a3e2fe4a4065b3b278cb3644c9dc43d96295921463fbbe167d216d72324b4e79f826add7e464cb3f83fb2d0b87acf061fc44887cecfeef1c2536621fca2bf1927d2021fd0fa3accf711)))
(br 155
(k 8 5 12 0x1de070b12385879947030b365c3e4a0feb30429fd66a7c2d9242c1fd672f19e1fd6698bcc14e3fd6566cb0a7598cf214df2d2462cd9656607259488b13f3ab2c1fe526ca1496a7c22e522cc3ab2eba1844cb3e5a3646ccfc2659f2d898c1a7c2c214fe608494feb3196c179859b2d9f0f9ac64518994581dd328b9493915acf30460cd42c8914ee3f4d7392d07b33d349283dc7e9aad70c042cd4e3d87d4f8776c83b1ec44b2c5f93132db24fe1ea721e9f33829c56609bc19679a24fa6717e1299f9544947e42cc54e7b518a72cc6087d385670b1661e70f1833b3eb2c598a79d8be2cc5f709ecfe2cca6cc5010f61670f1fc5f99c9a659844cd464ee5a91b651711)
(br 141
(k 8 5 12 0x11712296c8c5894613f33918b13042cebb3387859cb459afdd252c1fd122fc69262a3a69672d8983f9ed4b0e1a694d448694cd66bf1b24c546e71319a889aec3e3f110c994888ce5ce26a96b64749d4518c9888a356ca4f643c39e1e75093ca4820c3553e9fd823644fa8c28d3ed79187526a2b45bcb51f489110755ba2e1e085a18ad4955da7c2c79a5e1968b87c44ff295986589f89de4379af0b0ea1fc9a97d0f2644c8f64d50f3fc9652b367c645f8aaa1f1160929174196a3949bd9e17e911aeaac4433d3e92b848a28c33d9619e6f518773dafe9b01)
(k 8 5 13 0x3ec44de73148c21e6b5b90f0d642c9e9153897a1ef33facca785b92753acccf96859c2c67bcc0ee43d16b3acb2eba990cf799f60f3989ed23b18286799bd46cf858f322c41adc4bcbe29f0b5b99f330cb1e66b5bc3c65a3e24c8a7f59ab428959be81fd67132ae65c2eba1970b1ce98bce6ac1196286a3378bd9ad8222e46182cb206d7b18830fea4c3c14d9e0f6cf45d6443c8e1e6cf2dc799fd5a9159c9422cad6798233c5f916c611713226910f6e1a6c0435c65c9e3221ec128627e2650daf238585f8519ad1723a680fcee4f25e8b2fc45c3c8987e429fc1fe921fe267d5990b21e2168b56c8c928feb327e22e1e4ec5f3f9edc2267230b2c917e1ecfe4ce1eb317e6c867878ef21e673d86b06b5fd345f89a934bf87acd174b1ae91843dde7b64cee6311))))))
(br 100
(br 62
(k 8 5 11 0xcb3ec2163642d973d0fe65879ca6272d0b34bd6e2945f906264cab37990b2169685f924b31fd0af39b820de6bf13343d661ed22574eab708b528850ae53d06f3599fc91a7e371910e0f62bd4a5764729458ff1164fcb58a2c3130a5a79234ee635d3fcd616d988a513f1b89cb49489946e3f5d17e22d1b8f896660bf47c988f64c47352bbe5216652ca48730d7446d6646e6253c1ee6e7377cb61e2dc8b1299697e46c8d95e3e10baeca5dea51374a48721f1f45accff11)
(k 8 5 12 0x3fd0c4f83fbcd166912ab11cc1ed8a22e66184c58fbfc22d7e49e3e44c0d29551cc58b1b0a748891938247495ba45fe28cb312ae112a53aaa194ffa4a4636122f111b51ce49187fc6d234989c5448851cc4658938da450a32c739ff1f23e1ac658d6330a57da0d223fc4193e518f13fc6e62858a843d4acb14a730cb528a51cf3147d0a25448c8cab92338a96531b8c85bbfc97a62f114e2dc39a9d2254cff22efb3fc6c196b348c42d96598b332ce739a6637192ecf43d888acc22331659363204935a14950ee44479c4cd659847d434550aa56593432c93d0d4a12b11779ce5212945afc62a7c385164fccc98842cc58aa31295f9c224f4129ce18fc545f9294a90625241c9d0b8aa62314850713f90a5d59c663618a9dc2c4a57e42d9621c2957e2ea445387b2157ea379c4de32d))
(br 120
(br 82
(k 8 5 12 0x1d2891469b3785bc9c7fa031b5f90121737aac54a0833cde45d0643d5e4dc74cc67673c544dc066a42ce74d442cfe42e7673897d5460cc683150c13ce6e2261fd8337988bf3b87dcbd5f29ae9f43e84a5f66f5187b2cc20e16fb1f611926a0e166b5b87d9ae5b8fb07d67a6d466f11373817d0a389fe2ebf08227889998d72fd222528526445e524c9f485a2e53cbf5b934fe838d8830cf9b9067d0bf26c5f9ad0a4d143b8971948d62145d048d349a94cec268ababa7d13652493fc4de72d)
(k 7 5 11 0x304608c13fcc4912262fc7f1bd96608c19e9f40fefb9490f29a91091a69d4ba0e91feadacc7f9ce2a2cc7f99506910b30f65529a44d252266b5999523295688b891bbe1680cb4196e796896c2c3ac8df625b2f0ff2777c5410f579d6ba2b2459691b32c39ceb231ceff41ca45989db5e6e7d8a33ee023a48aa02cf6581fdf71540451a02405153fb2cf21827f0c13fa14cb41cd4fa99))
(br 136
(br 95
(br 62
(k 8 5 12 0x21e89454678d92950689cb454e62ff25a7f8678cf2bc6cff3491346c46c20e3615d364f1ecaba9626ed21bd2b2d94c654a7107b89819c218ccd23d87f1ecaf1b10f27bfd3616e35c9496e658d85bca5fe691c2329ed16b307b24ecf77859bce6a5551952819627355942b8cb15708af1e62590f4d93126cf399a7c27c9627c7995d36e11663159e0cf4fc6c214fe59a6cae12c266cf51a2cca6913346eae196578aa943296b8d96511294d5e66276ef87832a2410ccac5519ee5b37)
(br 150
(k 8 5 11 0x266878b308599b3cd28b32c0fe21546c53496229caf384b14549d915a1a54ba7b07b35d2a36451e8733458589d28b14acb269cc4dd1370851a326b348834a90144c3dcdca1915518896586bcde764d1cd4b2921e1ec349fc94c3d36263150d770a25462c41a5628b2330f1367f41835e62749742ce27292622da4945ac66628c226673114d35e62b129a28c58cccba694a83fa6c2487e7b1164d50a2cc67a8c9a69628732141c52a2545b2945c464352ee848989b2da899896d27694a324d4286ba253f330d244834924fe464b326a0d4b1b)
(k 8 5 11 0x32c34a2a28ce1449154a9ec988d252d1504d62cce868b03b628a51952a50c65d64a0b651673141bd88b6c86926c529ecbe8539ecbe565174b1363da6b5799bfc9893126e5566349bd9c222c448bda54629ce893d94142926662242b617d3f31a0a1434a55b208b6bcdce11c31509a4c52ad90ca29eaa255c207baa95d4a89028a5445a7e6202c90d0a6534b15461368510a2566ee10a228657aa957a0a94ff1b)))
(br 115
(k 8 5 13 0x539c28914e9532c818cf348fe8b29649c3ca06b34584acc596731696785f1c2364be538fc6c89931538a723ed93d8bdc4eaeff1662ce264a87105f67c4e360a367d0c14743678959495ca184cb1506658cb22d666514620c4a98a4195d3622483658b34c433d8a690e6a5459342bc584cacf49e8654c57a9c256d2b2c66622b33310e6c9cd665d9bcb4899660fe690fe834d84184f3f9a5964c44db3c67c4c54e6262a2b1f8d8518fe2cc3dc4eb2cb23e599328b26233d9633e262630f116a38fc6c4c8992f89945cdcca1173112a3f9a43f92a4dca45983f9a69a47e2a997fab44d89b708cb22c734184cb2c658679a516b3328cf19e33ce3132523ceaa8a89b292a3aec7e361945991f8aa65fe08baa9fc45a8cb4a336d021cf6af8988b8d8659993f136996c867a6546136853fcb66e7d)
(br 135
(k 8 5 12 0x32c2ba2c1fcd214f154cab4679669d9962cc65a9cf635ccb2b3331ae599a459a65172d098a9cb3ac92a196cf22c9f3e89f1ae2cd96cf132a7569cc5986bb3cb3ae93509f2b9751219f3b56833d67334646b84dcdd9e59c065b1b0cfa48a71664d9a64a22e6209999c04faff11229459b163235ca52ce02295019489516244a942c512528f65703dcee6226566659b86bc64598b30e239a96022626ba96331b1664c54a277312b2b116658a950a65cdc9a40459b1480a95351154ca62ff2624666a4ee2b370b3808ef4644c99459a031bbdd742ce1626e9e53c52cee021ec85929252d70e3013fa9494932b38d83f9a4991e64cacc7b0e632cae2764c95c733fa966f2d3e84ee2a8dcdc9ba54304fe9b0ef91b841ae523be4618b3718a690f67d8a87321cc559a655a83)
(k 7 5 10 0x9f18af32b29918a215664054b1b14b29050e166b0e24f0e2731ae808b76cc6d4a4d123ac93f4c45793f3734826e52599a4fead1169ba3619c8b918b725b2f2caf3598af3d835924249fd321b31b14f2b8b30f65789845d5c5b8f6d91de23621626ac95eae7f96ca54a7d))))
(br 140
(br 82
(k 8 5 12 0xb91721973708b879f622cef1ba08429de5a1369ba2626c711319bb3e8233eb31b27a79ae4dee71e63cd9609b3ad041c50aa1a73173cd7207519f3da08cf9ab9c96a6af38d8f31e628c334b52246cf33e9c49fa5a27ecba195744cbbcb5e68594afc217576090b65871197298d865ca51b0b78ba44e610b8d85c9ae528512724eb73ce5219619759859e67dca41ceb29490b49c6d0a4d9682f8ae4a5b222dcf1b18279ae44d4e78d86cbcd7313252564248e3295b87346c5b9ad3229f291347379cb4fa83)
(k 7 5 11 0x13643b9d2323620c5ca561ec10bf59879837a467a715b8b70fe6f609f473841c2c20e16653e86514f4f18267bcc43c5f258c179a0e6a2b2e70aec3cf20be857385bb9d067d18216e7d418c17983aa267922a60a0d3f358d88a9ac2b30b49cb4678ac95d5a0fa3da2aad159245272d32b9c1fc2cd0f1fcd35904f1ad66915687f0920672bb04fe8503fbed6ee73ea0e5299))
(br 138
(k 8 5 12 0x14f282ff2c44bcfae10c1a0842b2e5a1deb70cac125285b2cfa1ff014a44956ecb56a0c5c88912d949cc52ae50627cb115b2932865923272873b096a666a6515a2b41826b4c9f456a44cb2908352ae616fb0658ff32c8b9071b42d0442857bed1f8bcb54a0fe6f06f42a8c0ff4d12b1b8faddc21018d92d5362e2444892ab77fa949d8951dc47e8247c37b5e5a858db84ba23633e52a51239b91f5b813996cd50b130859ac7e36e13eafc505f61f6a3608a50fe9abed963840ef41658a0a451628e8e244709f4ad91a64ca0fb2d15a132cb147393e9944c8999cbee5229a1e5374c84cd363f2307960c4dfe4a42b6d3351629ca6ac5048947357092d949f414a9128d7e194ad1624a48abf3fbec988952654a12ab77094906fa6d05224ec5295f9dd044ed4b3551c7e36e7)
(k 8 5 13 0x11b3fc5689ab05ce8782474d4cb9ca68cf21e4a9ed5ae13293b47c4ee824f52d89d349e84ed6e22596bfa6c5c47d263ed665347d24a895188fb9d5ae15c91f07b8fc8c2453250452d342fcad45937358fb9c7395a2b52f9e8ad92c3dfe060ae4ea32c41b054a1463049b3ab9c9184cb9d82833e869568f433cb70cf3eab4b17387b2cc65c3d0608965a957f2d1324dc87a64196cf4ccb4fa0d723126cf0fe22c7b9199ee156996521376796665a644de5ae11661c52d5292d32e5235dc2830799e84f65f230fe3cacdc2fb077529c223ee19286b86f3bb843b89189b8ba8e061f71765a967a0a352ca4e196afe3701)))))))
(br 98
(br 120
(k 8 5 13 0x1250d79d8831e60ff3720e45d06af74cec405e6e79a9f4405ce449234590110b41abc46602e73e89b8f64ed131ed5e27689a0dcee913e6b8d2a38a8f30f3838af899bc5191315117518de1b2f3418d72066c91b0fbcc365e6834d9b64b4d09f8584488b77d34489bc778bfa383e9a43eb653f0b1b23bcbf48c5d464dc4590724cd41169b0ee83348d919f573e892a0c92a4e9b36d3441d133788ca269a9248c83bc0e3689afdaea324a3690144dce7b151566262b3132f29aab31b6b9c5e72d039e274d8d92f8487d9e64ee0e7d9a88da143b95a25e8714d56a7d0b2314d56b9e2a12345848d16ef97ab49d880a769f6bc6c4893b1463d94d29a574fa143bd359da1e470707b0f6459be2610e458a322d0b1303ea2d4b1b6bbce5ac9)
(br 127
(k 7 5 12 0x4044ab6480b9c445b673844d360f23d5fc8439d2128679d5ebb19749f474850c848588ab44dd7e11b265aebf43e8246c7b8ca122645290b9b9f48c891484888838cc6e8e4441b25f8c9f53ebf11b3a95ae774cf42645693764c4602136107536da644a92f4cc45cf1506d5f84466e9b849112230f285b6119aea7a122a536afdd325)
(br 141
(k 8 5 11 0x9c9744fced7e1b5061128c9193eafc528858ca0caf3d13243c87bcdce2cc87a94579ec6b9314f90f33843caea53f8710fe4f9f672994186bcc44d9ec598d798935166a69f672995fcb44ca22106bf5282969abf92820cbf29a20d4a20cbf4cd9e232d6c896a6422c529fe762874d1163f8e73b96b244b6826c8b329f4d45622836dc0433de642ce720e7a42c26cda23f3d52afe4a51cada9442d33194b525a093d4b428ccafb0fe2930b3e8f35665a28ccabf0e78c8bf20e5ab10bf3cc679e6e7ae87f13e7d1ce839ea966a132ad0cf9683fa655ae722a4667a9692daa89b265e6bf15a2b62a4ec1f53e464ad2ba667a4ec3f8db550895fbcc328ce3f8aa9996a0e22e9)
(br 50
(k 8 5 14 0x465b70123e276f389a12a505fbce1221edb80ac441887c1c7b0db518bf838bf3d98c8094273b3c378833fbcd162256206ba8db2891ce8b528809aea31469f0f61ed4e33d16e70963a442c3d16404f6bf10f528bf7486bcfc53c3c59afdb2834cc4452c6cc2d0609928d4ad98885fcb4cf0a53f922e720e295074ee5adb1464cb660233c96ba613350e732451a95164887da4f1117e97856a2d22e70fa4188353b6d3228c8b3ee12045c8d2299081c2d7e1328b4edcea52e2588ad2929dc2d33351467d93b0fa1f6774d4189956c45d315)
(k 8 5 11 0xa6a0e15b2720e92cee4673852c7c83a4e8fcb45fc95e7011929a8c977c245f83cbed0a13f5936452abc147279aa2afb8583dafde646420e762c66b1573ba436ca10d335192508fb155688094bb3afd350fa49dce64c569a554aac84528a536859a142fd0b7d1b4a229b4f8cb644a90a4186d2893b64841944bf74c267a1f46ba5443a244394e28b9c5993b3d83dbbd4a12a43bbe12c91011a5161928b0f66f3eafc9aa84859b636ca21d26dab50e1b6ad3a45f9b2748ac569b274d0e761a4551667d4c93f224a579a0e5b11)))))
(br 138
(br 86
(br 100
(k 7 5 11 0xc70fb63db4254a6a073b1f8930f68b3a89bce457c4c6595e522547f7f8751428725e4bc9e4ecfb3fa558f091468d85365f6d7fb6c4f87f3687dd0cd71434ca9caa44c3ee46d7848ff0d77fd0c9dcbc42824daf434beca18e831fc368d73fa4c24dae8b3aca662f1)
(k 8 5 12 0xfb1f615c7db1d42e719646c7f142d7a48e7116cb248a990f1335c5a4579b8da26c8b87b6e6226239cfe45d74498933786f638739bcfe5984bc432d0f7f848b6c8f87b638b323f197fb9e9a10619f373284ee2e6563bec244918f6c773d35d249449cec7f9cc398d68b0c77fa0c1072f638cb122af3585f15c833f9f424c4ec5b9cd26910913b8434995c3b89f3e8779cc9fa274d48dd4ca1ac739f429cefa59941fe6213cf67541ca5e2991b61b624cca2558f3b7d88731c438c7848fae95088b0fe4db3c878fe1fd0f4a9167b0ff84a4c286128773843cdc5bbec10ec77db9c21df626e8f8b4cddf73b6d879195cf013487fb9c7d93721e736d8c773cb420c65106c79d91b262c773ba53311))
(br 120
(br 62
(k 7 5 11 0x2175513260abc60b9c2ce02146db6bcb43791b4f906264c110f4c93e41d5d5e182d79d81bc3fa0d0b5535e5b290d73788bbed0613ee95782533751b5e5a3ec07f41c5e8ee9252305b6d79d860c0441ba5cf35146949014c82f8ee9d9cea34589f1074289f57a2442e7673a6cde10a9f1fed75f86ba14af1ce26642752aa405322769b608e7749fd074d)
(k 8 5 13 0x136db13683cec2bddf4309f24626e5e9324a53e5f57779ac898859fc8949832a4c894f88b9cebf48ba4398fe39d7e8090764acc8d9b61be461b6a309b919bd262143b877679259fc8e76d70d74d8d7264ee3a5ce1d28332451b5d26324832cc46e464965ed7041d0dde6b8a39292f2cc9bba44d9b6d7aba4c5991374b9c4da86358931460d6a35fa4439cf683748930853ba7f236bcee9a6d29a929323ece75f9310fb8d9325ba447d8989f6854c8b33ed6e7f4192524aa31ce3f8739fd06998089920e85648db0c99184d9fdb6a36b8ef07f5bacc44c89c6dcebf0aac2d23112b73591b7da7c2cdce6dc04598d6c910a1bc910ee64a8e46d72e8978a3378b3679dc5197e6b1ce598e736e9b010ee35b244a5473fa0e5ba0c91864c8d2951b5cdb2d))
(k 8 5 12 0x2fc5fc5c4f433e6f2d7d93749d7f1104ccee5a196ff0c19b87f7dced060cb419b41fd2a5d0fe9964b6c49e22465824e49914693c44306261069913241b06774d328c91366d09964cf432d262664625e990cacb36c7c3f88b16e4cc86320db6f329f5fe2cc33c999c87b2dc37a8e9efb26d8ee705565b290ca16e6d41c45f645d1114d88cdca389126f4736ca57e0fe2ecb43ecfe1fcda8320e7fb25b64653115348c7c09536a771f3d888a2488a55f64db1c196764d88fd367233e220ea9314d3aa54836089db249125e1967644e9a889b5973773c241d50639c8929a36a0ca21063dc8c98c2e322766bcd436b9c0fe35cfb1112240d463fc2d7e29e22ca21fceb39132910fe32c3dcecda8373d34ca28ce71324f832a8c993ec642ceba39c20cdb3daac4636e9)))
(k 8 5 11 0x8890394a8427f1111acf0a185c3e52ef21e2450f8f9110b387a0c5991f32a3606935a1d7243dfe8d6dc048b92246c8b096db04d917036bc242cc6d916d79887f9dcef48843e62db41a6429281c6c2067f59bcdae8d94bc48099e1dc3b9946d9ce6e3bcd794a3627e4fe3f290cf32c05220d75b5189512b5520f0920f370aec0622b90f648d168d9013ce6e0f6f31ae1ede72946ce60a28b405728d8788fb5c5188595d9f0f0cf4d8f62cc2bcea7b398ef0cf949eccb3709a95e1e26c690d28f85767c3e1207b2bb3c3dcf449e7e1c95baca7b2d9bc4542e1))))))))))

end OMA.CellHier2d46c9a1

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H4_R9.H2 := by
  intro c lit0 lit1 lit2 lit3 lit4 lit5 lit6 lit7 lit8 lit9 lit10 lit11 noRed noBlue
  have hn : ¬ OMA.CellHier2d46c9a1.Goal 216 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
  apply OMA.CellHier2d46c9a1.closedCell c hn
  · intro x hx hbx
    rcases OMA.CellHier2d46c9a1.r_bits ⟨x, hx⟩ (by simpa [OMA.CellHier2d46c9a1.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
    · dsimp only at hq0
      subst hq0
      exact lit2
    · dsimp only at hq1
      subst hq1
      exact lit7
    · dsimp only at hq2
      subst hq2
      exact lit8
    · dsimp only at hq3
      subst hq3
      exact lit11
  · intro x hx hbx
    rcases OMA.CellHier2d46c9a1.b_bits ⟨x, hx⟩ (by simpa [OMA.CellHier2d46c9a1.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7
    · dsimp only at hq0
      subst hq0
      exact lit0
    · dsimp only at hq1
      subst hq1
      exact lit1
    · dsimp only at hq2
      subst hq2
      exact lit3
    · dsimp only at hq3
      subst hq3
      exact lit4
    · dsimp only at hq4
      subst hq4
      exact lit5
    · dsimp only at hq5
      subst hq5
      exact lit6
    · dsimp only at hq6
      subst hq6
      exact lit9
    · dsimp only at hq7
      subst hq7
      exact lit10

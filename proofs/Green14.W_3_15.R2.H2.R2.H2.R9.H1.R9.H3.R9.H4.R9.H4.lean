import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H4_R9

/-! Lane-parallel branching certificate for a deep `Green14.W(3,15)` cell-cube leaf.
The checker framework is adapted from the merged `Green14` lane-parallel certificate by
Michael Siebert; the branching certificate and bridge for this reduction leaf are generated
from a complete finite propagation tree. -/

namespace OMA.CellHier0d2a0592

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


def rootR : Nat := 0x8000102000040000000000000000000
def rootB : Nat := 0x228240200000000000000000000000

lemma r_bits : ∀ x : Fin 216, Bit rootR x.val → x.val = 104 ∨ x.val = 123 ∨ x.val = 97 ∨ x.val = 78 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 216, Bit rootB x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 117 ∨ x.val = 105 ∨ x.val = 93 ∨ x.val = 111 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell : ClosedState 216 (rootR, rootB) :=
(br 125
(br 136
(br 79
(br 138
(k 8 5 11 0x629fa4de52510a99b9358fa6483a3e1fcfd988b94a454a1c98a66fa491fa26a99628a93f6630f15a2b4892e8730a2950fe89648c51fa9918a548fe5d3291f153073593741d073b04928e839b8cf20e1e10ea314617d0f318592319e47d0f317e952ed11f28f37518a32f4398ca8518a418cb171471f0853564737be92117a3cafa672434328e5ae6ea38794715a112c55ed461fca394cdca29471f8491f22e8f9248b90b24c5b2494726441c5e1f4328e17216c764917e6e8b9438799c8bafaaa887dbe862b70b9b93724c1e4a49338f216c70fa3a8e62ef)
(br 94
(k 8 5 13 0xb9182ef0c535b64519de2fcc26f28a6c9663560e710fd778994b92a41cd687182514e11dec1035883cbcbe6f708f542424ae74533b54c212ad54ba247e90f3f68a43c67bf4294378ca4994a325251345112304a4a24cb097789512d15ba2a8e4866b5537909212556934532a25c20514258a39935212674497c44a544687ed547e9bc83a34378bf289568a716ca1438885708cf146af778a30e20cecf7799477965fa172a4995da3642925cbf5da0953890acf77d148394641c7e99cca2250ae1aa8cf12f42c24878fd10b4567bbc4b8486f285448931fa6759b866a24644d24410a397d1f839170d66746c8f91f9ac1d12e16a890c1c35a1e83887c1e5e6728c8788751bb5ea79)
(br 50
(br 118
(k 7 5 9 0x1835508543851a56fa490856386351887292cf7e97c968c152c4c3890a3f6aae12624bd9e1465b4a417d468710ae19cbd41c9fa172cf112e114628c7329b38949643bd46898782dce4679662f9cc20cb32bdfa970e11c3075ca344a24ca328ea48e4f345)
(k 8 5 12 0x42c24918a584cb444d461537597955051ce50b2d0739dd144286f262b6a16722368a5f9181daa4a685b1ce96996785cd143996d82fd04c5462368b0d13b3fbd411b09326462aa77cbc1cd47239dbf4a2112a32e47ea0ead43897046cbe8a305470d18a9a8973e860a932f48e8a4d662fd292277231664bdc68a48cc51733b9cbd532db2764663632519a5a1210a38abc24932b3b682da645551942abc10620cbe5b4cace5a23487abc850f22be1e991692cc97c1edb397a8a92a69910a555726725a2650a0fb75548a906726696b92f82bcf3430ada596542cbd06cf1060719da0d5e1068da3e17cce9323e5b5ca5c8ba3e44d173394b8d8a9cc52d97acdfae1))
(br 160
(k 7 5 10 0x4d44c91f1471729d9c4dd0f90a96272a396cec96891abcaa48cb791b55a28289668325662fd033b1498bf68a4e5ea3547ed1483c3d0e1234abf433b169a3d4d510f98aa46c8d596b1497860a8ecefd9db6c4dd2a528850be5d43844b0444952d5089528817e952851fa485eaa29c59eed)
(br 182
(br 39
(k 7 5 10 0x11b4520e2366226566851314a83ca1532fd11a21e12c521e1eb2f1eb079db6c2bd064b8af2f8b910a794a84cb3c388c942abc2490b4cacd8a0e2429441be5e2666a7910a8d7ab8446c43c8cba10a3d71f1ba383c91a85988851c442afcc11728d1ea42a323d459a151b47948a4a144650a490b70f060bd4b20f25d1668d4297e5eed0510bf310a2c11c24d418e10e23cb3d5ad5)
(br 28
(k 7 5 12 0x3859e950a31c5c233c59b6c568e2e12d87d1748d6cb14388a93c9b6f520e4b8549e59ed50db28cfa568679752a3646c9c3650973ea1c4c8b313323b28ad424ba832128d6289c9c49d93b46b6dea03096d06ad03c93506a96a9441e45d19eed4a8569fc1fd261855a831927d6acc44a8958c8ed0f51df552e9aa5112b19418ed20c9db551ac1)
(k 8 5 12 0x6f1aa2fa1c50c7f389431bc249c66e831372f9da29452945b27d13ba1ace1679b9c4b650ca52ccfe132d90e137a8cfa14b2d0712dcbc679327f1da36459b15327da58f41f4ed918c90e2839b87f0a514b07419c46294a7dbd867cb4294fb31a5aa4364d50a56c99cfa294464ae99126254a66a8a5152d51ab370c72f10f7a9ab0741944e29728a3f69619c54aced59c86d974e114d6d8a9708db59946aa10633cfe294cfa5aa4708db38672999695348c7eb6498bb4e18c92309dd154a6db5433bf592851b24c523a28d93be5e25d2a25dda25e672765d041b6e72997a84b5530725daa79)))
(k 7 5 11 0x8d11adb0db84897a0c97708db15ae1a2bf470889cb4419e4faed0b910a79708b94c43cb85da9512347d3284819d3243d5b456d94322eaf226b370b14272e110aed3c93d1c34912f453151af502cb045f1c24d4189520c0a21865ae141b3d5ad5))))))
(br 135
(br 138
(k 8 5 12 0xad1469907f6489ba8d07438ad10e834c954519351e957568ad62935969f4b91327e8fd13335b087f13264ab46497a3fa8d8b450974c8ad438999fa761522a66e87112976acc42e50e526760f33b29214a739b94910f37bdaa428e9f0b0cf282879b87b2b52a53d3b54d0743908a9d0c27e52a0c9fae6874f968a32143e8b2a10af52aa652ed14a2db396a87960e4260d7b146266cb730873385b2bcf753968a3a6c5b4a942a1ca985b2bcfa106af529ec4088756850d1ed6a30da0aea1438ed1ed06d59480f2812966b1715ebd0a35568f2917a485532d8851942c892a1518ad0f2af19c3caa620cf65b0f21ed42732ba1e8a1693ca1c99146306bdd0c5ca86a343842a8d3347050a2529518a143b5662ef)
(br 75
(br 118
(k 7 5 11 0x3f4a90f6369aa2a50e7d0bd7e92ab915e8c9199f88341cc6a51474beaa6a92f10adb4d92f25e837ecec1072f3395e1ed2a25aaf42b845c8833c9211499788710f4990db55223646e8f39136bdc85c2f517246c94a0e8e10642abc37ae5c220c8fce54911a438875eae5fb45)
(k 8 5 11 0x25499132428858494b3508142852d854f14b3525e20e7f3d4cb144d88710a993e85e92b2d5c8a9953579f42349596ae6764ed2f4d45beaa1726727671a994750c2f6d35339cb6125853598bf441d6951496c266a5145e9454ccbc2ce5b07628b0d14a2a76a996b08d9d97acba7cb4aa92d0b362d2e8a0b6bda9cbdfa07b4187b3895584821c9a9510e9ba84576828998aa5aadb12a12a836a82548327b549903287a514a94922e83b09edea10296a141067b8bbd44a87b1ea3d4e28141bf55e1949fce42b91a15e8a1047943a14486fa1044f242a2c1d1af55c94925ab912d4493741cf2d528a9693583a142565e3c8a1969ed7ae1))
(br 67
(k 8 5 13 0x2b4568ad4d941365526713639a8c298e6505524c946890aa20d2a3869225b09515de28450a6d7a4b51f4a477cec1f50a2a55ae1515da0faa2bbcc90faad152836a92f13654b85ea7b0ce4d5fa4fc50e42f515a7ea7f457681ea5f27dec1ee6f3f70b3c4d6f627242ae44aab67e2149512b356c8956d82d9ec50d46590852a68e67778a97a8e11921edb6418954de82a96acc44fd5312a6ba18509728d0b976c647682a75597c85ea2b5aae1ae8ad08d5cbd470a86ed9c894d748fa324648376895172eda08ed6c9cd5307)
(br 63
(k 8 5 12 0x2647ec5c768a97ececf50f5549353145162e62b6c7aa52ed598968a96abbc196da305061eddeed52da43d8fd51a421792fd565e364ef53e5a0f68ca95450f6d5949453545c92d62b662e1b6a34c8569bc1b5ea569ec2f91213471324f6a370cfc4bc96a0e760f6a90a916cdead083a4abdc24a49fc844295f6d13f9c897d0e42f54ec278fd5992f9fd15dacf0995f8b3386364bca3d167219eb328b393983dabc3859e9523735548cf2c3350a39fb84145635b676ef4281e4513d95ea97a865831b2e72252ef42a8dab31)
(br 87
(k 7 5 13 0xef0ef76a9476a828112a6d9bc3b50a224a2945968b342bf4f54c8bf1da5f13238871284c52c8e43899ebd1317e9b2215db414084ca24224655ebbc42bb54a15a6cd4cdb379cc8b99e3d43b4c2464efabab441d41399c5024b5191facf19ed9384de3bc9d8aa77bb54a831317e87109899552fd6c92d10afd083529eaa976876842bb44be72f52ed4c2144cbd420deb498bb3c6dcc5c2106ed4c5de7b)
(k 8 5 10 0x13b132a306d94b543290a45d060f73b4db64a287b4487aacd0635451c6f3da9428f4b2d642a8ddf459485694a7b0f25c8909bd5aa39dbb4214429948ca0dfa3d44b5fa837683d93c2c50650ca99a92f42bf45c88312d629bd5a07d37ab4b6e125e5989dab4549e58e2f41e6928514390bd45c8ad3cd149eed4db3c3e867468fd2622f52ad916650d9eed428d5129b78e63550aa511719e873110259e0e41cbe2e4ae2f52127f2933bb546bf))))))
(br 100
(k 8 5 13 0x27f3913997841a6642a5147351215495b9ac4c46497cfcf64648b9194cd9d4b450f610e99145439ee1ac523e2a617e2f35a288fa1d2915f3584c548a9155187b41ca2b2c8390d94907094b560e839f9bc515aa28aa162c7d0e27f2918b1f06aa0cda22a89518cc2626517a3e152fd28a8fc54869ab313686a98a953d92451a3e196fd1ab311468fc54da455133b3f844cec97996226170d22a45646fd57b6c9d8579ec52c266a18e8718e568ad9ace421c949ed235683f87f9da4d4b456a8329271f2772f0d523e97c25454387d05b3eabe9a7b1261f43e944c54389927e62a1cf610e5327257887ad9ee761263d96d1ee72a1a2c8dfaef0195079aa850e10ea307f90a4623e39c85127b1391da0e0f72144cd55e0f62e4bf3f10aa2c8c1ec5c97e7e7f0831074591abdfae1)
(br 86
(br 80
(k 8 5 12 0x3b46d226a33848689b20ddec71523bdc23bce1418e10517686d70a0cde21235a1438672c51297691720ddf1540abc708ed3855e3bc6d1de1b489bbc9e3bc5b3e9bd3615c671dec722a63c24215da6a9e5061f476c34369963bd02425066749b3c768653b68a2a58a1cc2a5b68188391abc3b50a6a8c59185d0f25b076c4d0afd9f93c62879a2851b8462c2484a33459fbbcf63b46aa960b2ef9cda46ab1c76c8486a12354f3456784e616cb0aa2a5aa83838832a494952ed0ed10b392c8f2152512a8792a4fa243294e68a2045d84bbe2a87)
(br 157
(k 8 5 14 0xfee10c73daa4990ef21345578a906154bbd8e24cff550b605569efd9fbb42a4da39bbd0e172cf10e2a4aabf491b54f6ef6391511576aa55e5112619e8184887548c54c836bbdb6099679fc9a98aaf70cb46381c5c3092a4779da19efd70a4c778f699578b10f61729367bb454881b3c849527b49b84fe15efd063ce6161555ccfdfaed1321ec2cd15da4e49aa65faef4399497a8a2c2a2b3e6a07b679fc3d9454bd9e876a8fd47c354daef1154d5faaf6d84f33c7ea8a44cef2a4f6af131409fc9b87f207378a91f6a86dbbc47dfa27e90b3c428ca7b7795e8a87769e420d02424a9628263397e9443c8b9868629647e9e502876d8a90839cae45ca8e790b23f467ae5266524212a790a2a9b48792a547aac5450d07226578e6521fc32a4d72214f3457689f9734513f3299f3526ea38fd3283fae68aed315c26f)
(k 8 5 13 0x7f4642c932c5084a05de31421d52d57098246c9a8da7d0c51b4fa591859e6f19e21c992a828b850a14485769092a43fa658a0e136aa5aa8310e4c89cae439a65fa214cf17baaa4cb1769941fe321ec3dabc7f948cb24c7b6785b04f3db1c4aa5aaf28820652ef117499327f0f640abc2e5da2668a4e5451ab09aa9454d4c52124cbbc57836dc4ce24c9927b865a1550b1db13384779c3458cb3d0608167cd491b6c5787b67bb4f2314254d528ca423f0726e62c8d5ee10d52a49a1c3132789ba4291d5cb620c4abb425a8391a6ee157890bb4918a996b5526cf378c11aa429361bcef41b1c2050607eb850755102c591abc2a4657086506594bb566609fc7787f1c2834c84f26a1e5236ad5c50d06af378cb0ca1966eed10620e5ad549b3c6767)))
(br 128
(br 138
(k 6 5 9 0xa99ccbec5c398c728e2e147358fb9c4c8a9c7dde22f3909aa24c59ca0499bed1448c9aa249bcb55e28c51b163f3b)
(br 162
(k 7 5 10 0xa514d578ada665a4bca6abc97b6e774310e6d95b235b3350fa4092f0e6a3608106654cb84255b60e28370abd2e23566fd09736d66106e10e18c9ac3f9b6b30b322e45cd6af40b64f61b2a55189c8816ca949797eb34cb141248d608b4a254ad5)
(k 8 5 13 0x4d49ab141fb353155e7d1de4d836cfb35869aa8926a2658a4bd2d1fa549f5b625ac54d462a6e5cd35b26a8c51322e4ce4d596d92fa5c6c8d97e85497b2f4a849235aac11356c83658b4d9c92d26b1f1989913236b142f52f96bbc9a87325d7ad92fa944a443ce66a4d4548bf1fd332d628bd12ea52728683e8bd59db418cbea596b1452d4a25ca9a96b7356cc4c22457d5e5a15214a7f4ccb58a6a8579f4578af96c8cc17e91f1faaf13535672890a97e9aac118a18a9996996182629aafd97a5db615e54eda2732f8685c8b946995fb550af91857ce52e8683edb4266a6a596b144b8aa1028d15f2d0af96af54b356ccec28e6a0bbd355e5189aabca39c9332d629aa23f231667f0a99a8a94aabc4bcce1ed2a6a92f4b5392733b9aa5dfae1)))
(br 65
(br 170
(br 157
(k 8 5 12 0x4b41c65afd0f529f433fb6c4bcca4bd8233c7f0ff0b3f596ed28a25c49b3dfae11963d4854b95d1fb2d10e2eb157ecfc7ecbdda1ed290f73f2460cb2d86b3db212a42bf5deb1143678249832f3f94319ecb1ecc56c87f425dea50cb4b883bb58e31cde36437d5ccb3f85332c3f47b6ca6e7e0c13fad2215fb4b9789331c8777aa44d43eac65a0f7237e87b628c729efd09ecb768529373dbb491bf5de14b96d1416c6b3db1453e2e1035739bf5c2af)
(br 47
(k 8 5 12 0x27ea925e464f62e48dc668b0d08bae50a2249ca158a46c8dce44be423fb2c94a7218e12859a842ac40fe85bda3552f528a6394f5487f0aa0ab1b25b31639ee320fe438876ada6161bc29f4da9cb49fa5b0b28b2319f2f7ebb43d87b288c521729b786f26f0b10b41e6e182c71bddb2918e87a787690b371fb236790b42431552659232c4f6879fb6449a2e43843a4c6388765bb46590afd589175786d196af10a3b55e4915e8baa54aef12613cef3d8931ed6613c2a8adc5d2311b2f42bf572242234fe853b424cfed522e9188597bf552e1)
(br 179
(k 7 5 10 0x6cb3e4294c2c6a8d565c5c9693951e524b5391821ecdf296cc6c9b8658e690cdd9e294d59491936c52bbe2f4519e2e4af33e4616ccf6287f6ac244b8973f84bbf572126cf598919eced15791bf55ee1)
(k 8 5 13 0x6cd3c7e953579df23286628af77cdc0f6e71ea6c9536f578af2329086d272d9356a71b076abcde31caf73cde9e2db534865e0df374bddf2926e365623b55e3bd964bdfa3d5aa8715e2aeaf919693bcb30d5ab87f12e857ed2e5e1fc7695eef2ce6ee1112708ed658a5c5c32d661ea60d0cd563cdd9e102cb10ab11318b828c54c19ba46a97789cb54fd4548bae445dfab3172224c2356725d19eae89a99e6e2362e8da169e48cd50933fc5c678cf45cfeb30cb67ac67e304d515f451b7211de3bd8afd978b9173170ed7e8655886c9ecd554a1c5158a3b50f2f0c6708369734f3550e3558e6f1c21671709576944e14988aca5627f1177085d1027b0de4dcf6e17a891a1c40b85fa4dc46652cb76abc4990e10e7b589371fb311fb2357bbc937d))))
(br 156
(br 119
(k 6 5 8 0x24cc707ea2ad51fa7b50a1c9a919215da1944252aa10429fe62849762ab107b91862bf62e3f4919ed0eaf)
(br 103
(k 7 5 11 0x4d44bd8a4be424d58e3153526e7f29ead96e264d4a52648c9334d56e8b0d1725985d6392326ac72f8c50c591d8d42f5232065a062e559a90a08591d1486cd5fad914a51491bd49fc54af27ea5a188a95f431319fcbdfa2e486a9632ed25a7e98a3162e514429cc4abb4f55c89abd439b1566e1)
(br 87
(k 6 5 8 0x7aca45498b372528b9299ba14514559a82a92a817e87b62b643f519a786f21e623f43f90d9da14baed12a7e85f26ea12cdea26afd96890ad24f6467a9ed8ae1)
(br 63
(k 7 5 12 0x1725d14db3d1d370cb59c2c868329674510aa5288b12953218a898bb6460996db0fd988354df3154966e12864b62a1b6952cc8ca9485ca43d4b97e9973b288e7135316aed93562e1b229485cdcb6934ccfc6da520cedb4c89970884a8b5356ced216e12f8b4a534f54ce73b6fa36cab8dba7a6e772f)
(k 8 5 12 0x172fd247291316c8b92c69f170ca6d87d548f562a6491858d3e2ea11b232dfb3b1ea1ea8d3b61a53ced6a90d5889b5ca1c408b4d2d5b9f8c529e62b6c59b8542354fd9d8d51fa1faa170d2c4a87ecfdeab91dab143cbc54d07318e18b93544832a2e6326a89978fd1fa315b2810b17e92c6ca6e7e2c4354b944c5c709318bcbc3f5b21edda365191b2fd5c8990957e98ad91373dbb4d554cfd0e22e7ea2a9a9ea1dafd1fab90923651928aa50e3d5230b97eb65373f6397c6d9264bca99734f2829a8a999e9e13e5ed54394f3558e6f)))))
(br 119
(k 6 5 9 0xd524cc7098cb4923d84cc545092d98b558e50c25497b5663757ea1c42898d2e6a10afd768650f663a862ab10ce2a454cb4ed4548aa4cfea5)
(k 8 5 12 0x14f969530d2524249bd165ef511b9bc544b48c91b5cd161b67145978a28a93dbd49ac565231d19196b167a845288754a164b44b99ea1bd91b253672873b6384ed422c4be970c5ac65f9fa1ccf7e94d2168dc552d2533f25a1698dd3e53671973b3f8b93f68aed1ea0fe8d13142cb5fa4b44bbf421c9e55ea621c6d2a69192efd50cbc4cab654d2d989fd521ea9959b845988ccc529428b36292919e63cb62e214ed1524cbf454931a5cb5299f88520442ac4428aaa9152fd2c2a7b166a152c70a5949bc918ed948629fa972264f4ccfcae9170cb76ca6d24b52932e7e7f12d5894325b1976896a6ab17eb3ece12e378cb3fcfc3b52ecf0cb9f84b562fd67d2c4b43290efd8b9ce76d9))))
(br 80
(k 6 5 9 0x4d46388d9a95ba2c344688d1534336bd45fb1424d9e408876288a98a872fdfa11a9b24c98a1c43b1428d7e7d6abbc44cda6a9fa44c2bbf566e1)
(br 47
(k 8 5 14 0xa511952a1426c7b20e8da3ca449b3c4668a5345ca3446c4c8b91a5d4288d1024110a2aa8a999a8b6a5c1947b2368f2933dda1946d12e46a65fa2cc8da5f3511a2db4d4bc5d8ad913253d2e052c362f734987929a854d818e852e9454cc36320e646c347ad266a25ccf05b4ba658ae707ec25262143b5153fa4d72194934bd1751bbc24d360e6fd0e6c50514b8f21ed364bc3d9abd56624c4692611a7142bf44c87f1751af55cb84525361452e468d51f4853c8792342ec34235fa65065115db151da1455370bd57287)
(k 8 5 14 0xb28b93788bae5373f97e4545fb55df310bf3bd4632dab091532fcef379153553622ea39ad3c709b24344d9c2f55c8b9779744dcfea1a6a6c8b329ee17a8cb6ac4c4b8f5166991c5ce25c996cb149b87d779260cafd1db150cf7e8658aa4d721fcbf1827d17e779da32daa62a2546028ae4ca93598811aa4c9de8926e25d0e77996a90f63f6260b2ed65acc32a5a1b2877e8db1332d8aae4937d0e25c8b92b870ae46ca6cc73785983dc6e8e3662f6918a8b96d768b370d343861238513a3cfcfe126a9093329fab917251b1dde14394c1d2311b6291ba7b6491bbd7e1232d9f452996a9076a94fa44ae48690d89a4c5facd9f67)))))))))
(br 106
(br 132
(br 112
(k 7 5 9 0x1271279a9e52a4b496ca44b61e49ccf4704d3ccd5129f19e9184fc7d234989f214919236ba6c91a0e5a20e9f1bc20e724b61e792469384acfcfe939aaa44a494c7c6787583a4eaa2045348c29b3c879ee5a33c16eaf23039b3ea61853e246cf49cb506ad)
(k 8 5 13 0x28c3a99e09729d157b231525196785ca4246929c82a596122a3a498c32e2b3f9882f522bf33c67867a94ad9f9fe5a26c2fcfc9709c9b50648952cf29a628bd4885ea92c551a7e4610b9c8569d64f4d1222b49f93cb65e18c569d48914a710f6568bf21ef66d0875695524d0352a450f20640dae2068512781a257e2353ea326e4fe8628f6d7a8a1c545766f3f968679644f0b2911d69a7f9487b1234197f5710649a450f0e24a5156789112f4fa24c67f064c2e2a4ee4e32e1ea91122442da253e4543f9154288a98d13295fa8c4f897c0536bd9abc48f831a35124a83a90f7b25e9a93e32c7527841a7e46fd08321d0a1d5970f09332e4e43e5a3f44bcb65e21e879a83a9ec2989765c9c8f90f3d9c6527f5492d26a710b62025b48883c55069f09b23e8980896944e22528799c94cbd067f5297adb))
(br 148
(br 138
(k 8 5 13 0x13b3ea1454992968489922c9fca99da4c276a3af8a5549df030ef5283fb255acb07d0fe590fa1f54a516589b093d74faa51daa9a083fcd452a2452a0d92e526226cbd9d8ef0ea76decda324a515a750b226a3aa6454e86599d8ad65da4fe29254c5ecd6d33b489352f4cb29e32d53078789f13753c9aa54c41c9967d17b0f0fe4d47f4fced46f11ae5746f2da4c60f35878871ae35e37310d71c9f546126bf0c65f94c4d9ded74884bafca90b6488c62fe069b0d75ae8a25a87878871bc7b4887b21c3d8de439146351bbddaa1)
(br 122
(k 7 5 10 0x27c51e36d711b6b8892276f4faf483885ceeaa33c679fc8bd1d4a112a527e63aa53e294a90fe26a83838f71b0e6246a927c2daf2d13e6b8d709b4190e6baa4da4c4a3a173f1ae9783d97e36a53f8526369f51bc4548bf8d923386264d40fea5b6cfe1739)
(br 120
(k 8 5 12 0x1ec4ec83a1d5a7d15b3104fc4e76a5262396765e8bf2b49895a4f1064c87554a5ef66d19e1bc2da1d5a44c4f96d030bf27cb73b528779ec1ed9ebd0cf4dafd4291083a7c9752854a1c54a5d422448392ea15e85ed3554a5d970f11b4289b6790f9f90f2168d8e54da4c43d4741b2e6213b98a4c45e7e32e627b5684fc4c858ed89cec277558584d89cb493a2e2662703529fc44dde40c3e9474d4f6ef2f931438277034489dc0cfa11331d050aa510f778a18bcc57e1cc469126b0c6499f53e0933ecd431913324be2931b98a141265f4ee62593f9231433115ac914281964dea3)
(k 8 5 13 0x2341859232646ad1222f4f627703046a4d7f399187d1128d60a8c273352ef4528a3d9366d9399a94b77d363e3bc2b9cc39a4c976581fd3b4d93d2464ee5091a2bbe06a5136568cb488912b5de514910a54bb2c56922a39382fa6c3fc9c2454a2949793c7e3625c27c83a289bcb68635c9712db3a7e4ea52b431d4aa9838ad25a21e06492066d25a10ecf81a444d87d48c9b568da26c7b4893c4d8d725a9f528439ec4db3d5a5b19393889428918195a3048fa5aa5549fc394c647c8514950c9d2d778a3d34c18185b1128507d4297d3ea389841d5b35146ef1df2d26a4a84ba942567ea39da5a850bf4687b305de54a861eed))))
(br 138
(br 152
(k 7 5 11 0x9d87f65bc44b6724d4569fd9226c32ca13246aa3192ad2ebb40ad2e8ad2cce489768245468913b2966a2b712991261967f41aa5e226c48d25391e2a9508a327e7f13b272635187f56bb5930b04f84d3fb2427d06a90fe2253e0bebf1572f9fd92a342844a05423247888920d928505fbbca9b488764b2dcb17)
(br 156
(k 7 5 13 0xe518e4bc8c8da822b68aed1da3143e8ea9b918ad26adb1225295aed0a34fc4e3e9696c4d84f9050613757049504faed5287f1bc91a1648c4f9f6be42cc64c896a8aef8bafd468508dcd5da15a51c4c4d87577d164635d2d85a4c2a4ef23e2b5df458b92d858a50871927f3aab5dacb0cba79b61374922618e5f1fa9f5488b932bf27d468517e54854d25da9391a5a26a7d36ca4bb63f3b17e2fe46a1)
(k 8 5 13 0x5ecd44fc8c6488307f20e7ac95283fcf5522a646e504d4f2a3c28cb26a793ebb491923625321ae24e6aa55485e8eb3724f3b0bd536473d0a9508a993848b24294fa9917e4f8ad9469f91cf67735b48911365f9352767f197693ea8c4c89b316f2a509da0d26a9a0bc47e843bbca0af64e17b691924997a47cbd8985fa6e774d044af52247d0352d0646276f1083488f37914a13e3fa95b6c99ac04244f2448859da1da6b9ac4d99e46bf1226f1ae9b89913f170f2bd9a8991bcc91179a864a164660db448d7e7dc997c27d7a48c2645736a448b8819a9da7d22f435fced461171b4be48e7683064a15da5554947123351ae1129112317b8bc441992a288327ed73ebb54349)))
(br 128
(k 7 5 11 0x17a4b9824ed4b1712e8197a17a890895ed24c98d8972f61f2f236132a3099a4c6d7a1de5fd2607230de1f48909f91a64b62652627626527235f88fc5c63c8d5a16d2f8c58fc0c628994994118a9947e072318a26c93a245f8bf9d840a6cf12f96e0625d971752ce409f51ce64644c49d3924e9ca257e4bc5d9626445d32f15e83255a7b1225ea249394d0fedb9ca9452a5e3f35)
(br 126
(k 8 5 11 0x1237110bb8af451a6489a0e45c8b9179fdc5ea2848ba0dc2a90975087119e4f9e57a28450a1427c388f71b4bbd553351da45d0f3857a246a34c90f0d75089348d06e15484ba2ea109f12edb3c932bd04ba0d421e46ba84ba13483d250aa99ad0409197d0abf4c8750ea930d7368ea97236728f53a8754ba6c8583dcd43da4e2626a1bd0a49cbe3625c96a7e4683127858ef8989a9b7410ea978789b43c9a9271326b1b6ba8553312168b90b9889945e4611791bbd4232d230e1a093f4d63f0f19e42c67cd50e33c9f4d50ba5c4c32c1974149e9edb9f8a191841a541d52ea170c5d5339)
(k 8 5 12 0x13f171318d923898ef8ba9491a2615a28e631777a6444d1b49856a4c2f91b6ba5ef613b89a2e45c6bc4e82a50a3a0e2f313faa44f8cf2852242c4fc5d1221c49b5c9f917989fd5349122133315184f94443a449956831a2e5b2368bd549952ce46b91726646247395083c53e6bad3411ae78a6443e764d8cf4188348c87cd49ac2d1212332d7e6b0c6834cce54a09aa7e2e7f23612e7f8b91b14f8dc5cbe2368b97eaa0da991331b6b91722ec74fd242961e1c3358d91f18f1bad93547c52c3e7e0de4b9b647395489b42c43e164e4428fa992168b9b546bf21e85941555e20838b9fd0b4c90b9ca948f86d91a163c446de23849dd565a8325a27a7e2e4bc3c62f4712f45d06a51c2265e33587aa662f5))))))
(br 118
(br 148
(br 81
(br 47
(k 7 5 12 0x2fca3bbc2151ac70f646846afd0a5097b3f0875097a3844690e384daf511546e5a26b0d46db246d2f7ad3e72671614d67e4bdde63b5c4566a4d69a434234e19dc0e7231c65c6437ae636214ef1de70c0e5ee51c221e9a2fc9217f35172e19c8650639a93f98afd0ac91de898a2cb48db641c50abda385ce8f0711a70ce67e3844690e37d74709df393c470a62194fa44a165e9f)
(br 79
(k 6 5 8 0x7d14577c542e61b6718214a7d359924544498338c1d7e114bd1128710e63329245165a0e28546d7a47c70dcd399f846d165f0f)
(br 55
(k 7 5 11 0x51c630c636865308e10cac92b46106360a4676136872f61eb912744e864851997842c3c308bf24c0e72ef1922bc8ab948a8bf83b267244d1515e35c1d5a5091f4bc214afa7c5463c1e1e9528a1cab9528811cabf2b4408c129e4c9230483a06c712aad1439192f2274352b96760a542b1e1e71)
(k 8 5 11 0x11528496bbc8c87b2161e3bccec7046b960629f1543dde43c8ab9c4ed4764c1cc6324891ae2950b1912a9b1232968221e8ccfdae712b865a2487898bbec232c8aa266a8121e20f359ca34cebf232778c7206e1272ef408e11c2db3bc3bdcaa53989cbbce1498c7384ef3dabc4653b5c8735691322a5eae61e3251322a8cb2d5e0a24e4da19e4e650cb9a8654281448156d0e2aa177a1c8f91f2428ccbdde1931f23e3960647d72570c1b6c6ece3942287b4a8c66522a2151f9cafc0c681cc52ac9248659730d20713273159d8ef4541edde1ed2a978ef8aa161e7f))))
(br 86
(br 80
(k 5 5 7 0x899c35d0cf32c8fc6e433510f3e881c6d362e74377c5473867c6e26708399af154bddf45)
(br 66
(k 6 5 9 0xc110632acc549ec20475599837b0e1a694d78841c54438e1309ed932111f4388aa0ec99d88326e62c714f9c9392a55d8f91f22a145527b0c19bcbc43c1e770f106328e13bc7091f44c87779ed9345)
(k 8 5 13 0x1371509e40c932e4a612281081679852a24d0f389bc9c99687877b2d272a73b8aa0c59a0e25e831c2879edca28ee707f3ab2e2b19054abe7644e060f64387b454ff4b65bc44990f438639f43e9c2812da708779c32149984f6c9127a589f21e3e21c4391d2221c7094b3bcfaaf878cf27240c9338accc10493a8b91cc54fe651520c773966af41832accfe40c67b9c7085320e8367abcde0a27d0a2750ea16675708fb2107d22a4433cca648328a997accea7f4991918e324faef027a0c4849eaf3eaa40e4fe638aa43c3ab1cfa7104ee2a830af379f4729c472913d90f119579397390f47e0e15439d8e3b13e2a510c7549ec7886720903246c73c42dc54a27d22a232833da444548ace572489950e15)))
(br 96
(k 8 5 12 0x20e12f076ca076720e39e2aa297c234fe32ca94b893c0c4998f6d08d638d94bd1c8a84bc1e77619c9d43651a898cb226d952839e3713a289d8b3659ce7f27673b1e2a2949dd146c93b52c34738678ff439dc56721bcc71b30d0fe9d833e967f658a973c56aa8308d22a9b6786ca6d8e29493c4c418b31674b659cf153fa4436506214a93f90d3643396c63985a2c6c29749a2cbd362772f46ca94bc3c2874544820aa4456aa9306544af6920e2b90d643507432aa3587510aa541c9db20b3a2e14839275ed54779455e9963e9f)
(br 101
(k 8 5 10 0x8ca444de6a4be328309e46d2208d8d99e72931de41cd922b2139afc33c8abbd224548d1ca9c8ef23f39a28d572870811c89e468486d70313b5c93c4368ebf938e51661c57220d4ad98ca5c25c831ac40d0e6524865428a5166751ec858c8284f6914851910a2427b2d6879bc55deaf19e3d51a1de511159ca1c9fa34be19f3928713456762724e4bf153a8ef19e490852f9d4678cf42a043950e7b57849ce4728729c48a964be554489032d248a6a729f9948d3acd48f878d3c78d7ca7d1e36574e51cb3197c65667f)
(br 131
(k 8 5 12 0x972bc3255e89057d8e1eb308718e413e935448e114cdc35d4218ec9578e10f56caa50e5f1c22764f04f579bc2bcb73512dae8c72962a31d52412487a95f350586a6f557b846c9ea18ef5366c6a99ca0c47cf51ea498836cce552950922369211ab31c2af4188d584bd0bf4690d46d5d54d1c4682ce6e4a9074754ce5b22343eb246784e4dea957a0c2354a235529f638b329459a764b68a2cca58c98c5156652a345788a9f50e15e2550f6d14a2bc87b69ce76a912a2be72a2b861e850c70d967a0d6628a910d93386f48ce4bf28a789455c93f39b5d260de5f93b23ee15c848cea4f59d147a9661ec7554b6437919968956c90b0f4b92d31c4ab64e117a16d4a46db3270a929a5a2349caa5b2f514a2ceaa23465a4848b64f51064b4b64f8d8bd5261e11b418fd153e71)
(k 6 5 11 0x1523255e4dc0c5ea7c1d5063282a4fe7b46acc708e1449210c78a95433cb21149f0a295449fd5e5fcc708d89b3d524c4715994c366322be5f98c8c19c31a5d660b387aa55ea1))))))
(br 140
(br 101
(k 8 5 13 0x2f41fe3685842cb65f7d0cf5999221697d5467abd065f25e2cc2fe6b3f78859ce6364e4a9cd52f2adb428c9719e7f50e5e29658a0e5ab925a4bc637284bcbcea4b496b652141a948d95e0b72f1ed0e2cc8ab3c57966753fa4464a5a15e911234d07f598599fc97a3c6e6b130bf1fe8e0ea57cbe0e2e52e0c6779d54b2710a0bf414987290a7320d5e47c850e542accfe106a50b33f8835297e9a2cc25e835997c64a6a77afcc609530df44548550c342b5422fbc50e20c3992a2cc41a94b37d15aa16788d25e8327215b3533a4c2e877ae49ebf25e3f67e4fcef1df4b47d728710621683599deaf018de3554551f5c841b3d5a13fc29443f59e8d599fc5794a4e54d59a5ceb31)
(br 81
(k 8 5 13 0x36487a14a11722e4934d172bd10a57b8418d1f2830f5ca1c3887d0de71428a6abc42b252a31c5ebbc1cd0e3b0ef1bd8e8518e31c63abeaa64a544e58e3844e4fab9be89cdb442b86cee59193139429f1f248a3d3e1ec712351e72ef0935f8ce2f54d378532843bd4d569f449ae50e2e4ff3f8a9449f8379f46321d8e131a6c8dde7b07325ed71d87d0e2e54287d39c859c8c710a778ef3fb5e9a4bc5cc7c3ea26d913e87a14c6244851222153e715ea94919352630b9f82167f311e335a394d0a26796898c54579314fd2d42b1dfa08598896c569ac713ee126a131afa158e2153e638d88dcb4318d727e1a853c65e0dee51ae98a14214215ae931d8c94a974638b94c5920ff3f3bcc7236856bd344f8e53244f993314298cb693648c24cbae5127155ca1c48d2626b2d8db86725f)
(br 86
(k 8 5 12 0x19eaf3847e923938679229324ee70f633e96af97d5425454db55e0fe83738c755c49c1ca79cecf5c854eaa85a4ca9abdc225467c55223843f91541b9e8f391214289315e3fb8442d8e8705133d2b7d248a99e2bda4c4aabca3c54ea484b290785c5543311c228870acc66789431273923e83881679252a272491668987b70dd50a2e45c8af78d54ea1fca991f39c924e51f5c9d62b4d2627087f1deaf0a143e1a8723e5787f10f1dabea6e13d8e70fe899f490cc44f95e1267f2bea6e1599311c239d4ca90e1b2a1a102913ea0c8dc4c48875125c286870d5e36932367791543506a111b89b9d9f35)
(br 126
(k 8 5 14 0xc74396617cea20c9897c072194a2875ca5c4bc9b3aacdcad90899073f5980cae52272328df57293091a63538aa8414b43ae4489d6aa48d278aaf40ea9748e3e24f5520e67d94aac8c4da4e33ca7d4ecb2f0eb4d6c8cf25c6b8956797c488972a6367549848ce693d557a7115258898d2c8992f2a9fd661f5314b92f12f130ea67cc55e153a7cbc20c9144d2b2d0cf59841d555f318d896acc1cb395988354b6498a46af639ec599398a94d03d90e5172d043fa1e505cb2f4e44e62a55b6824628d1eda48c97d4ecb5f28e45636144c91931310747b6d34fa1536c8b11624e55e511cab3afdb44fd366285)
(k 8 5 12 0xaba94989315991326341529394c4a522627cf198accc62db314e452898d75662ae7f31e2b4128d7c25a832555ee102552e59cd6da1949b1c44fa56babd1923254f4189c8513eacc4d906a5b3848d06a50833fabc8992341acc9214459cc44d8d941a94ea32490a5c6c94744cfa98acc968feaf0c635c97d1eda51e26a52fd3424eda7090f124fa21e58cb4384baa12f858b646c92246e5a490d963962194709555e5d4184390f4bac467aa52a2cc288873861e7d12638542073a4c3cb2b646390f28cb4fa5f0e157887648e12f53e952923a8c726275468d949cc6708c75344b98ce133a0d0a26a850a7c3d0a06767a452739126524bd87922f10859c8b12e65e51c4baaf4d12e25d672fa78491235593b64288be939275ecb4e307)))))
(br 144
(br 100
(k 8 5 14 0xa91423eabc46cfa10e2b2f8838a87d24c3e97ea1338456938515e2c421686af899f416d0a8d8918aa84f6fd10343889d155e44c9e11c930e6afab863a0c57a4c9ca4e7e89babe46878a8e13bc7f12f0832a9fa7794676206efa694d175c2af135898fd0faef10ae12883fcec70c7cba2c49190397944aa873dab421f2f448fd508428709ecd6ad10a368af35a84898985110a633f486a2446a367ea84be0de512fd2aa309598813cff314985fcc4c61fc5198e9a08d2fa8c418f6af0bf5188543473c54a27f9d885206af12a47e2a4343dab67e77cec72a072f2f64de7e18c17ebf3f89cd50ecb)
(br 156
(k 8 5 14 0xf2ef0e30b11243c7548d1a2cc73aa4a2c107b72a1e11ae527e1e47d63d3cbe0bee53d43cc569243c57a25de384819452aa322a9a8cecb07eaa4ea152552da87b3c751c88aaa45193b63c343f55235d4695276658cb46bd4a228dc2290659f4c60fd3aaa477996890cb85acaf1246728a53a9654c55a2930b13185c54fb7d28d84254a20a2857885126a752568215285468e73c4b2a6a246514ad0454a6a8d1652895b13e9516683a093546e04aa162594b23ca4c28abc72bc472a36620d47ea549aab5c23041374160a8dea5d11226c51b9c41abc9ab2c3a9f4951c8af0ea52b045292aa312a2bd4acba0841abc20d5ecf2cc4ade5c291)
(k 8 5 11 0x86d0410715a0d0c505533c85f85bf42a5fb1b1156585062ac10ce40cfe2550ecb44a442a44fc4c6c9c2a38d885aa62557a7904b9d4fa385261f40f29570b3d0aa97eb5c435b22249aa8239b6486857a25e32f518589e5fa2174111a47c46ced7e6311219c89a493b25c85a1a8521b4d6c944165de8765b94a0889cd4bd598e10b39ba5aa926ad9678295132f5188d097acc9712f7aaa4a3490bd25c2f687154489b25f6525db22cb5746ca154d05830f08ad349b3f4a22144bcb4ceeda5112f21c89a466f28b8470cd552ad)))
(br 156
(br 138
(br 157
(k 7 5 11 0x67aa431e1643c81b1d52850834995226aa9a1e835783292a5d106b10faa942bf44d9235057247d52c127e24531638fda982a50f030ca5883f9d592935c87ec1c37a7f2341ab47e826d7e244de26c4d9bd0e5b1fa3fa4d721bcbf01b48e6f63c2c5f893578c7394c9378fe510855f98d2a27eb926ae51fad70fe81a1ec92fa8c4fe164d49aa465a10f3f4d63ecb)
(k 8 5 17 0x1cec10ca48cb6a31318588977b2c48ddf0313142982518cf1068765cfc0dea91fa7f4983f90b0b48d46a694125a9ad3ca7964f56781be7f0b0fd216519eab905356946ef37850d72b1329351fb2341d8447d032c9eac7286839973743832a14678b143b2ca2877b2c28d2621d970b98b6c2cb3143a46236cfa9d0efa490b34d8a9aa4a2cd58e18ea90c785867b1d528583877d142a53e0e754c6d06c7073c6d067f608cf1626323eef0733f90e9fc2d9632c32e7f0b48c3253f1f7e90b11f9fbf43d8deef23e918ef247032633fbed7c3f9354c49f3250a63246429ea875197c0fac79a9351472d735a7a8e5b0f09b73a3e4d55552646435490ad64cd7220cfa3ab4910ef65ae4f228a32c65b0cd442a8626ccba3c6e9e28b2308563a8a26e471b7a8f532c65c1c77c0c7a885306921fa850593f90ecba3c2e6275))
(br 134
(k 8 5 12 0x112a9b488539e82c725e3d4a332ed232e627f2821b285b6d345199627e0e98935a6826ebf4512e5c53ef515335b396d2e2834d44fc1c59b661e6309f838c75988550552215364c463acc234d9a394142aa4a6a6eda1e2a550686102b315ee70975797159bd66a7511a2366213745a0849ae4b30c15290aa910a73a6eda506861962be8246d166acf1b61be5e0e2dba689125ccbb392f0a365afc60a0e6c8c9519bc658cb649fc4b8fe41d7e6313f6589116242cbc419bcaf83a1e7612e42c1cad0972fe8e48b2ceb27)
(k 8 5 11 0x832cc28cde42a350b1c31f1065765f1b042d964e9a88727f27859274d6362fc9f19e4d6770747c9d89dd866a13b9ac1c8590e70cfd470f26a43c3da8dc31b7acb42be620e2ab9d68a2db3b0916c848a545957d56ce514b0cee6a12f2f13531a1c1927d9d8c712b7d9f93ba4945193619aa063e15e751b69f9b4728bf50e7e9ac8e1627f6b1359fb8460e6a4fcb920e3db6441abeab3b01f4973d9473f10e292649f503079dc7e1efd)))
(br 152
(br 126
(k 7 5 11 0x32c26ceaa122a1069372ac43d93eaf0cf8da2a4554221d6244c67b2c22715a9abca2ad13e4fe2626cd7509151469f57d244a89f8f83ad549ac8e160f6b128c4b946d716216264ca297b491ae5898c70fe48d06b3106578d75084facd0b53142296b33a8b367cd636d922a8d9b26589309f1bc7f8db95151988724c6ba54e5454be11333d962fa56fa0ef35e26aaa54e505f67e876595549c5676b9)
(k 8 5 12 0x11b14d51a9444a140d942a3442b860e8f827cc6215c28913697a6ad98dbd432cfe17e6315a42a1d422b4578bf1fd721b592cb3a9352c485b24162cb5c9934d17224caf2b5921f472a14c16cd0e2632c325968d26c365ca28432d726c9d64e4dcbc17c63648a30e4b16ccd6370d08733c9219ecb304ea46c7510a41d42639385f2848530536173370c189d5c3bd9615a850ef43b2cea2929b0c1a4bbd434341e8e19e1d4fead1ca3968683d242fd4243a24a18ad3a895146bf31b266a2e4122ef438ad638a118e5115a8751d0c498c7518a1318f510b4915e2e463d253f833a88910a78d2424d5ab943c1e163245cb0464843cfcc785c1c639476085ca6c3258e7f56d0e7715))
(br 164
(k 8 5 11 0xb0864cec5492ee1878c9a2c7c83c9c15ecb26a50c1e4e89842c3ccb19e2142151acf87c1dea29ad71ae6d47c5ae8a2e52a50433d53356bc4c2557225c42aa5c22e4a3a2c3dfb2d04f97e1621f35a78a9a7654e8a64cd63e1426b93ea39387f10b7a93b1634d0ff4793a0c1e66a93b94a293b0a39dc1c5f8b93fd364ec96593b27c4b89db1d06126549d53f2313e0933aae4fe51c9d820eb4527c2fe8ac90b964cec4f90626c7d3a947147af9f54232437b5e763253ba2c9dfb15)
(k 8 5 13 0x64a2644e8b230f283c9c838a96794532eb625c384faa9b084bc9eab1b11b44cb0cd446c89b5d6132d15b21f4955490f1ae0e2b9878899aa170732deb2d1032f48929ac91cea90c9a2860ae5361cb4f54cbc64cd6370d1ae246a554945648c926a5f0c6a1518c90bd44d143251b276b951c9c5564e42c2c528a542aa60e50c4f9472708391885c8d1f2d820ceb2726d26b91061ce832154a284faa9608db2fc3263e6797f351263255e2bc9fae50f0b29a10e914492d42c58ce59dc9d7228c9aa868717275649fd9626aa90cb9a850c8d0e48ca28b12be4683aab25fb151ca2bc7f818af2f65e12ecb097659af1b9a833d37230b965a772705fab851b06463042fc7f5cb2c9fcee4f411573f9461472783887146c965cd62a21420f6793883d9e87792369d93e19f1b2764ed53076bd865af1)))))))
(br 112
(br 126
(br 75
(br 141
(k 6 5 12 0x9f43d2115e5e8af4ca041eb4996d1c578878831f47b26dea2e50b4996a43171ca39603230494f8879ed622a70f5797a2bca091f72acd3228493264879ed5335)
(br 145
(k 7 5 11 0xa125e5c96ca987b4a867254e60f6950af2c4e2490b3ada64b613273a39d4516aa8488522ef50938bae59e21ca1c24a1c5c439438b88784d555e8313d2fa3e20d5e13942a542355b9cc7e26e51355e8a1ce40f7674d4e309578b39ec9acb63f01)
(k 8 5 12 0x909329f42496c3c216de13e5b8993187d0c0e361145b0a7e3f07083408d73d435e7f318984c4a989b95018f8d722693909ec17b3f909212cb3f19ea4a634b2724e67e5b07b5489f94d7b3cd8626079b08996b8a4a84bd399090f65a55f392dcb61e2a49f17a2be76a9c3c2f6a7010a9728a12543e96e1e54e027b152153490f271b0c1e3f35085a68a4d94b6524a48b12e6aa5b8795317a9ab5c54d55099089c89f84a028115251603350a9cd6032d8fcbc57887a34878f5badf48785499e8f41969431325cb94db9086dacc3d91f0bf3f728b33aa4c3c8db58a3eaf0ea9f8cea112a24d7224c9b0b65367a167229f432d2adaccbd28650cb617d525ec42cfcbd0e67b3cd866b17)))
(br 154
(br 89
(k 7 5 10 0x2134b0e73912344e72f5106272530e33f33a4c45e928095208d9d69265499011942b5428139832aa41c5027341abc0e749488933e87ac6c7acbd060bda5c6c988718fd1454e729f97b2f3ca7c7a9092a87113f1324f09226a9329272b7170f6a9c4cf27f)
(k 8 5 12 0x242930c935d4247c7da48a14aa1c244ad26848a84489e52a1e4e2af0e24aa7c508a1143172273f07556d149e12b132a64ac1c89cc61e21c226a14393c499bc89af5ae1e43299298ab40cb139faa4fe202c912345e76809943243ba4a8448d92848b3c8cf543e721ac37a5a6554a0d5e7b0ea4e6c2272793f8650e6a113e795e899102c91325561245c8364a1424e0e1275328b1791ce55e0ce7906732a7c6b95e3ca5483a46227316ba0c52d0e20c7557a8444d0a7a91345c57c8ef61431f45d2339d846493e13eaf379af1b5497c24ce62272d9c893087d55072d8481cdea8312d9cd84309ea9b5890929284a14388de1ea3b122953cce55e17c9b0ea952462162624c638d9bc0de95579091ae954999552cf))
(br 145
(k 8 5 13 0x2132f21223a0e6f15397939554579f97c7a945b185c8ad8bce4b60654a9d42452aa139c7caa85c8b339a0c41967397a8ad1d43a97c3a8b941a6d0a0ea2e507390bf1b0b620cbe3d44ad5643071662cce26749b3c212ada28c9728409cce51174288164a84be0cae580884909a29d4729093aacce20ea48ce446cde05f9cb950aa916707539d4e720739cd4e8b094a9090caa92144251b396ce4f1cb170de648b394d27849170a6c1e72a0a5a1d62e4f42881389cc4f55202ea16a7079cbd506af)
(br 151
(k 7 5 11 0xb36d9942cc599c53e23459aa4fe102b30ea8720e59a7cb71f0835c86bd2446d6731a592128f31548cf4851f9cbd41ed27439474faf498939838a9a992746daea123e2cdb647c90b6c9e1070751459c6e4e23f171077b22e426f7530de64c6d52af1ae2856f2e91f1931ba6857a3f39064ce54d12b552ec860e46c96aaa5d237476795551e6285)
(k 8 5 12 0x2eb4927214bb389f26e7ecf429472cecf0a97a8ff3f87cb48393e12b075787f3944feca98c1c2995e19cfeb3b0c9c28d5e1313aa4c9f6b8ab89f579bc51a4d2a24ce510e2f86b9bd9e855cc845187a926531ea93a8cfe1fc3795f1f0ad1370f484288a93c8b5c25271f3fcfcf61757510a215728fc3c51893214499ec42a8cfe4fc4e621cc98d4c256622e4919ca7c1726dd9672a2c9e0e27e2053e27dea15342ce42f9ce1f2d07a95f7d379272167cec8f88d4d8a299ca32f83263e4d0a651a4cfe56d211265685693693549fcf620d452029923e20e5aa949c93a3f39093c6c3c99d269f0f21eb2d25b456d87a8ea8daa5267f598589391734942856ce502525550c24fbd42be828549cb44a97daac859f17)))))
(br 122
(k 8 5 13 0x4d61f211174f9ae9c8972de9ba7e5b87cb48ba066b92d45d3e172854c61e42d231b6124de0be8791ae672a313e6ba7245c9ccd6422432f2be461e413e89879239cabc29735ae92396aa6624bd351ca6bc8c6b89f57cc5461fc9ac3c2c52ed705f0af9ada42be6a654b9669f0af9a96691ce49784facc395394f6b6979a8af91c8428cbe27d1227d661630f41cc5331b21e43d0a4d49aa24990834cace8a10b2323651caae26478d9c88323e35e0627c37ae52e712aaa3a142a453e6a8329e71bf9724fc59cd545172a3b6ce65235c6793e8f8859bd548f91f10a9f3ab6cb58832064b9c539149bc2bce210e2bcaeae4de5b87837a5c20c714b89925d3e756dcbc25caf42820d5e5d1062bc5cb6cea2bc67b39be722a4a9cbc4cb3daf23097a0d294282c50779132a9878892644caa5ae254a9841974f2af236b39ccd64307)
(br 114
(k 8 5 13 0x2771f28a9eb9ca0abc4ba3e47c7f49c6c47c2482bb579c924a28726a9486f22f579cabe4608324ce44a5065159ab44be364d5122370315e3bcaf3dce646a30af9aa9a45d0f13b2f8c9988ef12aaf91877c8e162e6273951859d54918859c944368519c9726f568972b44d29255e6a8529a1329758b9c9c8b39e91f9a9578ba4e37210e7379575789f9bcaf15f0f3d8abd9c21cafabdf424735418feb315e4fc6e7b0819189197d72a39c8578af9ed4c598af87ab44293f94a8e5e246992460a32ec8c9742d744bcde43cf6ad23e24d3e1dace3719)
(k 8 5 14 0x4fa1442c6c214f613626d2e858d87125c4b93e851ae1e421e654fa250b0983cd42f457a560e22641873c4e73352261ce6a284f659cb55a48c28e5e4bd233912a2bcbdae8d709f4ac1c57c8d0a17a852652e39c0ed5e4b967639ccd4214bd4089719f0f296a18972cd062f6b7779acb6362b446c59857d7d1f3dce6fb234b4102971d8955e9324e49c9ed4622f4b039578a5c3c45ce730ce59e15f1b59a0d5a4e427d4642a560f35a291936c3cc8c1068159a32ad12f27d6699064cec8f83b8cacd5a44c9cc8d47358085093e48d5f2f0a19e887a462bcbb539a88321c44d4221442a853b2a72d919ee8608350cf437a1e1ed0a19c8c9ed433597ab4938915686512157b24649e50a13ead23243a5eaf2da2f5ae46673454de86284bd33c1e12c5))))
(br 148
(br 122
(br 81
(k 7 5 10 0xfea5142e71673fb6c44923249135f8af26a654c85f4bd6226a45636bf12f37c2d4a32c3fc2c1fe1689ceca78a5979398597d1ae5042afc9ca34be2e54a4542fcbc528a52352f2fc2dca205b69f0fed7)
(k 8 5 11 0x48451ce5a194754c3450cb92865ca95cb1703fcfdca04f49994b36cc2c9193e22a63973554f5ca2fc5489b3ac55ce126bf24659a7c4fa9e5cb942fa461fe2ae74cc6c4e6ca21c4e50e8314a9f4688d4fc9fce6161b2991262953e7125e24ca5548a7cd6724e5330b6b81c4555532f4b8419aea947d0e4f097206720bd12e75909c5ae6f1396c83d10620d32d95482a5b33b0b6aa5b25b4b915355909d4e29f6dc1c25db225d7e4544fe2ae73f88ac6c810cf3fcd42be5a1447167b64548b325e753fb6c2356625c9aa7e50e2ecf6c8a936cd90db3ac54ff47418a50e28d20e8325e20c7f21e7f0b07513f3aaa4fe4fc8d2ce6ae712f5490e1670b2d361578a92045994f8593f8a9d4fedb9c897a945f96957cd4579691323dcfd2ea910e242975fa344b83dcfc9fc555223566e71155781d5673f29f153fc2dcacb))
(br 114
(br 101
(k 8 5 12 0x2325f1d4a508d145a0a96721dea58aa8c22475232819a9312a5921527328621442c54e6bf28a325128352abc0bec93187b4c43ac55de46a1c2d345126b90bf3a92193a6a5a487cbe32a53887b23375469614c42349386b65529715a234b911b214b823512a35f8b9122192895cd3432676516333f24e3a923153fb9c598834887324e17d668ca0d4a2bc2f74f49ae4489728912646accfe2e42333f53d26990919aa250f0b)
(k 8 5 13 0x48d853b0b99f9191cf4f5991a40d3b52e14648c95c87f2bd1752d9459848c9c939230b52cf44b9e25a4a59c877a942cd724f491529d64f4d22e47c59b9e0345152818454ff038b891ae5ce2071712f2325f4bb9d331b2269aa463bd152463be2abf40880c5c89c8e8a48d1506591a64c95c88990d2e480a27352fc5c226d929e89cecff0b5282e5b31712248e8ae78d89120345216a2cfc232b964cc45c8f14e69e40e8a364435733b85a965ea31de36a1e3bc979b438a7c4547b77abd0625e918587b12746e332307f8dc55ce48c9dc545a4ff315889f40c2e5de978833fa4c489152872332abc4ed0e3f8b09226557c2cb49522bd1b24f2f8c9193fb9d32ad))
(br 138
(k 8 5 12 0x1fd2d32c8193e57840d5a8727e0e10f2710e911fd96750a5b2e624dc3c49e0e27caf1fe873b07f8989db1c4ca44f626b135189152d274645894d9c8aa2b49dac49f9d4fa489fd96e70810de3f9d4898a19b9ecc10b19ba8e722a49cb241fe6f356593b2769509da54a513b4f93b39cfe75aab045482550a871533f378852a53f0710e4c4fe1932757b2db62c43a8a12c59ead17a2f542c11394c67e938a514acf9bb2ddf090578fecb3a8ad1826f07556abc418579d5967fa18c12b441d269f182db6b8a315a5e8eacb122a39822127556d0ddef1)
(br 134
(br 109
(k 8 5 13 0x5888342848532154b13893965c9cea9710e2952e4e483a1c83a5e6b0f2624c55a1b2b12f440d0e1850325ce27505343a1420daf3583842af5826f037da67229439acd962cc59b2e162f4a543c4994a25e3db2d2e750cbaa8912b492294329ec65a5ceb4d38abc97896abcd9b48d96093b2768350e0e10793d9c57859c1db27585883a6424f2f59884a142cb2759b660e75042ced8227242cec97cb60ea538a7c4288325b4b2154a2144da94578809269b3951840a1424341418732144e65f419da9582166b107b306ce8512e43d673512e20c49eaa51091426aa65599d5967f)
(k 8 5 11 0x9317ab3046a0ce22359660b3c0df274f8d74c8b365a2e750284eab327c1f4f620e6f8788d4fb3ed6284988de8d2135513f98c5e8e85113166551669127e87cc44fd670b262424974184695672cf65cd49c9093255a24f473259612f598c70ff093dab4488ad212973fb2cea212ad0a6ce43fc9c659467bb688d5c8598849fd9ead29a51b2eab474287b0ea4267e67833c679fe267b9cab467a324fc9727684a72cf3fb2e6ae7))
(k 6 5 8 0x246a3254528ef4c8ef65b6c80846a8ccba684d9df0f42c2417ea3072839c446e96995290af11226da4243c5999e9146d0778880d346dc1e1335)))))
(br 154
(br 76
(br 109
(k 8 5 11 0x11743c147392d8a36c89712e6bcbd7b01096a73238581d6732147c9ca3e0e33990a7e0ef51439c87f202af2cc59a5e2e2f5494b61e484a4c3ea6fd1691b3014b93b53e72112870c944887bc49dce54a7f1662c5065150f4e4859792f2630f65a5e2e25d2f107166d912e3fb2ceb312c62bc7f658af1b2b31463fa94529669139ce64f0d23e2b5de47e762253117b45878789ec224e61d4b09cc449aebe470a2c04fd87a1d5e3f43f602af27640498bf68b0f4b93b0fd59a143be7225dfaaf47d3e0834bbf41f55243b2cff15)
(br 133
(k 7 5 11 0x1068727cef09792f2ece65a4b66e7e839897da4adcb59f6d244a589f3a94b19efd46cc61ad92922367249c6584faccf219649e5ea564c86c25266ee509125f31868cb09f44cbdea29e5f14a22e5f57a4e7acbc44966cb728a1c3c50e1eaf11252b9465af5def1)
(k 8 5 14 0x1ccf113917b157ebbc988f589b641133dbf5de1faa922644abdcac90b34f9064888344c1549ab1d2415eb328ccb39a28652344f8ca25e6596841b3c1eed2b32adb443d669113e25f3f1531b5151b318689712ecf152fd46c4b8a97ea367525e14d2fb0839abc226627f8dc3c4ba8212f5b978a92624f8da7dea4bc20e622cd230d17e2bc989fe1e4fa5ef578859a4448a3448d2751b1490a4ebd12225cb3a2bf602204a514a890a5b68632c4af29a5c15a67908af8cc4c25d02225b225c2b62a7f49845152650893292e5357c04194f5438d93d4b14b9121fd4a830a544880ced47164fa515fa1e34f03eabde23c5eb5b97a365f065579194bb2dca14b211239c8f264c0424cbd97bc5df17)))
(br 126
(br 100
(k 5 5 8 0x37a1d4932c9d8cea29de5f1452be260ada7f3943c4dde0de97c84778ef57c8db67b)
(k 8 5 14 0x4e45ec5433ab656eaa19c91898468eb318db6411ab3728a5cfc1064fa1dea9893f63c8c4eec24e62626c4c56283136c791b3c498793f896b3d061236115e87a8427e4e48c7539a0d020cf2713e850ca735eacdb30b1459c9520afa2ce49faa4f60f64d46c57ce446aa52e292811239c8bd67a440f6bd33e9219ead28c5787b91a8467a367345779571067b16228502b310623672cf142139678f6832a95720279598a14684ad1d7b45162514e609f59d7c1fd62834288d15e4b53f58d852e21e9710a4b93eb319e8da4bd4578af678bd0674197a7359a45b3170a183a46878429970f0e29f042c5e1e32c913a9fd6618c7510a7a8d98690121e42a0cc63d48bb64cb3aacc4bceaaf0c61ea6ca6cea06384a0d0a12141bd486c24e29758887c241d50f509ecd707119566af1ae15b97c260252454e930987a5d7adb))
(br 86
(k 6 5 10 0x1661a1ca16745739e6033912233d17a2859a2ae78093172c641ed1573c241e432a02e54367243632026c7f41cb59ee784ac49c8c736c31d5e3f9b70d0a14ddce36c77b1602284db86a1cf6c9)
(br 101
(br 114
(k 7 5 11 0x52b24409710eaa513952a063f01049afc519227f64c5452966b8c641d5661de599d55e43c2c4688144858642c9464465392ba048ca4c469194091938a5d4a16187a5d5250480a04358e643b2480a322328138d155f17)
(k 8 5 13 0x9c843a0cbf64b9ca2b6c3c858c8454c5c4bc7c49afca69627f738ef2770f192a9852a26771f6dc0421d5ef10af33c759c893a8662272cf28a7b1669140887106cf25d1a0feb31552343a91b6d9cb3e1632452a2a54c0450a2f1923207f3ac9e9a3265f0907228d621ed92146a5236cf2cebe28a5f12e7f13b8bb3d07397381d515589fc9c9924392f3643db2497867393aabc528588eab33f838a352f0f6dc34489278488121c978090177877c250121e976d89321ccf10f4bb6de2bd1b678854cc5b241d1b169162a990c5c4b86725d9e1fe37474184ec813f8cf41d84a597e14aa957840d852f178784694a205672d22629636e736e72f5))
(br 131
(k 7 5 11 0x10ecf05b46889424e2f52730b08543a2a43d7a2f439a28d72c45ecbc9d8a53aa7c4393e071549d438af5ae284a59cc8421c754fc7dea4b48acc44490f215062772738c2425a4fa94b643c7538ce61adb)
(k 8 5 13 0x394cf031d4a757291936431cea17e26cbf3967a861a4e5eae72727a82c441a867298c342965f840bc4feb38793ef56c8d90bfabc54588aacf662f572c5c4f937629097a917112c9464878e51b29f8bbd48c8d7515b30d21e6b993094290914b0d939171ca62b246d807319202d9326b65f8ba944064627d4abd788224c6e71921630d6c86c90b21455ca324bf3d45f8a0a253ed978c5e360a135c5c7786b8b9428922a43444b96262fb2428ae58b8e56488d4543944ac55022474546c5c396b6394e71dea11cac98a98d12bf1b672877c5cdb06345dde5f8aac4358c744c2f9cb5b85863abdce1c5b61f4f50bed936cc615e593642bc3fb9e1a23519729c43e8f61ee321fe1b132c631440ceca0c56ae18aaf46647018ba9672a3))))))
(br 100
(br 126
(k 8 5 13 0x17e3fc843e973390933fc2c7b1722267d6389f21c7b226af2e50a17255c7b28e8b138f8b90b92f93e5fa4c2f94328eb6858c72727d53626af90828cbe4f8a35fa4d1f2721f58ea2abe3323093c64aa82e6328515e4f15e7ba6c842e4ca2c450d0ec70e61ccaa85b6893172638cf4d368a6994b90e76d2f827e872dc4cf7392e2428a1338873d91f2162e536334591bbc266821fe7e15e3f9b62e1494fc1c524eb151963f87f2be2b179387f15e849ec498de2153f07978ef20e9f22a7791580abe46db)
(br 138
(k 7 5 11 0x27c628853162e2654f29e2e453cbe3339cee1626228c989fe07178d857aa493849a14ff0b65b943790b276958489f2022a676af217395687583854abc224e628e9391cff0b65b6c359b644d464649387549afca285fc9e767f658398c59bd041fd06464a348b9636e7)
(k 8 5 13 0x2b50b15a1b6a397c244e49ea872118a314819653214a7f10b4cabcea31465a943fd349c8831fe76990fe579d64f2f0a528cfe40452b2d5f176d94513b35912a52123dab42f846a943a91a935f9273fb2ca68c507552d16831b272a09392a454a64be14557a64a352890a65122a54b1466f233093dcbdcf0d1ce057a962f414e65e2bc73c6c2e5398bcbd464e44e64f0b10e106af9c8a91522369a5998c5d9613dabc5c52a34c51175c82d9b4a6a244186d3ea9427cbeaf97a649c86b112b92562e089c5d4a894688911757c8d8a53c8515ea78a5126b92fce616a308d294b2898a285867673528932764fa6bbc0bea35fa362e224161399df5b52abe16cb90887106af25e9ca8c7b196106a94c93f9788532d2f858af0855ca8c4e4e61cd262448357b2e2ea511b515324e44ab1d6751c8e32e5)))
(br 160
(br 126
(k 8 5 12 0xbd0be2152a13f2dce6260672ce852dce437875428add16722c339b3c1c33c65062aab0c9c256ab2317a28d6d2658a11b3916259a46737acb47a927226c74689b24e8343c63a644f98e8d9fcc6162c2a284bafd432718e3d5632d0fa25c4baf58a46459c068a2cd610cf398b32c52f717aa041632da3945808b09f45191b459ca4c418b11d4fa132916289f7a825e335ba2c8e2ed910a21442c8cfa0a697579232a51a48c25c9990bd5620fe24e4eb32aa2655e63c8e16e50f521e4b93f39598935493112b012020f2f5418f538827a0d0a9725e256624be022546cbd4455526ca15067f5888799c6b1ae8554c1962a2a5af5b08bb165e316470113e2bdea7125e4be1e48c52c9e2dcbd3e4544f8fe855488a9eb3f12e7f58a0d3243c3d8de87a1c4be0221aa2cbe1e972024be1e25d154aabd7adb)
(br 114
(k 8 5 12 0x18a49c93dbe7b170a1db4a1a962e15e33dbe1721464294b114a8590943465ce0b1419722a6de931065787f16d2ea58bc34295159091f8c8ad843cfe9f218585d172a52771f8b91722f43132c542c58c5ca668b199192304f97d3b378630fa9f5ca948cb9c9f962468954083fb9cb952c5e5ea31e2515323c57e4c5214292326454c56062945fa8c1467fa7c85b22944cc5443456e3f194cd15cf1b1268c90f549194395e2a48c95210242c654651439c6526bf2422e65e28b2193897c3d5220c90a8a718ca5d4a464871394c440d392c97d461cc6d4bafd1a46449ae4a92328702f89e934b87d549fc8c9212a4be22f1928a1ce32935fa95ce13f49c541ea8559a3459902464239d4465392a4bf1752abca3827a4caf8aa1e16cb)
(br 122
(k 8 5 11 0x42c8b89f918d745ce790d0c2869689787b651a22f217390f1b3610fe1664c93bb09ce1f2d85b2c6ba5a1af2d46821d9ed7038932a56bcb58a18ed71af2d0996bc8e170722e43e8636523858db3c61a27610bb8a65b29f1b685b5c4b9af0f96826c752e96c6da7d0f0c51330d6db5e432f18a26d8218c3f862c1d3f3b6d86799651c4c51c35ce48c658cb35e772d8588308586c842cc8c0ff3b6d9cec505987f52a966dcfe5a1af2d86c2d322851f20e41d6d96c8c56e7e86c2d1b39)
(k 8 5 12 0x12319626db6a5040a164db654af104893e2f448a962ea335e5a4e48f9ce9980b14464514319fceb2765943152cb6d8c126235c4fa8e768789965b6de3151210fe43d9629f3996c5c2158a1e29329e8514543d3231672970fe80abe2e2c42ea9452a2418b394b98c2bc9744af43167687a66432f6d9193152d18b212433b2774510a22b192c4578673f8db19c5fc5d365c632a59ca8c4859e44cfe45452ced528cb2cae8264eacf19ea6cde720da41a94a10add1e3275a2c6dcf0d))))
(br 166
(br 76
(br 138
(k 6 5 9 0x90c9cc50f22bd5a17caf27e7f65c2c5e8e52952d25a3c4eb278b94948448d213abc616ef24291949085a48b932de2759392111d1f08e27d8b239db6c9093b246a4c6d8a2fe32e7)
(k 8 5 12 0x9f0ef464cb0123e1fc8f93b5ecbdcec50f12341fe6246a149cb14988b31f48d4289162c2db20f13acc46cce44ee724e44b891529d5e32f0af20e9f15f433a862a343150b3997c844e55e1622e50a8d05ca1672f13fc5db623646d8a0b346a164f391b64065f2113952828d0b3997c65cf0d24e316024b4a2a367210a62ce531858629c463962830eb31406460b12dce51917e4192313e2155f6f3e973177788bd2c3c8fa4068a7507d48c93a5a9f59b1420d459c8831ae7d90a15b6fd15ea2825cca935c832ae61623ec52368987e98a652363f170ef1e62f3d80849c8d97ce41b33993c2c1648d9c8a578c5e1a22493a949385152cbc5c8789ed223c410a78d0cfe7799d4b170b3488b34987f10a57bc54b0b2263bcf1234578ad27922330fd2f93e7799e2e0d749bbcaf10a9f24f2f85c8e42e5))
(br 88
(k 8 5 11 0x2548c92b0115a51852a8e7232c4654b2f9082b4ca2be2f390b99c9390f61fd732faac85b616667c2c8cc5c9c8e2d722e08742c2e0e2634728f39659d5b30d22e989195567221285075a3842d56470b24e25673174188517224e321f48d9cc5dde4bc0c72f848fe9707f41a5415f5584923988b6d9672756dbf4859398b90712aaf1fa971fa6589cbf62e7f6d9191014da8d1b06d9fe128cb2dcf1524223693ce55a50c9ca2a9b5188a883236974991b52c846ca1b3111a0933cae5fa242ef31c498f67f5689b137151de6551ce62e08524d4628e1a10e41926214f2b97ece4919666c8a32cd264bc8d52c8616e5)
(br 94
(k 8 5 12 0x254d722e1bdb645c8bb6d8a91173151b26b83654ad728c848a92d0b9869070e32796b653e32c1468bb165ad948bc4295122432f3144b5fa9109b96a95b221c9692d77b2c6cbf573011472e41d4c1a3d1442a9497a5aef13e435af0b21a54e02e72886ca0225daea507b166a52027515e3aa55b29140c648095e6b92d0cb48c9c26d4a28e8f2f73880a6d0704bb6d371510a40457a55b6fd9188aa447e896a8dde9f12d7eb5e1709)
(k 8 5 12 0x1ec122d98ba8d0104e67632ceb2f0cb3aa4428c8428e761973957c5db612f8090112228ce62ea319e0912cce51a20c25e5e758cb2dcf0d1ce45e4242c7889b9cc5c9c86ccf5398bc04858778854e6168928c85460f73923e1b33d4e62f010d91123650b5728c8596e5065c264e6286da6cc50f142c6c638db4d91977b06460db9ca8c3393e0513fb6d26c12421214dddeaf28b2e16404cb1360fea378ae428ca20db28a8eda3961662ce62f15))))
(br 94
(k 8 5 11 0x659fb491073f68a3f64e27b2797c2428afd938fd97c64456424265a32c515fb2d8b8a54247889b9092d8484bbf55edb97c3c4b50997860c64a2c8dfa2430d0e2234a24ccb497851e4f197ec5c4265a28b197ec8db29f29296a324f53b908f52424262ac19184f64e96c24858d92c6ab21042c36171997b5c8a90924e96c05961fb272128783990e4ac25fb2d85867a17151e2465cf1b04aa7cdb4065a36e8afd918a2a5c26e4f0b1b214a4fc9e5af104bcec314a593b9e5a43c52b9e7b0106293ea312e28d0e36cf61ed2afd96881a8c86b0448db6fda2c245182bdcf0d38893cb5327ec665f71)
(k 7 5 13 0xa38ace44861a49e2acb12d8ca42485ea485ca4849895590c3490887d5672fd6dcbc2643652146c1dea28d21728969392728ca0eaed904567e834bb6dfb23087a5f2112643e87317a92d1721eca1c3d2f6ccc61a0fe2b65f3109b07f9dab62b397292d03fd55b672c842059e24c20c872dd0ca32a620d5e7b9183dc8c46502b69d5b20939fae5ca155436dce5fb17)))))))))))
(br 101
(br 75
(br 118
(br 140
(k 8 5 11 0x1073f47ecb49890e3d888cc50d528295b3073f4eb4707b98967391fa11c429faa9a0d5e5cb245c8b31faaf2421c59e3fb947e8ce5c95ec9bd85287f8a8a51fe72830fd2354e23572c99682bdfb552845289ca685919d9e8b22a5c875acace8f1b15e4fd42365663f457c44388fe468eab3728a6cc593132625092712fbe8fd3acc497c349e07146ae49ba1a194486b30d97a3ea5458552b24b60f2f13196c7d66f3)
(br 126
(k 7 5 9 0x4e5475060f3311627f3179845a349f8f3509d697130b90b99d8b98dc1d0609e0fab36cc4de72d24250857cb43a94d57d041ed5f213e82bcfb354542a68dabcfb414e60e284579f43a9433314b8acec29cb99da2b390aa0f6af3ec863ec9)
(br 154
(k 7 5 11 0x7f2bc539241fc1fd332cafe73291ead90fe033ce492a72ab24538592cd1a4e486bce8a2347199c1c124ea16d361642ccea9dc7cff150e71fc4994915a489f916bf6c890afc2a8b33e8a72ce532d798af08d59b9dca14e752359313)
(br 147
(k 8 5 13 0x4544ee22455937b192853cc9885165222e227d2220753fd35e331729292148d648c914a7d0ff3122de713106394798a85cc55039ba0e4442d3155cbc4b241c41c440f28d5c966ce1cc4d9b452ce644c4dbc4dae514e295366722622d15a3879789d45388d25ea778bcc3f846cbc7f3c95e44d4d3cd4e59988752fd43252820dac99082954572afc514eac9948c98381267f9db262a57c5cb9cf311aa6b26264a49b93f948a5a9bce5b1f1255c8713662217e83cec5fccc738a652102f114abf0bf6c9d68e4844095ed90494fe8778ae5ca294819d49b0e5788815fd1e724854d4e5930d)
(k 8 5 13 0x48459a522ce4325242949923ce5b1f06d2c83ccc5e61663632479cb63f0719206594b94c98d85287f1c6db217984a566e51663c8f15cbce4b1324a39d66294e230499a3692d1cb31c6822fcb3328494da811b279a4a9c9642ccbe7153c34908a11423fc6e4a2822364239652bf2b32d8f8a114325117310f12794e11aa5908a792b94515024b516f38986d9d49097ea517f4724229672485ca1fc3f90399ce45394b212cca42728d53b643f8f11394693928d04da234e2b9869152228a964235e63c6360bf9999c4ccce798882fcff7b1e3312862b25141908bf9991b0ff3b2d32f51c5f8e79781848d42afe67292c87f133469c5721ec72a34756cc34948fe295b21d4a572878a6f2179c4eda9b)))))
(br 126
(k 8 5 12 0x4e496a024b4c1ac94b276a71c5eb0f0879ea815387aa9e6a8d20284a1e2130f4a8a710110f9dd55726546c44b495e16987a04404b287cd44d4e60cf3553aa51a47daa4e490c4c5c82dcd4fa16e431f0ea2054e89c659214e1ce2e8d08d7a8a798857a063f0f11622d1ba28a72be760f6a78987b07b579f63ec919e44e72236631988b942df350413f892d661f4111f12584c3e6aa7408a721eb9468a2a628ca0492919598a721e9aace628d090da493d16268c87d4fe3ec972845e5a3c84d6630f5483da848ba9d931f6abcc838d51fd060fa57c46021f43aa9c1cc8b8818dd14faaf07d1ec8114e9a9d55f0d41d921d48d4353108d5ea6b2508d92a22514a2b04205830d8bccc80959929458890d49483a8a98cd4ea0fe591c51b1b17a3ea1a4f66a434a0abd0246cee1edb)
(br 106
(k 8 5 13 0x12f50bc4908fe1273172c54368891e5cb1110625339788f114b2d14a485533179c24418750ff0978bd464813d52830da234b6c997846a76c907d64c0c4d5064c47d64cbde21f44bd5331054cfc54cbe632512f90c25e70719226693c25e21fcf322a84892c265e1c438c855ef1a180719ac85e2af3ec0452a6a0f72111aa56492950449c843c893908ff61036cecfe8a91590b25cb1f0f64bd4a20499294fa27ee58f884c051fa183a8991d4972f099bc67f353f81c51f9f8471e67acc62ea746888a84234cf88d645b5e66da6a2347572846b6e23312964cc88d2e62446870908d9d8c90e33597a2226b3b2760ea95aacc61307096f50256c33172c7d530f)
(br 114
(br 136
(k 8 5 12 0x1352d22fabc54a94294e24c5b23f8731fc82486928d26a2953621d1a164294b355a2927073598b393a3453a6cda50ca71434ca949b16653a364244c9f93f92a9cfee7045cf23da9d1a262a90e63d85f23e7d54cecfec914a14980cbd254c446a5e4bd3b80a4a234309ee637b548a4a651f07d52e62f32e29b852a2e3f3b9a93f0f228b6957a044d8e226cdaa51661c4b3a3a928d065b894507332dc53f468791ea8fd247acbc47ed3453887d29cfe99a1c3c294e2294f6294236b2b311a52c34529661b28b14353e370faecc4a225257d144690f3d96657cc4418f638a96aa2bc8da4a7f26ea18a5132b38dc3e8e22c6c8feb3117314962719)
(br 139
(k 8 5 12 0x13510354b646c86cc066a8128a214809c6521c4da1c54190a941b64a388d9121389b4b21b61a294e68d0590b28d9a899528812e49d9368a899809139ca94da0599aa348989b5c9414ca9642e71255491b143929b28124aa94684c54e54c6e521c442a529b2620e2831ee5ea908d98a420e32fa0d0d4a11a8511a46d4323533210998ac042a636a1c966b0f01e626a74351ac92b24968a3646ca8b35272af4088521e810833524aa9469212159256440abc4842396eb247e8aa70e2b94c889ce49c9cc44e42712d26c9d421498c3545a1c3d4b19)
(br 121
(k 8 5 11 0x2862ce8e8d20427859ca4ff131354693128a9911ac92963e1291cacc938a79aa64c902c8e28da2a9627210ea40929528b33f8993241c54a59d0d1a2943fca4b94d899234aca621d64b2f0ea26492a628da3875649fd530d137599024851f0ff031670f4c87f1525ca644bd665151a2ccb94cd1ca2a62819484f26f0312f9ccc59222c9b9324c51ab326211a4cc3d67139a87504f8793213d0f38ca422e1e4cd654b19)
(k 8 5 14 0x4f9a9c443ce28111221a7d4caa4b3a421172f44e1e1c632a5135598788f5948a792cbca2a4b1f868c90a50fe9990a4b410f59292567cd61e15335242a5073939393263e20493a3ec93f8a6a3e53b248f88d97a96430d26a4bd1f5492152c542964209952a2e024844a5532f50e1a14a8b8fc3e7647c2654f2524a8fc542354a455922345152152d342a54ec9978539fc9b03eb24fea9a0c363623e51642a50f654b245ca1e204c94a87129c1c51ab3a281c99f433fca40f301878c9908b314e9b07271a28813fcd6262432f47c4bd4b0d0a2cd67e4d5670f21e5ed4e265725152113222e1f5952c6ca990f11b3559c4e32e7))))
(br 109
(br 135
(k 6 5 9 0x10101d5430992a6c838468eab380cd49a84da0f019dc54598750712c81acec9ea54d8929d47f020e5eb34c90909cc6eb32f529c459a366b0d)
(k 8 5 13 0x9b27283c5454a0e40e72f514a2530d3a896c3506125528c93ac04a5da446d4b210411866252c9a86152c0494915789d5ea7b54901294789d48094a424f13ac34e226c86da44365b21078c85ea25aa586915434f13ace44852d529217a8759a878cd44a65aa51e275075bd89990c555229436af440bc53701090a62a94186d86b249f2f0d97883acbc4a6423aaa490cd43e87d3994a2953538cb60208750839a64fb0d64abc4d44b64b09808a7094bc4eb2f2765e83e9b5321f484bc412d4ec93ac062a44432a6a46d114689dbc57b0125240e364a62a4243ec55ce757a841cb412e362b7270b22acd5e210994cb51b132204b489b789d6121c49abc45e87594933432acbe02212750249d44c96cb25564a9e1a7f))
(br 108
(k 7 5 10 0x42496c4c92a5a808810ca286830f72f52aa41ce868d87c5c0ca38cd61e4085cc3d1a26b0f0b398c649689cd16328103d4e3358789c93b87cd65a991191d6728087acd61e8d8b88d08196c942a65a2a50646996230d)
(br 134
(br 63
(k 6 5 9 0x46ae49d902a722a5c9043d57214e8d2046488d2584b5c9044f3f0f54c87126af5192325067d3a8a911fada7e810ea591ea649325b5388324cbd325724f)
(br 135
(k 7 5 11 0x3d4a28279ecac96e5ea50f153939424849e2a73a92f25a97c254b3508b1ed7a1ec45d3f2fa9d022e45ccb412cbf2f52a6c13984b24ea20c8d97c3cefe7b5285293c8d97d32a916622e8e28e8b8d89acb44854a117528655ecfd0a47d754cd6459a2f45a1c6439836a9c5cc945ca14be328b9232a5389390e23d89c1c6861c4ca1c4f6494bf2f0e6194712d8c98dc64828d)
(br 144
(k 6 5 10 0x1271eaa91e71907ba3af412f2fd1d7a1c65223ef388a349691a22c7b0f74313650cb61f5162a48d3dbcc4da0e5e46c45a3ef38ca942354e11a8cc7c264be20c46a2cda4ecf72f52836c7e2ac9)
(k 8 5 13 0x14b152f43d8593ac643e884a32a53aa6c5c8f653a342e467a3ea5b3813ee22324f84a94ea711064b42ce33e6a4f529c61228288a95390a58fbce321e63e87141a9438a35722344691f8cda432a322e49393ce246ce5322e429e3f1914e8d6487533c1f4eb1f06520d9e45c64cb63f190ea20c8c9d59e2fa6c0bea7409194e45f05b13c675c6734111f3a95c46ece83529c493452369390954d278f92d49c938758db3ca094196c7c96a3633e4f7bad92d11f52cec2c8a532464c463f2711f2232d52a6c6490e8da29252130116d0f68bb4ce454a120bf479c846a3f014cd342d3394d93b0f69954d049689b41c444192d0ea3cd063dded52102a746b265e6d))))
(k 8 5 12 0xca2cd0b5944c87966272b38ca3e17c8b23f390be94c3c43c4f409fe4a1e30f2cc59cb4508ff2519e1fde622cb387c4e6b0911f26d4a2048bae445e3e9b1027f9286514e2125f59a0432a2423eb3408414689b2361e424fe599ac0452887a940b32f43c9b529f6023249ccd63e1fd258d8c914b0114a47c84a4d5353202294a1878a9cd63e8b1194a4ea24d32b389c542594a24b0f44d6623449521b3889c844aa51f53642497c841fcea2672f2267f49ca4aa91a20c2cca2469653311549094e44dc942365f2110211752c3d363faf48b896a42a5388993fd040cfb39fe2617b5984ca4206fa06554a6446d06a52483fc064a2948d12f26d4acf0b34187150465234b29987c4686424468ea0ea713daa40caa9529f4469114842870fb8ce438c254a5905b0652c8f30f46ace6af5))))))))
(br 95
(br 138
(br 118
(k 8 5 12 0x7ac2c85d0c3e93145ac42254e4da94458ef3fc52b3d29090c954b47938b4cc47aa1abdd1c9f8ef25b19be90d3be4b4d8588b262a487f5c98c9fa9485ce4bd82e64eb13f82247992c9e8b559da0c9da261de4ecfe515c90326eef2832712942c64a09373b52b9447cfe4c54d2620ca6386ced0644c3fcec5f14d939137e9b4a3a9a283279d9751613b3c91c19442cc442a9b7b289fd26c92763690a2154e2164f143778fd3991d2629ab93242946d31da424b4b4d4c677d14fd418ef1ce77a06e511f0f34581ce4284f23e99d3604dda4a26796c08e35d5e3277924789de14da3c9ed226cce6d4582b9e485bbd030a2c7dcea7077a6cae4e59e0ef1ed3439c943c517132f70ba38571b42ba4f3b8fae4fe75)
(br 119
(k 8 5 10 0x2947286b6ad1cbb8cfa39217289987c449a8751130f52848a949a8529cc8f0f518a324a4a522524ea734991126b39125b2852a266b0f222165625154b5541c5c4c537728e51cb3788c0c87852c3c5ea441d4fe554a541b3e7e264931eb0f13649a84a4a9e9ccc44a5621fd2619c4195d4b559b91121e4453252a8c445621e335b1a0c4852a5186d15cfe93a189088ca8e6a21ea34d662f1098a6cce1374cc44bd3fbd68f0b)
(k 8 5 12 0x14e458c72726c98a6a4d94728f253fca4a388324e0f0b1260fe932789b0759a9fcc64e45f23247e02ff0a39490d93a334716254a32c910a3e9133545891122bd264c92328b9191073922e4e4eac99ac349481d4ff2954bd6360bab1294648c93f88dac52929486a26c9b6aa4526caad91f0849fe3f4d6486b21a2aa0d4b270ea4368e434429d59221a54e3f4d80841a945e98c869d673359db9c22c459fc3f97c4d8d53f92e52122e7153176493133e6a32467c44788f335464b9498419419dc845188344cd43e8449f62e4a4949f6aa1d43aae6829b28241a1ea922694c654ae5)))
(br 82
(br 118
(k 8 5 12 0x23493088c364e15442cd72d92a0ca391f798a2a9dca19485bce5a0ce9b0d63be0e831413595979cb64a4945389b89b94929065388199c830e6a796bce4289051c960e13333947478692111a8f88d47cb30d2c211b0d92db53647c494a212533d1d1b0da19214449da5b072d219e8f0d938a34849ba5b030aac364e90cfe17392c221b435383ec35034d853c7c49e3f031362151b0d0b649a6f137294b1cc1f52d27890cdc86cccce9b7988524e42a9c77a4c3189997e061f4ce9b3a81649f3b24b3313624a670ce9b9988d90c34496762732799c1d07290c228ce628c16d36f322626e669f93951b950224218d36f30be1c433cc626e54293143457ce4ea3fc75098cb4929cccc1e6a3a14b238c850719)
(br 114
(br 140
(k 7 5 11 0x9c86b27ccc1c49e4987139a44246662454604d9039999cb3550e70f38a349ca220ce7108e9f924489cd4e071aa96d3640c879c445c81c7c926b51a04434ea4a47310399a6a1d467aca6de6131ab9395396c9ca8c4c65249c4c99a870f15921e4f136a7a1a730d8ba1416e2e22f0f21e912e8a91762243c389224f21a2bb0d88cce7e83)
(k 8 5 13 0x40c2368a2a4a2c7e8214f1f7985c89b9cd0c9cc9c6488fd2e8226c2ca3673458bc3486849a4f411529ccd63e2a4434ef5c941549595064f3d11a54cd446935409274d459d1b591064697341a28891468d81ce62f0113d6a8b6b2429ce63bcd6899a877a24539ce9a2350111b1310d3988d4d906f313b939139cc5e8a49eb7210d580846ce26ac042353b9c89193c344e21f130e643d0614e8d4491b23f4d49c93a6b398bc068a29c869dea303ec5ef620429a088699d1a9b81ca414f33338a93989b29c4d90da3ce45386b137279c9250224c1e6674d8ef4993c64d04fa26c18ce6a7449592241c533549922e93c6ad050711))
(k 8 5 12 0x4944966a731316790b92a0c428da2733192a6c204649ce6a45c45e964e521aacd50645c38c7d37012321174666a4665a81519360d681065969178ca8c33a6e1244d0922ea911b111018b8838d91142489841d0e37391edc4889118d8a926b018bd6dea28c9b21446a0c1964a222b293bb993d062e4428835ccb53648428e2f3913b9ca4a6d12533a0d1b450914184b6cb273ccd646cbe244265e7453ac661ae721e404429370f8487d071418836493c49e76106c98b828d126b08d29683aa9665220c9913381ca643016a8b09172161e45c22f0fb88f507092e2808356631787cb40d6838b93599ab681c85eaef)))
(br 118
(br 152
(br 58
(k 7 5 12 0x3f48da3ccc7888d9ccec29d1af3135a594d729391b2a111a4e4f140d36b99293328e50b3c64a8e6d93c347f9351168d3f60f1f03cd9e5b40d3609b929b5163c5472063f52979a9c3c68eb93fc4c1727f9f9032c23bd039bce64a29ca690a51106538d52c9034d9b64f0b07793d26459552894b4cc4e4e599bbc4e57244d4f3f2f9552859f19)
(k 8 5 13 0x1612323fcc6a710ab1216117253568e0a2894b4c62e59e8d04f77859514c646493c949fa66fd26633ce4a08f59f91949492d36664848893986c96765f2424e5074364a6d5890b1e239d1c85a3209f0b3ea5572831390ff24cdb214a890c2c484da24cfb136a878ca4466161f62644812682a38398c0ff21b69658c9450ac923233cf20bb0d5c84483fc9cb4946ef288a73cc444a53693c344966b131132fc650240ccf0c6811031b6826b0d68913f40e2624b5f4490d4ecdaa746b9446417e328510a9ca424e61b25588b12c667067898b127dec4290b33892ac49f6708d99859e4b3385c0d36125859b4a9a0623e2f98ebe7f0c681885ce5033fa354ef3))
(br 131
(k 8 5 12 0x4cc869254648e8b06d938a2ced334083ec9c93ccc21a6d93ced6249496bbd3515c4b4cf0b040abc4e2c4ce3bcaf33a3a0c9493324f357e91f050d26172744c44cbf4d2661f6272924e94cee5ac915996935a294528ab141bcc47d4611737778bbca433cb64e4649bc94338eb27859355144091939a6ea77993526b251df2926a3c64a8cd1e6610a0e7273beaac924a235061d51651b3c7a886c961617b692532d9393317b69778a39aa067739)
(k 8 5 11 0x46c859279925a3c4c1e713968933be430b08d3d6425064a50ca3c9c90c2e724e5252831f3a92179c348585ece43eb962223529040d36532714e3e93379c463e1fc4d4fa81147888a346cfe2628a1b536f31e68f95b49c50c4479c4e8a812ee858998ff1144e968d92a24798e520c41ced03272f5079ae68650c96220855089ef33962639479a840b28d9c851e729b9283f9393aa6e4eb9868aca26e51e6a109c9d49b1c426cea47a193386ae632cf)))
(br 114
(k 8 5 13 0x44c4d8af9fc8ca0444e32c92a73553bcc3250a4d454b25061dec9498c90e64ccf2a34691926a9b1398c9cc9ca6a77abd031700e71781d0411b339651741aa4496263fa9d1a4d4a0c64868799aa9d0311276504ea79875242d513951a362e40cd524e86b245642730d46b254ef3989b419d4e2ab113e889bcc53c4662286a71e6206a35b4338f33fa9e233146a243283bcf3116a83893936c5c3fa7281ca410f7aa32719a892d06728191ca0c351a43481a1a4d4af1722643de21f61b290f249535be839cd683111113c536263559ac650212986a3552cf)
(br 106
(k 8 5 14 0x40c2c45e630f041cb61628f2983abcfd08383c0443eb2326627e8a111798ce48399e93b693b41c87883ced26a12789328d7b111170ff1f0739ac1cb3bf44b51206398c4c50c9ad2c9a9ced3250e71740c254ef31ea26aa724a3e83f8639aa9e128144892c250f252245df0b090a6e161d64aa1679030539d5922665b271264188324e4229e530b19229de62bc4289140a9ca620c18d2553bceb73583893242632aa64d9c4886b64d7d4727284d3489bfc4dbcc41d9284cd453a761b5361929aced4b3190b779133bea62269b216a79f9132c69d89bbbd470b06353936f3c394c18d27848ef85d6c146ef879478990f10313798ef12977db4af1e644d028784cbd4eaa7859fe62f1)
(br 119
(k 7 5 12 0x24b090679c89194a5a14735044ce66a92a450f84c2c87a03171078789322603111464250619e4d6632519e33e6655440b3e7329858831530f1b40ea52c9f5541b3e2e43c8b93c9c892d16770714b28a90d5506cf88bd4468933a9060ea9327283a18a2a0e22fd)
(br 115
(k 7 5 11 0x44c50d1919e919c87f22e9b79c241363fa4f1f92a6b0113926a9cc4499c5c26b539cc4d9ef511a93864c9cfe1f49a88da2a2c173273f8a2c6e82133458c87f22ca0a4ca29713fcd672753cc8884f9d9454e62e44427cec4e4db175ca0d9f0d)
(br 122
(k 7 5 11 0x46c5c3a93f41a6a21e9925287ac49e4a525a090b075aaa521330f9ac6dfe08d39a0c53846a0c46cd5530f8b88d36cc44692609f315049fca507072728ba5a5192124a495070b0e649696a3c5d6222e4947122e1e42c52e2e5912d8bc3506b19a851a34aa8ff868672175522f4b58a0e52cf)
(k 8 5 14 0x830e68d107251724c856672ff46a14a3846a0c9ca67198b889ce439d1dfe750ff1428bc943a8838bcfd626d1221d5194989493755562531473ac65060ca8d1529c9594eeaa8388c1c4d4ff408ff46863286ff28e9d9fe8b8788d1fe494e650d554287d26e49eab112670932ac506092d65064662e46493ce5feb10ff50849a8483353ab3c10a83042975076792824acf4193cea24d0d46d2da6849506cf9a83ac941073167cd489cfe82106459d44650646d16cf7f89324a21b194959e838b91324f19073318a9215173107f9f8aacfe1a123418388522620d9f3598c2c1070d28d9f174680ba8b12a8358b3e22fd)))))))))
(br 115
(br 63
(br 138
(k 8 5 14 0x15b80cec7fc4c4bc8e3d552938a926c678a2dfe327a96636404879b64706dac5eaa92124265a32603279dd544c9293a84ccbc97cee022a454a6456bb454ac6267d1da33c94cb5622f41f5e34d0459b69b1b68358c249d89da0ca329938bfcbd458c89311b41a649f8fa46d06b15485f4fc4e4fa53922ed2f49f9191133ed844195b3767ac66a29c48a8b1b1015690f9a84f65f0954ced930d0ada688b36c3e8e590bb6761129dc04e5a0872c6e221fe88c2428e76a29b440676ad225923b49151632324318ea5ec6c728b1a9c4c588589f5013c90164cee6b1f)
(br 134
(k 8 5 13 0x3ac249087584a9c64a72ff035a64922e64b111ca1d43a94465589da10653c84a696776ce51a4b4a949d933b0e649672192f156952f3192388751c61224c326129ca328b5689b10a72d641959309548c905ecd61e1346b649542f61e20593094ec408799c4b6444caad0ca1c49e1947126c82a99f9ec1170f389114644187a926528ccb450d07211273893712593ced3541c244fcea212753884126b094181ccd42791cfb395891926f3f1132d92744d1b4993d5a1e2878ed23672f521e2ac943183189e83b2a149d82dbb43c5da93278c6755c89b394750ea1d5266523552cf)
(k 8 5 14 0x8f372aa3aca424cb23c83d1e5031119eb107527983010f62653f30652f127e4fe8650dfe899430d667c4c87c7c60879182db9da5207b2f4a61e29de72510f9291359c99a26f3358790a9bcd4ec12a687a268735848b90730dba5ae5121fea760c941651209e1e259c296722612a760cd602bd0a79f92524292b063649c1659f1914593a66588a4d1460c9d5b2588844a2c3c83a9958259d9ead89bb49289ad0e322b5454959e5144a43ecd63e898089929c78aa42657289152cf89833e273919f2727ea719e549f622e51395ea362a6224e492a764bc44cd6870f0fa1f5324cc72a1e6a21ca90e654a24729ee87119f90f226ed06743c44164c6a32a48093732907356084d88d9a88f4309a93767a1c944ec23d0d632d21e16335aac241f5622ba9ca1eb912187ac687111ca5190f27c4d9ef5)))
(br 103
(br 134
(k 8 5 12 0x204b912946d02a310fa090a7322e9b9367b0b639a0c2857f8d82a5ca3b637378aa2c4584696c279ec9b121426329aa2e5e51e2603a9734539a4c26ca9728e5a2a2e361423883909cca4775f4690f9a894c3d528b9d97c4589a88d2a6720718cac68b7f05054335bf838a34a0a0632a30da4d68a938d84d4a1a9a369310246a8e261f48528a9493925b0fbfa0c0499ccd42cc848e9312914341408389651aa3a199c2155a22c76a36762c490c6535798ad223394948c9d43988b106739b95323cee4e137799ca6311a93d4c72bb62687)
(br 140
(k 7 5 9 0x1334193540ac4409161139ccd542bd45446c2cccf431169993959c266a8abc4998839ca2a14667166ad89bb454e3624426e36a52c87114a2968b1115aa3052a054657a1846ca49b8a5a2c4452a8a5161f4321ef32be19686a3a6e0ea4a6666749c4d66e5)
(k 8 5 11 0x438a14dcd4589359cc549aa5223446a4ca2a96422943d94b6d0fa950ca204f34588b9422aa333849e8b110e24dca55a13693c441ed672113613c46cd446a4d672972bb44ccad9389b0a333d1e2649e2a1b4590913d91346acdca09993c55e22cc33a855b11622d424d566166bd31c9c9d88b2b823ceeaa18c17a5f36a2d429b84c949d8b389887a2c2b9293ec4d36252e509e234cf391364854133c3c8b89c9218799d464dc46864cd391ca9794b4e66711052da5214a545728b325b499cc4c4186751840d14a3898789649d95d361173988133a8c90a2ce23c478a8a6746c3e6af5)))
(br 67
(k 8 5 11 0x4445e8f699c6456cb61ec7289acfdeb1104896d4e4d4f70d4681ad7a79b048b8f3459ee3220c405820a184b066a6305b202bd3cd8218c4248ead3dc649f2f0a18993f86929111a29112dc5c15a6d45cbd3628a23583131122f4f560c5c486271510da290d46a673f2224050d79cbe6a39458e1a60cbc0931550c4c50880af583338c97c0eb0d468e51219dc3427a224452b09938e521473136ad15a1430d469373f3d888bb426d72e544814646cd602bd222ed60880af45eb6c568e590bb4c91924edda4dd0456c4429e8b05f31d4e262c4589e448b240faedb4ce677354662b1f)
(br 57
(k 7 5 10 0x111729da4f14a14b0f72c047fa762832187c341eb1b7f872c950d4561e1228909eb31ca52677158f84a9ec7a9335165aa51da2257a2254a6521e3d9e4e335202405ca1d5ea86aa487a6621f0d8b84cc3ced26a2949ee54ce7e47cff0a586c3c86a1ef31ff1b202295cb332e886a942063f0111b2fb248493f86a2b0f9683a97472a653330447c8da2ee54ca952319)
(k 8 5 13 0x109928b22f0eb150f54362e8997c80921103112229ca95ca1cb1376843d4a4f1664296e1a166791828104f4243c6523d4f184a14ea3c9c66a1da7aa1a484ed1e3251230da18911fe7521e791134960272913769656622f133254a5b4697b44c1d63e5150d878756088d09e8552859a3453e72ff14359c3e265b182a30994a5ca102bd6090128ae552cce326b21a729da9c8e53090f7891f1e280ccc94a9aa2c4c154ea1e30123ee592842cbc86c5d1187d0d1a454848c978a242e9e23c4f28d2023d65284a724343cc3de2719a8e5223391321351a851fe0f33587bc47fa2e202ff1cb0f59c4c4049abc57a4fc7892942a6eb372cce327b)))))
(br 100
(br 63
(br 138
(k 8 5 11 0x17228e631b1221ae7e7b06b2a86b5c88598944216528d8b917e16e504d6132fa192f1fb551fe1169904d41cec7597d0db7010369d4bf8a6dfcdab14187b02a944ea9dd2d4e0eab9728b91062c441cfe6e6727ea590bb988b4fe6e930d61633914e75288af29c25f3b41ac498a829cd2cdb4376c342266e88943097a1cda2f82e692fd9d8872bca0d24b74b1034381b69ab92b51640cad0973f3a856a2c5ad53318ad45c9c2bd13359dcddda212888a725e512a913432ae25e7584a8a434a2c464f4b43db71f)
(k 8 5 12 0xef1cb111db192324648e6b0ca48a123550321276ab6b31f0758487556c343b50f8c8fd206ed0ed32cdc53c3e3e3c456cdce58692721287c8452cca8787d6a9cb111aa769091cb119b8d5394f387c7c9c89ccde3e90893a3eb972c34db3f20639552075868818cbb55a4253522276c64205ca144a93ac354e07d57c4485bb488b9449e1240dda24f1172c7c1654e76887206af11aa724f113cdcb0d3683cd5a4e53521b453a820e32ad0967d42bb47690f147b6c2c88aa5ded51e64663620d1b19e22444908a788cecf38791981b94bf3127280810e7d88abc1327d88c7dca42c9088b13757bbd5f26f2181c7dda89))
(br 83
(br 118
(k 7 5 11 0x369313f5221fb4b2168c91d0223e75226868757f8d5103392fcc44e65307469ac3fd2226a9486d93c342fc65027326a4d483c9e765663e41c839199793ef64353b14b8693c89c6444cb68d22624f15a5bf67e2525096d3781a1c978a9cd62681894c4d192328fbf478a1a07b139a91f7e846a86325ba59292422bcab350f390c666e7b)
(k 8 5 11 0x4d44d61f0712fa5c04fd06b3d81ee526b2984a6268d26b158088711a879ae0e25e8d12f2d9d49ac3c468f6216ff2bf0f2964f29c4e62f10d6515353d9278489696d098384bdfe8d8092f153011379a90993c7e2a455077e85b23483a048a89ac563e8723e23eff469337e9ee1adb206408579ee864cc8a8a957ca43ce4245652f143cd62347b1e6910879cd223cd1aa586915224445134522e45dfa8a94a6b11240d1a4d4fda29ee3e4542384cc3ce64450f264f6a58c8af1d42262246e2a2252145627352228792724f218f86d1e6810be2762fa1cda5986a343d87b46aa44090e17cce25f372ea72204871333ce1a5d4e62e21c43cba7b88c6662e5))
(br 87
(br 65
(k 7 5 11 0x9dcd4484c70b4048d836cde4e06d2462a638591510f277e90b2428a88aac64e1247b9a98e1a46c2a9ec3f4a21eef6632521ec8a9212fc6cc7538cbb499aa6152a58b8a9a59151313a9b445e4e485272669097616a52c83da673144418d2952c2c2449c9d54b178cb9420f197693128a72a962e4648cbb6161ab31216a528a4ed0b72cde22ef)
(k 8 5 12 0x39441c8eed21e41dfa242ed4547e9db07508631ab09086da5da5697c3b49e3f4ed50c1d0224301222e52068892d217216dc3487a22485117290b7688597c42d4a9986cc443e6a21f473f5de06a4d6828176c1cfa3b50b090961528e5caef449cc13b88b95de3f46d121369fb3b27681a862a4ecef1499488a98e76779138c9132dbb49a82454263769113b5df37838ed20e06d0e7379dc45caef44a1c1243ea45da1b55212263396324651f778f111376a842a9cb1926639a2afd101213294463e232ed2332999bbcb63bc3bc7e445133b0ca12424ac66a435b619507355dea1077cee42368ef1df3b328911caa93e9114482e6e11131b943e915548fd99b6c9988093178b56522628988bbe1e7b))
(k 8 5 13 0xda86a0cb121b190a176a1a3b63226a4ed06ed83bf4729da41c729db139a8e58c88ac4d077e8899195ca347280fb2da5c4ddafd9f97c8381d62b0d76886ac51a2727b0239064f99c1c9394f2ac54e58ccbc22b0d0758aab5b608398d0a7e9ec9386398a54909079389fc85fa7d22a28c9b9763257ca5cedfaad12a20e86ce51a41e32465fa525193f62ab976886a2aed22b193f5cb1f1117e939465da28a6ac4481a1223ed58888fc04eda69ec78a4e4b6227e8a176c1d5a44425f31909078cbb562ef))))
(br 120
(br 118
(br 140
(br 103
(k 7 5 15 0x1fc21d72f310e5c821c7b1e542454b35526a654883fcdcb91360f66559d35e613145acdca3648aa8479a0e41e66b30ff18ceab941974396da1d5222e46b392364d60e1ca46d4ba3c564e2e44dd169124ef307f5993990c6dff2514639533598e51ca3945823c9c93c34ea71)
(k 8 5 12 0x56883ab4a2075bfab4f624a2fae4c62e479c1c4ce0f5912228f15a1cc5172f02f96417cb2555694b5ccfc46a260d63cce54393c5f1ca7b97898a724898c1cd22b37f849d0e21e42ad07b227314691343889a1e42e5102919fa9c2c8f244c89cfd4e18ce55c841a62591311c9e42154e25e72a8f255c9462a0f31c96c08f43279e4319351029cd2e7ea73d88327f3314b799314fdcb1308d262812d9074f26a989473ce2644e7e45441cd5130f39acddfe8b0a391ca3d2e261444fe2651cf346a44b97fc95667f10b4391b418f61444bed2729ec51cf624a8328e3cc61cb1308594c1c4294b899ec4294d2168675a98a1147a5c4c9892548a0566af))
(br 146
(br 63
(k 8 5 11 0x252579152354e591b2791e651c89bcdb20cf32889acd1a5915e3cc44de68d59a26da5514e4e49caccb2207374489c88d599642bcba8902fb954e1025956904b653c6cc345a65244c550624f031363cdb3132cb15272193ccc41e55a67814c8aa7448afd2c16e26f322acf252e521b3511324cb28d59a4426251d318dce4209134550e26e873391b44c46ece834dd27272be4bc9ccecaf9472ecc61a4c439566478995707572da62b432c8289e472a4c455b625f1533d16754d94943486cbc5061b3922693d1e96b9)
(k 7 5 12 0x1291e6632f4dab421a8d2f8f30f31d61a9b2d21e769a09473ce0e8d97ae423459937132273f2f8d9040a83276c912911e641e6a43494c553640cf317d1b319789c9b4798f7212721cd6644a45fea710720e7b11b2ca35662448692f81a1c5527219ece4c441d9de68d93386a348aa1a18c8b3aa6d72cf106102d986841c6e0e2444e60e7910659e0ed920e2049dc1db220c81449564eaf))
(k 8 5 11 0xa127ea713541abc4d422e6a916788357c6c16c50a459e20440cd507292764ed06123414d44fd2220eab3b938489d4af09e214b99fa1e171525a0ad2fa6f0b2367e22b2925a7fbcc4867ee5538a3cc52d25a870ea2b4819d50f2757821cb6f313f3cb544c4f210e5ba6b9459cb43ccb628e57cc5aa2cc48a242348998d75cb29045cde52b889f96c94a7645cddca49ca1ca4a59e68f153fc4c2464e0cac13f9312454e1230714341b3d5e49c67a4e750a79ca1418d660b7396788393cd5b222a83234729410ea9b8acbc9393126e2acf24e0bf3126dca1d42f89b3ab942b4ea838a9fd730d)))
(br 106
(br 135
(k 7 5 11 0x7b50aa4a322a1de5319e2f9428524a813990b216cf21238a042e902ef41854a6b374a498bbc3be62db3dabc8589f94c92a1681af8a594c489131524ab8cfdfe2044698e5ea711220d5a4942364a59538714ec44c959e3bc20c7922523430db3bd5e4a4ea7d8a81b6993eabc978991d42c912637f89ba666aa70ea5682ebbd5e832764bc92902f3081929644485f2ccd497a6a1d4b33f53a36627f)
(br 63
(k 7 5 12 0xb33f2162733f89cc45387a9643ce164ee27319ba2489a2a4bcf35564a3fc42ddecf21217cfa425461fead2267da5c548e1f4ef22a4555a751e627f091ed5a44c966e7919e1b67517cfa0ff9c9647fa127b0910a1cbd35849660315043964be424ff08496602db92a254e216812527b5696c252f5126a39e731859258481b5263acc424e62e58a87d0eb312123a9b55a0bf1533d5e83)
(k 8 5 12 0x2462a0b24be6a9183a84979094a49497c4c612424938acbd360b68197e1642c485252cc1c2864e8585597c55dead22621ca10db712165f9f90120ea10be235b617c719a96e5e2248dd6c1ee42a11cc85a261ec848732ca26021d435c94894896dfea72262b483106ef8583c90b6da1c276db518752d9f490a0c20dde5f8a8910a73728221e5e9b96c40885a04a2838388abbc83cd40799aa45423fd0721092bfe6e8996cf6af01e52948c544d4933ca5307508989ca932124de428b54927216751527b1227a9f43d9c41c66a4ec94a426385a0d5ecf)))
(br 154
(k 8 5 13 0x4093289112598835786788159a0e530b08367848a05670d22a2cc44c2c97c54928154eaa73f87b24a5996d5f0d4c9011662ce167f18259c351a1668692f80a9c598b31831b0eb2f86921456027f5eb6c8a80d4ea20deb0b5783fd9c8597c18337859372732967a857aef1e61ea23244a055e0fe8d0fef559a0c578f5449673785b948a9324688a9434557aef08d60b6d464cd0d1015e8853d426f31a1bcdca8d1e681599151311312da25de599fe236b320252d3b3ec55b6991ca7fa055e1eb2f12512f92a3662f31e6d953885966f5099235161434098d5e3d43ce627a818e87313d4fe8d59b959f0f)
(k 8 5 12 0x1250cf9094e85843672929fdb6f50a98690f14754c35e6e514e4b616263250fe80bd493a164390153845a0ca1c050f3fc55b61469d8cf4ee3633c49cec3ea16430d1665390d43e4af3728305724955e1ed2553c342a4fe2bc2e5067f93c54b08b91b667a0d0a36e2a2e4244ff1324277c5424e2a439230d72c2c2872f4962affa6a6443db62169307fa1887966621df3192b6c2627f50c48a122be62ef6d9d62a41c59a0c2ce021b2af41a04419de8d14798a2a41c4c5025f1156d9ed5e22a7b539d5ea15a831ea8910a2155e1fd1ab31021ec81538539d42ce1f4707b56a04fef32168c94da389120d2624d1a21e8340b3dcb290757a88acbe024850e0a797c543a8c114f1597c3490929599018abd4fe244879298ab6c2465a24c6b26c2450ea18ac2ddebd))))
(br 135
(br 70
(k 8 5 12 0x2cbf44be767fc3516d92261c632136712161a5493542c21506434254592539ca566e502a5fe3fe1b196c90d2a5ca5199c7a8ef5c8589449919eb9549464953513185a6a52d4fa08a980bf41d48597c341050a3cd291fa7acd49488d98cf39b9eb1154b95667f07b549193543d4853facc14b19858a38b88ca2261ae9174451322e67a5899c5c6a9117a9fd533f25e28b3526a670a99acbde62772f8883c94628d3bb7a1444666a98bcc5ca10b313f43f42666af59881ee6a993d4fd9fbfc989cb112364666621a7ad2c5290d3d662852dc5db2a7)
(br 80
(k 6 5 9 0x43488bf47e935869cc84a1a354a97ecc44ed624d53d86b641027b0f7076a888cc5fa4d43dc462aef0be0b384cd49fbf5b2a71192721d536b1109428acc2433ce50226c4ce72833acd5b2cf)
(br 60
(k 8 5 13 0x4288c9cc855984bc9eb11fa85acdead91194095219d4646485cd47a9194cc4566e51251c66a11738cd459c2cfd3983aa4afd0817ecc423f35809fb156d8f52167ea0e20c998acd4143a2c5c4ccd62ad527607a7b7a86b8384a9351ea971707a998ac45deaf28a9793b8b885082f31318b9ccf62cc8110b59a2b354c87aaa44cc5440cc44c5023dcbe221ea79acc27ee59aa6441d02102fd39c45b2a706dcd57a203353bdea6a8f517b1123edb19ed59c8e52043fcef7aac4222e598a9c7a8f55897ab30ff588954d622205ea77844566fd6d9ab4b1de17ab36dce49e13659c942c4f526622ef1339b932e5355524d4d513f9d8a74cc442b835d84bda38d50b95e8b14cc44a1a633585bbca3911a58aacee024d50b7793b8fb6e2a7f)
(br 87
(k 8 5 12 0x3fc85bd47aa2217cea8394aa9019e819abd6164d622b30719aa1a232cf19e4d4bf0d9c888ac492a9553172b246410b598cc2d4a0e246652a5888a1b542147a21632a519e33cc2811192a5153565e9d88a96e173731867919294e34b1333a897da443682216324d52aa44a6161d49a88552d2d53158bb9458a66205ca8a91522b3d0d6a2a528cb954a1631521239632a5859151ec10b318ba947e9358ace44554a29603296a93714a2062f431522046a83d729ee622a4e552cee22ef)
(k 8 5 13 0x89072cd676226871521a21485bd41f622ef05c9464a6d989112227997431a1adb598fd42c36ced7f12988bbe2ab1172588da0ef2fcc41445d6d8e594c553636c869b272ca472cdd667511725a1023d1fd670b092a0471279160ea9b528998b79ce870b59cd4445664b50722e3ccff251ff1958bf44d65245c8b96735a188bac6770d6c88684893e328101ceb30b4c8672329988acc9a890b647a42e5e26e1a4a5152445d445452ba11ce7598ca95cacf)))))
(br 140
(br 65
(br 118
(br 103
(k 7 5 11 0x914c6727f0959cb64ae921868a59fc52c6156cc62b2f0ff1667e5a57b52cc62d3153fc9e0af3745c9c4b487125599fe6e4e49cc365e13cad164a193bcc4454a2454239452833a46725907f496234b4d56622c949fb55122a114a4dc364e1ca504eab30e52fa2c446bb3f9892524a0f65d72c449294ba9bf6b333)
(k 8 5 12 0x98ce49486329ae4588791d572454852b4728633aae6625f29a1fb5f998f312142d6472ad331296b99785c91548bff2e1222e841288b93cd2558d3cce22b2911a8b1154894b5c846a44b97f94bacc94394ff1cb15209592a8e5389155c9d66eb30f6454fd1567e122a17788a91198bbc8a8be4548aa665f9fc356210d9f93c9997d7287262285662154a51c8acdcbd8b33f8a553642156a71b0fd988852524f14a57d479baceb3332891b1119493c94abe85bbc19622b31fa45637539694d10d9793c72885a392f27a94948accdcf62141d43ac9cb2429254b530e59792f272917f83a95f31c6c81a789110b392969a87f428ff454eb312bea5a43599bace86af))
(k 8 5 12 0x4fdfe2bc4b672cf8bac43f95e45835a562e555339fc4422d1a0634fe165f5889fc2ca3accea111aa93d0e26a811626528e7f9478b9d55e49c42c94ccce693d543a9459ace59f0d22e4c616ef05d888998a84126a489e68d0f32ec45664549a87988cc44cae50e263352043d84dcf64ce2f312ec455e4353521a9926222e5fbdc448592612359236520ce26e73acc2e6a49c9b937ac97622b317d2b3354090b45cac97622af678444cf2745485933889212424f55eb25d10b8aa443890d8b885446b222b290e645d0b5985abd4ae5))
(br 80
(k 7 5 10 0x1e61edfea722e45d5eb12627f891948ff2445799e759ac34859faef1fa21d9e24ad9286fd5784d64247c85c1e2a2043da1d5e05b3d8eb1567cc55a26f1f17c9bc1ca59fe3fd5339a9c2566219c33a2c87a589b22e4ecf798472b4af0e61ed5eb30934fe4a21e5a25475938a3a37070f6af8ab3d22ed)
(k 8 5 13 0xff173171fe2625f53d0445e9652c9fa9e67110ca22f35af8ff4592221c9ab3ceb0d22e07558b3dfaef12504724b379c9d4496964e4b6f359817e0eb9438a549c1fc93d8e6e29492ace96f314a838912a6f349d3196ce54e2727108baa83acc4be10d9c9d53621c7fa628b435e6b903ace4b24e40ff4b89bccbeb367bb42f8792090348929272246175f2389107520922599b90e4343cd17135446524114b44e233321a2166a4bd134fddb5f2fcc440cf61edda3b5031da818ed3a904913facc429171172c9c435835c5e7f1314b4ccd629717223332735f9f99cbea55393521a9310d38a6c97a2649861458ed4a44e5259bbcc9ca17353facd9ee5)))
(br 155
(k 8 5 12 0x15ead0f6568ad15a57678419ed5eef07b2be2249c8595d9e223395ec241ed4e4447557848a9c1d566af94841abc3ab3c33dff652ca215655887fa151a0e6b33aca4106755798228e7567cd5b30d0795683cab4a295d9e164a2a0d5e0cf49ca4a98a333cb156a731184c541ec4891a730fe3e4a456c8410b3394c1d0b01ecf3454855b111473d91242d47a492740e5315779151dead22c3bd0e2b536136f34595d9e1297f9cc1b290bfce6f3539074546cc9443a446c86cc34a2c1d154192519f2910f272531548cd4318d92b4e622a6d0d923acd070b1294950b28b119889dc949a87ba392948cb60e0f6871228915a1b50644d249091240cf7298abbd5eed)
(k 8 5 11 0x53c7c8887eab60e2b63e3554e252811ab312455edb10b102f32bd623cc79c7e6a33d1720c48ca41967229d66040956728367cd61ad905526a675e90745dfa4254b296cf09c9fa8157a0c499021ec810a3409e5aa27681578205aa7915e0d49e3f5030943ab622ef22a19d9e1670b3f4839073da2aef1b27ec955e22b3f0fd3667f072228ab3c49d1b83883bbcfd8892515988e0e168aabeaa1fb1b45477a7f0b23e4d4ef24ed583ca48a915a59074950e42c94c5481a6b0722aa59ed5f474890724ed90e644e96a724a44d3644c8d59b3de6ed)))))))))
(br 95
(br 121
(br 77
(br 129
(br 140
(k 6 5 10 0x1391472d46c44502444ce11a1f47f628f14350b4d5287f28ac57ccdc3e69a3e58a0a5339d61a14d8dcdc78cce4ad7046a1446a8e220ea7f4b88d598a2ccc8da6e4354599c449ea669bca54ae5)
(br 146
(k 8 5 12 0x14116701394588976a931769e4a08a522ef16a91f2624c61b3b29e9b93199c2dda89042955da4c62221442bb54aa902fa22a5869ca22446931aaccc44abf4576ae4506024b496c7c80c6e9e575651394b55da7cc6760af9e68b4d1ca1b61a858a562a9c729735d9b8ff10a4ba23651cb3199d64998a52730d2764de66ed11b52bc6da4361729046d357a2f6169f85ea048d25e664fc4fca55ecedce20440a243fe6662a95ab091222456614691508a086d1c65a7f6b87f2044ecfe46ccee76281acf26f0d637a04408519bd22a11124091f96a95aaf9)
(k 7 5 11 0x811216ba254a4458a236f9252226724a4a7ce53d8ba42a56ac04a6896d64c2d16b6356020fe4f5ab2d7c8f962c7c4a4a7cb45d9d92d9982eacb3759880c7cb3853d9e433b29e8fccc11345246362465337a691f217299f9672824b69ea70ea42842a95e2b910a3a8489654e174be536e6b18ed8591162cde630d)))
(br 66
(k 8 5 13 0x971ce491da8921ab924a494cf090ce8892f19031831c44ed3ccc4be1da792e4cf0b2424e2236e53cacc9e3b4768a23b56671266634b93326631a5cce8d1fa4e59e4c5aa1338b97c6319c5c92e8b9665b7f8678594b98c8c86720acdda752224c43b662f1155989db1128a78a2e44ca798873d153124c3672087a5ca398b943c662ed9483c62e76d5ca122e2f8ed50a5c89a6e4c5da43d2e444feb38c8b345cd711773c344c626d584a042344a51b2172890c4c8f91f94a4b0f10f94a3447d532d7693929c54a72d714643e525ca344494e4e5596bcb61a1522a4d5289173b6522a65b1311327851449730d0a25ca532578886c5cd58491726af10b98b94e1d46720daf0d28699a7210fab93c4e4a311549334e446c84b2ed0812e48b9fc43cc667ab83fc5d4e20c2ebc42da371315246d331dc451f27b9632a5)
(br 136
(k 8 5 13 0x9ca8c4e5471913f8b9fc7c8812b94133d14ab9173f8892cd1b33b142963214ab33f84bdec8692f334484ba24969198f8ab8726113944976761f45d9bdd426e975887152a0c86a5a28b4fbd8812e4a0a244bcdecf332d89750bb4538409e425e8a8d9288da5c4ba3420e6a799b897162a9a088125ca3a8a53c83236a99aa6e59c5f2b2a999a96322a44654a5d07d59a366714a44a8dce4a519166296325d0f20faa58c98440867c4d6244d1952841a7731232a52ece43e88338a5cb6e5)
(br 94
(k 8 5 13 0x7cc7c35e1221ea57ccb44690119d132112d7c87f0b3356272d1af2584d743a83abe5096aa5c8b889acd178092545e125a48b9fc295023fa8c67868812021ae4a9f9fc8086d2364a671fa2951b809c5ae2249122f2d1214b626fd1122462f01044b1451c965b096a97716628659e668987c942e52130c35db391f244c59a449a9136ac250226a86c5c96be46a92221b2d4d62f093fbc47c871468a54087f768811d421b699aa8a4d50d48d7cc52121c5ae204b976b3c769353b48ba8d02a59c8599358b9fc167179a8a693351a95da817892f19)
(k 8 5 13 0xb1202224391064f86a947886b40889a244fc9e8bbe44498a06b3893e4b0952b548c94a4c452a2433962793188121e8959bb49f852a249aca5da4a4b914ae51da295ca5d226d510186894c65ca205da61ae9253f53f06d408b35890d4654ae505d7f9311125db387f494879c566ed26a3787d1fc80a5a4f52b5672172ed2aaa0a32e50e2d54b86b3f4a08619bcfc235622c4a51468d94846acc97a082ea9632e50c63e54ad526c7c848817c91f0de8d7e8811741fa89cc4ce75048627317892f25768fd0fd8ba5c0a340c5e4a06f48be476a2626f16aa8452878c5cfe11a51459a37397cc4cce103291172ce72295e32108d599352cd4b19729350b348c644e454cfe2e7f0fa14f3527f17408369bd1a52a8c5169e0f93ed15668d99e1ae7)))))
(br 133
(br 106
(k 6 5 8 0x1691223d0be67bc4368ed4093d3893c7684f6431306338cb49e852628b93b8390920e6b5e86350a9c50a2e284a72f4c63b517044cde124eced508912135535c0e4aa3)
(k 8 5 11 0x1033715240a14fd12206d92cde12bd14b5e9ac5284e5550ff41278cf29422a42b396c3426566fd42a0c2cea512d52c861a425437e8a55e87c94a44af444889214448e2f952cb4b69f27e576b23c49a8891131152d86261aea514b431474713e2156650cfc50c894288952c364220483111ac85b5653f33266a3296296854193726e46a14feb327228c90a72850d648537389fd7a2965f564a1c865aa58c822533506b32d06b2a8acd1d6640c6d52c84868bd4f890af56621aa52ce0739929031624f96c209662d9fc4f9251391e96e2229e0618d035099c2cc529fb110c24de229f31890c644e50737468464b2ce66f110758c9928d3fa149d9139f886ce62223432bc5424e456c90c4cc6f14284b6672581a8e62ed))
(br 141
(br 126
(k 7 5 9 0x11911946cc44cd31a6898992979ac7c25e3e466660765f15220cf29f0833cac454841964ce05941c650a8d98c44ab94255d3211b2d6483faccaca3251e5aa0a5d7a214a910d96a5cab95754acc648bd4b5332123e55d33319ab5c969f280853d65012a6f98f8a10ff42a6662d5)
(br 106
(k 6 5 9 0x2271f17a1ce3f0109487f64a963e495e21fc8fc4df33504193f5389850a073992881ce6025148fcd48188140ce640c8ba9cfe41c9450cc5f2c5)
(br 114
(k 8 5 11 0x4c4548c540c945994a32489a94fe55ce70e6536262aaa50a6972ce6b1f46c8473a0640e824493b106a0a625d64829e62c96289899240d39529fc46d342ccfe40d1f29d05530d0839989b9fe262670dbd89f2975b4c42366eb314a2b6a53992e2ccff1f9a8418e7312041fd6655c1cc7f3144a358b110762353e2362613d98c4d4a0fe4a626a559889a95ce2cc974363e0ea9719e989668d046a166210b318fca60644c53a347f2daab85d86a0c998a31f4be29cbda0cab9f6db5b052cdeb2970a54b8c51e47d4fb3c1fc4faf656eae83528831fd1ab306f4182ca0d1a2ccc52d862a048786f3fa94878fe8d428c510a8d5187f0594344fb14bea706f3fa54164b3c354a554add0566832ecc62319)
(k 7 5 10 0x1fd667114d96b144089f0ff0352bc4418fe5065a29aa58189706f41a16f61727d0a39ba5a5f20e3223489a249f0a596a0d8a1fca6ce49bcc4a3a772d07f5289f4b9671f092a5e7227d1249566bd9ac349ea4a1534954ac58992d0e6226a507152c9506c57c91310a73053a047644cfe33d1aa3167a3913a99372325d45c5488b9fd4a19d1a89a6848a8aa526e7f1255148bce54ac57ca0e1ae7))))
(br 53
(br 157
(k 8 5 11 0xa79a9f276c3c4f85194f3576853d0ce58886ba123e435d1b079ccd496932a986ca410aed132a950e1a4d46aa1a2a606a580c84808852730714aa9868295ca9fa19111aa55547012526a90d35488b954a355f2a79ac7c3b6629f8a529731b385ea7d3f11a6ad9e1239622484528a52aaa39ac0472c463e2128d2a4a7102468814d48d6aa7c789394d5daa38387f1cac51da356122f47c91229e623d0de9162a8e0725)
(k 8 5 13 0x3b4818bd3560221242686d583c8417ad599899b9e6b171aa768f90a1515db11a18e505db3c443a9ce14a7328dab0125af99a93111ab31aaf97ec7c2a69a3e429ea39a9fb018f89f1066d26a4d666d5272549599abb60e1fd013c42a51ae51127c92d7887cd1606d58b89a97b07103286bda68bd39e6b3384945133a1bb49a91254b9623250aa4254e47c78a13173f966125514ff2d7c92d0a781d1478ccd8a12d5285b4f85ea95471f2224b60e52ccdda0a751667110fe5154607951c4667032cca28a2a7b1781a95cb19029d8a26abd6ac5e0212d4f852cce6b29042cd54e2252972c5e1a25a2f53ea5096c454a1436d15d4e50aa587bb45393388a0618ca710d2ec448bc0d4a13f1159b96321678890935481a233153844af5114fccc14c9fbb6230f1395653d5384fa25ca29c5e9fc9697b456ac5e4b4b))
(br 157
(k 7 5 12 0x10720e2c4f24f10f4249e43d1172a5c92887cb5096a9ca9f087b952e1134b878c344f53529fc448ed0a55ec4cde25472a253e1f4e54183297a852652e404d725a78913729ae1e24f3950643ce54ba946b8918f90124b0720248c7eb623e6f89a8ce2264729c42787d319ca39e1a833fcd4296b6324de0ca991e2319fd064948fbe42463f0124a38c2444cf14050d37b5c44b953ec5)
(k 8 5 13 0x1355eb562f0126a39c738e73fcd65235e5b0d25a22eb31cf373f8a1444446128088314a9f2f9432d628831ae971dab306f5e8b37697ca10ed598ed1da5f968ed88943317e86f45c9692d3952e4452d4fa9476a2244476cb53e2f484cb52e1d4ed3facc3f5daa19ac4c89871225aa43c86ce5da21a3169b1345e5a3b62244432a12888ed508e3351dafd4b8c521b4145c9a98a76c45061ae7122e88a0c1cf114a67e8b9fab1071529e24a49acdddab33fc944b84fcb50625cb325a3e4975ea7e2621ab3038a965a3157a9f9b8b309ba63131fd67531e2226b32553e4cd2ebd2a6a121e44dfb110c692cb5da10f1c506a51319b8718983893d89a9506b340c388388f29f59c45cb19))))))
(br 106
(br 141
(br 120
(br 154
(k 7 5 12 0x252a10735384ee53554c4760e355418811bc830be389076714e555311dd4c4297a9f2988b132c90a10fb4948c9eb64edaf0720e0e2315064f0974c5331757887cc49320e6f50c949483fd6d3206bbfd5b38a652e0ce0fe41d0d5b38a654a2642c93b418836b88b85ca60ef5)
(k 8 5 13 0x2a61bd1715116a689392be44c5eb172763fdea35cff24af904b839f27fdec9e459291eb258b9c4326922264a27e7a25aa7368bd1257f9bc24af950a2d220b30135c498b26d08191cd7929179691329222cd796c1e5291389011171326224e2a52d3192be4aa88a96603173fc9c8aa4a2bccf216621eb31528bd4f8bd08b27e2a20c9f92d2df204b5394116d4a7f24a7aa0e2ec509320c5394c9e4590720f291292c829c8bacc3d33317ac2c98903448f24c61628440c1d6073b92ce5f217a44d423e9ea17ccfac9bc3aa4c7c912a59485f0f29709a50a027aa047a9ca80a962e9b))
(k 8 5 11 0x2f4f35529627c99aca6b692944ccc49893952c2c4189ca5c2c89537a7d7a27ca3096834cc8c9c89ac1e8e2969627367207571374791885c8c419430796ca48b9160f2379f66a40d1a4451f282857e9030b236a3488b3c9888546c5d364c4378894f9014c6531f12e8a9353f42353f1398c454e454326524a49ecee420b73b08db6cde231310645d364ec4dc0c4dc9e5224f5511b0344c044d8c9456224053194c7d4ae5))
(br 133
(br 120
(k 8 5 14 0x143151593c845d0d3321142146af8b8a145cc450e6222e2a116a314328cc6af9e86d112c51174396b2490a5245c24517310bd29b169a14e284cea31134d96ce48a827b473c8934cc542866f50b3c4ee864ed92a59086494a67136458a1aca264fca76b0a58787d266931399b9bd22a314a2bc7ca4e72276a564d0e5227f1313ba1a72910532958a14b3ba1a0c29cce2944494b13a1b265a21420c6b9686b22eb6214a624c42a9ca386b52abcff43052912a7429215099c5086b15e4dcb75b094be526534887f87a8e62ef084cc62e22e8396820d9e9fce652f51122bca129a7506f3a9ad222aa29a441f54ac949896a8f3105a4c6c951e63152c633e6629ca46794e57c85061bd1707)
(br 118
(k 7 5 10 0x2465260f35022daea17ccc44ee6a28450b5e4a8883cb2422592550ea22dae7da4850a2451a7e1076983b2663151ae106f91929322a43c64cc51a3f9d8539acac9f30f155ac91598b24c72d035e267d3c9591f453bbc4568731089c56873b64c8424315a1881903243313199d4a11277c9496bd43f9fa444853d4cf310204d6af12a850de5b77d0d4e19c91bd420667aac9427f2d2d9ea64cc54739)
(k 8 5 13 0x49517390fa96ca440e529ca943ca8e878a1ca425aa792cc433a1e2f5461d45eda481a64da267292f4298cea728c8c4cd161e4811f546cf9c87913119cd67f14a3c883215130f112948a541e76c909eb254a14b2953c84518675e9370f551af451cc4be28c27a83a193b98a9cbd4492127ea7a8c8367ce622091b493564a9c4890f0ce919aa8498850cc4ce17a3d48a8c22cc1a1f35a187127a6110233d22a1ac89b0679c9bc5beff4b98cb5f215f4b0934c86751d1c245421267fa1d3c4de7250c50cfea387867ce4a5a530f98c462aef)))
(br 157
(br 77
(k 7 5 11 0x44c72c4489a8413e2245de24454e4444a5e21b66313042ce62ea77281e64b156b915112213031032c9acd738a96035722648891c95ae39509b3939222e53186bc55134582dce4889139ca949a8e552bc62f4322e1e21ad4b156b853a1491a3e29ca544e731125209a8d92c0c4487d9c91f1e31352c55ca2945562223646295159ab94294226aa818bbc602a3)
(br 53
(br 131
(k 7 5 12 0x2532d2522d3472530f7c90f8095b14e4187908b236525980d544596994c3e2228e832bb0f2b681b2494bd49287949c9a2456d9abe65aef11624d5e2354e15446a5293a2a59b4894c3c6495e53cb443cc7159abb427d319a8c58a9091126bcd64a2bc49d7c1c5265ea7e4ef1)
(k 8 5 14 0x9321ea713e579444464a7892343ddef922e4952312572c5e6a0555ca7f9ac5e9e18b156b9110c90ff695283250b2d9894b4b5f31777898917b388bad8a51ae56de3011f276909446aa6bc94e240487cc4891caa546cd42a68327de2c502455ea504fcb592f98b9293e496cc48092d7cd14ed878a70f9a2a0c39a7c554edb492d7ca630f40e22ef1fd5c9c9e229c5116f77cc447d4ef910624245d3c5b5ea22df36f778fe1e2df23092296aa9aa7c29e46c916f9696fa28f929c3c578e2538a743d06ed112145918ad1f52b96224961252422e7fa0a9c87992ed1ca3963e84c962b4322a2931529c539238acd48a88d1026353bb63e21ed71ae6d14e524bf3113244682444a7c3edaa57a862a7c47e2ad71178fa6ae592862c8c8a89ca96aa24e46e50a53f955212a5938912243fc566a94bc602a3))
(br 69
(k 6 5 8 0xf1062c0cda08f033f8319fd2a22287bd43f876c3c9ab94c7133ea8cbb913455922431122a911df0f12a1752307398f91f2c91de9aa04faa1)
(k 8 5 12 0x5dd67078c4ebe4544f531925391f528448faa578c5c2228321ea7769254844488952c45ca41c39626879258ba95e2710831fc295ae4fc9420c7f28c92d0d4a1fc92d0d031778b145249f282aadae220ff5519232547157690913f1122a88a3e84d0c4f94276a8e4a28e0214224daf2522b2922a1023ea94936bbb60f2723e88a12265f2126a16791110178c5c9b8cf1cb370e2d7419110cf78c5eb63fab853d6c4f89f9bc5420c9f44864b954b1313f0f125aa883495e317a18c508ab968629472a0289ad8894f98d4615e49bb44958a19287bb4c643c629296bc94e2f183cd488853a0e2e14e83898579cc88a269306d53a0c7e27c4f8fe53b589343c78a1e4b453cc622891e24b6228b89acc427edf2d87be68627c446ab2509121448966ab2926a9287d40e52f109f88883948ab8f3116488387cb60eef))))
(br 77
(br 145
(k 7 5 11 0x1033b440e52d708aa0dda6ba2f4312537a845e9f27692e1aeed5094c35ce5079729340f24d72c0440502a710a24b174095cd61ac428851b54ae52f9031431509135c0481b94dea32121bd420f246bd6022169a1124d1ea5094488a4a0df035185150a3435dea429251130181a9652214a13a8225422728d88bbd7a67)
(k 8 5 12 0x9284989392bc65309101408f54054a3d6861e3010f25f07ac05e25751c5c448a39c846a248fa94cf72c444c4ce05667508a11428b7684c52933a843391798cb44c69a14aa1dde521f28b7f9698bbc6721e51780844a34a52523e87914a67d0c46cc6224fe3f372623e926f172c4c8a8d704f92a44a648476d05111ae3b511c1ca4ce35c35e4b2902cc05cb1721244e724043e8492cce43ebe4c649c89a2b5f0d79286bc96ef579499d4a23e9fbe45ec449fa664cef7291ca47cd77c872bb4358c61ca5f3e4b2a594d7c7c8895291549488a4b6d72c5d4703))
(br 69
(k 8 5 12 0x4a435bc49292d948224fef18492524ae58884965288b3c22325679257cc9c326233f1277c90112d67bbe235b81861122308fef90937c8934c6526d135768c58190a4a622892067c8931aeeda685f1fc3191128a7e527d8984c5de67081a44de950ef288fd49881339f4928fd0b329729030a24064f15779ae46a31fe113251e3292f9250c60b2ed46ca60e88864bbc15b37c9d9f211df151296bc1e0612546c3c6491145491678c91113d50a8d115489be52ef9188d22a4853137b247c8f14487fa061e3e47c9153e48acc6fe3e51522b31b8bb592630d737af428898b243249177924de3245f3eca626a1)
(br 53
(k 8 5 14 0x12584bfc47dca29de21ca850e26287139bc6ae4247887f2f9130151c5c5ea5b110afbbd4e3d496a228aaf53e45c1d48399ddea70ef49c9a1f97a2f41fa0e4248a7ce60a65e88aa443f53bbd5e3b4c517a88a128ba344090a0b24fbe457c064e0f242902bd888a10815e9bc45e933515e50c9e2aef51c8c408da3f864bb40c996c5de2c50bd17b0115980a6646ef1de809173e5232751c0c949298491f0c59c99311424848f5889248b8cf0f10994a23255292d24b1107e5e9112f4ce9f4483fc445ea92dec9e4453eed22247c938091123f29388a2ca55ee5252222675e894c447abb506404f51444e6863f1492862a4a622675384c94c4c84cc5487936863f57bbe462476b12552a4e074b)
(k 7 5 11 0x24a94c3c4b48787192cd6530923e43dea18b0142452a02f5abc5c448a54c63e33e4a56cf51cb2576c4477c0c2950a54c76cd4713bd123bd5b1da21f293b54a3b52543d12a73f84b5e2890da751de56e2a0fcdaaf063338f59a93f1cb17a1a95063f50349898bf49291f7c8e58b8289d4528fd7c9c6ee9bd0c20ca2531353bd121f2f16299d3f13)))))))
(br 126
(br 141
(br 114
(k 7 5 12 0x59d5c26cce4b96675116125aba1566cf09b428a924e4b410a9598f52e6420eaf52aaa58531d50620e6aa0a1662b13241eaa99288ca148cb66820a73112112598d65ea6c9d46cb3d6221593230cf4290d2c5b24d5eb1709f0b28d33a460e2b121a89a352e48c54d64b11528d5981e482b348c39a4627c89a34cf31288a0c049a9524350a978b83fa1e12b1945cc43cac59f11)
(k 8 5 15 0x4952112e5e841cc44192f4b4ccd48385fa4845cc498acd324d57b0b12a13e95071aa9d63256c4ccc66a564f549432927599eb350de12699598a1962cf0b167a4eb39a84cc960f41065aa84f9d4a4b3e6a0a25f0a24699c67c3d622c44fa1ea0a4649a1420d661161e53f4b2fcd53331858cf0ea2c4a6af64719155a984f9d4cf9a841abf4142833e6b0f588214a70f0be4f43acd506d74ccc5fe1661221fe1eb39ac94628c5a28a3126656787f27c56d069959d046289959c062e0b9aba7c4fa6498a2e10a316ce9f18b0128c8c4353ecf0998788380833a14266db311f53eb38881d5170f27c1951388a0c8fa4a7103fd064a9a81332d41c34a08838bc968e41c1d4a66f0f2514fa6724a4d532834fc9c516621629acb61a0969110645d1e4a45c1e52a9f5192d4d5070f2489593168f25389cdf2d9))
(br 133
(br 118
(k 8 5 11 0x50c91a7c2a6466b88564c846b8c92cd0b2d14191867192a390c54a685ad3ed70d7a69f4be14bb7b5d6735042af5ae8aa4632437a4c968ea8393c1ca09b29c86c99c20db2364ea712a8d751c216ce083b79c56616f6c9c5f255ac9233e41e53ea35cc943a93f59859964fe14349273230d96b9259cace8629b238381965a635186ccd44286f107256ca9a511b2508d99a8a18a8a10a2d91b2594298c1f29b508a16c9d4cf31)
(br 108
(br 146
(k 7 5 10 0x27c9359c519268510f9895b13e32b5d6628c8367cd50d29eb79314e48b90daa9d6da2ab4f07941dbe6a20e830839a99c2cd060cf312cccf9adbe82b12662ab335c891848b90b33fc5e721e43cc266a04599c9e91a0af41236f16986a65ae4349f09352d6625a714fb5c33aef47938605ae1c50d278994190d0a64f3f9544c84ca2cda3a89932cc432a4672f9)
(k 8 5 12 0x505351619a8b396b5c48ca64fd4b2c323428f94a841a64bd6294b48c2c6c3590b3a5ac2919ace44292d46854cb562067418832b7234cacc3fd324b48d9c811b39a1c8d0acf9abd49a859cd419d07559395928622d07351063e832d559f11286f996c344fcf930b239c85ecfd23046a0d6231532a90d7a6899628b1aac9e5b072225887a9133aac47a95b91a268d548750837cb149196735939110c63e53f275189f13e87cd42893f67863a1891d3491916cf838a19fcea0c6790c6939444feb68b2827f33ac435e265060e26ca09659e10691883525ff5528a350a51d230ffa5b1448c7fd058a851061ae33a0d0d5994b2b7232fcd53331))
(k 5 5 7 0xb352ccf9ac9408b87cd424e96296b39adbe4a9909aacd15133b28719ace64abd)))
(br 145
(br 69
(br 118
(k 8 5 12 0x1475b50c2f6329cc1c5e9b21959228f211934d3e93f504a386564ada5526aa69f6a64b422b438cd3573131268988326b1327249c9472c7c7e4644fc95132728cd0c8c9259c925464aa3e8fd0a17b152148a8d99ac4c272b95e9432533bfc508a10ead98985ebe47c97b3983832ae489b64a19289324aaa9245e889a3e6588ae449925273075ebe49c91f88b64e254c5928e41e72d9272c94289caf44989c9bc9cc7d7ab90e242b6442a3ec951d145091906d468ea970aac66b7396c93909f329854620e591cb19142515352cb650b31)
(k 8 5 15 0xf910ab11d4888757ca542662a2c52a21442c4632b91621d5f2144cf888a106528a1593452722624fd15f2166468a311a68389072f93910a8333842cc4deb106583a3212265989192ca359e1434f8ac3fc62d153e4047fa8a9f2449f391197f919a29cc5150138a8c8510712f093feb61397cc1e8a4e52521632675e9131371919e852263e60e933a883404a5bfc3293942832cc52e7fd6c1c432cc68e10a5f2226b0ff3d4a27122221546659cd1532d928a8c867515fe33c98a8a1d44e5b3458999d624c4519b34533e2224c9aa1592e5))
(k 8 5 12 0xb3394ef08ba348ba6522235da1428d20e369d488b242655e9177a9c1448b97d1a464ea445354c9170e675728b319c2be8b0776a0c76891778a2d04a0944404bebd0f5193452fc5d1a4443ec54851018bb6532a30751ca3aa4d663b44faf42f88bc968a7fa34539d4e229c495119c88314e5387a02d94c88307e512f43953e8d1ca4fa4c24c7e1c5668539919234a70915ea7c20d1a4fbb44fb94cf4b1177283e91ae520eae20cff1065d0fa6f298468ead94b81e5ca41a343aa5d0a2f45117a309452c97c729de6f51885059bb50a2ccef50919233336c8ed3669a751b2464ef4682ce4b3342af4ce9b))
(br 153
(br 118
(k 8 5 13 0x5999f5719e4943f9ca4fc4d676b2ae11fa9aced62cc88d5d9e711fe4467227c92ce50a44d2e670afa35462bf1941d064942f6b21d4cf1903ad4d1133cc6966b147142ff1673992a3e28b0f8883e8e23246bd357f33a5c7f846d24e5b588d4842369272dad0a1d4ceb3899132f51103e9d4ce17b595995b17b4767d4e32233534d42a6d94292512f19bdd1c928bd8c919a08a99ab3c96a3f4d8391911a72942d911a41e8a591b214572a30b91474bb66261b2e58c88cb96226798a2c458ff1fe71598396274d0d946b3c46a1456235463fcb31114b9ff312274d15246498dc54221f13465b27524a8caf4ce9b)
(k 8 5 11 0x4f49eacc9a9cb57127202bd56d666b146162cf72a6c9093587887acc8ba622a61b412624985f23e4f19d365147523e3acc47ab3d16b1325ca4e462c7c898a9b5e3f5b22ecf226227595888f9ac58a3e8b4ccc5b2ff1015981c5669f43e8619cff13e0fa9fb5901adaccd643c4186333ac451887a152e8d4d8215326713e47c8c9ce8613f2d0855ec64ce97126514388cf534cacc4f8958cb3d1628c45d3443d1a515312e649eb34ba6acc26cf5a5a321ea175367958b3dcb11))
(br 69
(k 8 5 12 0x4299c4c8999a89912d4c99e7225e02d926247d31a6b948c931288ea13331c5935144a587d5dca127ce4338ea4960e976cbe433935534988a3bb867adcfc0eb31a0ad747b09152929886750c9c5085099d927287c8f992a6b41a3d6c504a193dae8a4b4728284cf4ba3cc4324ea5e83ac54bda2cd71629b194b45ecd48a86c8b26342cc4a286da090f2ce5a2f66b6b1155089788842d36422866a18e5a284728ea97157235b285085a3c566267a9bb4325da4c49aaf47c86d98b65ae10a98d2dca3644550a98842cc5b2d7262e5ab9353242ae859887cc7c5650b319cb64928b346859a348fb250ae51f8768ed8ac848a9ea3b543251ae23622285da1b49ca8a9708cd5eb7476ccc4ceff)
(k 8 5 12 0x394f909772c44968fe4bbb46c8e555d624d5fe8893543c6ba6b25768d707d4b9db1f1aeb7c9424e4b357c9c467915a98d9125a4dae6a1db2d4c472992378ed4d5314f97ca1888445394bc7c1d52e25cc64fcc5fe24ae52cd578ba141ea88ac50619e98a153e1fe4f4918ba1f432222450f7cdadb299051e628388893127310fa1f4cea17c9310cf9a9355e98c9f867a0e722ce03111fe3ca1e1e4753393951be5b2166ff1177fac42625f2e93146a331172896d04b59451b2bda7a973514d9893188859d0c988637fd2e6ae50ce519311461d4cea177d1dda9b))))))
(br 81
(br 133
(br 118
(k 8 5 11 0x1254343887140b64529b21fd34a7ab62df2da18a71f838c95b2505154cdea63071408710e240e4a7f5292520645c8c797aaf4969437aa322f452c6452a464eca1c8e2af59c813715216debd92c3c42a2a1acba0df1124a4e6622264ed914a99bd4528ca8a87911325988fa2261a853186b1e486a157a9f0892c2a11422631596a4e8531842c54639d842a2d0312a9395e8188acc50a631159f8506431514f3586cee72c9)
(br 108
(k 7 5 9 0x4d44d622113257cb1423481a2cca17d7b0d11633d1a19e8b08d2fc0e82f509cc666a09b38be64a2258a1bcf92261a9126a0e26b929273c5194d41ad121c50b2562885112c52f4929f244a461a26492b3c8388db6ca494a4a4a5259cd05ea9f)
(k 8 5 11 0x1429abc4a1a224e4a59a94750c489433792c245e84fa162217a17a854fc4442c966e2469ba6a27e4b397c92d22e2457b3978b144c99e19f2388850a365249433c9286e6b40c8d7a45c29a644cc8c919b43c4fea5878234ca8525292cb499bc44a4be18b3718b2333eda25217c7a53246889e57b394fbd41fdf21f44d612a1252f540888bd5322476125a50c24aa9fd7a4c42864a0f29929622f58784ca2c409374a64b0926e899490dea192be52224a2248562c2488cc4524afce5eb232b64a6fe11652bd6df4328610a6f6281bc8b91c44a1ca5ea525434d451ef60bec5266b71198cdd3f15)))
(br 141
(br 114
(k 8 5 12 0x20725137151b255e071920640e26a502cc0e328d11a44d3520686a359e06d33e770d1368cc0d4a0fa8b26a52a6c94c662ae724a28237c0e324a44d4a54dc55ce2152964c8c3d6863d5159a8c5649294047f1ea81889214be9b528649cc429363660339252316030346c5c8c86f0de8d2c89b27c45d368d3c85907a9c51ac54648c946460e68d21b171f442873468a3314489b8c532aaf3111622e669a87d43c8b8ca059e46433a249491a64a3209b98c6607572328191991d054a22d3507d2254a408813ca6c44b162b11)
(k 8 5 11 0x27d231f24348c8cf89a0489a34762851522b0d81915113a09138ac34f54593523e23e9b23e7192be48f88b58e322b68b23e814d88ba6de31508b379323e426cdf7111a4d9b44f0d488378ff1f14528c64234e63788b3f83fa6b370dea713c3592e720e8684699f0d7381f53f0d0c591c062e13ecf10a27e6227d9f0d08097e4626433a7d12c58891f038a463f250e61144c8de659387f1e29b9289927c4da4467a866b0d08b8088b1cc7d4fb15f2d9))
(br 157
(br 136
(k 7 5 11 0x93c953512d7cc34a09034591ac524a0d72593a6a10a46af61a1325f2249ca2c9ca626b62a7c2e686ed0f21f4895054a16431a6e214b33129489468a519f3748cb79234c6bb0f14a1c49f359cc2963ea0837a269b22e525167191ce45249a525165253715a1833d16591129f0e64c4dec90852c8592887344a358a1f4a545c7a949a19451f4a58fc3c33e423983e94b1f8acde6ae5)
(br 146
(k 8 5 12 0x33c8f913a193626e1af90c59191f25b0d0fe22c5ec57cc04389234362e0d727434358f145b15f29f2868f936143038488d1364586821b477c8819ad2740a6e2a45437a2f0d096c35f23e62a434aac5d4b271f245d4b3580b9c273354344dc565222c9f25b0d18a14ac5b083fc366a45440a9536f17cb5c898d78a90d4568633e6a18b172248993144ca51ae505744c9aa4e5061a8a9ae7e1b46b1e24697c1b502234bf6f4591f48c26e62f11162053646c342630d4dc0c458814dc55caed)
(k 8 5 12 0x1e34324f0122610284a960335101226f96cb1433d2326a4da9462923b5b264229452cd448d1a1fd4b1780b949f8e5459091cb13948cf2942a73552c05cef50909f33528619e7990bd61eed0a59493522626b018ba9448e3ec972880a948fd7c0de8b50a020de8b5163f35738a189b6bbd472849ae6863247d5166b1f76c546c89b29f158986d09b44e86a50c58fb2462a6a13f3596b662e23449e0645d2713a94324fe2be6d53cfccf1135295f9ac55ce2148acd472a6c8fa622964e0bae54dae42bf1f72846931409ad92a7768d745c49dcf0123e4b5b247d0f76a9c8a94a33e863658a9ac4df30d093b15f211b297a8f506f46ca4938a1116c586be5b222c0c329468793e4c73511623e8b49c3c503353887122c86a6a5f46b5c204de1bcc62042fa144e6528d35b25db07)))
(br 77
(br 136
(k 7 5 11 0x434d94591abd3d444b142665f76a94a49253bc67bd43d672466ba2e57a3d47ace4cf3376c3c2961a4360624f159181028ad6cd7237789392781be49298b236cc04175162148b9e48bc8d1a0794698d120ba22e2b232461e48ba3245ce6668167838d0d290faaa91746903456525919e46a242da0645d0a0fe8b8ac3187d8bc0c8b8c68524c654ae5)
(br 146
(k 8 5 12 0x142f94a473a2a1cebd0f17c9df6b9ca443c5db0f22a8fa62678919a842ca51a45486a15dae510943672788f117b0d0f16783894b395ec3ddb3314a949337686bcddf23962e394a123eed067365428fa026b91f35e9af920272c5eb7031172df035ac80922a704060715288f5112e58b95cd616f8185112309539ac80885768857297c2f4ed8199d1a3b43be026b9ac4499d4a314ef19ee52023d56c779451cf3729276d6d17150c5809ca4047698abdadc0cdf23)
(k 7 5 11 0x2be8abe48c9da45476c7df35b2121ca5f86a2e484728bd174e55cc344659f0f76ccc8a94a22e6a315157c8e718a0a28b86be6d71322a116cf7a8e7394394decf9a894903a0b9443c89ca489d059ef54682e9cf157c88bb9481b9d4a0be2ba14205ea77c547a9cb0376836440a9e026b080bbd1a5f06d84915365f256c6d18aacb646cc0cef809bc1ea6d4699d7b23)))
(br 69
(br 145
(k 8 5 13 0x55535033a846b8cc9421686424858c9399ab647c89ba63394044ca06f96cb144d5b233c6d111679034c995def517a37a6a4d6d60967d1723d52738af424e3b338bd37dec42a3f1128aa3c4d3e47cef24a8524a33deb398791964bb4878949ac46d6e060be37994a2a3233d8b03889194043beb21f51218a6f67c441b6531310a10a65a48850a233cb28d2fd6e72e518a3b50113f2fbd49b98b4577894b955528442a6f1913272b164a26442835a7d7aed0853d5da52435a6622ef13272b16b715)
(k 8 5 11 0x4247a8e59bc348490986c947a9237b0914e4f584b9c8c8f19294d2e446c961a46492a333519e2243e90b194fdee0eed0632337121a4c432a258b396c8f524e968858ca7c4659f0f7683e98c2e91a5f05d435196793729a67b16b73972c4480893c7dda21b3f27e86b3e5218b1f7c93f1caed27e2348ccfd9f290d79f8c58fbe64a33cf90c5232e567ccc779933f8891524aed23e8a8ed8388f8c56bd364af906576a2a3658a4546cb160264867c648c91b3772c46b70309ac56b6434adc564a0a6cd58a1b2c51cf358685ea6ac5456b73911f5e8da0ef44c550210237d0c48d1ca3a6ae7b7c95f21af5b1314f894c54ce434938f14fbe6d617a9f236b64c4d73946ba6b5b0f14f8f17cdaedf25768ed073c9e1a92be44f8a3c05b2465da4a5377297c6c94739e1a5c5da4c47d72a262313))
(k 8 5 12 0x192ed2328f93918a6bd364ef90c94c92d17b0193c4449d1f809ca18ad924ae588c5c8c84064aa59a89293527d7b0776a2e2724e50162b644653eed24aa09038b8a5466e2e588ccc3e5325e9ea2f5da3d5191eb074044ca123b4f52325f2aae480dbc3d57aa10a18a9154c9155ebe6723d4aa927263394058ad90bd4fbb41331527240bd45e9bd3e3d52d1ea44c5602ef09cbbe62566fa4cd15207458bb96222145e90945e8641c4f9af619a9c476919818e58b903396de8d079818de2253e22e8d72b164b23))))))
(br 76
(br 141
(br 108
(k 8 5 12 0x1112232713e4b52245e032523e78cd44d5664d49aa0e722630f8f92305e9c5672d808a2a7c671e443e63357cb1467845832cb64b5911a62a4b4d85843c8d58d6420d1a4c52578d362e29c539b42c64f450cac57c88510a67202262c511b4541996222a48921650e22b314727be45665a50ccf4de220aa831fdf2671162f8b3419d66b0d12d21a2ce5b31858b38b88d49420e172d91827c8c7f1237faa432a5a1f4b69d4970b10683858a0c516868b91a36524e44fb5c4993e27b5713f37418d713f0badcc42d89385ace6af5)
(k 7 5 10 0x791f49a97c4d4be534b9294d4338b39aa344b92d060a978ca443d2e1d5313c567354584e51a2ce1e832627f10721eb39c8b34a65a8b85bd486886a2ac959c494234cb0d27c5d061f30d22e1d54f39052a9e1ac9232649253e6869318a7a9271f264b161a12786b249e3d40fef14e6870d8ba0cb64344561b39111ad90d6787f8aaa516e7))
(br 136
(br 108
(k 8 5 11 0x22d0b87a03251164289fa28ab3526a4d6162e28b1339b9311127f1673596c2c28a162768da294b9ace50642c8d06b5166b2d08597cfa29c1566b7135d2d3e3e440ca654c947c91b3580c3440c8093f6b22e1c53e87d0c43d0624a4d65a714fcecb61f44950a0bf319a99c0fcce434a24346759a0e1624b0f13e3e54e1550610aa783ce43f88d16841ace6b0135883897a28554487f12f450aa27eb24068a5f38cb48d21a43e6208398cd4839064b5999516c5)
(k 8 5 11 0x8aa0c92a2a7f05f33867a8683067ce43cc5506673fbd48a9158789ab15159c825b399db16024c48ac2cb89299ca77370cf9c8f20ff1541d2dea5b272081838819fd4b2d629238a94b18b3924f157c90722b0b48c5394322a339fd074b7a9ac9692319e7f7a83fbd52d40c93c8e2a8b0c919cfe0f599a0c4e4f5998fe6707f0cf27808c564d2cd60b27107f7a9391332c92d38c047aaa58b570a9808857a9131eb39133abc047aaa58a3e40fe8ab32422ce8b038699d16e7))
(br 131
(k 7 5 11 0x837abbc2361a8a9351ae713bdea8b03890377a2deb230918189cc3440b1462bbc3151f25aef93835e4f0d78925316066b9d9250db0d0ca77b1516f90d69a8368af3a93145d1e2a24b394b5f24b4498933694dea22c13f239c925434a4ca65b336b845b14f1078a1492a4c58a0ca62c5476bc344f858a1a831399485b42a7ca61334193c2a6528b6bbd5b30b)
(br 133
(k 8 5 11 0x16122c7904a687334193e1946d0836799d160cf033fce4498fe20d4a16652d86832d25a9494a27c4fc3c33e527fa184d6d35d4b6621373f98b150bd4898a98ce5f2ef071a589ba0c98a7d8a2068b0937c99e8307f1b4598832053e53a5da44c4b17c865accb61a20c9f26a671b441a0640d164fc8c4f9ae24ca61474592cce4c44e65b41139a09432735bb4cd6de1953326b3994acc459330da288854d50f32a2c32894cccce8359b3dead9)
(k 8 5 12 0xbb98a9ac4df28b8f945dde1f2449fcc518b0173880b144899e73c343e480b9d8b5721a779ce1f2e71069cbc62f439d96c405b28188bb646cc0df2234819d46721b470c5818673fc05ce40c3c49f15791c062ed920640cea4cd064547f33b9eb63c44f6aed909124ec51359cc35b23c5def908ab1543419171d50121a31515aba0c7ee79d9ac43666232d7818d9918ef21a44d8ad97c87ac0480a3323089be446c058a8cd5c44df25058a8c99c47ce24550d41ac5ce21e81bd443442c647e20c6758b9dfe8b)))))
(br 66
(br 141
(br 114
(br 136
(k 7 5 12 0xf52468123ea0a940ed069989f1bc2eccd161bc98975b22951f87aa41e50219c19d534152a6c33cce399316485140b1491ab61937156e7243444cf28bd6e420e64591fb8cc61e2523c86529ca3316ca34989ce8988309389c0ca3acc4a481a24c9529665b2891514a46aa4a0c362e4dca08a59bc359e7f11a4c64719)
(k 8 5 13 0x2a42cd3643d1b35054cd66278c941164dd066214a9b2dc545898a50536262add5c678b34d94d1b210899d48992186d354a494a0c359e504a0a33578ab9c4d8a91ff2109b7fcd5ea2a487cd5159284f3651522b5f8cc8c528a59895b14a2e357ad8a92054f319a8d90fe49ac446b164a2628d0b929cb6aaa73d34fea502ea957207f5cdc69e295cf4186c5c5c9437a903528528c989a0d332621d5ea8b43c3ab65520671e88f96e06a516681881965e2754d9150b39891589b3c2049398829687157ac5cfe29452bd47aacd1a1248ab9e3329))
(k 8 5 12 0x2044666b152161fd524e54a13946878a42ff3aaa66af509b8c8b2628c914aa39927f8a8b944499ce44e65222e8388c8c94c55ea1631322a22d7a9b0fe505724563217c9ea6c4dc54459174db3e72751525162e22ea54491713d52a33458aa0e1ae713e679130cb45599e222e83af443d6648d1a4c42474519d7b194f846502b311246cc66b1162845b3ca5a4a41eaa46459d2e9a24eb311b3126e13f3798b3e6a4e4aa99f3506559d2d7b0b11a29c59af5e21439aac6631710644a2e29e4d51755678c50b28d2324654e9f98c461a24721032c1c2788b7fa2e5f46cc46b8b19087522e791261e51ab19889ec5d6735046a7e625260e13e810b97f9d41d53642d3d2174328a0e8d91ca5ead9))
(br 131
(br 133
(k 7 5 10 0x96c949c93994bbc8c91143682184c917b37969250bd8cc344369a5ecde72ed07ab3e528c88b1062d9852776bc4294c578c844f85b20c9b82da0eaa53272d72664a4a3c4663198689fcc492d044aa7e4fe73297a91951c92d344ed07111069da345d6333f21a4fc9c588329467e598b34982f90d9299c5b4f8f545ce5dad9)
(k 8 5 12 0x5ebbc8784fa9d8a43c87ce5ea4344fb15b311083318abd0c87a9ce221ea777bb429cd98881c4a09d6468329a28a7591a9dda28a29cbd328837a9b3111de234d73252659c24a1e64bbd0611a5048da29d50f53bb6766b08d3bdea2c4aba0515091a35ea86b66524d48d454516464859e4dc48e734543e76f518a86b66221eaa91ea1d5de0ea1765b335491522b318c9240eab3549291951a1d446cc632d9125388d94686cbc43793b456af41548710d9a9c4e32d71b23a878aa65d99892d14f59182894199a6aa99dce496945919352b3195e8ef1435948c408fb139481f65313292f51424a62759bd86ca346cac43a92aa99dc3dda8b))
(br 114
(br 69
(k 7 5 11 0x3591943e528d166939de09a8d6c992b11ea1ac919928c9bc466261798817cb215b32a34a3311232ccad9451af513e499982c85f464b1248a1994a21445b311f5b21741f5922ea7c3d4be1eb230cf3128a361ea9)
(k 8 5 12 0x1df4d1677d2632524a20cc62058ad914a319de29d8b032ae6794a4649aa953e1f4f5232a5388678cf24b4d98a7d8b3318a3254a33dde0b271314cf2991718a4c4dea719232716a5a189c8f264bbccf0c537a9c556724499256ce29aa96af3b11f0ba46b643892546ccc63a69251122a662c90a798a045390f59a349187fa0ca79992387a965224b152248fa32a5077a324943d4b438b8a51fc325de24b333651a1fcc74d11929d03528a717ad82535577cc42350725125578fc57a24504fe253557791550523a188308d53d0c4a6aa87bbc4a6ae52d0f46887bbd93351fa96766b0792e898c5c530fe974085919c315b29726618e52b34682e97d412343b6531908306324aa6824691721f598cd0c2670f2b9293199d4a9b))
(br 108
(k 7 5 12 0x13323f0f1668fa7c8496615c8ccce1f250518587d24b1926d0b338aeccd25a184b8952a74798aeb199c892d0c496630b4f8b6c64486b32587bb44666622e1642ca3c66620b28d1434d8b385c642c4859665d8c85946ce418ccf23617554196d12e8d12f192cd3f0d11a2ccc60aa2cc657a235064255746484a63351095ec961e4c484a1b0b1094588d9d9091133185cd53ec5)
(k 8 5 12 0x1668198a9b0f5909211131362867bd6668b0f5998671eb331eb55091b3deb5b4588b51c3d4cf234da0cc928a28f374f8a5878898c981d5c22f7d32819cb69f5ea2440eae25a655eb3d8a40e2a24729246cf05d3c91a0be8d9c9452f70b48eaa831162da7c9d9179193b4544689ca34cb23289092bc7f2128d26d4b0f7abbc146161e44da167f33885cb57b12996ccc529418ac868642c2ce16ad886a6e52112ef1169b9d88b67d0c858ef24239d37231362f49b2eccc1fe8e1f9335ec2cbe224869eaa94599e721748cacd390712264e8c8cf54a2c338a91395998e9a49d7a272bd90c2d3e50c6b07aaa4ce0a992b3e868b24a49492af4ce9b28626e3e494bd7789b7ac8ca78454ce9b5ec2c54937298a533c45c8e86149aec563e08ba1c8ca577cee1eed)))))
(br 118
(k 8 5 14 0x17ad90675eccc3d4d991a0c3656126a4687341d1646a724a4fdae4b8d709f43419250816b9b4369274352875129419654e11aa713943d4f3535cec3d50615283929113c4a697a671024496c5c92588896cedea8317a3be72465e29399875102495ea3a93c9c9666527e931275e8bd3392d3c49e9f6cc2c515263d4d912a33c85af45d47deb390bd2cc8d1393799646195de554aaa3e6593d16222aed74ec235b22ae51a29e34906cae51fa289caf4419a99428a545c8a96c9412a672f59486bc9cef21632b64998469ae4613599af61617275157a0b5e773917236bc64a2269f2548f9944a895194c74d0813e846cd61e2826f6bcec2e51a4a89cd0ca97aca4ac92724f1f0aa6b4f8d917449d0b25a4c4a6266f6b93587af65a4a493272bd42c2f4bb27075126cf1e2bd99d64495b24d44a5e3256b8a3b64bd87c4e328b)
(k 8 5 11 0x1641132d9d9ac4990f42c379ae5af912a122959c88589f9da8b1111b48a8af993840d171106bcee5a88c9c88c2e4ad914a7c90b9abc405940cec888f93589185a9c4b6164ece62f4b69f22dde139b489622c799b9e2f92d24f89f448bd1ec444090114e6f2344fa72bd27e4693f5e97e232d6cb142c4d9458bd0a59ccd458ada2c5de6ba2e524d52502da7e5a2f49a92b339cca42a44fa5652d91522f672a094196854a7c54a2e52d78593904e54f459d9ad0b1454ed1aaea2e22f5))))))))
(br 100
(br 119
(br 126
(br 145
(br 61
(k 8 5 11 0x29cc783cb41cca68c8990879cd4c99c66b6af23231d16466b61521d55a62a1ca7a5c7c05b9a9f56216c0c50b1104f29c7d5a4b4c52c3355089ac8413cb7391352dd6d5e07e9ad6c1d6b2d51554f130aa298a77689115ac7458279f48f8812a97c1455a4885f1cede8731c47ede998e647d112aa9eb73b0af5e53ba194352e3e10a7d076a123e50ab49d89ad6c9eaf142a78983e94f4303b5090f2155e53c4df21421cd3f56a1c39a9c5895e7d143b891a5ae76558896b0a79cd363345)
(k 8 5 14 0x12744488ae449e3217c97945939625588818a5f112e65b6d2443e6da17d729f25a5092d8089921e22a727244488a168a2645129927498a705694ede870874e58a29daaa286d1729f0ad6290a8729a4299420d4536a9e2327a188540493cd42bcb0a1eb6245033983cec194a920e328f941d0eaf2762cf132772114546c44da21c6ace4c57ca9eb66b1077c839cecadd941d4a253111a1d16da0a67d1423a90b6d5487d073514852893528b1132ab53e2770706b83a8443a8a21df311539114042d832944d74357b6c19dca17d0a50c2b64313b086514288ac43e82f99572852322e31344519b6ab68a2e433945978673297c2c8d53e87d42885329453e4443e9aa3a8e5354c3390ce2fa143090a057390be855c9958e8b))
(k 8 5 12 0x2772d0a790c4c49cbc5391f0db53c9e8a22c29e4edb3f93b97c44267192733b7682dc8414cdf272432f6dc1c48a4e9a8c518b1f20efe194b94f94b4d4d62b53d1625ad0aa5c9c9ca4e58cd51621c58a0c4394e9c885a59ac43e6a1f4472327f5889303099d0e855ca2e6610e99c3c53909a9854d5b11a5c9db649c49e7a59672c52868f94b93cd42865a56e7293845e5a4e61f4525a43e6a27b0f8fa454ed51718789322d2725b5724f0727849c7f3528ab932a1676f90a14fe1e4465e4852f09aa1e1e83a9aed14b09ea16a7098f94f297458cbe66648496a9690cd42973d2669cab7358fbe41beb628a858c88f9f429ab496a0c2644d6d649a6a9e971189825b0f9c88590bb421439a9e862167a4e44250a5243e95a8b9cc3c9e8c74f5174b8fbe48f8854180d67fb5c7d2fa58a2d849abe49ea7f2d87c46767b))
(br 106
(br 136
(br 61
(k 7 5 11 0x36cadc4c89c7c6d839a9d133122644c31e47450af2b98ed62bd2328a98aa66f6d81b54b132ee14e8991d14aecc6972907d52e1e52c9fc7e8a4d487c7e6220ca2853143775acb74b8994b4de06870be449262941855a8b63807d4297e8f3720c9195a144fa51506555784d0fc12aa2c8e9639ddd4e1074b06b2a96ba28a2abcfa98c3c509065682ecb45554cdd0f3b)
(k 8 5 12 0x1f2930b222e1e1f5f283896cec9dc1eae9f20e36c33a5af92770727a1c4ec8713f23b684f90f072160fe4399d165f18e1ac359250e6d98aa420c1fcfadb1aca24ecbe1ac3e5079da0eae20e7d4c46d9b41b45f9b87d1ae473b498f941c5ae766d93d0eaf0e61f543418819f441ced2621e27e969d9f454889aa69683041d2e5a9487f9ddb44192f53c41ced264f358c740c214922c91255c289fcfb291063e91221462835cbd07574f98f3b45a94295120df31262633f93b2774b4186f1394486f36d2c3f8de631422244c49a6da5a0db610e6d036cb512550877c88321cda2ad143394b9392d0cc9f312d89da950726a42cde13c83984b72d1071527f9dc3c4ee8b2312f9192f1fc1f8c28d52d2cd60ce296534b21e56e0e3e5074f883a1c52cfe918a572974d73b0fe2632937c2ce6a7))
(br 124
(k 7 5 10 0xa74c44f89f1eed252e4e09291d6c57d2e631312398c5c1fd57578a715f17a6824d5e2be1f239abc487842c4d17ab93d44cf648d1727b0b2770f538a72771f42c54cf61263d986daa6c4e6b392464c457d4d576d8988854c4d75715a538db439d84debb3b048da44d4d76d4c6772383853985372b250e773d037a9e873148e1642c2869667042cc6768581f942af23ea735d5e2f2d)
(br 128
(k 6 5 11 0x45ca18f73d093c5c83a470f57cd4919354f4f648c206612067d9489ad66467b5783fabc839554e2bd7d07f57a3e4bc7d81d343f9273d52c844dca5ca63e4486b20c7b24c1172f90c0d4b45)
(br 120
(k 8 5 12 0x42e7a830a21fcfaa50da1f54a42e0e27d0b89a4c06b43ca76b9186b1cc6d853b96167f5290b8388790f9ac8cf6af15e3d93b97c0c988f60f68ba693b8386d296160b3310fa42cfea5428879f4831ac9897c3f885418859fcfaa50a70709dcc54da587d8386b2260f6767d879ed5e0feaf2243aa9615f99a971345d36072915a22ca5d349893114f5b35c5c4f94e29c53a4456c853323898a527b3b14b310a5a1abc4486d26289b3a9e1642c57a165f20616d3e2152757cee0f2d)
(k 7 5 12 0x9f47c1fe7a24f4589a4c1fd0a830b626a6b1ee4687839adf4348e162474542d06af0879ad4a43cf643e3ea729628b31067a58a752cd62b5172328a29caf2b69a29b4591895969ee261173328ab08a706b579ee3f238785090f358a72ab5996cee0e2625f02c8a67d5786b43c57c2d4e6d057a164615313145b0947a1c8e1e15f23819ee42ed)))))
(br 114
(k 8 5 13 0x9f07d528b963a4d0310e578b643cb14585f0fa2bd8e659191204faa86bab88b8786b3f9f44fe1645a4227f0b3fa0d4a0be1ad2105b9a9f512af10b44a9c14e41d0c398fe7d9a91921f352247f106a73588345a953252c22e6228b4baacbc578579b4ad9fe624be8b37024a9ca594853d5e629a92910e2be8f31a2898a7f458cc4c9888358931263292958e1f463a255f2325e8f863d36625793154854c7c22686a514f31878a912a52b1c31c5d44abe460a74b14a41cd45288357d166e2bc4ddc210562952062a696a715e83aa8ba889a294520d4a52d37145a3c3e6aaf3ececf711)
(br 118
(k 7 5 10 0x113272650af31e73192865964eb496953c844584fa2ca2a4c94ae6d64865e5f27622e3e85be4484a2c7e464842bca62bcc31f9d93b0a3cee4721a1945486060af9ac86267b04a9ec35a167610a919ecacc2e3215e246af35c641f498a16330b0b0cd6462043ea467b087246af9aa16533b9c831ce4ae90f9c9549ba475b13b2aa9c4393153a5421d273e9311232788343cf67d57a165b07)
(k 8 5 13 0x8fcb4384878492f25a0854e627354be12e13d94d2872d07b9ac06462148ba86790a9a4f3b21287a1e73357cab49790953884a1d0a21c21e4685a149b899cee467b578852762c33591c042d94e2167611a5f10a21cf73b91bc65b0721614aa74c89bc244290e2172139c1d5a10b434ec909216dcdca2830a9e5f4b3d8e114e87212f90a739c8c4de42990c2a2842d5ef984a149da5e29c84c7e9625f3b9ba467b9e88b0c21bca27d0fe4586d85ba59450e6d112157a69f6029924683857c4d07ab81455a872bc9e850da4482d9f46d06d1fe12a943837852cee126d0412d89250821e7e5b9d9854e2470320737579ee5b11)))))
(br 131
(br 109
(br 126
(k 7 5 11 0x13b50456cb4de8725c08725e6a4d3e88713b43890a1cfa45457d0f42cd49ad756d242b5270112e6b858a5e5e1aa56a1cde0e68510aad4fa0c4ee4e49d3e4ee5e1099a8a39391b2366ac9ca66f0f69d92370cbd42a7)
(br 138
(k 8 5 12 0x959aa1c5688521d721468105351a1d4e6f2aa1346ba4cce8326210ac58489314f29127350d60a337c0d4f3f0f24192642a7c5c81ed325b53c7dc37d2aa4dc56a4c35906851529a9c33f3784b95525dc30397870a9c1c2a7908a748cd63e75088d5d5225dc20e12da0c384b69797828ebe878f88daa47096c0854196dc2790e15c8e1419cc0d52b50e40cb4e12d9ad3e2e45b10631602ad12a21c4d53a8cdf3b23e09535a7c628d7255528725e770f)
(k 8 5 12 0x43c53ce452be443e430114e1ee2243c9f42c241327d1aca7a7853c4453ab44f8dea39d84d50e6b26a9511143818d1aa13da9e132d0ad10ea7938939be164bc16e3f358090f2b694c844183992f3b988832629aa1d5a21c9886d9d96d4f2d8884392e9524283039a7d06a51352f72d2688d4d491a772d2da9e12d512e9b86f21c24ccea55c89710e6f15a90a7d0609aa64aa83106859d47b05b4b93b4193c4ecd6486229f27612284a8d423a850cb54d1117ca1c25a8751ced8a235090eb2f24456d0ea39a9bc35844d0cf607e48cd4358f6534bebe23462ab423487628872466aa337c7d4f0d)))
(br 112
(br 138
(k 8 5 13 0x31e730310f4fd4e4bc53cfc88d6e067b083578978faba2bcb9262a381939a38af04aa16635d40e524c51f0a19b88541abe6b1b0995789531d2605f51b1c9f11241abd0a51c4093e6f13e0be9ba8d5e85131a18bdcc66ec7ae84297c518d6c726e204519bd42a79fc2c638d74f8859125f2a663a0c7ea1e6b5793f1fa63a4d722bcc715e10647f0b53106c718a1e63f015396c2f93e43c89579ad3221e1bd4241a5c404a986f28ca4b67e82a543358790f8f91f5ed8ea714e5061e9b85f418851aeba818a11ac1aea6834893511236d4ca9d5c35a458aaf3d8d71373d8a12bf3587a9c4c8f61ed42204879ed4e31d530a7a998f0f35abc448319ae792f90f35a7c2155e40c49ae4be2044896c2841cc5e4d4a9ed4e50c4a88550cc40639ca054f29359bd473b)
(k 8 5 11 0x3797d0a40a7c44c9e2846bada1c4251f04b984f711ad89bc2676a724612242c2676206360768dc648c84f91c241ac5fb3c84f6af1579192318e850a19a89ac3e467b9d8aba563611f53d5429d033520647e6b1b9c88511fa1abc2155e2bd8e6b03ad255e5950b0b23f1b8cbb42b64fd4f3b0cf272cf239c88f8af47ca647e5f390af85c8427e4999e7218ea725ead19e43553a82c30b5064e1733b8fce425f49506172112156856c842bcadd9e7290c8cbe42c49d5357c8c2be172141d550a25f3314e55e832323e898aba671f9192147c99c8cd75b10f4fea629ed21ec56d4761918af1476193cec3792e27cd7568af04babca625daf495084295a9f142af41c6e6afd))
(br 118
(br 157
(k 8 5 14 0x868af0936a904d61d48f821d4f0f358a74dcf6d512756a16b32915586857aa5559489324e46e1e2530f2f8854481edaa9141abe6af101f4c65f1222b4fa819a8b3848c9d0212f54a54a781d54254a740cd65224f0315e31d5a2454e75099a0ca740cd61b3906f519279493f054d85430f09cd1cc64e4612666b1e2352aabc898811554e2852aa39a841d64aa95b41abc49cc64d53f94a9daa262a1262950c6939f50b2d1315389125b395793118eaf4288315fa9a9daa25437a1ea7185878ecc2cb5462bc4096c42853d4d498f8a35798e4e142a7098b554e4c48541abc9c83590a6f518d549b1e1643c30b1c4e61a5526a20d8e18f032a9ad531511f8da1e25ed215410e85589f6c296854ccd270a7408b98fc5692355672a654d2315a08af2b4b918ea714e29d22292ad3ea0672fd)
(br 133
(k 6 5 12 0x3f4989223986d10a6341abc2241aaf99898d4e06fa484dd222448aa8e626f318d51156a9d67ea750851b1c2e58e754985489897d46c70fa9f42d7c17d0a4b54ef3)
(br 141
(k 8 5 12 0x1fac740c8f94e5dc8557cd448906429fa214ad9a9bc4d49cd655f470b9254de1729a9bd26284acb544aa152e0a997cfa854f935263850c2d741e63f3531cb49a9354c6a6a153d7c968b98f93728d5e12a2bdaaf903ea155e25e3e2545cc56af1912e1ab1f53896cdc48a9c429aa8357cd4c6042a5d5f1313524f2d57a0cb90919aa9dfa0249ed5e4a8591250a7d54d3427ec2a689f93933ac8b9ae83ea5c9394f49e26af2e6ce09f8ad4c54a5423526b90595786f13c354df5350a9eae093cd54e5ccb4b38a79ace63e17b31eb2a915e2aa6f53c9e0729)
(k 7 5 12 0x54d0442bc48188d2dc7c2a6271522610b390b6accb5e71915213f2d89c8c4b62625e3e26b0d4689ac351554896c4d237e889d3429e720faacb1e5af38c9332673515f472072f14705f2330f31cd626819351358ad272a8712d898af48c969f55244d23246a77e896abd238cd34878aca866a21e7d4b98e13f54a1d5a25a81d654e4b53309e0fa8531c6463897a98a11f4c2a957ca6d67b))))
(k 8 5 13 0x2029a97c4b4de87089106975288725c6f8185b1032fa8c972e63f0d09153a3e93a160973dc7e024bc9f835a3442cfe427b18a548834b94f3b84b544385687342a7c43bce5a0a393be61a8a841a5c4d49320c2f9072d8d87d1266b9da7c4393b13e8d13e8541aa420662a4f3b438c524d3ead21627ec54c51a18df2a70f9538a50d63dc8d2f5484fc858a4ec9dc9c43ea72f2630b8a8554c70b0c548dfd279695b24e54d3149e522641f52327adc6c94c2c87a4656c93a44359015d4a70f3e891d6cada45073b9aabdaaf1))))
(br 107
(br 126
(k 8 5 11 0x9c91b3b434384c246452de713569ec1866a8cbe47086f5ca5c6a8db4b8e18a91926a769f25162b1356853626485c3155ca4c8d897266f97985f25a2066a0a2e187827c9df20d628d25458aab43cd0f454ff4bae626852429c8ff458459bdf221c48cfc43a2c9cb862a1f43ac6c8da9d2e48479cb470a9cf610a3ad4d1b24ea7bce32a1242969532a67b0f61468bafd6e6a172f91729799829d2f218d89721ef914e518f62e51739484908b9aa88b55450d4f4509351ae693159d88522a4b52f1b0a74b8a73dcd42aa854b8b98a90f03fc558ea73dcedc24fca99272e516f914253813cbe855ca5de71f)
(br 106
(k 8 5 16 0x3149688978c3c458ad12adb4992708b93bcca6c8e5b0903aa0d262a52f4a63620cc52527f3b67715010a8b37bce5a2872d1d43fbcdf222a9304865e4f50a9ddb0b1399883dcfc8584854a4c4494e0857fc858a07f927312f94b211266d54d3420d521b5271514d4596715a8b9493b15211a5f45bce7e2a4234b66f15216cd7234fcb5e2055cdf1545c2c4a89f93d42a722a12a5f4286d49aa5db1307b9f88daf89f06b4fcb6262a489cec9a9531b9087f2a45488d97cfead8a86f0db9a86dc3e5a2442769153b6e2a7f21e43e6a2962ac57c87fa5450d319686f152939b69a246c507f12a751ed0c94c9cb6a784c7c236121ee8a246619a93b1fe2a11a830db9a87f8a86b14e7b1273f9f6431f127a28629f6428ac0d4b01)
(br 138
(k 8 5 14 0x1192a427cfef118e3f9191d572e125a5363e18e8556c87b6e4631442a02e19d845cec26b1fafa1e06d43a9d8adb0933c86d6386121d0a21ca7c0c205033da854ee19c897a76c53844fc8e36a324e173191fe862424dc8da6f358c827ebf1f9c8a942d3b0a327ca743a49542fcc50a2a4a328a42e628b508484df0b2a450e3e9fa167f498c51fc195168d8ed98a149d8da3fa4de20b651d0cb93c48590e5388b116c5818b949c35b6ad)
(br 134
(k 8 5 11 0x62cc41f4819abe48c8f9629ec4d676053cfd1a2e5273b768a514a62be5356da8c3d8db4992d054a17319ba4d5a14e93cec9694e408f6db51cbc2b5b6273352322327b51bb63e266071b0899ed5a09f0b26ac52b616997a2d064d62739528a926a9712f3f18a25c62c4cad16b8cae5165b8f9191129f8b626e0d6a798c668a6510e42c8fcfcda14e4de9b193d8a74b9d4468fe1527d4b88911a4fcb99c96d16119a59ad4ea50892f9373f95a17c6f2025b4591b23e6f0e628cf73753b1606f3)
(k 8 5 12 0x85a849da1e7fbc487844d0f39569454fd1f42d1979be436e5e3855a23244ed2a179c24918f648c7b849097c95212f0f1e6f90ad70845cbd130def9296899ede70950887be4515e7018fcd427f133d8972067b53847db7391399aa46ad0c249d0b98bce1209f56c4c8d82d87b2b48545cfe26f3788a6c8ca512381a649b81f4a34d2654af380cb4919f20f6e18988ca26875089f3e43a93332cc43d953134982c6431312b2d13f2565a4c444d2ea990a85e61847cc642b66a0f29f939e3135184855b0b12187c7c968309ec9b9412a952f329a54c6e431305f237132373790898c2d359c9214b54242c91a6b3912d89bcc2af13a6c6cfa25d1b41c650aed)))))
(br 83
(br 143
(br 61
(br 126
(k 6 5 7 0x25c4bd9c54a8a2abb44bb9414d2e3f897b394b45457854a666b236396b0a9b0cec3f87f32e3c9dd6e7ee1)
(br 112
(k 7 5 10 0x1033943288197e5b150fe0ff014092344ca2a430376ab4908de3b52e1db0f40676f30973085d0be619e8b5cfc9987f25e6f5b057d54ca4be341fc9255537ad84fca25b4ce964fc299534b297379dd35ca18b3b0c59dcf425d8a0fe63d2ca190fb596cba231552e9b654cdba6d6e2b11)
(k 8 5 14 0x16c4b9fca3ada1209932d368a3cc59e8b1162a2a631198a93b21b435693388cfc4be8a2966a4d5f24bd118492f075a2a641d4f99c87546d0c59e9a213397cb14519534468a29673358681568b0118a515093fc449a84bebec584a62a3062c4612f9132758ab6c90856cee2a27f55ac9294549c856cee2a55a29134542b69218cad579566a081a992351abe32ed111a19414458a12f118c919062c6606f3232316de53553119882be2335464359e62650f0b663cee234352b948084d84899c25523b49f90f4247b391ca972762b5da1097ca829691db71528a8793976a024ecdb88a128d22253529ac92384aa686184289bc1f315269fc849119c88730911212f98a96c80bcd8a4e4610f31e6c51214b8b65798cc2a520279897454ad769566ad5)))
(br 109
(k 8 5 11 0x52c047f9350f2c5a287f70c549da6a05b2066b979fd4a2761b4ea7f13b1d4ff1b8ac343846b409571f23162b4321a6b0c58a9317c94d0ead09ccb5013687f212877c8739fc62be61a49c2c8dac524e21d8a6f04d36945426864ec9dc24f9af9ce7f8aa8c13f43cdcda4c43f861b0d15120fea5486024452d7c92707f93cfc3f8a19fe5af927628ca53e6bf7d24609a8d1bc11a6b529febf2f84828c9a8109137a24908c50de63a58514dac507529c9cb62766d26a6f51a1c518269b4f93782ea94892d893be65a28c6b27a3e49a6f0593a82e9ad4a4496ebe25a4c4b3090b345a59fe2ad5)
(br 141
(k 7 5 12 0x96be4fd0973c824e6d25cdcfe378549fc4ce7a0da174fe4b52b5437a8c9a4649928e061d4104fe3c944a3098922484b28d3788aa44ea22444a94913fb54b6e504f96c3f5aa45503519b47c95a518d53f46abe52244abcde0d55794c49daa1bca3319552b4ea4b1552968ae15aa5b3f890bf49092b534bbb40fe5b5690d4541128a98cfe5b4c88c8ff15518369daa30fead07f568a521a974c96ecee7)
(br 53
(k 8 5 12 0x7cc34454fe10ea97692170ab44bdc22348ca2ae772a647c9238a88105f9ca35da22ae772a8c768f337a4622aedaf8529f31344440a47159ab548a8ed7c8e191bf476887bb5aa22aed548a51ca3b5f21aaa546ce4a91462950f6a9520fed52b440b1ddb15a18235daa33cc76840c3daa3fbe46aa966a10f56bb497c55c24f497946ed48c4e451c55da43dca6d0b94e5daf97ecec2062acbe2a50c97c55ce3f48c9c315295ca087549193f4beed28a4bcbee1569153f4a185b36bb5ab4b)
(k 7 5 10 0x12efd03f3c8973ac54436864565ee71273f50e3a870c54f2e518a0ea3f97dc22327ea4e871fddaad113468977e8b591a7ec4ddad50a5a187f7095b4548a90d46b942027f8ab865e1437c9fc50cfeed3855a0c6ed0c58ab944fe72455ca49dda6d09a6f519432aa8ac9c8a9d414b43888a52462a7f21ea1a4e44d4349cea50c2b4eb153fbb5aa28c6aa5c14739878910a39fa1c6a9fe2aed0fe4bb85fb3b)))))
(br 134
(br 115
(k 8 5 13 0x9792181903899549b921a690f452264fcd625b4b3d94522edba1850d5bbd96c8aa066b2765493bad91718adba1d84a183ab6cf656d4335d2e5e991192d8fe0f1438fef9a19430fe4d49ace68a56e13159786528a36e721fd3b9f954328c240c24f6ad0f99c9176d83d9bc9d897994f7094682667e7b8c87b22edb01ed5f131b7179ccee6aa308bab67f0836291725f5b3fa642965af93583e61e6329e2335b9ba5f033dbcc4bd063987cd6cfe22a1d4b67f09aa33458aa0d5a4546da5c3a8751123ad0cfe5b1128a8973a84f14a7597a0c45e86734c840abc36d02469bc3e6861152cbe6b67f518234a19fccaa30a3ad935147458a954466066da94f71b)
(br 109
(k 8 5 15 0x4d5294ec1be36f92760df1b4fdbc1fe2b2f12e24e7c9bd46a108aa964b9d65e46c4862b419d8811b49a9ae5a21d5a4544ecfe895183a9552d2524266b330ea25dfb2f3dabc5c8b97c94b12d62c9e6208362cc415f674c8f6554bc444392f2bf3b0fe36cb426a633fc468623632c45061353f906a535837b144090ef95687f0fe206c537cc54659494cb496c446b25a314992626f88c6c4c4de9a9422bd033acbcf74f12e0817ca2a1f3273287b1465e6f5184395493a97035689387b28e2a6f1333da5c4ba85fa4bd5518a97889aa903969bc629454492f3dd2c0c67f20d321552f3da5e235b053978535787b20d5a25c629ee2221c8dc0ca2c4443ab457a8cb231442d5ead08d122c5988c57c90b1033b8aa8cde21c569bc969eca112dadc466b37)
(k 8 5 10 0xc70a9a0a173b27645616a312efd0a09ac42ca73797891518ff06d28e3646e974f10b8d8a58ccdde70324e5193b1069724e8923250e5e7b1f82fa34a18899986b33d3c46cde11b1b9ba8c21c43cdd8a196324648913b99aa4ba7b9881fa34819fc9da164ce325d0fe0e6174ff3744a6430897cecba8c9ed4b1105f21cb2515022870b08131c6c438874884c4c66b40ced464d440931456771b242f350840c2d2725e4ecaac9cdea313185bce06ed)))
(br 140
(br 61
(k 8 5 12 0x28484abc8891157cd4898af236221fde62135b3ce5f2d098abe6644647450c248d5e5086f4bca6840946b6f3968af0c3119acdc40c2be473524697d6d471527a28ae114570d6e2240d1b79889cb52111170d151b9a90344c0c6a151a5f5b14b1b8ab9c236a3738919ad5e1e65d3f542ed226226a322a62c6cadbcdce46cf3819130ba97d6c978ad92f8dd74ba0ba4a9250f54cc410fa99adc226ae1207456295b89cfe22e5)
(k 8 5 12 0x12f1157095328ddb230a33f62628c72c0c37bce6211597b84579fa51bb6465f22a76be43188ba6698a5ee579a945158a10e5f56911314fd728630b2ad768991db2328a8a9ca51440bb55a395fa514ed21e81b95e65f063a1e8d40de6a535d2c2065a18e40c579fc5f9ca8e2a08163a8cf376881a8c4d62209157d0d32a572c2c28e2a2730b1464bca545532e710f11aa39890f2654b1172839a8c3a902ab89120546af2264e51556b9c4b837975467ea85db1b))
(br 128
(k 8 5 14 0x14d70cbc4bdc33b44c4ec36e0663cddc206f9d86d9bc12b3b37c466ee151d543f8ff147418883fcec90890a64fe292772d578992bc9696d9a93b93c45c34303d837d349970c0c4de9a54d374cb9e5e8d8a5cdc918a0d166edb24ea6b862248c30a8c5149bc555ae70db2c849e97773e4c21ec3d994a0a6edb8ac466a4d5232462a9112da6440d5a799350d7032076b889ec918ad2d92f28ca1c8c236225b9d84692e610df131034c90388c5497c8cf6e1137132e79785b8d83da832f22a4fcdc3787b4bd3e22db96b1489a464ed2e4bd4d4542bd8f233d92325ca0c44919958a92eaf11b8883a964889ed2f4f6dbf48a897ced3712ea7bf4aa18a550c59bc5431636f9a2893840b16474b14a2058a14a7f93c6c3e50e21c8125dfa1ac52a2b433fb6d5ed5)
(br 61
(k 7 5 9 0x3847ebb4105fa3f5c2a129612e9570c444566e22aa10f98db9e1e3f4e705f72c444c5da4a5312a73788bcdfe4553125273c248a8610f488a95ca3f440a8c35955db355798c76931728f9444988536973188b958a25b3f26272c45c303)
(k 8 5 16 0x15af90a325e7225c35a1c4ba0e22e1146132c58d81bd428121c4397dc31503a96c8373839e2a9f8c51030b57ce54623635c85e646c46e8a670a998a36ff04fe8662d2cb68d8a535933112539a86b1fe36a7f433168a9926e4de06a388b9487840c9c8d3789f1531b5684ba632179bb49f835a7c9490b449bece2248489f37a34be255da1ac9885151a360bf35314d68118e0fe463b4da454f1528728fd45ab8f9294ed8da0c4c62ead86d3e47cc5cd68757887cd44561624f313e417c1bcb689b6c54c65ac469ac55e2a90c2c46927236631b27bb54249c20d4a20d133588b540d687768e524e4543593d5e51542ed36896bb4285db230ed508ed22b6b35a1c8d8798c5339ad1b50a04be23476c6c3162270a652efd))))))
(br 137
(br 53
(br 87
(k 8 5 11 0x46462b9448c9d9174386d3dce58a0f63b76ab43d88702ccf68a8504fb5896d36067b629310be918a952d3491912990c544a8c418870834d2473b628834cd527b72c443187d1e90343d521ec9dc0c9e87b29c8c54e2a2149e8f6b73122ea7cb58a2973142c54a8a837285197c4561e59d53419ec4a6da0da832aaa4988a331c2ddad510b15227d6e462669abe43e8aa7b10691aa428c6f9d9214d4c64fc55dafd)
(k 8 5 11 0x7b2b446485798c503f62c555a8b1197ca2a52a8c395fa6a81f5caf30aa8590b3eb5424dfa2327eb950ab91cead4587c9fb0f22a9f88a9159da161ee511a4550f8cb9c1be2ae151b1c3b5191dae179847e46e521476c55fa3b42e62a1731545bf4789234548aa731973b149f90a8186d329033db855a207150e5888ed7ecfd0f0569bc70bf62a1aaed0ed508a12899cbe8b11570b1d528718a768ad70852946e50ed468ad7096e3e38470ab42f9da47dc2fd152d54987d0a945e6a51a945694644b86229f))
(br 65
(k 8 5 13 0x50b843c53d57b14549ce2a4c57fb944b91a27d52154938a9249f55eed09714572b9dfe152e14fa642968a11b453d87b3fc3da943dabd8a708af266ff15e5915ec51124b91952cd44b87d52a645492e7f8435459d98d5e7b72c444ed168d8a2c54a98693509e03f279ee6aaf2761b5166f6283da1c88a7dc221caf10e579ec4f91522aa957c6ddaad1f218b1952a76162e5638ad0e13c55a5f18a2485493e7e7b438a90a976bfd2ef31e20619fbb5522a58e11a78a94446363caa53e505312773d06f45d8b2d0f60fa5146ca99ed8a530889f4f65494385b943943ea1cf61ed5285bb55ed50f6232579ec0c6852369d94e424e43fd6311a5857a7f118ca5c8c9fe1f4b94f90b1ed5f237289713e537085f1427b085508b93ea5c22cfa4ba7c859192063629f7b0c753246e53dabddafd)
(br 126
(k 7 5 10 0x15e28b494842a5454595e46d3f358fbb42428715a4d45b457688d9d445a140d50a3a9ec1ee46ad70a843d87b13542a2c908e124e6a9f7680aa6145a156225c4392e5309a93f2342b944382ca1d0aed5485b1419a82b4bc6ca99ec42c7b91b955e7d)
(br 81
(k 5 5 7 0x4dc50cd487043b155af103f8887b5292ae515a42d3e42c32850a16331b57bb40ed3da150ee1)
(br 61
(k 7 5 10 0xa1908e13ce1e44454ab52a8b1da4d54235447dcf21889115888b143230ed54870a849e1aaa9385170f13f0821ca2d8a22ced7096d5a8721e444a99aaed50843ea6ed396322844460611b76ab4a194c848d9330f5491139463042b9c633c8fd8aaf)
(k 8 5 12 0x11927dc208733b1456d0ee115e2c50ae5888709354c58aad11958a5de63851110ed5073a1d8a27dc3570f1628e14bbce765b015e7d0fa8572c453f0b0909311f632ed11576890bb5194aac4a54284b21b7b14a2dc0c894c8354faaf18a3855a19d1554a142a5da2bcca31e2a0f2af6a98c4b8a53862239470ab4394faa54292c2154a3b43b50ae15696d3e15a39ced3684ac850aa92344295ae149c6c12a97769ca455520fae55282a52a628899ab96224c88c90eed394859ce314853ea95e6216629bc7d04946cdea96a87d21c62942f3046cdf155490f22b452724b5578a9bd8ae70fa8591b54bb422331b283f1be9a1bd199e9239a88776b855a8b))))))
(br 143
(br 126
(k 6 5 9 0x879ec9d97ce5076abcf61ec3da165aa918e0a9a99458ad6c2475b3db855ea10f68a854c56b61fc3f9ec3d87b57c8dc2ad022e8b233283f9b4858a94510e21c939d89da4d4715768a5a1c8cc8dcab9)
(k 8 5 13 0xf6ad0fea30b9439393fbcc22480a94a1ae53256b6c91a7618eb61239cc6572233234ec242e181cbc48d5270d6c81919989232430370a54466463868ab9568a30a940d2a185035ca1de6ed0e1448e14657240c1b57245e0739518519fc22dc254a1de62767097c3f95e39ce11524d15349b09f43850e9588b942be0228b013951910e96b85720995c952db1ce508a57ccd40fe855c90f2843fa2caf2eb862246449952979314a9195cbb4db5684fc8c5c8b9768ed39c769ce7f9aced4715115768a1469094b51522b492129522b012348a942566924aaa6861f30f2b6153313e5b7111b610e579ee422b4f3aec040a3af831a8d23a4cedda4c45b6dc566ad5))
(k 8 5 11 0x2943146295b278dc544f91b246ad0998ee227b5789f31cb910b98a662ae122a738263659cc2c2be6250c555a12ea179bb455ce78d8a51fcaf858a542c9895ec515f4588b944c9113fc876d8e1aa854c44b2454f30f9459458aab4568a52b62a15b1512e7b96c4427d5aaf62830c443fa22a523646cfeaf6ac0429a54abd1b12131e5f3b729b614a6dc441531b3f88daa58ee74c90b2163dabc43a847c88b31e2a3dcec29a62c565e31c62be44668b158db9c6290e24d3edb568a531425ceaa11161451535f3fa94f98db9de70d)))))))
(br 120
(br 106
(br 119
(br 135
(k 8 5 13 0x202265ea2b301a1c8c2f44f696f591ce44e46dcf6465653d85c84112f5b482be96f59c89f0358f75fa5a9caf4c8db8bc94529b61f4a589891d6452a4685a0d5e5657a44d3711a35d232550ca445d4e28db64a443db4859593d917aba9d42294f91f2db20e50e4291d655e4a450a4491d657a17a494af22e972342deb3525236c6d894c2d83655088336c6dd5d5e0358a61acf6a711699a5c8c4e499538a98bc2deb311231163d932a59088907b9191aa99889187b216ab292bb3172857b6c2be6291d0c3f90e08398be523579ee7a1fc20e8342a7c50af4a187b98a0e4c5f2b883d90731106f93fabe6b3b)
(br 145
(br 81
(k 7 5 11 0x7d2999c3987922a7d2fabc4088d204cea70a61f53e2b42054ef52f4cedb0fa67a2c7c8be24450c0c5098b5b578af2f44c9357cc548b4f88d14281539ac454ce1ac8153a6c89850cd62a2d3159b8a52f8a1099ad97d5e22f132b496a2ad71eb01539ec728e54566a21489a8f2922abd7c86b33cf233c933d5030a18aaf4b26f)
(k 8 5 14 0xcf42c5e8bd489b63e4489ac4192d8aab4b69f12645506206b636c49c0c20ca5a1c56421e48594a9321652a0d22af15e5693125f339c8488f9279bc36836d2e864e51597890bd4ce836d842cc4a68ea4c8929c489a2e39a590135c448754ccbdb68322a1d6161d60e7302aaf4b24292d48891449bcb61ea9f1bc750757aa641d4514d5324f529284b28d22630672852628b901839071b8da810da1d481579429135a9c1ac750897a9bd4e204468de5e86f67dac9e17c3aa2aa717a6793e5e14993885288eb15089c951a3a890bd4bd37a9cce9b20e48896c4e2a265034548aa06e520e90aa59e8b132ad89a9c416d335b40e422069ca5b3b22e114811bd2c3c9ca1f6b645e973548848627390c57ac054e1042462a9b13627a942d8898aa9dae7b))
(br 139
(k 8 5 11 0x53ccc5190e4c4539468540c2c53a6c19d1257b6c4c50226701285b6075bab6d0e29440a1c3e87f538750a6285465943b6ee64713e0d6a507ac04fe7b539362f42455e5313e6b19e9b3c87ca1ca714e29c8e9150d2c80852e6aa713ea51f89a94a250995294f2107d5288d1f2a536d4e7f42856a1c30616409b6a75087ca943fcec394fe1f87f296870b121bd879252f9a59ed5e8322a1f29c8f64a113133d65a146af988578d64d8cf2ca448a9f428d5f31c7826582f514398c2c1ed5f3b9a8579f4c14549c94341cc5b65b)
(br 133
(k 8 5 11 0x15941c629133929a2bca5d352d9ccc4286d25265a284224a9438854cd1e63151033699e2bc7d288ad15a6f11a4c67a835481bd5a514e49120e67d64f20fa790ad3c91c1d54e0dae536d5a5b072a950a2b472a9526834cc842bc43cdd224edca304f54c5b60beaf0fa21c7c9fcb2ad4980d6a526b951a33c33e6a3a93533ce422aa343ab5421f2871f2508e4af06d5487aa62a93f907262f957a4c9f875978594bca93f87d2845a6974343b6c678af15e42d55caa54182ca449e86d5394a5690733c50a065948d540b27f56885284f553ce4528a5899131f50a2947d81b94df29)
(k 8 5 12 0xcf26ea506f52cbc13e8bb585684ccb5228b97848a8e8b4be060ad48a2ca4a53031061655a244836789116d3e49d0357cee4b0725a4b41e46f5694f49a18d72d74b096d0dae6f948d79a89307f1ae6fa1c9c52cc65f151ea5082855f4b3d90707d2da2c98a6c35cb641c9b419b435cb635d067b4984d97c4587f4293622c9f0ce3dd1e96835284e687251aea10833f9030f5a1915a3e1ed68b0bda7a6c4286ba9c9b22cda3d4a91eb474488b1426b3d94735c910daa952d2cde2f4a3d24a4d343d88513948af45ed1cde4f42c94d8a87b9e9f52650d4b290815788310e6f07b6ba84a5abd2220caf52c944da964ecba14741abe7a20452d06afa6cc5f313)))))
(br 137
(br 87
(k 8 5 13 0xc51da87c6c3f828672638581d5da8702896452c5eb67f2da9c0c67f1421be52a98d8e5147178597c3789293929e4ef913f2351862a7c51881212a5a1c5cb614a7f142a90811029f10b317c89f91b16761ca631432dc5e162632708729b144090e27e1e40494a7c0e2c54fbe4fe5113e0fe1e0fd2207ef9264b6a5a59ac16e463f838c254a1fc3f87152d2ca585f9ec6d521fc7fa2e3fd17a1d2c40a1213f2307152a4629687099d829be5230e2a1a96965b14a29a617cc6d8a295071cb7b0e552a871785a0c45d4e3fc5fca64f2764261f532462967692c5ce240c1bd5a7f2361fe8313142a84c70f5483ed3445cff4b1173fc2448c4097cf30101e9bc3cc24d691123bd85b21291a98f528e52e73538ba0d8a7b)
(br 63
(br 152
(k 7 5 10 0x15a8109179a724e54e892720d6a579a6479a1e2950628cfa20c6314928852944b69f4481ac89378c429506410ff8d98a5154853ab66b0b71b0be8ba6c54cecb28507b378be3e8874d91b1325f085aa4ea17d333f27d0693)
(k 8 5 13 0x224f328649de63162f3924e7ac242f51620d3e50445cedda146f907c9f5ae9318abd93c547a87da684ca44a68a9628a76bcfcf61fe992447d8a89b22e499177aa0c2154e3cc79d0c49c2d069952c8426e961ecb6424de4255226c6b1f2d7529470b24d84ddc423506a5a1bfdea20c41b044dbe44fd07430be1ecde41b5d2725054c95ae4fd398587b2455b112c510616cd609f9065544b1672a58b86f16d17063ac95222c35a06122049144d348b8d7b68891129b0d744a7cb6a50a52d8bd20c44a0420672a5628a514a856bcfde72d1ae358d79392d2b41f47b56a4c2074d8089b2ba7d729276ba94528ed13ea5a95128d17a548852889b214a3af5f227c912a54a214f510a7aa9c116d79689b819eaa54490309ef922cf66faf8831126f1da591467d09137af480828d0d06f5a78454d6a92f61f29))
(br 79
(k 7 5 11 0xa512998c6c264b62f6966b0d6525ae1adea89098cf4678d8f343d161adea1da831ae52c8526a914e26460a4cbd358a71472d0a935a4e6222c3ea4c539472d6bc9c79879a2d063e54e45c518a345c8dea1466b1461ad166f5e837a8c5286b4eca510a4194646144a58bc248a86b1c57af90de79a24b6c5)
(br 83
(k 8 5 11 0x3f1fe9b1ec3943f448a52241227585d5c666f0f58582ca35da870f61ed8a3e5364e4f528616670a11ca5b0f9409caa314251d3cde153291828aaf4f5878858f6a117a217395096dfe6314a4e4a10e55296e7e3d43da84496865b7fc5c3cd360bd4d9b69616794c04e52d92d14a4292d48ca4a0a937b8d8a53b4a123685922215da6fa78378f5358ce2f467aec8c37c6e1e2726f24b171cb0b2162f47117a6fa1a6e7e4f)
(k 8 5 12 0xf9304858da811462b6d6ed05ed3d363140f6a176aa50626c76890a06a14d92162ab42b4daa92fcfc508917c9531214da173f09e498aaed137035690b3cc5f1e6859b5526f1f24686f5493120582090d6542a976c3c116a187843c50d7d528b7f8a514a0db7b79845ced46c51253fc46dff211430f45aa4be266812a43e88111aed50c3d0e0a9a5c0c2da1c9687ca525593896bcd8a314895293d0be52bfd0f54a2cded7)))))
(br 131
(br 133
(k 7 5 9 0x3ea0c48845cdc7a8f546a0d52455271498abb55a870f9a49315265e2847a94283a78509552dcbc16c44a45427a9bcc62b4106a990d567ea707121c409ad2253490d1c76d55060e2a70e2832525ec97b3e421e52948d54c6af)
(br 157
(k 8 5 13 0x96a844f92356897369292636d87aa44f92e11acf10287458f614b2515a202711053f2312f032db144b8f315f012d89f21c8b1ec11a855487d578ee1f35048a1e8725d4225c4b8a125cf70f54824cb30107b1e4fa0c67b50a44268791f2c53e8e30f5794c21e972b4f60da5f25c42a030f4583ebe445a241858a1664ead2db5c2d8812361e4988488d2dcbc2da030f4385ea345ea450f0e22da715684d6bf5b224f96287118aad4096d3e143230929c64e6289f9196c7693580c3d5e6b19e4b55e468ed12e8d852c3e2b5321e4390f4fa355225c9f21e224d74fa341f427e52d738b3c1ae8727d1a10a25c8726d4c439ea8d87aa4b48e28091b40496a367148821eab290fa9f1559483ebb6d26387abe6a83)
(br 141
(k 8 5 11 0x18b3750c2c98b3118aac8af524d798d3443cde536d219ea9a4c94a18a10a94fb5d0a19ea119ed737cb45493140e4a4c4554f35996bb4938a1282c5928c598be4538d72469e578d7678293315394c5389729e9e2859f43468f52141bcf5a488353c845390620cb225c2c99e4f379b4a38af92c3d520ad0fa5393cde6d14e2c89f14c48e92a737a464f291311232d06f53837aa44b8b6534f87d1daaf41ca6aa10620e4233c7aca54a9f6b898a0c98a9c4c4c6a1252af2f45ebd61f35)
(k 8 5 12 0x4696c9197c6f18c9997a0de848c59aa3417b3597bd46b88497b3599890cbde72d2da7c24a9140e46af06f4885f33c92c3e6640ca184f4bc3c4c94327a06af9182866a28553594547c897798cf12f3599c945094e264495230357c8eb67b067a430315984cbd8a48c48deb0f5490f20284ccc17a99cbd8a3e8ee6a05b1e66f56a4456a4b3324b0f6b85b43c245e66f0b62b491378a187a1c5e92f25af318a2f64f332da7cd60da8313e6b12f94bd43b50625f297a87b50aa450ab4508d6bd0ad3785696cbd2f8a928506f307d978ad2a5062f45e906cf2e8f52f4d723bd8cf20c2a59ed70de15a5e96c5697a2f523234f9aeb68b))))
(br 107
(br 135
(k 7 5 10 0x46c9bcec9a8f96283992edb23621ce637a2d521ec48a6239a2c25ea998b6c3d9298d8876dd5e4aa1045aa41073154921a984f9aa66362a42a54b3b08b9898a4c66b1b9789daa427e8d3d89793d1b1ed32a711ba9a8e46f5)
(k 8 5 13 0x4ca9448eae4dcf392aa4a489eaa5422e267d264a26248e4a5c531a1aa4338fe399060e2a5a1817cfe972962968e839aa65ea27aa94b52915248d5a19f234a5421fc2a69a55e46ff4dc960614d44a9450c1843fceedb390e299528c553bd6031b09b9989b49851a166a33e5a27ca7809352d23a93794a9c94a8dea1f33306f56a4c679e61e66f14e7f7ccb5019392f48c97a46a70db24e67a6d5217c4dc8c6f56a4c4cc4ce5e9492c6d92925a6d5204bb6e5e9accc13e714687540a532353bd40934cdfe0a6973fa6d520fe5acdf270fe26c3d9fcb649cdef3152ff4a44da532356c0e4b090852a65e4b426d27259387f0a51b5523fa4c85a18790f29b0674da4c9fa850191891d25290a967a142a4ea0df2945a86361fc52a6c5495a1fd36930aa48a84678ed9b929a793f224c50daa997cc43cc067715))
(br 83
(k 8 5 13 0xa1a631525e91c248b840c9d1756840b14879313aaa487a5a4890f4ba629922a0de917c8f921e1fd4731ab9663643c84a1f432a4848a38bb1646af2926d89086b48bfe2e0de8bc6e2a0f648d3598d2c94c6e1ea1043c87cd6468a9568623691db430637592c81866ac522a2052343e6b4384859092c265e25e2f432962cc6c2433d0b2c50f6a48db979c6872357c049792f8792f10252a7e2e4bc50a03176d8629359cc244fd373791862a7d391049cd3c62c0441a2e18a9f9bc3e361d44492f98a9f1725e1d69f29031a25420aa8941929247313ace4099acc6d3798c3e16f5)
(k 8 5 12 0x975495f0f2764a437a9490cc494a85520a154da427d5ef962c5413f3b4984f81ece2c567ced5f090fe1c49952829676631fe91b1491cd55f0118a2af1b3fe1e2baa52db2911633e77238490f2d24a4b27f04d175161fd2f67a944a59e43d4aaf85bd43cdf22473909ef384898be49ba1d5a10e394ff1507b3a90f0907f58c94cc62a0b33f84cdd2625c4fca7dc55b1525e4b8a3678a333c97a7c5d424e4912aa296426f0aa871ca972427294a4250e13b84be484aa45285949d542951b79b14ff378190b08b92cfe10b2967a94296168dcdc2043fa25064a43fa8c4a6164fe12224cea59bce5ea4d5431155ed3c8aab4a18a281a5c1832f3788110279568932073722e1f60689529fe029b))))))
(br 131
(br 118
(br 154
(k 8 5 13 0x17b391022bd127b1195ebcc2470b9c859c65e613f1b6bd5c4192655d4208b6ba0c6e25c3e6b29f24641b3d6605b38acd7b330a7508b35e83ce6e4988dc9542cf2f420cc6af3d8a711b67a4cbd38a445e95b0bd9c93f1b2d89f17c48a9c5390f0b07dad8d64652753bccde1f4d791a8c5ea46085a48b35ed65160b31c43e97c389192a9192851a48a9eaf598dc3c2f8f32f54612f3f33c304fa1f4aca2d0b0f5482f90f2d25b27246e1e3c98506632520be41c6cc68505f87a8d5f3b)
(br 146
(k 8 5 10 0x27ca7166149899c5728b139428972395798c6c5292d1ae48a4d733b13e57846a142bd435b3d8a3ccc91a9aa394d9fc4d164e428eab4725b4d04b522b3a6be6371914929263a6855607418d841b3c8729279a072f17240e3741458831e652a5c79855aa8f32952f2f15a5c92e6b9bcb38852842e4ded745b3c2aabe772714a5793312f03143133d859ec34726729207418d8d733c378cf99a7e4fe26d92825054989c3d1633c5057222cde4a55a470a54b88d33eda7b2be76a9)
(br 138
(k 7 5 9 0x4b442a8e549ec215ae5fca4c3c5090b478c8a154a2c5ea1a50d5d26e568a14b547478c8a154c6c4c53eaa8da48842a7c4f8b9459bd470b10a09194a1d5a107553184195b4918256ae4a4abe1610a15ead2928594c3d533b)
(br 66
(k 7 5 10 0xa94652d08d9cc3454a3211a93a335986db414eb2565b296954548b243c879192f8d941c6d3b9490f224d9289f43886ca0d5254ca305154b6632224a70e253e14549f65a464536338b86a941b30b8695907191be65a3cd392bc4695a3e48d15e63ad9ec27d4629228df29f99a730b17a103396c8b32ca2e3365)
(k 8 5 12 0xd94b52906f9d8ad08b1168329e521aecf9d9be372727217a8b9389f1466f0a737c9e5b0b050a9c6ca5b470e227c8b51c2cde0e2d92f4a117a2f6da8b79c64998a742e721664e22c4def73b12e0e2d94190353c6e5225c858f68326693d6c37d244f871bd91b87922a78c9d441836d3516234bd16ca7858a71068792ea91b23cc5e9e6819cc64f629b1317589a24859aeb951827c8337a4f394c420ca7378839dca5821bd2702cd3e930df038d86bdb44997b559dca45392257467d5caba166f49c6435ca317a933789388d1edae979d8c2a3444d3f0b13e35ca3379e7192fcb4e2a5)))))
(br 119
(k 7 5 11 0x41a068b24b3b24a25abd9c8b6a953914ac545c8c244949294fced7a14641cb43792d4184094b334286f29e994fe73297a955232a125a4dd2fa7d3420542102ad29e9094685aaca62a46429ea38acdc7aa0c4298a26f295ed54a18a314e522058a48d7b399ac2c21f3b9184fa165a07b48982a13164af9)
(k 8 5 11 0x1295643d8be27c40a9cd6a515e17d3e27ce210e6f46427e4f3f79b145388707b3790ef3067ada7df32510a4b4488ea2e50b4d5e93124e43d8a1ee7633c316369f8594c27d8a2be4e969472464b5b7cc3450d2d4a51a2646f25f310b320d3f1be5b4127227e710a54196685051cb4fa6f4fca616f50a59a8a56287b09338cec598c152c56524a423292d35355288d0712d86d45a94dec50979994115228e6a9918a4bd1622e6aa59689aa64b908399aa6770d7989f8de8b036a2cde13e6f9dc9c4d4678cf93842a6b2d8ca2e664b467935172534f822ebe9137852ce4ab279dc3427ca3a766f48e4a3649aa4b3b52b15f2d7)))
(br 121
(br 146
(br 82
(k 7 5 10 0x279fc84a2429e5e29d1a29d36b91174d8a722e9b3fbe47ca761674313653cbe1335172289529686d81b5c04dcde334d8190f2274d21e0d67b48c642786b20cce1fd1229ce2f97384d89b3696c40a4e4fcf62ea0c1ed0244cda6f6cb144645492989ced0a2cd4712e4fcfe9486f27e7f08b41a5e8f136c88da6e7f26e1ae4ea715294ace06ed)
(br 89
(k 7 5 10 0xcf1fd351b29aa7c4f8d924e4a632e7a38a94a5fe9aa642447fa0941a3884b9e6a6281fd230372a343fa1a2265f26a56c2467a45ce21e916ca048c88d25331508489fc51e7e1234140c4db21fc1ed9e3fd2d3f08d4b8afc6d4b3fcde06ed)
(k 8 5 12 0x4a4378fef9142ed13e508ed6caa4459fe76ae4768da7c8ff0d92abb5520dee712ed95c88b15245d467f0fe45e96172d9458f915a7f27eeda7a1c9f358a127ac52fc4c5690339d0246840c4889145d3cde4dc4267f433fab5f233c6792e5525226f033dab48787fa5e06b976a6c8198a1b255768464f6ed1529f91981ca4968919d8a1a389143484c0d02284a6a272709b938918cc0cdef956854c34a0c0c25e7ed95cb5c7686bc0e1210973cd47f8d9898ff81bb41bdce408d940ddb4d44873d348b9ce4b2064d61a36497c0dda9b0827b4b87fd0472ca46ccd48686cd04ff27e2614f536372781bb6621430d2e4a7a377d03fc352253612810e786cd5f2a7)))
(br 134
(br 154
(k 7 5 10 0x13b10a29cb326e538b1cdd670f13726f0f59d2c5993367d3d7b19099529523e41fc7d4c8892654b1b01f34f99c654a5b96b5c1fe3619e5d28ca92da1bd4645d4f8789fcdcfea54d853e330f598489475b16353d370f07fa18a34b6b61cc9111a426b67fa5c5c3e54a295229bc6d4ee7)
(br 82
(k 8 5 12 0x9909990c4c1d93e44c90b5c9e26ee36d13626d2e6b9ec1fd661bd2f5383da8d3629c9b16642d4e147374dd6454d36624dc988919bd3632167372243d8de0fea99d889a6b5e43030a7243371373f9365ed0f53d3e32bd29e1234d5388d9475d9b8a7d34af89b9b8c589c6c46c8cd3d362b33753d4f2f9c8107378d8834fe760f68329c9dd0e5f5913ba1a274d90b9c4da3246532215131373bb888327e9b2260833fb3e6e8b1378c9325fac94f09b9bc6df206b33e7697aa421636244cf97c64a7be5af2d)
(k 7 5 11 0x12d31440d52e50908fea942859975ce2a4a70ba90acdca9913196862c6c538a751cb5cef90fe2f8466cb6b0919cb143f85d5ca15364b52110297598878e27b08da15f2424f66f22687a128153af40a972cdcfe0fe4e51ae55985197c4c4fe489d54e908464fea7097539d57a21e999d54214e17a978c964144fa89137678a733cf61f69a1fc2364365a0aa50aed)))
(br 137
(k 8 5 14 0xfe117374287f3dace32bd17b8c87f4eca106f53b6662f90793596614ed908b1a94f4313e1ecfeb3528d9166204ac9c438cfdb2bd1460d631902d9ac8890de3f9ec44b5e9a1ae5f38a958b2d0819888921729a68a6c8414787ace323fca5cee505ba98539674b5e86b25e4e284b2a16620a927f375985926eb32a853a5cb3a089b15a4d94662851b226e8554a941c54b5d0614a319988a99d9195ed36422849b9678c86b54d365215255282549f41e4cb6506a2250a17b4d146854583d93f38845d7dae7f0d7afa5e7629a8929ea6c646ca423667f0b2fa965aed)
(br 128
(k 6 5 11 0x71a68a6c653649d66a514a45cfe2c852e5f192861ee971722ec15392713e49cff1759cd46c884acd7a29e54a334d5284584d94626e9f2f05f4dd6d4a59c6452d6607153a94b373c5e6ac5)
(br 140
(br 118
(k 7 5 13 0x2943fa6c2d85f9bacc2145d458216368308541aa45292e0727145ae5ae0fa752e4bda953612e7113e8553b643585ee86a525d3605b2f86545cdd66bd16622c672e8ad1664ba150653a845687f4d92d5389f26c42a9d4a26e9f08d989312965fa79fd670b14aa78cf50828445bfd9f4353d362b54e2848528642a9f391ca4e6cb370fa25ca75097a14ea10a1994e242af6b2a7cd5670f)
(k 8 5 12 0x53cbea514af9284a68f93894342a6c4dd9e6cacc608a13d91b87852bfdb250ca1c5c53a9f0f19e8789714b437fb653652d0f09b87b9d673519e13e425592fcdd661095650ab35381ed0a7d4c5f203daccbe26c519b25f9bd3440840ace6e0bf3726e9a2cd0abd968e71b2b314a1cea69743d9f2854d93127ce759cdc39d6639c5d52a0c6c8f615959af459a62813e50aa79ab145653d1ed021362ca9d3794898cd54a1fc2e93552c3d6614a9b286b326a59d3dce267554a606e5))
(k 4 5 4 0x9abe4a6c6c52842a9e6aed))))))
(br 146
(br 76
(br 107
(k 7 5 10 0x23303237231de17248c7f48c6606122931b23662627c8b9dc9e1af91262a4534b2ad81845c3c11ab32c88521e2ea34a72aea38b3128a52ea0e6b1b7abfc49e0604b94e7f7cc9c3fa77358682ce8655d6328e979ac6deadb)
(br 89
(k 7 5 11 0x7aca440ce22c972234919490f13f1b1522a69f03a0bfca1a4e4994139443e874b2b6af3591314e8d2b63950b193d88cc54f51038c93393b3d16e7029c9df27ab647f81ee1e3cabc989ea97548e73d51a3fc90abc2aa2a7fa7e4edb13e8784dd69b1899ce5174888d98e635b6c95b057c062edb7a8af05387bd5cb35)
(k 8 5 12 0xb925e1fef50cf2ea966a21f6d3e54d0db7aaa4b343054c550f6dcc446c1fd4a857390f25a9f6dc34529437c9fe4a4f9519173e4811170f439030aa1cb4b3dab55e4a53e262ad2f8a90e58bd2c93927465723fd52971162e43668ea57c8a5a4e2e12c972a48da15fe7f21a9f41c4c418f573939528e71ca857f943366463fd239a88a94b3f14a7cc3439e1a569cb5b3d8f54d486a4ed901ed0252c4e86e7a59171227ab9c50dcea52632320650dce4c498a14f2ff1ea435b3358d856c5c9c92956cc4739173e64e3666b0d0a57c92d456021fee710e52cf6af56d0db6a71162bc57cec8b488af7a829651c8e2ef53592915ead022df2594995e9108541a9487872abc3f94a8394bd68643c3d69689c5662ef)))
(br 81
(br 82
(k 6 5 10 0x3148b96d5e910e745c3c37a7c6297c7c881a2c2be86db44bbc3887f21572d70fe40c45944a18de7f808cf3d49799e50e2ee78786796dae9b)
(k 8 5 13 0x57c24212a7379fc53c6489a323f92321e849eadb3799e9b19e1eb1542487ccc98c8db6ef07389b87bd5821826310f8dc5d4f35212214ef4d523202425123d652e720235e824e50986b6d4e8d1b2145723962a0d92e61a872627f81933878d90deb914242c550fa192720643cd994c6c57d358da475b10fb388aab5b74353831abc4a6061fd16ad07b14f31116b937849cc424e86a3ae4fe4655ee5141244c62e5170f112464be9f8989db6417cb99dc544fc4c4da2723045a45430f6bbb4102e73f93106a91578934f9192f9091fc4255e45cfead040c6d5e91538d915a870e72155a7f33d360429fd5b33286286ada687fa3c4d31226a188b26d5a917785091610b432dc4c4d90d6d8d92132d4f8851de4d96c67a8503332661fe262e62b3b07f13e3fc5676045a6cb46ca8f0d99a073709b8a8849c4c54fc8daef9))
(br 86
(br 118
(k 8 5 13 0x1130459bd26d71ca1bc526264f73a9c253130e753c6d822973f22cf63e44c5cb29599fc39c592585392c2e86b2bcaa729ec94acd2246c52dae22e26935cc64b48859489992caa05f3a9fd035caa453642142d71ce6b93328d35f244c73a367f60c9c998913785d1d4fe0ce85116757f8a12075724448bfc508b943c3e462143da1c738be8b22a87b6c5ca422e66f03978852448182c9fe262842f964833194a6c4bcfe548b697d364e449aa405f3a96d0e9b0ea5483ab06867f5c8af13739cde304fe9b2420ff157cb5e4f3b)
(br 124
(k 8 5 15 0x759ca9c50e269986b5c88b21c29c96591726f48c645791b2370d1ff4341967270833790ec514e29c466874f3788bd6d033682a9bd229b22e18a8318a8da769b9b89b1ac93c3438b16263fc536133f12717a19fc8690d29c599564e29c2ac55334db6c4587f28438823a2cfe933a850c4d0e4cc379572e4fe314b943455d02388ff4dc26668522609b84cce6e4553327eab89155ce313a5a4c52d8a1bc57ed67f07b3aa6e1249d2303a688a94b89d0c7fc64489334da843a8918cc0e521d449c4c48848cfc49a7e971910ec50f65a50e2448196cde1229999dfe9b9188b1fc44cfe9112222c7f0fe918ac9c8a87f44e86b99db5c284da133a3c9f021034b28655c936bd3445d1c15740926d7a694da3ccc3f89329b4393cee122d68bcec9da6c94a2a4ec8b899b4238d79e8d72a9ed22ef)
(k 5 5 7 0xef1ae729ec1fc8ab322e214a6b9537311428194373c244ed131825367f43738a909b6d92e6275)))
(br 96
(k 8 5 14 0xcf05cd2dae77be467936a51437c8a1b5e761d40eadb01c9d5733b7cb5d2629dce1d4358d76da2e26d9ea50832ce8e102528a5a5c4ca58b3a1a4daef9ab9fc3a8b939d4b0f0b99d89a893215728d042dc572a5035d733b3f93b4fbe5b70d21245d662133552bd45092e40d0d9c8a1139a787f9bcec738b339e8f151422cce73fc4d0644c4556623627571b68a82ccc56689a4d3e2cc59ce4a52860c6a794989d0d4e234b959b9c94a861eed)
(k 8 5 13 0x2e4172e786a949d8e71132757854c354aed14a5cbe4155da43ced5794a2345ca945487b4694aff13e2a95e4354aed1271c54a5cbe507130ea1d59e3e572434678fe1fcce33e6222e99dc61b3924698a1b0f52a6c3d5ce1e47ab662e314553d4a4cc4818597f9b741468f51032a4d920cc652234a110fa19418695455e5227db3317690f11726db3314354a18b232946294a9f7ca9c4a5524a4a91e416652f57f90d6d9291357ab65025c4b913e22e9f33e62d97c89f4cd0f13e8794d45d29419fc94b654a1528d29ecf19e46a949c93946929225cb3176acc55e1e1e43faa4c57f94d2832352887b6c4e4b2504a554bfe6a4eca6c64ab90fa5aa4528a553496939351474c5670d67b65dad7)))))
(br 141
(br 107
(k 8 5 12 0x10314ac5454266322962b2925a112a51463fcb66a0fe858a8a907f45687290ea28c7f4ccd5eadb0819a889d5d037284c51952d5c20652a18a86c8a5549821664f4b49fc59975061954f314ccd49e83fa5e8614a750e24f42ce7b474193e6b297abfc44db25093112998c555a4549dcb4449522a4598a96793720cd5b30d1599a92f28c8acb452b669b192ae3c8a56c93b33c6cbfd363653b059a69b24ed13573fcc50aed)
(br 83
(br 154
(k 7 5 11 0xb314ae508576816582e75ec3c0c53f922e714ad9ad899182632ce86ff0edab9b33113245c87a65660ea7f166d99392d39d4a102f91f23e5b29948c34409314c98242c73a04c114921a714684fd2503172f44c4f2751fe72a66b613edb0994f9cb0b43e6ef5)
(k 8 5 13 0x43c0f481245ca8aca439c73a072972873b962aff3e4948b34fa1e0917394d40e632972bb496a2a72c04ac862b9e5a4f5138a842c2c52a06245cf29728729c4a1a6228eae1f23dd0c3f9225973ab494a5a0be9896452ace9a8576c644bc87c5d7212d4bc9e854c893b6d0b1b643d4a39c6c93f2d8bd657a45c40897b9d4a5f17a09952c2e06739d69a294e72270f0a1a95ce75a0856cc42950a4c537146afa6c0c42854abce73a94240d3121650b6e6e534819d448a869f2f14d819ce2a4ea87d05da25a98ae4968e75052d48c54c515e10b39738429233996a95f30d2164b62e609176c92d4c53243c9ca16db5e842d3e3fdca851431325a1d46da655213283166e585d3e52f5))
(br 89
(k 8 5 14 0xe51b20f6f92d87b8799c3089b90686bb61eaf1fe2f48d908590f28d1da8187a5c45cdb21aed14a204a6f92d8a7a1adb25a9c91aed419352861651aed22644cf90e2bd22e9aa05b30d11752bd61e4344361e7b1ff3126af502f85f2dbfe625919e0b9abcc5fe44e52a52624a498d36264c50d81bb5ca7f13d6c852b94234d92c959388d93fd06ed8c820df225c165db21364be3b083b39173fc8cbb4be1b25f465f25bad84c4a9d3632ed8984c6330b17b2310f448598c8cf6cbb4968bd3161a2830d9a87f8abe66e9f26a7a8ff998bd3d61e4345ebb4fe43444d7aed4fb047c88529e1028514b8aabc4c4b69f8987f81ca5daad25a8093343c80b052e4048acdd3e4d48793e26f0f07b48abc36e6e41a7e6b0d03c907354fbd5b214d3540c8990b4d5ea9f10d81b3dca99)
(br 77
(k 7 5 12 0x244296270f089ca5ca3fe2aad14a43c87b9e1a172f90677a91721ea373a9410a22ccea59c8c12161eed2885296c549722a4a7a2ab986c5c1f52945e2a2ab0376ab4ea43d151023d6066f14a294a23e61e853057a7f04f4cc73c3c1861a4361ef9528308c6a511787a357253d1305298c89af61b0f60a5c72887a9516608a52e45c93b3666f0f29e2a66e14b1714b3773b961acf)
(k 8 5 12 0x1b70d0db39e1a36439e1ae50e73f90d4fc569a9910f42dea42dca0f68586842c36823948cc546d88573c369aa50fe504b23d87290f7aa1aa921a8952887a32a56088b27cc136c1ca8b3fa95333501fee23669a85738459fc8aa6a42a5c93abe765649aab252dc54d115a6ab632ed0af39dda07f42a5c5c9b30f25a6ca7c18d0f42abe1af90852525054a978791524ea55784fc5445a32468a69f54a8513e4a5ce39e2a12e52ca5ea997f8a510a93abcd90ad57c55f22bc579ec738e78ab049d93b98a8253e2a968a51ca531533318252927a39ca7fa6a15da14af50818ad262853fca5522a54d52b943fcfa436821f4f50da1d4fe50c5652304629397fd3443e1a62d054ae716d9ca62528a5252ad8abe45287d0faa54548ab048aab490a2a4548aa16536d549472628522a4a662ad09bb9e8f4d8cbb4bf13)))))
(br 96
(br 122
(k 6 5 9 0x28d0b10942c9b9184cc2c4dc5e6235c8ba0d0b2e682a5166455171498ac8ddebd10173a1650c4c8a51c59ed73be1e56c40acc1fc41a7e762b24cc066615580cce5e2b6a3a1bbe2f35)
(br 138
(k 8 5 14 0x9bb8c4c4c93621c9b5e8b3166db9ac048989f14b6d13e27df313a593b232a54db5c9a8752b65227df23e54227d7aef24e4261689859c2c858e793a53134ec3be16526269d94ed61ae94c4d3b3d8bd36c536033b97880d24404d749897c057adb28e808db6bcee863bc98cbc50cbd77c2c5ca1635df21f42cca39f69753948a3bb663131364c6266bceeae7f21629eef09b769753e87da0c4e52137139185ec04539b6ef9a9131af3b9884db6c549199a942d797923233354c47c9db4914aa48f96bcec1f5f2a1136bda1c3c6b88ca050129d7a226a77389d88a871f443e26ed2f542a3)
(k 7 5 12 0x10f21eb32962356629411b173facdb70110956cb643d0921e43e86658590127631902379653651c52543849093a91950e1e8750bbc0893f9f44f903a6a9652ed1195e8d71f29f45d4314e6bcbd5513645d0b2f9097c89f4257a24ead36cb2b5e767f22e8ca862f4ed97c3d0a13b7cce498c4c43c2f6724ec49ae62e7f4db6c7cb5d4a36c468aa8322e2865e931090feb36daf40d7336b8d7518a38bcee6b0d)))
(br 86
(br 118
(k 8 5 12 0x93c34989ce2436515728ace16396471927606b94573150b4d3d37909ee1a4c428c2c28498c8d169b0be4c646a7017293a6c5646d78ccbc5192920c13d06af13b49b5dca0439543fcc6ca857c887c642a6430d054c84a5ca41563298d950a2433b4a5cb133d826e89c6526af262396420fe858cd3452c738f6e589ca5660f67f28ed726236e8e97a1c9b966131b2d248988b6ba4c89abca35f0fa1ae5105193be428a27494995f4d2624c46bdb4b6d5e27291f221e8b2bc3d9fe261167f0ff316bcee2b43)
(k 8 5 12 0x73ae49c859a461a1fc3fa0c2cd22af90b942d8fe86873c354e24dde2bc3fa5a8b4ee87151b68c8a7c2dde1af312134d25a9da6435e62a69d6861af231f48590b216839b9ae0fb0b77cbc29caf15f0b2891642d159dd0c3e8d70fe7387b57d0d229972ca49882862684a1c73c358a09ec9d72e707f51a1e6da14989314088b1ed3b509274cdce07f43c9e1ac50ff0939f87f5994d167234a4f62934d07fa6c9ca4ca5161fe77136b817646d711643a842c87d2887f40a1461efe8583aca43ea274d6b845ca484c2cfe9377c5686f9))
(br 81
(br 151
(k 8 5 12 0x3d4729ce91d6c7a84a5ea818a90376c2c50e0250b6c17a8b1cf0d528858bd91cddea14f1533d224ed174de1e1435ec8cc514384c5491a0612d5ed0c819bcfea580a6c62881295ca14e4fa24bd2464fc55b61f5360d7151363d4a6c24ca26cdea54591506f72923071214a21ae470b4fa9445c4fc2eaa42c8ba466b62af4be1eb3920448dea48c85cd485a531548af542ef21e4da460a587c646c8b99dc35da1169f11a45871498a52348b7a99db6d7)
(k 8 5 12 0x9dc0d4b4f117878f53950f9b881a2e5f4c69e870f56da2e45e1e1170b1cef99b931216a51e69e7f2327a93723286b954acf22e2cf0d0ed49e1b5b44842bb6620fe1bd232745df2233353b480b1457a1ef591a9c0a593c35b607f93cec8cc3dda43c4eca793c35f2424cf26a769eb0f91b5c246af247357c9171434ca3294c2dca48485c8c2870b91ca5ea22e26c9a902a185b3c96be44b58a0f6919a90f7ac8d7aef0bd247437a9297283fa2d5b4ec9d90d458fe9b5287f50c5e94ac58b85366e8905ed0c5ed1dde17a5f4fc8c579ea17c8b1363972a96162f45ce9b310378bb31628d752c35f313))
(k 8 5 11 0xe74c439cfae510bac88acb68698bd485c348a8db868b2c36163948cc569ab912d6d87d72887c85312172d7a90b10f9ab6e1aa50f54569e1cee510f9a9ca36e2b01a184fa1e42d396dbd662294e714a1eb159bc2c93a622164226f03286e7a68f59ab6e1aa722e4068613b85d0dca262999434c6530b25a29603177a8a1a7a24e62db1ea0a53e9fd26750a3cc6165f0f54187f5494f5ca2e2aef10f42829cf7237a84288552c9c96a1e53cd61ad7)))))))))
(br 115
(br 77
(br 121
(br 134
(br 82
(k 8 5 12 0x14514f0914d8489bdb553211173fa5e41861302b6cbd170a73fadb4d16d36c44bb3906f0ff3925d7a1393fc5d4f69088aa47b17a2dc7cfe20d3940d4e0da2dc7d2e4dd1f22c5491162c0cde29f114d45ea6b090de4b906f91134ba069a8977c897c3e723921e21f093e483428c581a24bf2d26a53841cd4628a381a24f68d0fe4691f4b87129ca1a3e9726e16e062a42fa5e2e7faf88b1fc3f99c3f91a7b6288b1392dc5d0719)
(br 154
(k 7 5 15 0x892345ea84adc641434bdb4a7878a7518a73fd7c1fd4e8321e54904599f41fcf6112539bcc2911f20612dd6e3e2d73f9b89cd0e260f99ba2d3f9d91909f9f26137a4467912a3a7cb42c96b2cf5ba091a19e59ce4388a742a5e324dc9729df345142214b30de911062152ea740856e72550be29d2e25e32855e9290a73fc5c538414bda42cc4bc5d03192c648a84ea25c4bd7c4bacc4ba9d1b09)
(k 8 5 15 0xcf3faca3948c925466cb470fe1fcea5db687f17233cb9a39d48fa2e548875cb9682b10899083dd16121735928e21f25acd0c5c8b30fe1ecbecfa28a345c84a2e2b92d7c458fe2ccce1fcf6c59c829c92315126f0899b9fe06071ac8a21025b2fb3c3d9192a8a7848b67f4282f9d47b0f62265fa385914f1925a92c2502854baf48c9622cd191cab11ca338f648a3443c1c97d2e2a47b3f9d68f2908b6781ec459fd8b394863e1434315b8fb167e28c92a5a8fd6c459fe2640c549162b4b76919e33e32a3a78b114e59166678b38fc6427e5f1c4a746ae68b1117a628c53f91b17a8dd068a0df2d464a29428c9d44668ac53092d28a7500eb4789d052da28a71ecff254b8a7c6423f2d4262e7f15b8ba368c87b29c2f8e2bd96d150af9)))
(br 146
(k 8 5 12 0x29c3da941bc59cde324e62e14a7f0ff2725e3e2cd5a1e4b30672ca958b01033a5d622cc4ba04488b3246528d8c88d2323cd643d94e50562167191e51b4588b940752950a972f85d17c9767852c5c4bc7cfe1171f0c647d171323250c0cde2cd1f0de81a455a0aa852370322e818793fce42f50a14e85408f34562be440cbe28e813188d3786f358cf0f66d5983d8eb3517c40a5c2067b9b9bd421fc0ba6d379373f96e861467b03fa226da1967270b63f8a137c0d5b09)
(k 8 5 11 0x15f50c67acc89a4e44d032cd4b010e20d695a6852be41acb384a050b190a58095925c95295f31f166214a14b859d0c29cff171673719e33c22cff4dafc4e122342b9bc8b94333a5e033527229f356c93911a3db663e4e43c9425064e1fc52b663f357c8b321e47cf6a50fe24966e107f42a4e14e859abe6322cc56a9a14d37d3e230322e2266745d4a5993949df33580b141725d2950a26a529c4854b870cf43da5c18e9a599627913919e59ca68a8d8982cd9e7b0fa369e4529172fa34a285f1748daa86d28a8d539431173fb84aa92e468f3453d84d6b745a0c7e220a93dd0c9aa3f5b08d87acc4088d94846e274750e1e17622cf10a49e2e46d274de22226cf03f9f49bd66364119e22cde56c3dc4cfa839aa9632e5)))
(br 86
(br 138
(br 58
(k 7 5 9 0x46494c4c4351f288fe7b26e4a606466463e5290c750cd5198999c67a5236ccf768a13d90d2cc79246818daa133c94285190cf091430358833c351976818ea18195536e773794cbc8689ac648cbb431d42285193ebe66e0fac71f231d430d898a29bc1f5f29ab1e3f1b)
(k 8 5 12 0x5519e8fc2412292c36ca2468dc9e2222f1f11667cbc28501a78a18fcec31d47131193e9174661b1b9aa048087da48e50e5a6d7c8691b0f3018f8b389cd672436520f29a92544d9f5d21a2cca189ca6122cc978b3928cf51c8c434a3030fb1b8cac49295224a79a4854a365113baf8f3252761f4a23c8799ac7e7209db1c5b2465f3712291a76a7c9459867c6d43139495b2452744c2898f1b8cbb4918a2122793f8145ff37062c966e4dd8f0308ca84ff9bc8c4267a10f43a84519cc4cce434508fa40cfe67cdc4d4a68ab2524aa19dc7ca3a3e4d673135182899f3718a1bd422852233c7f1bcfb130a20fa5163c7e36f9))
(br 124
(k 6 5 8 0x434aa435db2518a2464a7926a06f48c0e4a07b42d6e1aa107f21463c0c8fa1c252ff1ff5f81a864b0924e0b628a9d0a1fc1ecde5c944938fe869238fa1c1ee1a0f70d8db3e4b2d)
(k 8 5 14 0x22cb34440a791a065a16681cb43d88b91d14678f71b8cb84314b221c81174f20f66f28a1ed0e798f8b310237c8c273354091f2cd6279808273173d9134e493ca48d91b9ca1f1167a049192981867c4c67a3e1ed8a33eb7239c8b319f23a18cf8db8632e50919a8515031906d4085f174f6439e62240c466724458a4ed398fc8c9ca06b380850c0c89b3c538da22729059c4cf7350f68567a0450d1f17d0e44c59c9d9eb120649c5999e859a903286527584c944be5242443c4451ca6060eb29253030eb4d3d83fe0675598929fc4668a46cbb11092c4e122a62212589c26527b67c3447d8e143928c78fc44f24e63218f1f11618f438fca45c90394a922927926a5f7290f252ff9cc948989cb1dff1991894a732522213928ca64a8cc8d66159a1c3c8da1f19236273292331b3dc3459c4d9eed)))
(br 81
(br 138
(k 7 5 12 0x39472892ca42454f39868165166f8081667670ce51981d3c4443ece6062323ece4e5212245424e4fb239f8488a1709b458a6adb9783c8fae5678e51cb1b13b72a03033fcdc878e551e1a21ae58d93b22d0f1fc3f99e7d122464c78799ea1147588f9528bd1fe6b0d9cc4c918a718e53cd67692a2236c9db1c5e4ec88a33011b68b9e4fe4045163719080af54b3526a466473f13b9ab6cdf1f)
(br 114
(k 6 5 9 0x1eccf033e825b4095c3d99f5f07ba68c76788cc7ca1a26cf919170cf8bc345291f3d87b67c4e762b0a58799e21cf20d6a746a14929259f8589c26d294df03)
(k 8 5 14 0x2961a48dea2132543488bd67f371163b42cc36074f10d3d5251ea2617a89a2c0f75b86c0e6e7f206494496067b8491f207257c92526b096786d19f13768819b63691926a617c9be1a9119e2e54a19f432e45053b67c4cae27f0d23ef519f1baf90d48db62868894319f3589bb4a4852c6e4250e22f5067c86370d27607b89b3c671135e87caf4c66f29e3625425686f588d747c8f9898871726f465da3e453cd444d7aa5869351c3131724fd7b437ace4c2051528f62b32528431c4d9e5719e2f5f2871b62b9fd0b0f1279190310240ce27f5286dce437a966a49c4de0624f4324f1f3fa964a17af922e17b13213033792740cfea5868486472f02f45ecd63edb919351b73b52ce5eb01)))
(br 136
(k 8 5 12 0x1436da070127e8a87981b942c61c61b4308218a4192d2e027281d8ff1f87a5c1ca87a3e5f2030363acc17e1a80a1e7291343d1510f3eb9417d0621e1ef5768792031f036a85061e60248d1f87bd4254ba3cb95c2a912e31cbe3fa942b65f0baff8687f8d87f26aff1fef5899376d8a962863c6c8d8a514aff8997c1c54acf1520a786c5d4a7f418679743d92e8d0f2a90fe21b4167a942d8fe1fc3f9ee0645e36a772821cb7431093144396e87251c31f1668fb6c8c8f98fc6e1e85)
(k 8 5 14 0x38445ceaa71418fa94a1a9a508e533e5243ca14a63e23ed92421fec748e7259206a72864aed0a718eff9c8ff919431ff230fe31e1e145ff3952bd45e84b925529239cbfc8fc3dda48ca572c645e85e9fd2e29c8d0b93faf69a2734b05d16d3953c5caf8c21525cd05193aa2e5f5286397c31cf73767c3416dfe8b8c70ff19232e514a384a563ce62627246539288728faa5639fc31e72cf9b85487572b1e3f150a57f8ff50ca114a5cc34ea1fe3f87f4b90d4187f96a9450e8a3fd06a79c8b929c96c64869431326a3b67296c7e1ef9)))))
(br 89
(br 121
(k 8 5 12 0x9ac049ac94e5111469539ac344089e11a11ac2c961e2132510a4d51b0d97d2d4e6b10d9784259f130c5244927cc365a22ec713989b3c31d2d86863c348384cbe328f813e5e21484cbd9e5b26e9fc0e4a10996b3d0121e25e7127846cd4be53c344bc9e405099a81330d6397c4a5116393d1a071a28b3d1622cf62c96967b093b1622848316228497e964bd37868928ae1966f6b8c93715c49696073451cb1926aa5c3e265f6388cc3c49697131ca88854d661a8cc7d2e8b)
(br 61
(br 136
(br 112
(k 7 5 10 0xa5cb532ad09996c048f95b9a91f9bce42fa264e50659d5b48ca2c7c9aa8b2f80bd48f91f22e024be07151217a95b8c84658f679189ac666e2cf432cf1925290c4c52e27376795b48c53ab7199f863a2415333ad97c8b9784fe965f0f2404be26549b5b1e3ee5)
(k 8 5 12 0x62939a1bfc7ac3c4cdfe4c8894e462c566e81c04818ac906322244be6b4b808a294a610ff62a147fc4e86e523e132ff7288fb942ec3e96731063d4ba4252920313408854049bb9632083528a2ab4cb0d28a92897d2e6e8c85d9ab94e226480b6c396264cdfe1cb594cdac45cbb030f2294bb3754841a04418633284128af928d348aa061f2ada5c5d8aaf10a4be462a48d0e2849448a90d0e2e5a1a66d621a5164a39452c9472a349e7124a4a5eb3521e43eb247d017aaa696c718a565ca3146d296711764a56c92ab681050e5e9972a72c57a8515ca2b61ac515b7298f19818869350baf52b6a2b14cf392124d552096d64b7395158aad2c24668a586864d462c96961e56928b19a38908851fabd4b9bb9626cf))
(k 8 5 14 0x1cb1518a43c53a8b1f728c5102e18ac0410b238aa1e8fbd42a95e29c316973781c344f60218f5972831dc31508b63b96471920221eaf0eadb33e1a1cc2474ba6d15ca0e563bfc52e02db21a273013954f434681e4b646c0447e8ae533d8a33c7f98f01091c0e8a94b9633250c21447529a76b949e3941d484a5f25a5ca55e1f3254359e3b4328f27c83aabe134b10248df23e4e50f9329d58e4243cc4d9f399a889c543961a1f489ca62a991398a9435b497a8652ed5489906505d388fa5b9cbe58a26a455099b92f0ed89cd59e2640e2af9bb3d236b086ce59e22ac733d3231c81a8638cb5f253489b3ddb5b8c844e6af9103a2c6426b394be32e570ab4154f510f769066a215158c8410bf4b23ea5c04e609f350ff7cc6440e4aed23247c4cc6647151179abd58ec1))
(br 109
(k 7 5 13 0x213251d41aceb2f869c424e99889cc11a7512f6284f46c0450e5e2022161b2f27a0d32a70c68783fe0201c4ea5586ce457c064b43222b18f511b432d8419433ac344a4eaf528a3a94f0131cbd3223515088d3e5e406872560a5c18a9980a1e18a9943efe67)
(br 69
(k 8 5 13 0x8d11ac710246872c648d63ca49395262b3c638e525d8a1cacf8c87cb1440d2972c6419632c7ab88aa1acf282c519e8093748c48ca5cb19338368d61529738b9480a321c2f50ca28a7172c659f570da909399991963881ce67e2465f0e5628718c8c57a91949c86ce6074f67a1e678882fa720e22fb3dcb110f5394809ca5f88d6d1f1011fa2a395153fe320a9455ca5f9b85f8fc8c8a848a3448c961a9bc0e5e991023a911425130f94462648e7e56c8ac4dff574be32ad)
(k 8 5 13 0xff07eaf48c1c55a0f93b4eaad57ccc3951a8b883222a09118c846a1687252232f18a8c8a518a2aa1533a188d1fe838893397ce53213c8aa441da712dce582a7088c7c88c3e863d4a1c955e3b444e6b252224de4a5f2028683287b431114245f1ecbe4aaf1828d1ea3d6027295ae149862c7d130ce21f4339817d8a6710220480dbe3e44438adf23878e5406b7439287ab847aa1b0f11f49646e524e4b5c246c065e991434bc899c66a44c97c044965eed46b052e43c7092792a069918251491092d0622e50eb0d1eae157a4c2528d72886d1443e86c50ba8d11a4950162c441232546915708e12f8e157a1f2f4c8ed04f489033560a9cd74b)))))
(br 83
(br 141
(br 140
(k 7 5 11 0x72d9c9a9e66322a9cabc9a9da609f30f17a3b4aa47d720c6ed548ed1da495723052263a1bfc3d847e222166a9726b15868a19ec88a65ca21af312d4d6ce26b43aec3df3452864950f5e98a15b7989987a5c5766e5165af9868f908587a5dda444852b63da65cb5903fd64565325bad8aca668622ac10ea46a14763cc43571afd6c9a899acd0c60886a16e22153d4461e514ac96e3f6727848abe06a5)
(br 134
(k 8 5 14 0x14310f4b82bd0f8bd0c1232d4cb154b5922a56c8aab6a997bb4529522b24ca358b4d0975e8bd0a38992281b49172f4419e6a5968d911245d4a83286db4681ed0656d6c720e6851ec3da8d433509bcbd4a295da13952bcc295e76928755a6c84429355188fa354a5548fa369a3d43fa9428b358fbcc4dd5e97a0c921325291fa6b1456cd4be28b173cd4311052ce4378eab9428e5518b90db528add56724e5cb6338841a049143d150f68a8a1ad9222154b399a84ba04a56287b10aed548831cc8791f3f93c529b687c94296b2e514a43e7ac50baa94cd042b456a463e29545879391474514a8515a36d231f10a4b63f0f3f93915a50a466a43c2650fa0a958af9)
(k 8 5 14 0xff2422b41066a57d4590b061eed25a295599a84898b357fbe436d5a28745728ad564a984ca5dcb4562c442445b516b60edb71526a0b248a8a8d1fe99a68a1d3535528f31fe286ffac8a1c7e8a09e2fa354ae58891f4440f7356082866ac194c3c40e9a25e4226aa1d3652e5769291222958b357c93918ae58ac4c25c910ffa6a64a0c55ca294a312943c07ac19c98ece6dd0c2f463608e5102c112e63899ff35768ed10a769fc2467210b173fab4258c62b5ff3515a22e529fde6c57cc9452939ad91111a879293aa849ca531f5481ee264dc89ce50687a84898a311aa9728a30bd2a6a6c187c7e6a39440cd445432a1e834cc458af5)))
(br 121
(k 8 5 14 0x1b248490a1f0d46841b153204b4697c84884d0c879014965e8da5c5c86a330338838c3c2890f62cece64650f0e71f21224b011330d10f86c26971740cfe0b265042cce3289c25822731f24b0329e53e4a2f63f330a1c365a4363e267250c670c7ece81cedf26b0758483fc25f211789a321fc966b1f31f21245c45cfef90c709a19378cc9447c8bd2e0218d37226227173f9acad90f898c19ba8613355e92105d88c9456cfe6b099b844bd16229dc7dca56c496963e480d2e8b1740c9d9cd8a444994644e4fe4b676f91114e4fe4b9547c88caf4f9ac897a1e6329a1feb71720e6b0908da5a0627246a067f2ea961a7b)
(br 61
(br 161
(k 8 5 13 0x2649ace4f914b9fc243896708bd2e127cd161e1b64aa8c4e6462cf3760cd422f3b5286dcdeb2306132580af427f3936e2248c8b92346c948bad64d53925f2d25a10635a05b3456dc46021325b1334d232e11c2f956b1410a6dc450649513273195696728a8fcfe1eed2223feb6152ad4e62e0849f3015198c84a72a0a1f179d92f12f7f96c7529646a5e1027f156223e547010aaad6dc3425cff28cc644486933516235b1329aa234d087a34464935b88a962e07ea2c44a2c9428ac588c667ee5)
(br 137
(k 7 5 10 0x15b1fe39547250ff808ff43d42c10a9728c524ae5a5c445158a2061a446021533315f4b1214b862abe97257287c8a39a9c3850fe30486a9ea39a87f70a04709822bede1fd350fee140d2e73171428689dc54c114b62c460243422f399e8a93e622c5568c5464ff0ff99a6f112228cc95cb03)
(k 8 5 13 0x8a8285830f7a90f13522aa3358ad62c5e021153d66aa34942962f2f86cec8aa322b519868af35c0c4961e1acdb88a333322e1cb2f0ff97a47398a89cb1499a84e5889092128bcd48895a0b4946671172b164a0c592cfc9c8a1316233348c2b646ff8c8ad24b030d9978e515aa392cee1b5b0f5276e18a8c13d49ac961240c9ab6e222668350903083808ff72c949a9f2246536075b8cab4b3885152e59f93f9188c91972d6e0648c836dc458a253354ec62a7288842b9446509a694588ab6b70386cdc0a97295b119f8709ae9618c4462ead13f10b1726e7aaa622e5ad91791835c5d0f14a22f35609d47094a15b9ccd546e503fcd4394fee18bab6762a446911629239ac0451ab5b71f)))
(br 109
(k 7 5 12 0x234445151157cc944458a3abd43a841cbd8a1f27522f11a1c36721ac3fd5c4b9529ba3f2f0f9242a58684bcbc9192388cb58a0529fcb74b1f223ef93fce42d87cce5212ca5e4b4380a648a91f1357c9be1a4947cc341fd1a7ccd602a3272628a976880a22c58a8c522315434da24442cd442a6b2d315f2ad)
(br 53
(br 165
(k 7 5 9 0x89b662e8d52b941cb1562891c068611ae522a29686c588870c0d0f97a64629013b476cd4e19189aa2697b162aad1112f6120ff6780831c4dda1db43226888810ada1ca6132521ef50bd1484f09e6332c066ac1)
(k 8 5 12 0x7fabb148b8a58691747e0272d0c23e818a8853154b2f0e53f89fc8c3f8ed48be43869f159c83b6463862a47ced10a9ac35f33987a8c45d0347d093b4769c2a39189ab162a204c524a849c49290f86994494ed9c8c58ada47090fa1cb5f2ad2728092f2df678490f76880c7c8f9466517a7a89cc3d09aa9c4a18815198e6ac122691919132232a572c466625b1111957c8e0615a2b4e58ac9481903a2a2620deb1122284923445eb352aa48c91c0e8b19ab8c1082444da109aba15f2ad14ae521a8c9232de4fb3a7f39232396222b47fb950a9ccce86213254342348a9d6a7230e5888c155445e22e54287ac2462c467333979034543e61a18c818ace481a767086f1fce140ab44d47a9fce18ab95475b))
(k 8 5 13 0x59d032128095baa91144d8b571820e18fcceb72f097266a57288ba4b4d48c7293952c341fd8a434b22249772c45321c4379b55a2de45eab012721fe0256c941fc6389bb583430c5384819fd5a1d58245d010ed60d54384f9899013947cab64ac5ab93911a096c351f9c98df22f51f60cd4e1518a315b8fb865e39476b044a5da8bab425e1e3962f1f135395464b4f95690f21e6560c0472856a16121f36f18c8087556c26ce2962f2510a7c83fcbd4a56c9686f38be54643d2d56c36873b))))))
(br 65
(br 155
(k 8 5 12 0x2f98ea910d638848e54298e22af0c544cde4cd9e48c8687f52953114bd323e51318a2125f8c90997c8d5a3e50907faa4fe314cf111116787ac550997c8eb68b25a29467b95e62a582284f584854cbc97854b1cf6ad0b633cf91524898516f3868c70a960d5c3b58e265162958a70cbe2b3b07cab439a4f251123dbd45c87fbe55b0d1fe0c556a2e5f1537b6c3849c9c28cc548c8ea464a945c34de1ea222f554b041f49958c546284ca9552062ce55af9132a5868a50eaad8a8a509952aa4ad8a554c442961a56c565e8b3f87a8a94566a3b50d0a23fc5412e8a888e19cbe50a6329a3b42269b0d113445523b4e18c8ed9cc5486911a08614462a9cbe50a2224662aed2ba45632f956b1d5f1b)
(br 141
(k 7 5 12 0x3848688698a5f56be417d622a532132285fe5f56c547988537a94548548a9289ecde2a4c10fa9522ac73fa4c72a1a2c4c1258c1768c14a90d26486972f900f7219aaa5dac10ed1cb351ca869eece2148698a9945a961e2e4529328b7fa5c94919233450a5b38fa86d342a5428cc5449cfa5061a629531fc8cb1e2af907b30c3c9684bac4a0a961a43527315f339428ed1db1505fa98a149cc59cbe55aaf)
(k 8 5 11 0x1bc45d1150d5aaf08bc355e60857c45ca33c4d58a54abd5a29e4f2947c98a8b88488bd0e6a8188abcb624b5f19f1719e3b51157d14ff999ec5787c8af36ab43fb04b61f2af182628f95796eae12da7a4a1d440cd476aa6ce1f2af1f2cf8bab4548a94bb04f610d25ef67b18a9a8c52f8a526b0d4b96de73b1621fc284c537a162222a7f115508e1629bc38542384f9628fe3f5690d24eb118e3f8ff1feb6295190df5b3fd0b111232f8f9a794f88886ac44b61a990a986946b6ad33821af9428f918aa537d3c4b9257c8429bc7f52cede68b)))
(br 137
(br 53
(br 121
(k 5 5 7 0x10d182425f293ab414ac73788fd6ca2c5cfea310d14f1c31f37af5f207e7f1f41fd1937b154a8b)
(br 81
(k 7 5 11 0x8510252cd4454a59dc3c5e94a429232463d9c80f6b7391e48a8a17c98e6a4044e64a5089cc0efe5793884c0c0a2ad2b8a50ae7b2a8f91431531d6e32af21e0eda7917193862a17b4f22ae13d9012ce93ce40c735b3d1c26a8ac04c71f0e126b0d9cc3df220671232b9529bc8f916112e511a56c5d0a4643d9cb25818e140d171ca87d4e724ed5328f032764e5164713545c7e2a7f)
(k 8 5 12 0x2444649343ae481abc2651643572246f52945287f7a8b2af26a205357a8512058a08932abd4a7b808264ff5b0ca27c8c4947f14592b14a21fcc532a327b23210b194c88b44a95cb110ed5c846d2d26c10ce4589907bada1c76a467c8a133a2e323e4750dae505f2890337a4c8c9272325f272f937a2ce20daf91020fdf28b10f4c8991153e517538ca1d8a0de590de494ca45632465da0652ca1c3dc5e225d1290df1943a042062a454f2993f84d5f3390f99ca1c4a53d4e50f91b95c2ad)))
(br 61
(k 7 5 9 0xa91e6c51c252b948c9c276ab4568e521ee11b31154a540e58fc45520e462a041c95265569fc444e51151d672a15488ba846f21a47dc25b11732840904549961a7f56a4c4d4f53b46293586a0247dcb11548e12723cb1450a1a384a945c3c328c53c9fd5a871ca43c2e8ca0b68196cd55a16cfa1daf91d40ea56bb63688aa54220444902e503f8882d8ff397cab58aaf)
(k 8 5 12 0x588a5728c518b254c9156088691f708a7c5d8a8724d5a2c41f2c556a1de643c56a1c1f2c543d5c18aad43bce765b03ea1aad2d8af21e1cb191fcc53ea942950a1ea3d4eaa96092c3e50a1d5421d55e284995498d2e4943b13250ce4266322a52ae50fa328e240ca115e3f9f6320fe86d655270ab5271b07d14af98788aaa444a95ca434c53fc9196252b9622225321db190c5ab8997f8fc3b5426710d9a86f132650cea16290d84be41fe6a8c9350ba3ebe58a1f2c59287d1321964a7f23e6f8dc555a15b4d10d5890d56be43f8c53ea95e68b)))
(k 7 5 12 0x2643a88494d48be4e137ab43fcbc2b4ae24ef9132a53fbcc0c12b4b7436d84293d8e93122091a192397a64879eac111986bcd721c26d1dac11b687909164556392d79be4458b2509e6910998090a7b0fe516331556a1c3d9ca87831d6e722149c9228acd6764ec49d192a94af304050fa4cedf2633785ebcc9395a215ca4e492d15e75b117a190921b019390122e7b2f66a273358acecfea3))))))
(br 80
(br 106
(br 135
(br 119
(br 61
(k 8 5 12 0x1aead1f238470be66a23ea38d717b4537be4a3a3eed948385f33549529999291eb5f0471e9354a5392d85b2533520a9c2f835d14aeaf91dac25a8fbe456c450e47c6b578af9187e9317cabe66db11394917023ce57b351db291da5ebe44dd07114381eb5f91cc444e6a4c511baa244d45b22a3d918fd8ba23390de8894576ca54e2232328af922a54c955f4b1f23f4f91fa4b5357c974ac8419492156bb44854556c450e2244e5f245252255f23d11122a1444686735392d28b5d23f39042cb6221cc4f31137a283c8fb45888a925af976d655f3b)
(k 8 5 12 0x76c2c454859cd7a890739a9da42d7af9106454d61ac20e6e98c441d8d6182839f95e16672221d57a358889e4a91521cd5b291f3536dc1c252489ae0e3b5074392527731153430d70739abc378891bcce0eb079d840be46f073273239284fe5a3d9899e1620ea920e4911a4099c90911988679c8a5bb652c1081a18216bb079dbe4d6a70879b8879983d0e61bcb6a7a18a714e1f2a79c8ed8aa04629bcd61820e6917ca1c119bdb6a30fa1da61378a2c56724a4455af391af2d7c870a526f07abb60e4a4ed8aa1d528b))
(br 83
(k 8 5 11 0x47c928f98fbb498898bd66f2f45c7c88d9291f799371fb757a9bc379124ec590e67aa2448bf437a0e44a35da0727508537898c56524451544d2dc25b1fa8a890bb64a0c141c4448eba1bd2d9b85f104cf3106f3058e29e819fce42732d98b1e897ac2c48c339e65f24842b8448d1aed94876a0c3a91b230c627c1c1d60e3384d60f3b7697c9888576b0552314454c6ed089da4a340b850b7c9ac448fd0e646a249289fc86b2051428af3ac85eaa904154ca5da12941eb2ed02f98e62fd7990712d7c8eb1f20e4542eaa66bcd63f2344c27f3111f2e893397e831c4e2a48d1f88d2c11315838639ba3e29ef522b1faf8a38bcedc27b)
(br 137
(k 7 5 10 0xf31e6813b49f8e14555b4b037b1e9631d5a6b0fd7996b1fa2f62a3d6973570820e8249494db4f533aa5da7b08d9ed5233c92c54acaa454a2b210a9cec3dc7e6af92b233c928fa7b9aca4c6af0ce2f95e1eaaf22a489acc620431bb45795a9f9391c33f6b9ec3e4c622a81639ae761bc469c2579ec76b5e36a31c21eaa976876aa4d6638a9037aa5fa8ab85ae8b)
(k 8 5 12 0x25c57a2a4b952ed10b6791b54e7212e25e372112d98b8552f503acc50e48c7e9c2f9578af52c48d5edb92c7c3b676234f64c43395c15ca6c7858a93f4f96d93926ec507b8fb84db106378fd6daa52e3843f4f6c1519210de2367ea91c23d49aa1c46d1a731c2979b63d6366f54cc41bd522a5db2545b5c928af358445c254a4a97918970e194a541f2e157a0c8884bb866f1509754870abc94aa50612e4b55e639b9ec318255da63579ae761cc419c220d527b0a9494f63b4c23e49abf43d506ed31a5e36214569cc2a65a2a52a3e66f3b24a2233111198cd506976d8e10f937a4a0df732faf42365f2526f6b8fd1fae108730bd52a3b4f59b891c44f5929378aaa51707))))
(br 155
(br 138
(k 8 5 13 0x4dc841f6160fa8b33d36ad0f94a4a945b5c4182dc9d4e2d2f9858cf4da44a9860a1cbd252ad888a315e2f5474517a9786f518a33da6c93a2e4633c459295a4af22d222b5474f0c728e7276cc616ef0a77ca5220c489bc752275d10b77be48190377ca68e0f6a32a41bc75549df69122246ef2d93f0f71f53be43e8970be933a90b16cc740cde5a4cf28cf7296b8ef28d4b02da4cada8dde24dae169a5bbd070b18f1b0adc8dde35e7e44ea74316540d3fb6a272916b27f233d93f85a9e72e1)
(br 136
(k 8 5 11 0x4fc42e9ea709fa1cbe53c4c28d7a5160652448d536d63bbc31cde7f848dde790ef3084bda4f32d4855e1b670cb491a36c712321deb215488b3fc1edea77c842fa36c71c2858ef3dabe8e21c7f95b4a65ea70cf89b844c65a31cafb68f642e9eef9ca0c20cc23c8779e68a19ee19c93138441b3c93b6833e728116d3c9033ea1c1decf3c833d066119e79968e133e7239ab9fe2a41e50edb152e12069c83cd6642a2bbcf6ad)
(br 124
(k 7 5 10 0x13d2262454f3520e49daf2522607d89a8e6a1564b5d24a4968e28f358990320e92d1e3745147106e189913a2836d37030af2d94657453b1ca3a8e620d73c8ea0ea3d204c6efb7c2e4b3905e89b48c9e3e0ed5386f6788357c94186da2b24093128ce64aef8584892577d1c14f3185bce0f2d)
(k 8 5 12 0x1df21262113579ecff90aa436e0e9eca41c36946c12edb54c843bdb636e5b298384d4cf94cb6163bcc70ef3da267fc848590b77abe8e8304b92131d527525291bbe0648e2619e5794e5b2625b5de53b1c4c4be3056d24abd7799c679163fcaf2d892adaef99a0e173901024bc8e73251526089b28d1b91c84518a348647298188d86714ec754cc498a46246811026f18267dbe4b3905396e4696ca616d70d798896d6441d03a2d064a244ae8db92c1c5666629d821ae48b3e5b139484689b2350a22e4e246f554c4c608ef91c0e42ed))))
(br 145
(br 107
(k 8 5 11 0x9b0b61ed2e5189b909398dc0c378b62f4ce2a4c149899cc5291351ce6616db73953c2c819214a4a94bc1c989492a64a13128c2c3c953139086daa452dde2d6a5bbcf71394bb416d2e4d8970fa8597d2626c429274884896db6a73789c94e4a546ef25a89a0ee13d829e872d0754897b250ef9d829cde0c33b3dbbe531341ed20a7779ed070e63bcfa20f273783ece54b41cf7290be29c9fa8cf683b866af9122498b4a4a6749d362043dca5464953f0de24c9b3a8a4a6d9e2d67b0fa92a6e52ef76849c2c1054e519ec1bcb617ca9499463bc53cfcf7132824d6c231c3a8f6a79ec7dc315)
(br 119
(k 8 5 13 0x63a4c838f6af035a9c67a4e8631c9305135a9e5e4545b2bcf7391166387b57883be47c9fb311fb21456c633c538899bd463dbe41ec37a9df2fd9ca44498f6ad11557846c1d2f3043865f395384db3ca29db13222930aa24c4d9bcfb15568a388d83ca43851324f0737be42f5f251d1370870b3d27154882fc2c8b09cc4cfd083608e197c46da1831338522514e1227478ab1c2da16608455c26f4886f1026b2b64565f0b9ca9cce2a433ce44e52210648c9696af3dda4538a4c54de4565e1f32522b4933896ca4fd07b9495e83aa92120f293e4678cfb1c555a29ccf2f453870a9ccf130a714e7b0f6612da8f926184f7290339ed4ee189be41ed4e5e87b8bbf47c8cf2f6262db2d20cb0ab71315f1f70c567335)
(k 7 5 11 0xa90f694c1c54c4c7ea521fb4789a0c2a50697092c6c8b83859cdf25029ab49f134db3c3a91a4c49fcec2360f2925291aaa9c41d061ed5e0eb2f1bc1bc7583a4428e1615ef9929118fce54edb12f0dea92173953898bd49492929d0613157d1df21eca72b623451f25a66afd838a713656b3e26615452343e54e17d8e2bcf429e7a3d8fd456c6912b45794e56cd63ee1)))
(br 107
(k 8 5 11 0x8a7692641d0b1db1b46aa426c8354a14468949db2123623e8783bf5520ed85a1d124546dc7c9a898d0cc30b05f2ea4df2731f27e9c23e5154d8ac96c54da6163f5da3e492a3f076d89733c7792e67af52679076c6e2a3d43863ef9818fd2b60e27e9ace5291269a8933cbf419ddeed899ec4c444c2d4e2630b08711729abc1c98a9dea2a436cf297116185414397b077e891131b4903113b6cd67244e52e18a90710709b939c303489fb1f1de3c92504d2dab6ef1b72753c2df26f)
(k 8 5 14 0xbe6791581c4ca5ab622ac7819734bc89a627ad6c526973585bbc769ea1318599c4962e7b22ac7778f521622b0b779356da1e0e4d4cf24210f0b83883a233b3dbbd5e42c88c948d8e185885bb64aa70cf8b8cf85bbc564f5858fd0f254c46764eca2c4498a230b0a794c6dda252a76dc1eaa46c6399f130de1f32553b6c639363d66a3d70e263114a9431ea490a72dda6164d41f27b54cb7693f62e5265eef9ca0c19f1327b1f9c8af24f077e92533c3dca4a776842d5f0710e3795eef0db8f9172b6928a34c4c70b77ce5f2910de3d952102413c83991742ee205d3d8f506917c8ef41c42dde83893c0e3e216ef57be5b622e123038fbe5c2ad20e67898931858918398d4e2725f22e2629754c7dfa2074f14385a9c9d94714f3185c1c4d86f5389b2a6fd4bc7df2f3)))))
(br 121
(br 118
(br 140
(k 7 5 10 0x9bc7c96906d710aa723e54c9ba2dae0e6635397c53820eb2a90f685a9cc612d4297c20cbe494ded745c1c0f7534194b10a8b14b7e9fe832f8854bc42885ac9230f53acc2b6620d919d672da58378ea9b2b64e21c4aa2d52cf14e9a8a73aa4a1fab314b18d665b1668b26d0a35cadcb429843d2d066322cf697)
(br 150
(k 7 5 11 0x111223371c23f662a720ebc84ecc70710225cfb13b083ec4e4224489b841f52efd32cd47e90b11b98bf5b29482c37b88c1c14d2f1354a5438507948b15949a93619f0f54d66f23848998a14938f24fdb23652242ca923e29e1621d3642c9b3c8cf54c0eb325)
(k 8 5 13 0x21a41ccf89ca448a622162226a4d6274b11a5b2669aa6e52c10a5cd62614b59cd50714e24453cc64f0392b642cc8525e2622e4e08314e67db4f6410ea4fe26599136b9f5524d453aa46ccc4914683d8fa19ea912e33aceca8502ccfa971412db3e27350a986820b3e2249c48d0607254dc845763e10aa98690d9a886a143e96d4aaa4444854aa26e12b214ee19d89789a3e44c4bcdd571371f02f98c54c1e762463f69608411236110e48c7db335948948a9ac90e2a4fa8512e4a89153c7c678fa4688d2a495b295921c51a7e850fa45aa414c9b3ea5e6b13909131b254b3c26c4daa59f590a739a464b0f)))
(br 112
(k 7 5 10 0x1114bc645192f12f0fa991920f392324cc8fa0f0f9ca5e2241c25eb68990f83ce6133521252cf98c8f94648990f8c91949e6f099a88913f37c241bdae1ac28e227b53c665ac52361bc3c8839ccd6261179c9f2852267ccd63e4d44394e8509898e6a970f914f319aa544a89b4b93b53c7e1efd)
(k 8 5 12 0x8dcd61ef907b538858992d09cbfd2f1907ba3c94429464188520d6617c81438ff1137fcc52f415893127b1f11ba78a7c6cde54e3f2d7c84ba270914e0c742a9d1b311023e63f2d9abf47fa5a62845c6422c9cd64df2d06f9682ea2c4b833cddfe24ecf37a6eb32502d84d37a2c0f73792a6eb2137250f61ecce399334bc6503355e86f0be1ec3990ba5a1cba42c2aa2c81a6cdf2d21612e8f89ca450937a6e4abd093c266a2666cc2c33cba0bd45da4df0992a32c57c92523f3509fc4e7249612bd24e29e16f91257f955a987b49caab044086545913a9a5d7a11f14b899bd17537cc65fad7)))
(br 107
(br 126
(k 8 5 13 0x8dcd48390797a6b0b11b20e8dcbdb6bd07b438915e93b1ed1b2cdb254bb4277318d89ac6e3e3b42152e424f73589b8418f3b8396f85870c250b938938fbe47a9257f8876d89b2ce599830b12543b6c6c9150736cace16819a92510260cd44ce4aff095838972367b92b6d7a12597a774525a9a9359d9f42f53b96a2a2f41f52e54cb51589896d149192d05da1bc7b08d54cfc97c242363e23f3fb59b739097a0673150a33c8a96dcc422e0e29d2e3d8670e65d1bc3390725e92755491384cd5c24ecff0bcd7e9658677354549e8b0a2d159ca62a995322c9b11612343439431c27b5389151cee6b1f0ba4ec9dd15da4d5b642c2155b3b3784ba6a22c41e733532877ce57142cecf72d7cc3c4583dc4d537c87b0fa378ce5ea2c4283ea1517531672784c56753b88915ec6ddb19)
(br 118
(k 8 5 15 0x9b1c29089b3cd649b936d9125a0845b3e42a922a6c8a9c19c31924a4a49da5315708126277522a4d637258c915232465b28d0db1b67343867236384e644c4959f6143c3c19f0f288926f45aa50b0711320e879484dd248f9de3bc67c953626c83d744dc9e4729a2826e1f450f62270f67cd448e1687cbc458cf4dc6c59a4e237192370f67c96422444bc97b3dde05b7ca529799eef3da16871de0b6ef3d88ca6eef85a4c8ca4a19d6625e6723292c8dde9b0c2408a4c2c2fcec48483290fb190ef3e87d30c3ca22a454c4c9b94587dfd0e8b8aab4778ef8a91f1c25f588db0ad1c2495de853dc4c25f5b0ce9b77c564620f291f32d4849689b90a535d1256d8a1b86367324a38446a9e5a90a149491648c94c95de3bd37158792f22c454f64dca48785f45c6e32a3)
(br 138
(k 8 5 14 0x44c33e6e408811d6520df2960c2c459298c92d25b39136cf859614a4489ec48a4c18e874a4fa48ce527919431231f67231d0fa1c2c87a467b12248cf6a726e1ee469b6092914792c641f4a211421cfa51ad87d0a29299d372351be451a121fe7793985b057a246a394bd431d5225242c4c4588b9dc3e0e44c2265f9ac8c91d6c3be469b2273b0214f73591cbc2e8cf91c6c21cf23e91448d266d04666b2310a44e6a4dc77c8eb61745f4d677393da9d46e1)
(k 8 5 12 0x1226f25e7b56867ab437cbe5a2274b15a2b4ca22cbb3908b41cde28d073d9266ac509b858978979ee4622c2ea1c37a5e56c97d252d919ed5ae162843c949a897a5e46c53842344a50e4bc3db613729ce70b24a41c94c961edb9ab057b0913648e260ba8b26d0b1336788b2d8490742c7788b2a855369bdb61360f73b43b057a1b68710f48e72ad1133d92341c4cc9b0653da8e473956cd408baba073710f0956881cdc40e772326e26f0939836ce65142a1d472562be4166d90d985cee6a11aa94e454cc5c24243651b4112d10339858b16dcd4918a94ab8421db66291b25447e7329709ee0e25309276e12066d898a531b7092521eef136cf1c25f91ac54606f84a6cff12384c2d82f5))))
(br 119
(br 126
(br 145
(k 8 5 12 0x4d49dac44d62b21131338f505d7a9ed0628b1556c4445d2d0ce46cc49899622a90a31ecafa29b60c27b14e163453db6e6a0f6db0db1ed02a75e9150a745cbd2ca8c8a84dd162e5e99c9d8ae17af53389517af53c88d549ec5195a45cbd3399623391395e898d56224447b579556388129c518f657ac456ca39397b11a2c64969438a8a320f2da3833af4af9c892cb422b5ba192a57ce6da2776512a256864558f6d15a4acb42b6a319c7b4eed3353e81ed2a2276dadce49ca6b53488811628324a7520e5bc6b53b04899162f522a310624499d2c40a9cd615b9ca1d16106b12f5354d99c489533a8db5789ac4ca594f43879070ce3ad0c628cabd08ea71461235b838a392abe727ba28a727707111578adce54e7b06548a8c9a99e62f9)
(k 8 5 10 0x36c838cebd14983bb4568ad89889a0e631106b2bd222548ba4441b6e720de3e9455af9107968a49099ab062e4547d0fb474ec3eaa5da4c44c435b047e10b2d1da60ab4f73b8889dce4103459cccc2933b10ea9a463f351336d82154e56d0e772d18a29713a287b28d2b317cc3c768931634da9657d1c2f696145429ed5f537c85e95e4c58e51531a9be414657d15f31728a297450953dce5061834556c462719))
(br 136
(br 86
(k 7 5 10 0x1451f24bc7b84cdc84cb4949214288b1640e4ca79a2bb4564accde421641950e79a288710f592772d7c88125e5d1022065d206b132860d5460c0cf73743e13250c70b6ed9b8ed0769f50f0f07958c261633c3ca8c609546084a692a3769f43da52b4d164715)
(br 135
(k 7 5 12 0x1154590729276c569e870575db0b43ac43590622a8139abc0ed4e4b7079d81d99e16a70bd4d84867e96bb47cc641ae2a8c9641ad5e3d8585ea1db6a30895184490b419bd4e1dadb0b66b20e830d63d4bd4d83ea63153d4455257697a578599d0ec1083768bda994b38492af42d74370c54a18950e176aa6c251e8af517a0ed62538a91e9964610b2d2974528a3e92a16c769e4a77aa0e767b)
(k 8 5 11 0x135051af40daa385b865ac50a3328ad9494da8e1626c98c2ca584390ab185db58e31c9ba8cadaa629d8f03968bfd241ec9b9bb8647152da136a35e85397453a342347bad835a1c6f83af41bd7a5399646f508c8c74666b39538a7468672128aa46cf242af5889bbb419dea8ca9d8229d3715e2a495212c596cec1e45d8a8792a44ddc315255da52ca29e490aa5eb230c21e4920497ac8e423d59e44c91ced5251442bb48991591a6f4b57d1c26dc22bd691c3231b7376289b1b7377ace4f683)))
(br 86
(k 8 5 13 0x4de2a19f15408818bcd42c59e4dcb11d62b2908b087679bc8b9ee6ae119e05197dc323ad889a446509167cdc4d99e9d9238bcb49c88751a0e1ec49d0e428ea6f848871ee46c10878586f4d9593d839c2e5b199288b0fac10914a64b1926a8ca5a2449b678854b492c4d470b0194a28b2154652483129b6ce4fa4888b93c8e2af923e94883ca64a9095342e2a1461ee8a92c5483a4a28c918abe42924ed074514ba2c9626574458db195223dd160e49d450e65148f7328b258aca458e5f21918a4a8b154848a8a90ca4794c1c329294850a49481484f909b89ca62aa303d9f5218a82a6528a9ee0e0f72928e4aaf878859231511548c949491567cbe32ed)
(br 96
(k 8 5 10 0x36c217479b9292c64f216a787cd452c754386f03796c724ed0b1acb28748be414785cdd7a28c1ee8e9ac3ca38a787887122a39bc2c216915395b273350fa2f5234951c8df3151178788726c5394748d0f43c2e72f514e8a9431ec4be4e6b25290a0e8e4848aa6af924a41eaa4962b294889990b455294892922b2154a1e6e1442a6b3250a38abe43d88d3394721152518a915291b6e0f291159a8a2c5454c9692494a3908244cf4b20f3b94a9e1eed)
(br 81
(k 8 5 13 0x2347c9c27aa06bf0b1c21f30985af48a9f240c3e94943db44daf6173716242d7a4d48993785c55c3191257c86d1162f6b74513631c9b4d48255516e18a8e120e67ab6bd7ac8c0d7394ddc24d48389ccb496c0d9f0927221e4af95e939217372469ba3283836c4c89a171914326e17370d64585d63936314af9ac8e72e12924249b9b8af22c0bb6d7097b5b918af2329bc2ca389b2f68b2392be62a42d151132322b190db48e52456325848cc54bb07107226b242df28c903065a2c56472576a4420ee110ef92127c90720f099aaf42f6862af2926cbd898b6dac3149589c8c59632a1a470b70c5426e4648c1eb8491af616f59c8db10e58891ce57a8bbd429d0a465232870b12251647298abb64b0f)
(k 8 5 11 0x1192528ca2a872bc495da16db68324241a1251458a0c91768bd245f24dc9120d9e24430a0c92a6e9698af957d1c9a9f218af9918f53e446862985f3239d8bd07c8f646a76dce4424ea36e723086153853917358a945455ea4a453cb43d65b5d2323d65aa91619491715048ca62a3d5532576c3c43dc214f0f7c8b10a73a90b4190b9b88b87b862a21f392c448d5243d234d672e124642cde6d9232bc57a0e8e14e7514e8d11b370c746cb673297a81ee6eaf0af968afa2a0c2ba8d54865152399ed5e25a516533b53c3dda85))))))
(br 112
(br 86
(k 8 5 12 0x1ec408a226a859b9da9b20640c7b1357c8f66b2687b0ea3dc8d031acbf1f07b84909889191ec3e5033d048cbf19a9cd672445da07b54e6a8524652e2ea9c7c9abb5fb131f22265b0398999cbe0f6390be854441d50745769130add5e6a2a68fc268b237ec1c5990f2475b03abf4f65f0913dace3e17c49c91a6e8594848a0d0fa2bb4054da66a4d6735b91bf60eaf1357c89e85d9ace6120f64f8384f20e13d368104f37a0c3283793c5b409ee3209b89ca441d15dacf)
(br 126
(k 8 5 13 0xda4bc4c2a5397aa0c59a3e911075393589863a0e2bcf75b2548587b2363e19c33cd60ea72ce4a9350f62da7a578fc4c1ea678986783d1cea31ca714e14f5b5493583cbc8b93559a862aa4f83abd0626b090a35786753ce429e2b130d657c7d232315219c999ed4e4e53126212edb9c9391b628cdb9cbe68a0973d87b538d453a8e6b2328a2bc5792e950ea5f20e6b1b8389b21457a463e1eced13576826dda671a8ed5894761139918a99a90a1534b29d4c9185d438834ab1c2467619cbe19cd618cf6a726a4289b46c4b51b54a92ed33846c8b3397c83a9a5e270f)
(br 81
(k 8 5 11 0x638879b97cf508d97e6f07246b68458df073ec4c4687aa3616a714e18a29e2a67ce626464bd3b42365d76a6f1583a4485911174ed236f58383d4ed2fc1c4a676a70cf8991953cb50a13b53cd48d99e48e2619e53c1c42c4e6ac514e3e89b44c35a9d0219e8119e2469dcb54e7b3c891a16a733bd67218f3713b9c92d4ee6e4e632a706b3c87b9b8ed4d54e1f523070859484665a7c96d25ac59adac6394e5b5233b9cc4e2b0f)
(br 66
(k 8 5 11 0x3d536c722a48deaa70f54d897ccc9cc2d1953c3c3d82e9ed4e768ed898a7c3c9c8af4e6a69acddea830ce54d2e0eacf4d927111989118ab1c7aa2a05d9798cf693abd071b063a9dea2464b97e3616cc7091d4d4e48d52f5054bd46b99d1cea514a2a724441268f4519e33cafa9a6b3991bd42bcc646d8e46d278cc550629c446625668a222a746e72f51164441d553299dc544aa221e453ca68a22ca9a22075aeaa6533b8abb61f07)
(k 8 5 10 0x4642ebd437c5476a120cf37bb519081ca66f558aa442773f515197688dd75ea13516ea72922c588fa29d133b8ac3c48a6636e1e46e322bc67628419bd3b23646e6e29e1ebd8a9291066f17a3391b230a92a663539238dc3deb3918a2ce6e41c7ab3cbe19ef58986f0ba51497cceeb4b538114f2af22a6292f28b377a924628797a8af48e2a5b09bcbc2eabd8a2cd070baaf0a997aa7377ace50620f4529c9514e8f833cd60ebd0834b89acdcba2be3f15053c549220ca705db4c54f211f5794e26e672a6833c9767213653a37314553954bd61f11)))))
(br 118
(br 135
(br 77
(k 8 5 10 0x28b25222214f592c7c19d17130ea42be47aa4aa78309f62644c54c943092154bd4853192547ca36db041f433b06260a28521a1ee267d18292a26f52789b8fd8999c1f5f2a345c548c88ca0e864cc5690a8cc6c8da2e6e484ad28c489522b6963a9594b42795d0b1b8997f4dc518a59eca5d0c9f6715a3645b42acc51a2e4acf1459289baa5ea185114294914992c4ca4c7c9d9f5fa11259d14214a2f5226289f58297)
(br 83
(k 7 5 12 0x20f4513f54bd47fc4c235ea2347e96c3f68a7b8f9250ce3daa45068a5151afd89d2c43915519071eb216091110ac11ea608f5889ed520549ed0b07287114694511a96c4c48c7dfb3b1821fa971a8fd408c128cc610a83468c197846a144bb04de09137bf420c97609466309e3650a8d2d8831672f2267abfcf71b0a3488548a990b06b2234a38c88ab045e88541c45eb0b)
(br 75
(k 7 5 9 0x113a2be4949f2b30db59b0417c2da2845c4deb070fb1924a4fdea1844ee229aa0e0e106750833ac849da267b26a92b6d82a924a1ee26888b6c4df244c419b679a48752668d883a29499dc1c3dc7c4182d99c7b3ac4cfafd)
(br 103
(k 6 5 12 0x152a59ec2348551c6c3190e19c2fabc17d5f1b2f64f3d826a85acaa5170723256a0c24aa91531101f8d9339594b4bf3525b45899190fc54a325f9b8910be4f92c6cf6494ff23516b3)
(k 8 5 13 0x464a915245622ad152c11ea3a88b56c7c9f91622aa3928a323417c6b33aa5820fb492924d5f248d844fe925e445c55f3457ec4c50e261ac48c4cc61ae7e234419ec5751a053bda26399ed533f12a2a50620c5bbd98e7626a4d5521fb459191915b490f52c95b358981f552ad9d97d161599ad7422cfaa9095549222368b236dc1c8d94610a214eab38581f2a4c7e7659c55fa3e52945492a231911f9dbf42445f1fb3b42e2aa32527e8751ea831ea598a959227452331123efd7c8f94a5191eb150a354cfd9d9ae0e85318db21c7a88da0cdf5310f110ea1ac1d9bd0643ab43f50a2141750a92c1eb22224866a8a914309d4fa10f117a9ed52af)))))
(br 86
(k 8 5 12 0xa2cbc5187cbf488aa67f130fd98a8a949492a65f071034d91540c4c5f2fd2a4be2a4359524da2e271f0b34869212798a0498a6af97e83dc4c8f94922b29899f552af0751222d947134db3c9a8915262a44c3c87990c443068b27092c86230305b48517154d822e527d1112fccc1ec8b3e889a227bacc85522444a66636c3e820ca6b27b90aa55e1f22bacc167213daa59f370f64a53626f131152fc1c2f95983cbc9bab31f458a33f4124faa99f93121c8984545f8dc4c9e1fa8114b26f2f262473aa0d675f0a32441cace2b295787b07b59c6c484f6a91354964244c1f4b6b38aa6d9f19)
(br 72
(k 7 5 10 0x4544555f375548d1134962b1919e4662653857c1c91c4c18ce6aa887232638aa9cba45457c2c42e0f4724e46c9b8ac6442c9b8191926e2b2392a8c4960e46889a6d9e538cf29693a16a79bb0483927928b3236950a73987593c8e6215f072631f20e44d5f4715f2d7c847d4693abc8da9e32fd)
(k 8 5 13 0x9726c4b8af9089b6cacc3592e2a566c107b19d0e4b818e32974dbf442cfd24633c30bf4a61f4d6a943945246fd232929fa266a99b9ed5e182632ccdb1ed2f071459695d468954544dec2f5495524963226c454fa26c25c3cabe43377aaa492c662211b8c97c9b2423d65a4c5218c896ca519248754b40f73788c8552af13622c8d83b3d0a1bc97a5ccf1b626d2e67cdd821ec41d6119cfaa911b8c9450fb19898db24646e326183a5c22b1b8c93b83abdfa1150def54955225b339a857c6e324643c8af15f7b549b44dd162221c757e9ec4ee4a46dea5262a0de67c1c2a622f51eb1591b06aa83))))
(br 109
(k 8 5 12 0x7386ab4a78a30a37c8f986ab4de0bb2521aa321b3787a6c3e43cc94758783d9463061ef95685eb04ad35c7c8f86f4a8bd9b896937869237eaf5222f4fd21b3713439a561e244ad17a56c7c56cb4505fa56c3cd626afd0f94441d5f2733791109e60be66aad41c1c429363d42cd0b0d9b8c10fd4ce4a4366e7b0c63a8750ea637e87e9d582b38792309b7a9233d487a37077eac443cc67e88390787bf562851f286b05069707cc955a21a43dfa751251f888bf502ad0ea970ea88911549491237cc95fa7b59abc252857a8f9205fa0f986a166e3fc4a5fe971528684f1fa86d051a0f6c522e8d888a94343d6460a24fa0a3486a6f113e6728541886a6a6f037916727ebe522a7)
(br 126
(k 8 5 11 0x1070bf1708599d52c72aa3d43dbfca29eb238ba9c44d2742d063d447e2e106a70f6af89ce6460f6a7216b309b3aaa73924a899132ce93098780e4678997cc1182c70678784e62e673da9d1b3521e44d0722683b1e7e273132ce6a20c25d064d9d5fe0973d8870f7232963da5e731312eb38bac425e0e2444c4cf0b9c822e95539cc2ce28cbeb10f6af898a32be0f470f641c7fc4cce41897598628ea7b5789d887489754f39918871163dce43a8a7339cc9a8959ea5c418530a6975993153a161ef9)
(k 7 5 10 0xa320e8792cde7246e1ef910b247139a90729d1a3044c6170720e3066aaece425e0e60cdcea1fea7217073050616645d4e60cd459a0eb187bd4859462170710b83a14c1468ea33c2054f1727240a8c9bb066a166cf1193d95985c1c41ccaa35882aa6a1352ea9d22a314e33e36194a72721ccba915187fa8f6523e8d92546e8f3560cdc2cc9b67a0e0918d9373560c3df30d)))))))))
(br 75
(br 140
(br 141
(br 114
(k 7 5 11 0x1c259a4c33d3228e2ce6ef33fc0c152f3388a53b50a4d4d74c98b1f1362f898a0c9b7e89b8783fc4c9b137235288d1594fbcc3cc7946a148fa1e13f6913e1e47d2165efd2529bc3eb299599292b2c543d4f11)
(br 118
(k 8 5 12 0x651664cc8352c44538f2a5af4928aa9666549883888378d73cae483a9d7afd1ae205362bd4e38435d624987d57cb41254b11418a71632d23ebd0fa20eab114a9ec43e5e2569a1aea52cde62346f838aa9944193f07499213e4ac88d255fa23493a7cd783cb441d3e938f89513e2ccae24c87a950755889c44f887abcfa47d2301f52aaf8794e0e4450d0fa88a943f4c64c42a9f44c4c7858983ecb66eaf418a3a733308b9cc3d214d90d23e8790f9cd9c87846c3c775353844e5a10f8fa349a986b25522b31139499f5664cc90c7c565623f458d3483d1c41d4ca645487a0d33b8cb5ae85)
(k 7 5 10 0xa513f2509aacca726d7a243598f8a517a1c49952d644c9530725b45cd65b0d23e4b49694792a644dccd7afd1664d82061e951629b9a8a0acc409063dabd8a2cd1f2f413f1f0814fcb532162185728516299a296c588bd5c8834c9fe2ae1)))
(br 77
(k 8 5 12 0x2f431a1a5e880b164a87b6443db2ed14e87b948698a419473161e21ebd70891ce48f9670f7691722f132cc067aeca5b2a572a1421442cce22424d714352833c450a599a820e228586b041ed8a2e48728abd4289527f45898757f8830b1419453acfe460b346c45ca18491a66791c49888391bfddafd08b99933818a7266f98f899c44a19115ca3f4511f7cb5dfa26e94c4c89a861176b9bc3c529434de1f1115b9bc0c1c516549458bc7dca4b499a6e8f937969c42e4f23a9133e88f98cf61cab31cab938b6422c3fdae4f092c9db290d354a0e28d2628159a15da0b2459bc3d8469650a67117429172c9d4408673d8e11099ab64ea0d92f9d43d8ff3a99f164107b4090a1fe3dac4ea5723e21f43608e1134f6286ad8594de1e853390d11f4297c18c6c97d4a593accd7af3)
(br 69
(k 8 5 11 0x8ad4c1672197b943e87d338a53b4769457292fadc8c588e5528e54cc4d0614538a1ee5272878833b4c56c88d265ca8559c443e9b23b4ff2c4ce222d93b5064c4428cabd246e51ca3390f48e5eed59817ea64294b0ea5c97b5333bb43d842d4c7b7c8852f4d97fc4daefd10a48e9a0ce91966855e84aaf49084aa157a81c55c225b35214e10be4aaf44febe1bea617afd27ed9a3894a6b530a53e9af6b87c4c4f89fa3a732376c1c968ed294fa1f62614aa90992fae5ae20eed05b52b5c76a2711226266ed6bb640b6a56b8fd768ff1724c47272cde2235d133fc5894a856cd2d063e4486b3371458691f7e890a15daff17a968d90bebda986cd0c83a275387832b5dff7b0ca3b432af5fa4dc816c9372f4424e2d987d2d66f3)
(br 61
(k 8 5 12 0x1527d28a125c3011da3b4faf30c5579112224455f13729110af7ea231305557879c45527d1e70d7689fd9c888f3769f421622c51da86c1db22c4c53848795ee5162708a572a14889fa2a71114af33ebb4628af15e88c3dca4b4a3c4c87a5af376cde968312d8f88fc1e2a11124dac8322301628bd19c86a0e79d4c7e8bd4365a2558b1114a11afd436970f2524458b256c832cc51323ef321e79a55da26f1120640e9643d0dbdbcc7ea1e43c8e4958b1372a9c1da7121e60c4cfa384fd1c2415386cbcc1b3013cc79c4cfa1b24f41a948787ebfe7e3cc92b66063cc729fb3f1e7033ca9e96d7)
(k 8 5 12 0x14ebd272ed0e24c61e18b4341b641bc89acc41a95b2e514e8a89197c88c948b97717d25889134564769111899134968b3972a6429485539454bc40c4566194879af7b86b0429c3a902b35e9138892314f2f08343ea71103acc626ff4289348cff09f9988541c44e2089ce53253c45ca21f13226ff0b354e672f76bf443476a965a1f43fd62111b6a95ca2146c90f589647d76a0e261bc819c481a1c7fa068510e529f41f5da13ea596a0dae2f50f0ed4d61f671ca1dad92f61e3652d97cdd66f3)))))
(br 150
(br 121
(br 89
(k 7 5 9 0xfd3285f36a64468fd46d33350fe4d8810f23e54140c9444c8b4c995fad927e101a0cd446825c7d32652d97ae10fd0d940cd6268385b1b24a5c22c4aa6538889ca444cc6894286c9522a51b5f0a943e7e97bf64aed)
(k 8 5 11 0xed111769f5527b1161b31f5894a21a4a94b358397caf94a0e189bb66e8383660eed1133891144d52a53ea1a8314a16daa80852cc4529f48697e2644d032067b206d52f50d9b8ed15449dda711c20fad9768fd6aaa41c5277685f22e38be5aaa58fa6c43d3643cc6226709ecd5a98993e5171dad91ab0f988ed0ed8d9ec7090376a6c10f76c6ea62549b8b92e3e86a9c4c9aa24ad58189a91b1324a1f626ed6c886cbc8690d8fd4d035389b07b83bb5620a66f11322dc25f0f9424de1fa5b6a8f69512f54c732a64b8d9033da9c818209ed629b5e8a91172913b94c1c4cc040b64cd0324ca53640d5211b17cff390b79c4b7299ac342029b8f91f23e9b86be54ad7))
(br 107
(br 106
(k 7 5 13 0x10f133074a487cec84a1f237a81fe070910f9a86f9489f9b50f91891c2491a121b653070e18d838cd6770f27bd6da3f6822637b11220cda46cbe7f43e2aa9087bd4da40d3626481ca487bb483a4af938a944ed1a25edb4c8411ea2251a3dcec978f548ddb1b8783f9bc3dcfc98b6e2a4bd352661c46d4d89b3790f254f7231234683896ca1c9cde11b2597b6e12a7)
(br 126
(k 8 5 12 0x512a48d91ba5886a1e67236a742907a6a644d909404792654ebd1520e625e6f1ed4f095e85e9cc4351b97883d261e672364061e654ccd48fa8e43db610b1f166f58d9453d437c3c5c8df139d933132a91531b21f011322a6371f08222c7b8483da9ce229d3254c4e6ae117a8f82e4cebd1733b838d91733b037944e21534133a2c7b89853af4a9262b98dbb48fa1a2149290954e3e650d94cacc8fa4a47d252f92abd4593624ea7173072623b5730f9d8a1a7c83c950f13386a9db6f9)
(k 7 5 11 0x14b35272f50f54491593bb42990f58972e116211a7917a58c250a13b24f2986ac420d5240cf594a94e22347b1b65048dc9e9a11a93d06762768d13b529b32716735949c5da0de490a54d6762c49dc9dda717cc1c2f5b67c89abe44ed077c8831c487c6e6a26ac51070f11a20c7d2499c711b65edb86862a941ec8b8793506587db47b8db844691b81846a6b2f8681f471b4c846d83b6dea99)))
(br 109
(br 131
(k 8 5 13 0x3f4aa6f0f32f2369788d2d9c49a85b84909379092473508d328e26f62c041327d1c6020b66512f849c53e0851f47176c3e362034d2f44d4b6194e6991257e89f0fb0f2da1416e5e769c646b32229c8549f6764342967624ea545d544d532b4a23012022d8f53f4356535540516163550f59cbb4d5080c24b74d1fa9ca0299918589aa42d55019d93e5e0a2bf646991da4be12710e2a5027a64faa94f888aa4429454c88521cc2fd21a7e858a14c31b1521324c5aaa988cee1e83)
(k 8 5 12 0x43443563114e4589214cc046a911365529f21a436762a535386370f202404aa1dad954848d119fd9c494da988aa38887b65534f7e845dea3d54a836aa6c50d023f93d4342d8a988c965e3f47e9c48a92345e4b3f21b2f22a8d9432367f9291b0ada65fb2f86a0e7215462d1454a46e11b23651a103095e93513538c45c24f54b4cc88c6c469c69efd25e3e48acbe8648c4550d2acbe6a9980a9c2054e194bd202494ca9fb3884cbc9f43cf926a70c041fdf27691b25388814a50926f0f14e2e31b9bbe486a2e11a798dbd4939ea2934511af53c87ece43f4a29f7c93959e132542890c344de5e454435fb2f41ce41fa224548aa4b0d9ba7c388c68d91b3d48dd153e46d45079418fa491eb2597c0492aa62f45ecdd458d91b97c3d32b3))
(br 118
(k 8 5 12 0x4548dc943d6468dc1c4551124e276a77ecc47eace4a898f526a38ced1b13b48caf215fa1671b9ad1c0f6afbd86148dfa15f7b49c1ee62fd588f54ed1b9ad560e8311159a3e3f62623efd2622f66a7ec8d1306510a7d83a0d160fd5c8b911a5b172fd29c1c8993907124ca60e7d11a04983857e8b2989cd50a17ab97eace369f1235392346e4a4dd3b57cfd24648e92b11122bd497acd60e26c528a90f6af7ec4c2366f2bdfa27c38a2cac8de7e8619a9ed53073e8acc1c539ec3da6c2f6667e9c241c7ca9e8514ed5af8851aa3e66aa7a9c6e3e0e28d12f7ea6c14f292f429e3e898814d91b5f4282a6835f172bd7ec6d670f)
(br 108
(k 8 5 11 0x9db15010b1a19012a58a2c61a9b0679ca1e18c50c7643d073b80a9c2cb0d8b9172630d7c90f2ce5e43c52c04b32022cd01928832cc419ac349d8655289f22d6643c91887a0e7701539351162966a670ff0189b1622990678993b21e2c443d02a7419ee2e1ed3527c4fccc22e8a48c205073b538814d5370109b62a6a314ce145b387badabc9d88b54eb74f80c4e2213b539948690d9cc944a93f1f7cbf45551a13f3b868539c4808b338a2c809ed8a0fa950957ea2c7e90193cedf307)
(k 8 5 11 0x46c3e9668d83fa662a8304cbf5669f26a206760d59bced4e1520de4f5cbf5370f07c9c5fa2044997afd8d95f2be3d07b918858da6e1f1f07f7a85eb162220c4194dfa09f62c442ce6a167357a8bb9669988da44f8994189b0ca2ccfa8305b29a7e6a276b7a342cd3e41adf357abf6722c41f5ea29c91ae4b6153358d87d1363ecd4fefd87c4c538af26c87a86a78a8416289ac7c48d1b1b286598588fb3b87c5499888a7cb616c87ced4ec54c891a9c5396613b88a9ccb452923391b0a5c7e476746bd42df13a59439d91309b8faab6f0a63dd86b626d0f24e56ea713a485154e4dd0c4f8e2b384cd5fb01))))))
(br 135
(br 77
(br 121
(k 7 5 12 0x7eb94ed11a51cb30fa59c85da51d35163597eb641dab390af45288911737768c126f394857b0d16d9b87920e862cdda28a89112b95e93526f59022e6b6f44ed30928e3f6862d2bd849642427b5887b7ecc43f65e44dda204e2b36cc947c82e6775511699d65fa0de888799abf5c223431a9c3e9522a6367b1628694314d05ca384215173b03d93c8bb0ccddb1f)
(br 126
(k 8 5 14 0x246e51727296c1e43ca82710f27b588a7408599e51a33c8d6b859cf6a90e2b9152d7038d0d725b70bd4768ea08d3ccc5c23862e1b68d11b7fa5e7a9d433c5d6638438a3572850f623475ac88510b4114e338f6797ca5e0cf4bd72ed9282a49e51cce3dc4c4590e1fe71678ff0f6953ad0e46d91c25986321e968d8e11c2268631bd336cac44cd1b7083ebb5b2a93dc7ca485cc946ccd6021fe8b9b4db316721c26cac4495b66ca043392542966823654f2026c9014969e436263b5238f9ec0b263408ce47c8dc4c8485319c972542acc37ae4a210a84b848f93391b641eca7cd6021af0992b6d1abd)
(k 8 5 13 0x7ac5d021eb171eab3468b952b94e123e2ff412367244886d05f213cf2ed14a468a7708b37686748c3b476b64cf3308718d7a72d0e4a2cc72c6e3e16254c6c7a8faed2661e49894552e11525e92599b6c8a93392d3c1847903687a234a945ea495b23fc3fc5c9da2e3fac4384f2a9276d972d0c5251b3666a1e45129dc23b5f31f3dc441339fa94408debd7f9092028496408128cce2325089ca5357f9f30d1662422066aff52bd5b24dcd91662950b150c6339010f633c954abd6d82e5b3334ec36e772f29e29d7b1b0f68d95917b336d90d2ce3dccd1ba788d06799a366359c9446d0221a99883107718d98e6ef50c6338d9869664d428bd637130f60debd8d91b59c7ddac1)))
(br 109
(k 8 5 13 0x8dc34d90e18a9151156acc64a4d5631114a13126646fd6c892909247316a8aeaab3b8aaa623071457e8895e9411dad914562c44222c5a2af64a28b1126a4a667259b86c97a366630d26a5ec5436480af66ac122a92c446295980d4e5e0753890afd15992a6e40692bd446362225b17a889119ac8445553291294d57b1b0a0bf4ed6c8c58891b26aa49099296d7b2383acc7ea2a2647691a719291558830a0c41a967610942a54868731fe6a2f725212657eacd7ad7)
(br 141
(br 122
(k 8 5 11 0x22e830ea4cacca513203f4cd26268bcd43d87b9891722f315382266a9959c447e8b3116609fabdac860aa42cd82bd1439887122d1a999a921053a664285133351434cd9c4c9311064cbfd528b6ab5c2161a3564214e598b39290786860c36bf39060ce6be1ed1323e631aa8b9dc8552234812d246dc42ce8f251aa44e8e5a4f246c866aed1325896d44c205319d83793e4612a0e29f44abc6a8f6a99a94e0e264b945c4c8653d9f4c515e3293e48c918b127c5493f5f9a9860f314184c92a265064f041925aa4ca2c41ac5aee1)
(k 8 5 12 0x7ec7c11af389853973317e88d5061a3fc59932fda48a514a0f27b2154e2349959bce3e51444a9c16d32b314a9888d053a268a9959c7e22e526e6b9593f60e242850a5429f42bf351aaa9949fb0715220f399ac3676888166c10f28589a344dd6630507539290b39490d2ad64d5a28a90f3a0accfb35065a9a22fd8fbb4429520f23e5214a952d50579c42e4f2854abf42163eed03ca555e112c59a84ac7dda0f2af2a47d0a94a973317e94e0e2e47e963490fd1fb3183abd114186f12a3f572850fd5caf5aee1))
(br 61
(br 107
(k 6 5 10 0xb11c276c7c769075888d52b64384fd4aaf4495326a899132d99a8d5468f512ad5708793b4768ed6c8d51d499425ea7121223ed553b86d72318209daa1047f9f8b1c1d623b44694338b554b3b)
(k 8 5 13 0x3d5c22f73576aa43846c93f39915366f73b88a54929c2798af1c2768ed9fbd4296de80876ac4e25487698ca97eb66263b4f307d9196f1533f98bf49886ab94aa98d98c46f6578f31cb011e676c36a73722a2a5156a83eb845797b15ea986bb4c23553538454ec6a988c1e768306535432bf429c55c249492c4c89aa5ca2229f94ae517afd6c8bd2de44676d917a2a5ea3d5ca445b355238364f5bd87fb66266307fbd883b567e8bcee620ff5f8f8bd36491c9417ad98491322f3b2a5c22f4e5040af612d923d0c3d5113186ccf511222e59dcc4206be1e743226246e1a1cfc708fd1523d9d8ecdf1f4a888cd49791af50cefd11f7991723e14e62f39a93b88b9414cfd5783794c851151eabc15e53a588e621fc1d9be3e23b847a86f8fbb4f2a7))
(br 69
(br 89
(k 6 5 9 0x3f53125e12faca6622e51f2d70d911a85839232b3070a9d260f137ebb4445ca2431376bcc35c1957a97bb5fa10b2f3b43b50a8d1319791f50c8572a662244c9a9092b2ed92b6476c45e74b)
(k 8 5 14 0x2549a8fd5ebb41f6524263ee11fa255b37b0fa252ed162e138895162e1162ed428a96a85c8c5a2b84b68b92c68a57df2ed118ae9fa5266ae105cc850a389b295bdc8cf32224a8b12648a9399191f84a15c2234b126aa914a85768a50e2a96acec2c45899dfa0e2e10a93ebb60e1c4a512abd79c4c4a9da22b111aa314b6aa62276cbe7626aed26b0d7984a8ed33bf4768484faed6cbce260fae11aa951117082a6927d8986cca47ec947acd6b2ed1237a8858a9b22a4b1215da07188aa5ab3b83a0c14a839283b4b97eb66261c21c4ff262f95cbf49db568635476932212f56ac94385320faa56acee5e0faed2e5531c22f45eb564b2f2a628333b5c4c9a85ca162a354b943870ae43b5727137cee0ed7))
(br 157
(k 8 5 12 0x529fad713e4fd4e3d4fd112d56b94c528b97088ab5422499172e18ac466e2945bdc26f45d4e3f56f6bd0c88858bd5c21bd0d0998acdd4e3f4d51c22e5fb3f6bcbc989123e8f91da3b4fd6cc4d06f31117a8d786911365da3b488a52e10ca469844351a62b64869c309428c51ead94c88d1f31123f2914e4a5234a8712066a79c25aa434fd35c7a86f235fa11a5c9bd0ae11c24c8d73b54a2557a819c86a9392e5faed11229c53ce4892e50a25e414cb862b07)
(k 8 5 12 0xf924b1145db245dc34308ba62a735dc27699c70966354b36bcbc8b931235b22044cb949aa122e64a7a9cb43598a5234225c25284f5eb55ae0e24cacc57c3953343599431c28d1c2995394e3f2300a76b9a90d1ea86bfe86d926aed6084c5ca14f352833d0c64d67f316cbfc4d52359be4a09319a83ecfd1f91b845064a35c7d9abb5fb131356c8b11da2e5fa8321abd89892a22ed2522e49abb49ac244266b3792b6566f3)))))))
(br 126
(br 143
(k 7 5 11 0x1625b13228aed0ca990e13fc9e7145acc234b64fcf63547b41ddaa710a5e9b2979173da6c1c5721c51612abd2cdb29f18a52e4a4ce6a4ec9cd5622454d517daaa542e52b6722a4e6cf4d0a72a4b09943d89b259e6721e47b99cd5c3010a29397fa2d6635459d148bbfc6c8d9549ed36e5)
(br 131
(k 7 5 11 0x14e0e2db33ce43d43ecd5c26dc045e898d4dda554adcd459af42e57aed365164e41d5c229d3229d1b2136450cb60818096d66bd6dcbc70a4212d21a393580814dc3010e125a0ece40566af11620c167415ec6dda3642668228a997aacdb69f)
(k 8 5 13 0x3d91c97d1c41b9445dfe384e5b3aa420dc22c5cab917a6c8cf1eb1772c94709b66a8df011b61b281628ed92890acf3117a8a8d9a1c96722232f07b40abc36d119785b0b6db57b846d90957b6602a710a6c9c2444d917a50e2ab3b6e7236d3e132ff08b4cc45ca15f391ea46ece9f17a8abb45162ed93964a272a6a641335939622d90e63887aa6488b053e36441d6d251b21f483ad9d65edb236888815e89a9c55ee180acc4d91622e823d8a1c9422e8b313a89b1fe8b166588999d859a14f5288a70fa29dfe9932a0c9885f579661fe7b4a9d67215b3dabe0226c3da54588854db3c2f53619d17470fb0170841a2c338af3dd1dda1454c8f5589312e5fe2c4b99d96c2e53e3d4831625f7fa2c5986ca35fe9b0ff54939578a94d9edcb13)))
(br 131
(br 118
(k 7 5 10 0x11b15f3309f99c4417a97a3e2599b045893b0df2917a9d89f7cb5e4e11f94a4ad726a252b310eb92da7d1a2c48890b4716647e52d770d1429e520f733548af0a94fb6e4ed9149928d9a38b124b611b35f5492911a851ae35ce2f99389dd544c68f110f229ce22bd0af57095b0b37ca2c9293b7cccc598bd15e4f1e91a13eb3166a73396e6b39)
(k 8 5 12 0x4246ba024cc97b5d0170cd44057a07940c05c21164b13b59d3f1114e4065e0e2b34fb6e4ac51ae35c2f643014465e4453e12b012029da0c88aa480a9dc2d507944921529526c8a918aa711a20daa184419353daa459a34ea28ad71355498b391396c91114e8d90853a368a4f4c87b1bc266f65b0f645b157b2f0834a5326c83ac854a1328d59a7db62629accc3786fae8af9726f2bf492bf352d857a151f0afb3cd66739059d1cea2cdae0eadb166af41d143e94e29cea0e2db6b8b1106234eadb2b65768e1d483aaa2e5e29cb31668357c85c2f5))
(br 106
(k 8 5 12 0x394a2cd4c518aaf2124247b3fdeaa91f26d9ca0daf53968639499c0c3d9fe3fc7f9d686f554a6c36d8a36e6e12f62c464a15b4695f093b46d909386624258af59c93325edb0f61ea6f6db14578a4a43099788babd2f70d0e02a7109213337087b426022a501395371f17a1f4bd17a9f7a84cb14a50a9ce5219793ebd47e0248494901909c47c86f47e529b11b90aa6061c2bd14a6d0f32108362852a8b034dc9470c7e2a2662b7494ce3e12927929a5cfdea2f42da547acfc235ea1bc4696d7b2f6da9c4bdb63d4db90aa612d7)
(br 96
(k 7 5 10 0x8917a8dc844c8f6487262a4ea2b31b92dec4554acf24226c0de9b97c057adb092c2452c04444899299d3616633d4a9b7ab640a79bc855220d362726cd54a2ace6cacc7fa22259284d8f747898a727e3eed)
(br 76
(k 8 5 12 0x2a5011157aa7c8a8c518a31507117a888a42c51214f9154865ef580acc6293113554d8488b15ea1ec8a93590cbe02a70a527c92838c953f110a5c7ca592c058a50c8991f81aa48fcbdead920244c88a0c242755388d8888d89ce45391f9cc05ea25ea1acc2cca73ace440e830144c80c7e2ae11621f4ce3164a18a31643151625498b110b12d9163d8592e4c5152d992c4d062a7110e2234da514e188880c0c368f590c548f9595b66f1197a2c909113fc13e65629014696c2236d469b5ea2c5430f5469b64b1b59b94038b16067b18b139281359893190d6c369ecad8e590cbdfef51ca272f59987990c0636d7)
(k 7 5 10 0x26ddb2517262bd44a4892e5ea610ed928e13b44d96626d4e751fed77a9241ead77fccc81859d7c539667535c769aeff7ac8414ee12265b7a836d1a0e2d962acd3e2c43e8a52a936ed18ad915ee141846acc8909b4198ad9729131c214b256cc048f94a44c62c7db2e52267c9430e299b8462b6602a70c52a6261377ab8476c965e394c53853757a0cf711)))))))))
(br 70
(br 135
(br 89
(br 109
(k 6 5 8 0xbd1da80c448d87521b09a5952c11452c8a97e94b0ea7b17ad7848a2965098f91f0eab986a1459d1fa08869da853a839d14398738d892a160efd26a8fc35329f)
(br 118
(k 7 5 11 0x3cc94a8a7b125608c13ce6e7f18294a8a9f12524b234a5824943ce327b0e620853ce5233520e464f652c6160ca636272f31fab99691907b8cca4278fe4fbce225b19e44552f50f33f58e3ce424d4f33f6962364b54b79a96720a579c8463a43292da17c7f24b4b7a89f08327b1c359fe8f392c8594346781ee5b256395422eae41c2f8e75720db40f71b2f8fea52420ff1b9cbd55285)
(k 8 5 14 0x4da4627245a6636ff05967833efa79a0a3612fa4bfd1b2368b29d330b0a99a8a919e27c0a70b92b3ce629d52997a844e62fd22721494979fa5253624a90d644d531acbd444d9eae889b3d321ae8b54d2636ff2920a09e692f592826b578dd64a58cc2c4d4a58c8a58fbcc296a921654a95e644c47d4b198dca50a2147b2524c95d4dcf7591ea50c94a6e8e4f03cd2cb610af54c9e62644ca158aa70e63cc3cd0b31ae892d761610a794a4a2a6492a6e4dd25a1bce969f0f254a1646c135528594943214a9799fe22e5)))
(br 83
(br 131
(k 7 5 11 0x13312f99b1c868454296c1ded5549314a481429394bc86a72710d597a1666364a9252852228690926a97aa5ab3363814e72f510aed518ed1b30d25231aa43847a97ccc989fa215daa33d935314889c2d54343650aed173392dcec4e42773586bd49ca1ad91061e48fc65393a91994a15db1b)
(br 145
(k 8 5 13 0x15335096ce52992bb49288d93d8a3641edb2a91ae97a364f7aa64272f57788505b42672c504dd9c999cbd5c2215daa31397787acece1768d93b47093b7694aef96899132e110ad962c4489a3642d4613c5499c50e7619eba4447a8cf09a58679c96c3d636227093891b338ef2127152a15063143d4ea225c30b0bd6bc6cde44497bd45106d2a5097aa22671c21bd43b3828e72f52531177c2c51cecd63b44e5016ba2480a645e91313999c7dc3090f576aa4f6d50ba30911a28a2ce5da47cf56c89b28c768ed6cc4cbe1c4266822668123e996ca142fa3e6c845132d933aa4f6fd)
(br 152
(k 8 5 12 0x13510d8bb642990d1364354b4f8bb944d4ff8687fc2c70a172f1176cc6dea9911b728f5858e5063ced0b9cbd5c2a311b7a872d043d8858da65b216742d046d8586127689d040dec79d9edc2fd15253c8fbf48d90d9495752c7922ea93d8166332952b950a0a54850ae51fe264a90994297e6afd6cbcc2127b9d87ec6d524a6964248d8e19dc7cb62764e5e60672eaa4f6fd13f094284c912264a935881153173dcec84a964bd5225aef9cc2c2666b1b7ab540ef3da16aa3be6a112e17a83d94b3b385aa11979d2c2a5aa28edf3b05b4fa2f1b728ef13f4edded596877c24d925a6ca658b11)
(k 7 5 13 0x88939272899112e93db2f312524a5b889097ab54888ce0f5889c50d9c87ac2c96c453212c8f8f59c86fb596daa2f442ddea325238b54c23d5522770d0ed0d79da16f59ca8c47e768594154b55121cb174b48b89642d3b2db554a3548fc448f91f1b296d76d6850fd23ee13faa4769ff130a31d91177a263d5136b854c449c952fd1291d50ed58f8ed86cecf73f))))
(br 77
(k 8 5 12 0x2248f888c954ac1071519b24b4bd0e2d9182999c313678f5384d935cde4b4f507b52b64449ea2f582d733ce4ab8aa1de5543488b947e82f9c5ca7f96c28e4628d9e7f87f8f697bf696f5588c74445199e3796c2f86bce546f55285f19c869ec14e721b68b918db6099ea35e984729da6c8d9528ef1da59434779da7b24acf1b298870bd59eb97e8929ecb91b249438a9626cf79888c946d867ae48fb65daa56093c438e5164d91da22e76c6cb20b23dc6db20b27110d38c4d9e5f1fe9c88d965b26b99d4a434fd3bc7eb847e982870f24363670b3d7285)
(br 65
(br 84
(k 8 5 12 0xde25a12d53fc37b849da943b4be37c1c3bd077e9da294ed86a7c438ed39476d1cb2182a50be4ed4a8b7786dc9422c9a936764d52d215b6d583c441ee0e1ee224288cbcc992631172907868d72aae51ae3dcd4b97eb6485835ca2e1458529db3b23683b84779da4d4ed86a7d0a3849a9fed73bc899ae3bcd728c8c88c1d3246c3bc7e6b21c215da1ccd619c1fa94fe13c13359214bf2f13f98bfdae8b6a8d526ec725e6c8ed86d2cf6f5)
(k 7 5 10 0xed1c2fd0c10b30776c44869fad91ae678ff1b2cf86a148599e3b435b862646d0d83bd42666217cf5216823d4d97f80cef5a5a73313f84c8d986b9443677076787ec2c398739d8289ce16991ae41d0d20ed79d8ed35cc27b43ac46ca22222e52e86bb3d112232919f096a86f2ae1be77070672c9b2d7428590a286b042c90d608d91cb117997483907399c441c9e394db86a153ea5))
(br 92
(k 8 5 13 0x4b43be22305da651335d1de730cf7e8592fa14778a62fd2c6087ea14731da536bc2c889ae2160e3b4d741ca6db1ea1b5fa799253d492d05520b2799af413050a6b0ce1c4e63f47eb047690d6d8ed8cc1ca625b391c27690d29c6c39a9630616ef2f87a832c45faef1da3b6469d91148c52cee861c2fd79c7cd69f059838cf0df3911135e967324a385eaa97e85eb5c5f0e636e1a0518fc8dea6b4c87ea263f5df231391cdfacf1256b90d1b725ae8fd1d46dc94869def59cc1ce219e33ce2d71de6b9ac2c9c2246fd7781c5fae16b8e13cc919faef132d73597d0a8b)
(k 7 5 11 0x708a297dde3648dce60e9f0d71b7095190735c36e0e1471177c2519226d935a94364f51b341358d56d8d539479a2672b648886783bd4f60c25b1daa58c716cc26b1c24e60e038b14be0e2c53096ddebd04b2f8d91fca63bd073d4d935aa53e08e259c42f9ec778d72d9ac0d69f8f8ef88d747799e73083bb4d63b463a0267bd5af391da8688fbb62221c6ac4ca29ab119cb054689))))))
(br 140
(br 114
(br 89
(k 7 5 12 0x122fd15b4fbcc245da9315d4c6528f9317e8c7125ac84f638fe29759a4c6e1614489cc44a626a51fb1f79a14678a72163629c7f79c0c3f69641825259358f73f05f3dc7c92cbcb628e8509b859234dcf73f1c31f24a20c9f2f6382e841a1bcc4a63652aa424b373d9e4fe0e2f310a709e679101564b61cc404be5b70a653f11)
(k 8 5 11 0x10d3f470a8c4de22445fa4346f4dde69b1b28994f54d0d998673b5fa53d2f79d2c47c2e8f2d976837bcd1326f33316231b2266c888945178f9113ce5e21476bf4ea44443623372235d0d98b95324a2971740b16231322e52d3788c0e7e7b0ef338fd8987ed641df1105988c4d0b312f8d93d91b236fd2b23cd11989ed4ea921a55c9b29c53ca6161fc366528ba6c6c90d8ba9c549ee220b21c50a632731733d461ac358f61655f37d9c37837c6c86c2e6e29e6b11735c45030979653335b66965f1b28f8d93799e9b0fe898cf2b66b0fe1fe270b6c87f1522a71e9f88a0de6a5))
(br 118
(br 66
(k 8 5 10 0x7b14425b292f8f6410d998a0e6bac44b5ae3fa723ce426ca94969253187fbcdae9b2624e4d9529390e2d96b85f3283ac1c6ccc4a5868a514af313952890a9686590879194ad792a9c2ca5a1fcc648c8d97c85a367fa389ca627e964a73a84bd16fd1fa756b8fd4a44c4c647e4224b4b7e9653e4356549492d6c4e4a9ab8a92adb43f889cde424944f8a93fc4e5a0f6c71067f24b2d9ca944e4ca8fa5a18e7e916652ccc5e6b3)
(k 8 5 11 0x725f1e65ccb44f98451851a7e520b28344d2d79a944f9e72511621cf37e8f30ca8b0717987b1e6a59c83dd55fa918f9311e61ae714da94294e2a7091929e494a72445257eae65a5b1064a49118e3a8757092d8dce420ccf8d9ee0e23646c8b67ae4246675c8a90c7288ff2973f38ae59f25071599d5fa51a4c19ed707f9c59ef35c81c4be2553838b3c5caa4ea29c67bce6a1374741d0b147288b33108341de67b28c3d8a39485390755106519445393e5979c454ad9))
(br 112
(k 6 5 9 0x202889e6a7088995e6b309f4c89f79837a462046f79c0d11539394457a26c1bde68892f0def3444f6a72220b6654cace5ac5)
(br 119
(k 6 5 8 0x9b30460c2c9284b64b0388c041659e0ea6b8982c5074588899a8b1f0673594e07ba2ccd36bd1720f683aa88ba2c4646fd)
(br 108
(k 8 5 13 0x1558899433c85518889e67b53cd4538a72893514e29ca3118d888a9d466788ba8c41c44f623e6b1ae9b10a831ae21d364197d820419ec43c0cbe20d17110d74287513e8541c2e0f0d04dce56227f3320c19c9ca04bea7a094b27e4f87b53ccc53a0e2214445a3e4e50617d4f1109153d040bea7a08a720e2355328831063da0e8b0ff6b9024d8d741889a0cafa26ff053d3c89bfccef398a0e136c720ea72369f13e839197d0a21ab114367a6ceafd048c1d3e4d89128c8309ccd5e6d71468384f41a7d4a294222237399a99d4a3dd9c8b81666aa513542c25e61e7032144d0f6a524619d4a598897d4ec5)
(k 8 5 13 0x27247e6aa524a0aab341e6a1fc6f4d49996982bd01bd0b2d06f83907338811bcf7250ce4885f166a740cd57b09099cd68a07b62cde721fe4ce128510253d2f5992f60d2c7fce4a226c7fa2cce0de67853d3e631b0529fcd64dccc29aa5858529526fa7862d34917fcde0646c7526a54e3745236296723168a510b945aa63e264598a3af6ca94e4ca38a59492f26f1f14a5b9aa2e5b0d0a2cc440898c4dfeb3a08c10ff1bd164db3c07f2dd7d0a2bf397facd7afd))))))
(br 126
(br 83
(k 8 5 14 0x1de3bc3669b0798876acee29f1670beff6c86ad0c751133a9edde4844ee873509dd0e6a658384c827a64779d49f89d9c3a9c2b32163565aa29b3317ace44f8750ea3d87559a0eb62f5211459c9ec3dc45de2429f0e12a642384f52f4214f2549acce7513e31d3177cee0f551b6778db16617db29f2223d47b38bbca61b7074f43ad0e5f011414f941a290107b29a8a809c5de0ff41e728576c94598f64d470c4c708e127a46b62447b222ed132264ea2cd22e1389070a69da0e9f2763d69654c05b31f)
(k 8 5 11 0x4fd5331c9f12f7a91b6385f21c4c9416a9ad3f07276a9916ef0e19d90b4399e3fccf898753d47b7784d11372a4c838e598b6413f2fc2cce2274b67bd4b2b113e44454bb4e1418709223d4ed4f9ae3e0f59c93f6724e59e72ed139a2b860e21c83943a5a7c850ca4884896e7616e4e264714f9ac4ca0e41ca94fa0248a2ddeb91016c8378ef36964cf5e89fd0c7291751c7c5e8f2ef0f69ca263963e1d45557a5977d140d97a964e2cf5887f8ff8999d27106855ca6c4990644dda04d672f585c95137291324caaa0c54883a0e72ed0998996747e4a4c5134444d8f71f2fb958e28a7123e505ea1397ad064a9919e5cbb4b39013a899272f50e69ca128592b6d3eb3))
(br 146
(br 132
(k 7 5 11 0x9f1b55216d2893d390d636aa54ed514ea30a35e8870c52ca9c19c1ad7a80cbca4c7d4ed5278bd17b450ce3544bdab012d90151a9c4290e26ca75eb5cde18a52d1409e6b5284494c6753819d4e5126b553edb)
(br 114
(k 6 5 8 0xb3110cfa19ae9911710e1bc6219cf70351a6c7783d5329f21627e237b41aa4174854c839a659e23e1072f27c458e44442c8d96dea88a653eb3)
(br 118
(k 7 5 10 0x11122639ae424d3ea9222446de14794bbcb4a9313a588393f49429072e60745111548a0c2c4fc446b89f88aa6d229c10b1353b5c4d9122e60e8715226e26cfa4cb49a851a6c48a1c29d22ef15f33d6653c6e0614e19d8f4916253bbc2e69253933306e27509b29d46878594940c42ac4419af67048a1e062caf59ac7c458836386d9654eef14143a529f167529675c842a0cb3459358db3e0f39)
(k 8 5 12 0xa914e5ea7c5a53edb15b2e4a78f8552e4de4b44c8a79c8712658a5b4f84c904910519594caf672c513e1bd0313ebd0de4ca9e72d577c0447c9a8ea5e9be721469f9bc4d52d80c7d0e47c852a5450a69a9378594528e0f394f8a4b542153f451335488387a5b4cd455385926280a9d4739778bdc0d0715918ad2504d53c83786f53b55532d0b32369f0a76a8b307153a666a5d9988fa9c59c1c53833cb26752b54da164538bd599e4b604cc7e02a751ce5aef5))))
(br 122
(br 156
(k 8 5 14 0x20e276d54da94b3059a2e1635daa2e50b17259a2e0ecf0d6364be11cf6445120bf07226116efa1a3e995ca1c44c89cd532294b31671b0ca35cbe3bd7235d7a36d669910944cd70dea541b546e44c88837c45079db1462884b15aad702fa76890d79da0daa236d72373b2160ea50b28f82c9118fb6d32b90ea1e63646cdb4caccb626442e521c5da2e683076ca7c898de20e871ae3aa0c1f85f97a0e6b1b8750d535d9c405326aaf4da2649dc1db21ded50de1f844dab3f3da363155f8391b47c83bbc77976673b0ef808ff27e361bc212d7ada24ada65ab672d8839ac7091b83cc435b5c185aa838abb542d8f6627513e4fdae898e10efb6c4e2240c3d9365d8dd9ccea72264ecd62365f27e47d074fcedae216890de9b6780fcbe85a7c338ef2c99e9b5e93f40d0b17a3bcda425ae36c6dc7e036711f6bced4ea3)
(k 8 5 12 0x10110e389cb030e5858d784a142a65a40443c7e062df2d85a644d92d808997f8d90de6cc04808997fb5d4e0d9988d9948d9167297fa143154e252e559842b6436454bfe6a736ba653f1b098c260616d8082fa8daf0338887242262d7a284a6bed796c0c4fa6a4a50127c36506d796aa532164b325e598b367a0c29db254a7ca28b3146992a65a36d3584b5d0b070891db214250620729216a911b94a8dae113769af291db210839dc2439af435e1241cff90aa53e25b4b25241e5a8910636921216d742a6483935808851d483ced3e47c850ea4d57b2f6bc241ad3e4bc6d25e36c25ae1ac1ac6e3d27aa54ed52762a6aa8087b0f69b23ea9729211df3b4054e48477a9cbd1dea2a8c132e58f8b3849cc1e4671214c96d4e45d668514e1ad4722f5590aa53f11))
(br 114
(k 7 5 9 0x8fc0d132925b47b15709a932cb56272113e3651f485359789f3854640c40edb3923f35099a7e7247d2981a25ab010f640c7b4d913225521323dbbc47c94bbd36a5136132e18facd8e22441a9444c89db5454cacd3f11)
(br 118
(k 7 5 11 0x139609aa918fc0ca28a2a7eae25a49b5dab132c67788329c51b3c5993142967969316ca7e363546c8a92cd0b471b240d2daace51640caa9af671ae116a541b3c548d5538872168e4d453d5672ef0a79cc7e770714750cb2ce6621ab390a39ccc606366272111635431d724a54e657795544ca385932835672592a6aaef418898ca99d1463841cc6ce41e5b5518228e8a4288b1475594a1d3f11)
(k 8 5 11 0x10727c28e0e20e851ae65a2c2444973010a714e6b9be0e28c4db0451bbc608c141dae28c9dc1d4edb80cd48f91f3867217adb2764e57b358394d282712768490970a8c1debdb682da9dc299026ca56dce5462731f0919ca12bd83cd60229cef0de9f1de1c2998090720edb3bd3f2d88b1420d524fd392ab0702ddcdae48c7d4e06f538a50a72da153f0713e0b74353c7db62525254eef1de0a99dbbc77ce54e8323e02a96e2e1ae76a71125a54e1cd079d85535af5de9f889391de2fa8c113395e835a95b69f0e144c4cb1436c89378f7359ca221279e954e1484338c21ea6b095ea9e02d5))))))))
(br 135
(br 60
(br 77
(br 136
(k 8 5 14 0xf32143663e778549ec47dc2511462b49e814a826ad943c7c19cf60f73543bbd0afd06f3e45cb652a0ad43c7d250faa2be4cf42bb49288fa1c5563e5d449191634508599952e13d91f45c3d85d8fa1e465144feb254cdd9e2c5661ed3315d215e6a70ef5bd4b438feb10a72b69633c13cd630a3e7bae867d74b6464b2ccd0a8108328c36b84a65744dd5a838c8a93f97662e511f43843aa4fe1fca329d0220c599fcba4bc43ae467a66b6cdc5488799c7dc214e4f33dda10e8523e0f6627b42c8b90628d0f2377bd4709ea1fd9e3d420d9e8fd742e5eaed2768fb6e8315)
(br 118
(k 7 5 10 0x15a15a957c93d152467989530a2b2d0588f6fd27b6407aef33e7248e2af514977a3e1ec5699dae3bc4f28d4e09e511474128215b1f3dcd50e21ca706128ab443a8e2a237450faad7c84ccf346c50e92ad27c4d9e85)
(k 8 5 11 0xf38ca148b885799ec13779cc6328fab41fcf6ef0853d8226f567a1566d91e64b4b61253dbf5b221c7f1de670ff3faa4678fe6c9de831ae1af498aa8deab118a3bd418a9332c49ca6a1be46712ce152fd9fbce3e2467b12d2eae48b8cf0fb139aa0c989679c93148c7b54ccc4b6667e83d2627b08791ae6722e4fd24648ddf398aa8dea20c6790e4f1ea8999cf30f535ccf1b19e33d0eb90757e85f18af30befd2e85f1e64f0bf3540a9d0ae1272144a74a96f10ea4c7cc2262513fc35db26dacc48dde7f91905fa2ccd0ea7429353f4d90e1538798d72ea9d0e856291f276ad1de42a8c5988551d062af9)))
(br 89
(br 109
(k 6 5 11 0x8a8f9495fa852f4496360632166a26553251152f66b1f08aa64bd9acdcf6af2223892524b1b15397c1dfa9f11f5e86bc045e91557c95fa7f)
(br 114
(k 8 5 11 0x24af32466c9232035d2dc6caca4a245b2091d2c856bc95eb0b23e3cc13eb27a853b14b71b12f7a87d53e330b42913242f309f7ac2db3351e63fcd78d8aca14133256bbd6163cc3d5fe6b838c859f1b3d8f52a47ac2cfeb108cd74ae8ee367a86c9e63ccfe67cc4f53d87f10a3db3d622141c632cf25ea727c979454f9ac4deb24bd4e4659e7b26e47cf59a9194cc4525e25f5d8c96eb31b1598c92f7ac2d3311)
(k 8 5 12 0x5ebfca090a0d7490d7414cc2c13ea7bf62e13f357c87517c7a8e24bdfa9f1ea679ec7a9412473119e38cd5fb6f42899107331ae1aefd1aef524b5d4c9cc6b9253f4f54fa16160813fbcc465553a98a2aa75314e6445132231922262cc50afd1ae97885cc562f51ea10b2f35dfa1ea4c4f53db1c799fd62244b90c579c257a5643fae62325109888204fef32658a2645393f2f1fc27ce7011f3137e87325e8525e997acd696d9)))
(br 83
(br 61
(br 112
(k 8 5 14 0x3d44cc5441df247e72850bd23a221d5fb6709faa52d4e63e0eafd396861d4e512f839112be3ef535ccc1eb3517a7ace5df1322a4ddea45489a3f2323e48deb317e9e64c48310733106713ce234b0ea35e5a5a48b95e8335dfa2ab392226376889a0e4185ae72811d44460e85aa9ac41ceb1f051ce50ad72724d5fa4e4fd3092f4e4d751a23317a93523ea1906271ae3fcfc98a871726241d179aa3e638a888c7c4ca23151e626b1f7e8ef88cc5cb3b)
(k 8 5 12 0x5e8f93d46bbf4e642b647aa2a3f6760757ec8d7a0af7e811e2b235ed14266b796c3a9cca2a15fb3b7c931514a29c4a28cf6b0e2515ea56cee22ef0d910aef8b8857986c8d77abfc7fc55321fc8fcec7ac54368731de7ed66c23cc8bc6c9ba8677cecbb3188b943bd7a8a88525f3b3591f1fb1323e2165e47d0f07ac8e513931cd49f93f3990afd08591888c8e964e439be442c4676ef0e21e645215fa07a45215de19a2891a7633a8c9c89dce4c70713983a22a920e0519ca22bd919119dbbdeaed))
(br 141
(k 6 5 9 0xf507abfdb29922e45c4653ef32e899395b31128a31498c95b23d492bb5af23143515fa18e72575358c95d4648ca6aa993e28c6d31ce4b70718a264c59a90a27291139b6d15daf9)
(br 133
(k 7 5 13 0x51ae442b846b8d7146e19c97caca2af9121768857c88abb42da7af926a91876c8d15578e121d0a5ea8e7248c91d54566469a9ca7188bbc445ca10a510a357a4451ae5da0852f5feed91c943e51177853c1deaf1ea054688c5496bf5c331033b86624548ab5dfa48c97b1497cc491b5d32102205234dca63599c358f546f5)
(br 53
(k 8 5 12 0x1317997ca1a6a3f5e6991460a297a8c4d5faf32f90128a4d6722473998bd41bce247e7efd03d408de18ca71583b843a93528cde35d8e1bcaf146859c839c7c3194c70a8ede262811b29ec8c2049991cd58a14c89a8e2af910a20e9920dc227cfd7784cc6d40cc454c55cb1114615a518a85690b4323ea37c8a91232d29315838a9152394be853a848abcad21502ed0ea3f5114c87abfd111c2386226cbcc3bc77a66226d988750d97e9ea99132511da3bced8887ea046b8da3bca2997a99e464443aa1488854945daad0e1a0a662b4b)
(k 8 5 12 0x76be44c5c32f14577820e47357092d76c1c15b1f769ca132e59a88541c4c93e0b496c1cde717789f70c4408777c450a385461de8512270a8df24bcc51de7c93570851b870afd98dbc3e4888857c94c9898b077783a8a328c8c2871fb48d751be43786f3150a47ca331c1dc2292f941c8523e8398ddb3909ac45ca1fc18e3e50686fd7687517b839bcc50dea320e8f93f48e829970c542f4de3a8ce0ceed3688a8519cc8d5a1b3230ef91b1436a5e455caff25ee14c8e50e2ef0679186798b8447d31298679988310a6791976234b)))))
(br 81
(br 107
(k 6 5 10 0xef8fbe42b31f3d5de70c8c678f51ee5e3147aa5a3d672e191c6c3e4e13d8ad40838a15da1f298a7223eed8abf41ed62e19f89c90afd0d6e163cec384ad43891bbe3e07d7cab50adb)
(k 8 5 12 0x3b440499355ca122fd1f2c71fddb3b1aa7e8d51ca76bf4708e14f9bc1aa7f9f8ad7e8e5989ee7627c769c35d13e394ed386ba851c3398d8af056a05aa1bdc206aa44c6af76cecd71319e2da96b1c8a891a298e6a47c8a96c6b05cce62a917e84fa269509f31a1433c67b1cde2bcc6538d8fd244989ec919ac4a8633586f4886b4fc54628fd1db574284fcd5137a8bd3b41bd5ef51da5e8bd7ace4a71b709b70708576884c7df210e5e9c33526626448c7e6af98988f8ec1e91c6b9187f10e3fd0c4387a97b153f94c438399c6861bc5ea5a872f86f12d28ad6872996c8a93212247408e14443d5c26f5c9ae1621c4387b390d52c87b150516a7154388c1eea61f47cb54bd07da292599bb42c9458aa6623438354f9a287d24b3376a1c76b853e3b1f23f8719187128a4254588c7c5ea2a3689947df32da994db6ef))
(br 87
(br 119
(k 8 5 14 0x132731326b85c541ae223d53226b1904ccd4853ecb44edfb311fb6b7c87320c3a932122d5769ac264d76b9189924a6b0e64c8c53b55a0fa73106e16ac2c3595348e8a98b6e2a3f0e29d899358a91ab4b23f530f93a83d3e9cc4487cb547cab4fa876d94c96883388419c6721072d111969c4e627d11122812222050aed35c1c102d53b4228be09b2509a3f6ad2cd622ae13b4175c2530e1769ac3b45d1a93b3590711448530d57ca4a48c26647592fc7d5a7b)
(k 8 5 11 0x2327c82b53f0b8abb49798a3d4478890b216c522b016ab844f93b09939b6ca63840aea96dab4f71f0549f48315a5b09f5687d4852313b9abe5aa6b11b5494b319eddb1318a0d6ad0fa5665a25519ae833d534298e7220c9a83ed665acf54c6c3e47a2a642ce4506a7157e9155643595a7d54cedda22b1f1ea8a9ac20ce227c63398f62462466ad526aa9bf41063d88bb454cc71535cec0e63d2629f1d9312a44aace73298f51aa4741c6dc307))
(br 79
(k 8 5 12 0xad222446730717a1da3ebe55b0b088a14fa22ab92db6c7e8b97085c88554bb43b572e18d810aad339cc85a0e19d073896dde2628f92c26b1f7291f778acc7dda5e96e265f0e23953246c289c4997a91b111396621db118acdcef1b688c1d0a1c2175da715c89ab6c729de6d90a7d56a0c448e241c839c4455c27aa25aa092a2b4b88bbd1f1b7074c8ef1da715c83544caa6230711122ad57284cc44eda58a96dc7d5a6b)
(k 8 5 14 0x25ef51327d10ab91ae0a4c56264e60eed1490b98fce5dad77e84190af3628769443b4aef92464450b6b222445db0777ab450d323bc6ba141df1541a6476bccfa3bc35d1170a1488bcd7218a9ebe5111da1f5f23be23151f262a1489bcd5b4b1520ed56c667e394969f2d50896a859224429f6225c9191da85159466aa1fc3696cfb115695dde35422af91ab2d77ab45c8b9638455da212ef7ca155a2b5aa3b6bc2c22a477e876c45de4542791cd7a589bb9423bd552106d50ef98b9470841bb62220daaf54486abbc3f5e617cc7768355caed276f97788abe45166ad526c7c2f8f93b5de85054bb60e1634510a47dcb3b77c455a7b020f096ac4512099215df111ae4288533c1cfa5c8d51de83cd43d87b1def96b8ef29c7c7687d7ca1409e531aaa299dde3b49aa0e0e99c455adb)))))))
(br 136
(br 119
(br 157
(k 7 5 12 0xb129452aa460899112d5305521cc5493142a2d4a9f1aa7c8d5988f94c66eaf1ca62894b06aa3d453a645492960d5462cb662531124c84d5ab6909f6a95e52cb6620d556cb5f222c879187c9cc57853be4e25b29d0c408a294454d55aa3b4aea8a40bd6465744aaa454902ed96c1c5792315e246afaa9ac48c76be55e7d0afae95daa9696a831dca6adde4731a5842a9c1e91c58881162f9579f4b67b)
(k 8 5 12 0x2c483a7c9f8f627e671eef69b07b5797f1c227d334308bc955e7bb48a70b29b15e5393621ccf7f09e578a7338b7a7c27d4e712d89f45d0c43898a1d52515311c54e1db69579eca22645399c4c8873396c8b162538539ac9a7b32d2c5390e264316ea879f843c8c1f8574c8ad5d45b43cfcce10a215536727e2b62b5529c7281650b15aa8ad27ea76294c456aa1f4a9212aad2d3e15b4b3e55e3fab8af1f21eac1338d52b4ae87121548af10ea9918af368a725a8544b844f8a72c35d2884494c54a2ac13283e50b3196a66870b0996294b454fa1f2459f53e354e12648aa4a35662455319b93783a7c3b4893389a4dc7396a1d521b562db))
(br 131
(k 7 5 11 0xf51c26aa151514a46502355194dd528aa7c29531a18a3cccb69ea6ad0eba8ab3c51dda978aeb1cd596a6a36425b7b768d545cdd520d6a726aa915551e7250e8aed094d54578d709ae83dcd552d50ba112af042d56522e45d98946ba169989966b1570cec2e5c20e6d548c48cce399b3555493b22a6a86acc66ea910a76b853edb)
(br 155
(k 8 5 14 0x13106cd568f674fc728c1d0db20e2f384cd44d44c5b2c5798e51cb351da72dbe16365b67314e0b6bcdb331243597288b42ca52b285acdda6da1426cce3d9fe22c848ed4f8e53dd2de61fe9aa946ccc6163044ccc44c616876daa42a5ca628e5528d56092d7cc049890a2bc5155acf709394944fd523e53f2ce9f2d7689b29e98885564166b2ed2e94562d2c59a6262aa5cb190470c56794a85448a5194628c567a15324fc98a955242c85a37550bec8426c7b54da5829f890ced9f4376885972cf70bd40f72d708a92936d262264bae1054da6862a65eed7a87087d76943608e14cbd61642c96c042a4e18087096cb397a7db715)
(br 89
(k 8 5 12 0x9cd158adb24694b94628a9236a5266c50cfaea625d7290b46ddb1918e514ed0eda3919679ec7698b231da8b8a754bce963943959e1cb293599c27e96f385862a7db72523223731628acd2c8dcc43fe36a51257f8a54592f3db3c988ac9764af30f64f827e8323808f55164a33c9f175458ca65ca33d2f172a2c949299ef576d0c29c81628294fef32ba968f385d1dda214af17499728f331c768ed3d8769fde68bd2c2bdb23cddb0b36e4a2648dbb5eb4f)
(k 8 5 11 0x13b17f7ab8476ab472a0476916798a58b9fc7692d6c844bb4b11dab97a8a538498b6632cf0ed7a87b464ed1da8cb66fe87071568b96c9170a992bcd6245c76b0445a2e3b64af3528ed1c2569ed8e1b66c9ec8a8d9286ed28c94608d9a3a164e4f9305e6364f71943d3c2962a0c596c8dc24d4e513552b15b23b479cb4364fe768a2b94d9628319accb4b1fe3b53f0b928ff314769ff0b0e59894a4cc6e323fc8b8c13dcec394c56cc6c79898bce963053185c948582dcecf642cc51fb318dbd4609fe628ff1db3f8587c9cb5318aff8dc669ea7)))))
(br 122
(br 106
(k 8 5 12 0x12342c288e60a24f42a643992d25a778ef3991e62212511cc439b5ae8913f6b91346c97ced8e204378810e8813dc8dc3390ef9190b6790b28f2d216cf0e177c8cc2246ef2ca12af0e608598a9ca587f42b5d328493f50c629332771b25a9a836b3d8b2f45b5e72a50ea14a3d9af592463db86421d43ab8662091d0eba35e7b212ba595ae574c250e7b311374f63648c52cf6760e189c8c9d9fe70d0c9286d7fac2d79c848d2b5d28e919236b92c48e6627eff6bcf6636928939424778ef0ded7918758dcc48dc86aa24699246e110797876c1ce62947f26e83a7d164dcf73b1437798a264a56b899b5c1c9c34398c2c2bcc75e5553142966a266f2d7908d74bca1c8e7248c4ee6ee198c6e5aa9)
(br 112
(k 7 5 9 0xd7121548c2565171af231126196cc4116d722b37a0867b5c4ee2b379681947b54cc636992862e45cc4cd76785cc5c5cb3c3e8a94ac4e4618ea92774f12f05f459bd3554b5e62fd172214d7548588309ad4f23139768a798c567627c57c8c57c84548af91cc49c8a91fa2bc973132cd63707)
(br 118
(k 7 5 12 0x1232b254d532d030ace9e50e473926a3bc9caa47794e850b9969c6760cea906340cd637071524cc32d2d6626d258a8af8bddbe872513550e4a3d19ea2a149d8892e536166b985c56822473b0fb0b0a4ace4a2cc53bbe474b05a5673592ccc2862ccc729ebe4eee25114f29f3baa8c78387f152c74d6d26386c6e7250c3ec8c2a65e5a467a96873b28613c8909e1b4a2a9b4c6e42c1)
(k 8 5 13 0x1392bc33daeb341c6c885b6566c12726cae2968d71b33129e2cdb317aca0e45c19f359bc2c85b5c8484faa5358bbbd82a512324b0b6c8d7262e5548d70ffaab666a262a907b0feb3a187f9fd2d53e6253c7310b3fa1682d922aef7e93b83ac441e763951627c29e374f236e507b60935135b4d2696ef8b8d729e89a9c6bcbc6b8a7262d79ac6dfe14f312bab12620eb25588fd4e4538ef2a58203fa5a8662cc5af699a9946b88db5d2f52844850c96d7598d72c59f499acb49b8b322a27d67437294f5bc2f9431feb78d72f278ceb31399296f394ff143b7cb5668b6bd061699))))
(br 108
(br 118
(k 8 5 13 0x48c29c96551f27d294a18a1cd61a11bafa9ccf929292beacc958e14f352869a84dccd43b38c7a7c96721698dd0c59e374f2369dc348d88da873586853ab31b1363d944a4887a7935acd0e4b4b2790d15f539415299f2542b04af99e2e4cf08dcd6be2cf5f85d0d6614ec11025a4eab3a78754fccf6b91b236b3067ace832525a1f682a90cf5064a85898a9acca58e6cf8cbf4968a5282852a6a9908a912d59cd65229467941a1c4c42d4a6b19e13f0b9b97ba189bcd69646c3f8be4d6534b898a913510a5fafd2c8da9c729fe9eb39294b03faa63629c929fe9624a94d2ca99fc494489fcba51cf769a7acc92a723d89c93f7742a9632f323235d5242886a7c928a9968a7566735f15354ca6363f4876d92d13f48e72fd07135e52868859baa67707)
(k 8 5 12 0x54e02990ba0a58dcd5f2f319e33eda48898ac489a9452d4b1922691854a4b4180a66362cc7129452a6c89dbc599020a7a789e9be268526254a173552c65e6e522e7c917166db16626ab38b898b15357cc6d323e422e654c9021031753cd58236c96be60f0d0739687f35d07063c958220442cc5aeb3236808c14c5e67fa9c918853054e305660d6c10cab32a86b1945399e35ce6b34886b94e35d66850856399e18d4e29cd714e17dae4b5499663354c9172620a93d8cf42cc682950ce4d445eb29a87521685a0c956622d1b16642bce267f14b848aabfe83195883fcd51b48cb125a91895145624ed4f391438684ab6e0e11b86ace96731ae46c8dcc4fe5884f5334153a15f2fd))
(br 87
(k 8 5 13 0x10b10b97ca454bf45a676858754a52554b548a8c57c8813e4f655c4a62a55df25b20207e517c9edaa162fd0857ebe441c5296539809397e90703d3e9ec838c798cb5f2d59d8f922a7cb5616ef08c9468648c8ccbcb619eb30c2a1bbca49159baa4f6455291418aa5313139b2c95aa2cc2b5668c95977d0e163bd2f0869ed5343152a18a52864e4fa7b77b544295277bf4456a60821f65a7b3092d14530a7242ca5de4548ad4c8aa72cf7e8612827d2948688ada6c60fa6b2730d309ed53079d913153070a9948a9898f98698442a32494961eca90d554c4c18d0b1930cb636ed1236a9150f74f9d8f98c842d1b62ab4455ab019b86287ba1c8c98a162a6864eca6202516966b3db55de0811eb547ece515054de5da514ed918d58a9ac9a84b378fd98c6e0ee1)
(br 66
(br 150
(k 7 5 11 0x8b14efd2761adf307029e72d57e9091ab312b46aa95f2ef2124366e3e4a5778fd16661838fd0fd8dd3c52bbcfe294d5162f9162529077ccec7c883aa5fa3fa65aedb1167ea36266fdaca4614ed515acf06bced9e91bf49c917158987ca9cad779158cb8446e9e9488da92717c91b2b3255488b2b30b0fe3fbf8355ae8b1671b1faef22a294b38dc66a607d4faccc22cd9eed)
(br 157
(k 7 5 12 0x36c91bf458c547e94e679633514e58bb45c8e52723169233e62fd4c962252a508989867c4e52ed0ed4a53989898b860f150d562c24848d79c8b1162cf98bf4a37d1538385499e3854ed5848e1058ce646ef084b84c267c1dfa26adb424529076dca61b551aa7c8a97e833dfae114e67bb62616250d1b52b949bb6c728e554833d367ba1bb61a10d455daa91da2e5538ab8467bf60f41)
(k 8 5 12 0x14153b546dc1c495231ab1394925a09592cc8d9fc948e15cd542cd734190b9446d232e66205c975c2651de6a8b12a5c2519c898de46d90767ce48987524725729319eaa682fd1257e8e1628fd2c4ca2943bdfab11fae10a536e0ed5aac244e5fa29e2a9e91b26e38627151079c88dc1e6a98bf4ca172e11fadba0be43f42962b0b779310acacd159aa649b8265af778d92129f77129aea421051354cc5e6a5728f90f65cb9483c55c3191668491509f4cbf60e3f40fb198a8a77ebe5de1feb316648e36b116246dfe48cb916d1535959c661699728a712390b945c8132659acc6260a99ac6e0efd70877c843eca42a8a96bc943e9122ccb1be994a59fa9295383d045987d2892f949c209f59ccdfa83c65db49)))
(k 8 5 13 0x19ead1aeb115a29cb9328ad62b844a46559972ed0cf4f90953b54539ae27e1648d1b21db627ca714eef9d9cc36e1a1358cb84f320233ca770a658a2945c9c459bcdda19e4902f98438a049233dc3090f99ba9c3899e41ce6a56ad743e41ee6a42d324edf2ad77862a6a991fa53d5af90b33fac5b64c433e273519ec5708a7c6c53cec85a9e173079dbf459bcdda20e9798adb2324951979bb54a31d090ed9ba9c9b9b67c9daa56ace46d8f913edb5690b119a1b845c93e77a0edb4c9354c441e6b3b2b476a95ab15)))))))
(br 108
(br 82
(k 7 5 11 0x5785529e2e81102a682889b46d4f11a7849d4f117f840b5cf63fcbaf326a2272922f6d15e7b888851312a4df350ba4d4fe19f3589c2c678a7db50a3d8429fccf898bb1179b9449c859ff39328493e83f99f110cfa392339988319243194e26c2b99dae5909f1ff39798f320ed724347a69f444e47254293f394a72469486388abcf6ed)
(br 118
(k 8 5 12 0x22d4f6b8fa2a9bc4facccf24648d6624725296b3678871bc51d23af99f2519e1671ba088733e46e533bf44a84f9757229c85d3cae97e0e26c1ae8b38d2d9e4b4858e58dce41d4faa919e33e262069e0ea650cf898b2a87674d69f252ed2d66f30b129e4644c89c1c4587988ac4be46c85b94127118582adc6362631b28f1131cbf4f10b29c91bf68683cfc1f66238a7d668504296e26444f3088ace72cf998552a4ff918cf1ff1348d364444c6e26f0a717d8eff152af8d85562279d3c89cfca987514f4d7e9e6ff2228991357b3e967b)
(k 8 5 12 0x2cde6e5107868b314ec19aa0462892b3c629ed5e12d534e53dabcfa33c7b314a6892c4c8a41cc11ecaaa70cf2a94d0dee522692954f6afa288510b0d18a3890d3152521b6d539549f8f34b53f4f886b959e1fc86b047b09e53473b3d2c379fe3fd3f1b5395f31166ba9750fe4186ae4bb1126a59846d6638a16221171113942c2e0e48d1707d16cf6951232cc1fd361670953696cf388278ffa5b3cf67512327f112f8de17dfe236b33fa15fab1)))
(br 136
(br 114
(br 82
(k 7 5 12 0x33c679c4388339f52767a64318b642cb6ccd5e45c2ce165111b98a82493fa141bc927b077ddc33cb25b13e67ccc53857abd3c4fd4c3789c9bd4e3cd8f4fc6eba1ec2154e3d93452e6e3cea76d9a8991c427de6265175da2c4c3f84d2487f458a7bcc165e64d8d8710a7aea661a5d)
(k 8 5 13 0x7d0fb371df1313e2166f57262a90b67785b4deb624b3785abc27f139c9594fd3731cc20bb370879fc4cf208594a2f13579524dcbfc4c4290b9f8859bd5c13f134caa44de164deb63bcabcdd0aaf9197c779131de4f43862cdd5231cef0ef89cfd4e5144962f1306f24cc489d6c5966697a4737579ec3852f1c30b3f83dca43db855e46c2650a42e97374f89ba7c2d8af3d84bd4e654cb858a23646c79c2e6e9f0384ff7749d3c5166b3f89893bcc86a642f89f79cc40fe1fcae93a785f2665ee12eacc1f53224ece929172b292a1d5b3d87d13f331fe161fc3896c3d87b2e8fa794d828a6413f3779d9d25127174a28b07f8987084f3e925330b1334bcb616e722b3254bc496531307f37a59ed6609f2fc2cb3a6e899ed5ecf))
(k 8 5 14 0xf94289b27210ab1a3d2e8a1546b1f44f93163d543e4a74d9163dd1646fd07b3088b2d84596d321671b9a9574dc9c8ff4f2bc4bd4e4dd5e7b1354f87b57b3c0ecf61944f99e5b4cace5a2cc4dcf6af27219d165b09f5392326e7b57848d5e279ed0249065598a72ce9e0cab367a668ae110b1165d9c94f41ccf7987909eb118ea93d8551c24f8b33f8e1638858af99cc4bb391f248d8efd15e35931598af1ad2a2c47b1623dd4cfb2d428549ec1f65a1ecb31e65918f2d9ca16ea126c717c5691b79acc1ec53c6dfa17c3d8f4b646c3fc2d266708b91a5acf17224c2fa6ccf568792c4a93da56aa3cc358549acab592e64a44c7b11b9683894f42aa5e67f272278813d92d9499e0e2cf25a9f79ccd4aed))
(br 87
(k 8 5 12 0x3e47b1f283c2c67a5e24523456162ae5f226cf22a4dd9f0b9a9fae50ea83a968585106159c8c86831985677126253cb63616628aa448d662ce5e16743409371448acbcb74b121262909d4c221dcb0b0be16d535987d05b30acc5987d4987d40946bf1b56915286fd534394b71310e7e8569549aa633967ccc53459d266e44d9f4b0c614a456a74d10b2996c6cf6ed25e45d2f1019ace4f61ec212b39a8cf8bd0c4a5672fa58ef28b430b335840acd373dd6e4650c628a5ace5e212b3a1cde161d442c2d158388541c2ccba42c5427e1626aba9852742b1636e1)
(br 73
(k 8 5 12 0x1c276cc492be4384ed9cb3cc11f276bf47692f7798228aef7e9431ca33cb67d306932325e89833bb4ef21a5f438ed1db2308abb49f4367982162f90ef918f62e59eed7edec05f4fc4e465284be529922644d0244c89a6652ad2959e33c54e27397093726f250b3af937678cf27dff4316692cbc7f8ff4dc5cc96274924627c3f8cf33ace5e638bfc4ea6263137fbf5db4b0f98a85ca15c2244850e14f8f9384fe1843fa2ab9a4ab5da19c3394428903151c2b307f4288a967250d7529672f94859cbe1a9972c2c5993e3f4aaa52c714a59a7dda10ab90b12662a45456cb662395667f05f41c7f5684a5caad59a7dc31b)
(br 66
(k 8 5 11 0x3e4a285c9bd337cbf48b81f65235e17157c82b696f97ebbc3e54e54c83a9c8d92f91ae62ae105f3790b22b351ae22cb34fc8d32173151ae56c8dc20fe31c2c53dae4a6fe132a7d0490d64bb1b1293f87f0a93fddeb24843f93f2989bcd4ae506bbe62a14ef97e83f97248ca22b29f1ae1f66a4959a65ca0f6a715ae57083da9c4bcbe1bca23d9f4548fe42c85cbd3eb32e27c95389bf46b9662735359eb685c1ddb4920e589370feb1266a714e99bf5f222c8d8f9538f7532733d528a51fa85be5de14e7b1722e637157085894c6b22a2c4cad70a77995d6b89f22a7f9b8fc2369f599841ae52c563614ef97ec9c2f9160be7f2e22cd8f158d84bcf7657ed4ddb2d)
(k 6 5 10 0x14b2c44e61aa51fa42df233d0b115409f55aef04facd0b8d80ca9f79acc8b89b9669f216cf4084dd3eb333e6aad62b848d8a54d4c7388d719e35e372f7e87b29629737b8acc248f638a95e6ed))))))))))))))))

end OMA.CellHier0d2a0592

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H4_R9.H4 := by
  intro c lit0 lit1 lit2 lit3 lit4 lit5 lit6 lit7 lit8 lit9 noRed noBlue
  have hn : ¬ OMA.CellHier0d2a0592.Goal 216 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
  apply OMA.CellHier0d2a0592.closedCell c hn
  · intro x hx hbx
    rcases OMA.CellHier0d2a0592.r_bits ⟨x, hx⟩ (by simpa [OMA.CellHier0d2a0592.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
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
      exact lit9
  · intro x hx hbx
    rcases OMA.CellHier0d2a0592.b_bits ⟨x, hx⟩ (by simpa [OMA.CellHier0d2a0592.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5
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

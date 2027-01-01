import OMAStatements.S_mo_39198_c2

open OMA.S_mo_39198_c2

namespace OMA.P_mo_39198_c2

open scoped BigOperators

/-! ### Tiny isolated `ℕ` arithmetic bounds (fast zero-context `nlinarith`) -/

private lemma bd_mul_le_left {a b c : ℕ} (h : b ≤ c) : a * b ≤ a * c :=
  Nat.mul_le_mul_left a h

private lemma bd_sq_ge_self {v : ℕ} : v ≤ v ^ 2 := by
  cases v with
  | zero => simp
  | succ v =>
    simp [sq]

private lemma bd_1_1 {a b : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) :
    a * 1 + b * 1 ≤ a * (a + b) ^ 2 + b := by
  have hv : 1 ≤ a + b := by omega
  have h1 : 1 ≤ (a + b) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hv hv
  have h2 : a ≤ a * (a + b) ^ 2 := by simpa using Nat.mul_le_mul_left a h1
  omega

private lemma bd_vv {a b : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) :
    a * (a + b) + b * (a + b) ≤ a * (a + b) ^ 2 + b := by
  have h1 : (a + b) ^ 2 ≤ a * (a + b) ^ 2 := by
    simpa using Nat.mul_le_mul_right ((a + b) ^ 2) ha
  have heq : a * (a + b) + b * (a + b) = (a + b) ^ 2 := by ring
  omega

private lemma bd_v2_1 {a b : ℕ} : a * (a + b) ^ 2 + b * 1 ≤ a * (a + b) ^ 2 + b := by
  simp

private lemma bd_aa_ab {a b : ℕ} (_ha : 1 ≤ a) (_hab : a ≤ b) :
    a * a + b * a ≤ a * (a + b) ^ 2 + b := by
  have h : a * a + b * a = a * (a + b) := by ring
  have h2 : a * (a + b) ≤ a * (a + b) ^ 2 := Nat.mul_le_mul_left a bd_sq_ge_self
  omega

private lemma bd_ab_bb {a b : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) :
    a * b + b * b ≤ a * (a + b) ^ 2 + b := by
  have h : a * b + b * b = b * (a + b) := by ring
  have h2 : b * (a + b) ≤ (a + b) ^ 2 := by
    calc b * (a + b) ≤ (a + b) * (a + b) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      _ = (a + b) ^ 2 := by ring
  have h3 : (a + b) ^ 2 ≤ a * (a + b) ^ 2 := by
    simpa using Nat.mul_le_mul_right ((a + b) ^ 2) ha
  omega

private lemma bd_b_av {a b : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) :
    a * b + b * (a * (a + b)) ≤ a * (a + b) ^ 2 + b := by
  have h0 : b ≤ a * (a + b) :=
    le_trans (Nat.le_add_left b a) (by simpa using Nat.mul_le_mul_right (a + b) ha)
  have h2 : b + b * (a + b) ≤ (a + b) ^ 2 := by
    have heq : a * (a + b) + b * (a + b) = (a + b) ^ 2 := by ring
    omega
  have h3 := Nat.mul_le_mul_left a h2
  have heq : a * b + b * (a * (a + b)) = a * (b + b * (a + b)) := by ring
  omega

private lemma bd_claim31_1 {a b i : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) (hi : 1 ≤ i) (hia : i ≤ a) :
    a * a + b * ((a + b) + a * (i - 1)) ≤ a * (a + b) ^ 2 + b := by
  have h1 : (a + b) + a * (i - 1) ≤ a * a + b := by
    have : a * (i - 1) ≤ a * (a - 1) := Nat.mul_le_mul_left a (by omega)
    have : a * (a - 1) + a = a * a := by
      calc a * (a - 1) + a = a * (a - 1 + 1) := by ring
        _ = a * a := by rw [Nat.sub_add_cancel ha]
    omega
  have haa : a * a ≤ a * (a * a) := by simpa using Nat.mul_le_mul_right (a * a) ha
  have hbb : b * b ≤ a * (b * b) := by simpa using Nat.mul_le_mul_right (b * b) ha
  have hexp : a * (a + b) ^ 2 = a * (a * a) + 2 * (b * (a * a)) + a * (b * b) := by ring
  have hm := Nat.mul_le_mul_left b h1
  have hdist : b * (a * a + b) = b * (a * a) + b * b := by ring
  omega

private lemma bd_claim31_2 {a b i j : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b)
    (hi : i ≤ a) (_hj : 1 ≤ j) (hja : j ≤ a) :
    b * b + a * ((a * i + b) + b * (j - 1)) ≤ a * (a + b) ^ 2 + b := by
  have h1 : a * i ≤ a * a := Nat.mul_le_mul_left a hi
  have h2 : b + b * (j - 1) ≤ b * a := by
    calc b + b * (j - 1) = b * (1 + (j - 1)) := by ring
      _ ≤ b * a := Nat.mul_le_mul_left b (by omega)
  have h3 : (a * i + b) + b * (j - 1) ≤ a * (a + b) := by
    have : a * a + b * a = a * (a + b) := by ring
    omega
  have hbb : b * b ≤ a * (b * b) := by simpa using Nat.mul_le_mul_right (b * b) ha
  have hexp : a * (a + b) ^ 2 = a * (a * (a + b)) + a * (a * b) + a * (b * b) := by ring
  have hm := Nat.mul_le_mul_left a h3
  omega

private lemma bd_claim32_1 {a b c : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) (hc : c < a + b) :
    a * (a + b) + b * c ≤ a * (a + b) ^ 2 + b := by
  have h1 : b * c ≤ b * (a + b) := Nat.mul_le_mul_left b (le_of_lt hc)
  have h2 : a * (a + b) + b * (a + b) = (a + b) ^ 2 := by ring
  have h3 : (a + b) ^ 2 ≤ a * (a + b) ^ 2 := by simpa using Nat.mul_le_mul_right ((a + b) ^ 2) ha
  omega

private lemma bd_claim32_2 {a b c : ℕ} (_ha : 1 ≤ a) (_hab : a ≤ b) (hc : c < a + b) :
    a * (a * (a + b) + b * c) + b * a ≤ a * (a + b) ^ 2 + b := by
  have hbc : b * c + b ≤ b * (a + b) := by
    calc b * c + b = b * (c + 1) := by ring
      _ ≤ b * (a + b) := Nat.mul_le_mul_left b (by omega)
  have htot : a * (a + b) + b * c + b ≤ (a + b) * (a + b) := by
    have : a * (a + b) + b * (a + b) = (a + b) * (a + b) := by ring
    omega
  have hmul := Nat.mul_le_mul_left a htot
  have hsq : a * ((a + b) * (a + b)) = a * (a + b) ^ 2 := by ring
  have hd : a * (a * (a + b) + b * c + b) = a * (a * (a + b) + b * c) + b * a := by ring
  omega

private lemma bd_claim32_down {a b cbar : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) (hc : cbar < a + b) :
    a * a + b * cbar ≤ a * (a + b) ^ 2 + b := by
  have h1 : a * a ≤ a * (a + b) := Nat.mul_le_mul_left a (Nat.le_add_right _ _)
  have h2 : b * cbar ≤ b * (a + b) := Nat.mul_le_mul_left b (le_of_lt hc)
  have h3 : a * (a + b) + b * (a + b) = (a + b) ^ 2 := by ring
  have h4 : (a + b) ^ 2 ≤ a * (a + b) ^ 2 := by simpa using Nat.mul_le_mul_right ((a + b) ^ 2) ha
  omega

private lemma bd_claim33 {a b i j : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b)
    (hi : i < a + b) (hj : j < a + b) :
    a * i + b * j ≤ a * (a + b) ^ 2 + b := by
  have h1 : a * i ≤ a * (a + b) := Nat.mul_le_mul_left a (le_of_lt hi)
  have h2 : b * j ≤ b * (a + b) := Nat.mul_le_mul_left b (le_of_lt hj)
  have h3 : a * (a + b) + b * (a + b) = (a + b) ^ 2 := by ring
  have h4 : (a + b) ^ 2 ≤ a * (a + b) ^ 2 := by simpa using Nat.mul_le_mul_right ((a + b) ^ 2) ha
  omega

private lemma bd_case31_sum {a b s1 : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b)
    (hs1 : a * s1 + b ≤ a * b + a) :
    a * (a * a + b * a) + b * (a * s1 + b * 1) ≤ a * (a + b) ^ 2 + b := by
  have h1 : b * (a * s1 + b * 1) ≤ b * (a * b + a) :=
    Nat.mul_le_mul_left b (by simpa using hs1)
  have h2 : a * b ≤ a * (a * b) := by simpa [mul_assoc] using Nat.mul_le_mul_right (a * b) ha
  have h3 : a * (a * a + b * a) + b * (a * b + a) =
      a * (a * a) + a * (a * b) + a * b + a * (b * b) := by ring
  have h4 : a * (a + b) ^ 2 = a * (a * a) + 2 * (a * (a * b)) + a * (b * b) := by ring
  omega

private lemma bd_case32_sum {a b s2 : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) (hs2 : s2 + 1 < a) :
    a * (a * a + b) + b * (a * (a - 1 - s2) + b) ≤ a * (a + b) ^ 2 + b := by
  have h1 : a - 1 - s2 ≤ a := by omega
  have h2 : b * (a * (a - 1 - s2) + b) ≤ b * (a * a + b) :=
    Nat.mul_le_mul_left b (by have := Nat.mul_le_mul_left a h1; omega)
  have hab_le : a * b ≤ a * (a * b) := by simpa [mul_assoc] using Nat.mul_le_mul_right (a * b) ha
  have hbb_le : b * b ≤ a * (b * b) := by simpa using Nat.mul_le_mul_right (b * b) ha
  have h3 : a * (a * a + b) + b * (a * a + b) = a * (a * a) + a * (a * b) + a * b + b * b := by ring
  have h4 : a * (a + b) ^ 2 = a * (a * a) + 2 * (a * (a * b)) + a * (b * b) := by ring
  omega

private lemma bd_sum31_rhs {a b s b' : ℕ} (_ha : 1 ≤ a) (_hab : a ≤ b)
    (hs : s ≤ b) (hb' : b' ≤ b) :
    a * (a * (a + b) + b' * s) ≤ a * (a + b) ^ 2 + b := by
  have h1 : b' * s ≤ b * b := Nat.mul_le_mul hb' hs
  have h2 := Nat.mul_le_mul_left a (Nat.add_le_add_left h1 (a * (a + b)))
  have h3 : a * (a * (a + b) + b * b) = a * (a * a) + a * (a * b) + a * (b * b) := by ring
  have h4 : a * (a + b) ^ 2 = a * (a * a) + 2 * (a * (a * b)) + a * (b * b) := by ring
  omega

private lemma bd_4_1a {a b u1 : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) (hu1 : u1 ≤ b * (a + b - 1)) :
    a * u1 + b * (1 + a * 1) ≤ a * (a + b) ^ 2 + b := by
  have h1 : a * u1 ≤ a * (b * (a + b - 1)) := Nat.mul_le_mul_left a hu1
  have h2 : a * (b * (a + b - 1)) + a * b = a * b * (a + b) := by
    calc a * (b * (a + b - 1)) + a * b = a * b * (a + b - 1 + 1) := by ring
      _ = a * b * (a + b) := by rw [Nat.sub_add_cancel (by omega)]
  have h3 : a * b * (a + b) ≤ a * (a + b) ^ 2 := by
    have := Nat.mul_le_mul_left a (Nat.mul_le_mul_right (a + b) (Nat.le_add_left b a))
    simpa [sq, mul_assoc] using this
  have hdist : b * (1 + a * 1) = b + a * b := by ring
  omega

private lemma bd_4_avv {a b : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) :
    a * (1 + a) + b * (1 + a) ≤ a * (a + b) ^ 2 + b := by
  have h1 : a * (1 + a) + b * (1 + a) = (a + b) * (1 + a) := by ring
  have h2 : (a + b) * (1 + a) ≤ (a + b) ^ 2 := by
    have : 1 + a ≤ a + b := by omega
    simpa [sq] using Nat.mul_le_mul_left (a + b) this
  have h3 : (a + b) ^ 2 ≤ a * (a + b) ^ 2 := by simpa using Nat.mul_le_mul_right ((a + b) ^ 2) ha
  omega

private lemma bd_4_a2a {a b u1 : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) (hu1 : u1 ≤ b * (a + b - 1)) :
    a * u1 + b * (a * a + a) ≤ a * (a + b) ^ 2 + b := by
  have h1 : a * u1 ≤ a * (b * (a + b - 1)) := Nat.mul_le_mul_left a hu1
  have h2 : a * (b * (a + b - 1)) + a * b = a * b * (a + b) := by
    calc a * (b * (a + b - 1)) + a * b = a * b * (a + b - 1 + 1) := by ring
      _ = a * b * (a + b) := by rw [Nat.sub_add_cancel (by omega)]
  have h3 : a * b * (a + b) + b * (a * a) ≤ a * (a + b) ^ 2 := by
    have : a * (a + b) ^ 2 = a * b * (a + b) + b * (a * a) + a * (a * a) := by ring
    omega
  have hdist : b * (a * a + a) = b * (a * a) + a * b := by ring
  omega

private lemma bd_claim42 {a b u2 w h : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b)
    (hu2 : u2 ≤ a * (a + b - 1)) (hw : w + b * h ≤ a * (a + b) + b) :
    b * u2 + a * (w + b * h) ≤ a * (a + b) ^ 2 + b := by
  have h1 : b * u2 ≤ b * (a * (a + b - 1)) := Nat.mul_le_mul_left b hu2
  have h2 : b * (a * (a + b - 1)) + a * b = a * b * (a + b) := by
    calc b * (a * (a + b - 1)) + a * b = a * b * (a + b - 1 + 1) := by ring
      _ = a * b * (a + b) := by rw [Nat.sub_add_cancel (by omega)]
  have h3 : a * (w + b * h) ≤ a * (a * (a + b)) + a * b := by
    calc a * (w + b * h) ≤ a * (a * (a + b) + b) := Nat.mul_le_mul_left a hw
      _ = a * (a * (a + b)) + a * b := by ring
  have h4 : a * b * (a + b) + a * (a * (a + b)) = a * (a + b) ^ 2 := by ring
  omega

private lemma bd_claim43 {a b u3 : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hu3 : u3 ≤ b - a) :
    b * u3 + a * (a * (a + b)) ≤ a * (a + b) ^ 2 + b := by
  have h1 : b * u3 ≤ b * (b - a) := Nat.mul_le_mul_left b hu3
  have h2 : b * (b - a) + a * b = b * b := by
    calc b * (b - a) + a * b = b * (b - a + a) := by ring
      _ = b * b := by rw [Nat.sub_add_cancel hab]
  have hbb : b * b ≤ a * (b * b) := by simpa using Nat.mul_le_mul_right (b * b) ha
  have h3 : a * (a + b) ^ 2 = a * (a * (a + b)) + a * (a * b) + a * (b * b) := by ring
  omega

private lemma bd_claim44_vr {a b r : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) (hr : r < a) :
    a * r + b * r ≤ a * (a + b) ^ 2 + b := by
  have h1 : a * r + b * r = (a + b) * r := by ring
  have h2 : (a + b) * r ≤ (a + b) ^ 2 := by
    simpa [sq] using Nat.mul_le_mul_left (a + b) (show r ≤ a + b by omega)
  have h3 : (a + b) ^ 2 ≤ a * (a + b) ^ 2 := by simpa using Nat.mul_le_mul_right ((a + b) ^ 2) ha
  omega

private lemma bd_claim44 {a b r u4 : ℕ} (_ha : 1 ≤ a) (_hab : a ≤ b) (hr : r < a)
    (hu4 : u4 + b ≤ (a + b) * r) :
    a * u4 + b * (a * (a + b) + a * 1) ≤ a * (a + b) ^ 2 + b := by
  have h1 : a * u4 + a * b ≤ a * ((a + b) * r) := by
    calc a * u4 + a * b = a * (u4 + b) := by ring
      _ ≤ a * ((a + b) * r) := Nat.mul_le_mul_left a hu4
  have h2 : a * ((a + b) * r) ≤ a * ((a + b) * a) :=
    Nat.mul_le_mul_left a (Nat.mul_le_mul_left (a + b) (le_of_lt hr))
  have h3 : a * ((a + b) * a) + b * (a * (a + b)) = a * (a + b) ^ 2 := by ring
  have hdist : b * (a * (a + b) + a * 1) = b * (a * (a + b)) + a * b := by ring
  omega

private lemma bd_claim46_final {a b u : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hu : u ≤ a * b - a) :
    b * u + a * (a * (a + b) + (a + b)) ≤ a * (a + b) ^ 2 + b := by
  have hb : 1 ≤ b := le_trans ha hab
  have h1 : b * u ≤ b * (a * b - a) := Nat.mul_le_mul_left b hu
  have h2 : b * (a * b - a) + a * b = a * b * b := by
    have hle : a ≤ a * b := by simpa using Nat.mul_le_mul_left a hb
    calc b * (a * b - a) + a * b = b * (a * b - a + a) := by ring
      _ = b * (a * b) := by rw [Nat.sub_add_cancel hle]
      _ = a * b * b := by ring
  have h3 : a * b * b + a * (a * (a + b) + (a + b)) =
      a * b * b + a * a * a + a * a * b + a * a + a * b := by ring
  have h4 : a * a ≤ a * a * b := by simpa using Nat.mul_le_mul_left (a * a) hb
  have h5 : a * (a + b) ^ 2 = a * b * b + a * a * a + 2 * (a * a * b) := by ring
  omega

private lemma bd_dv {a b : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) :
    a * b + b * (a + b) ≤ a * (a + b) ^ 2 + b := by
  have h1 : a * b ≤ a * (a * b) := by simpa [mul_assoc] using Nat.mul_le_mul_right (a * b) ha
  have h2 : b * b ≤ a * (b * b) := by simpa using Nat.mul_le_mul_right (b * b) ha
  have h3 : a * b + b * (a + b) = 2 * (a * b) + b * b := by ring
  have h4 : a * (a + b) ^ 2 = a * (a * a) + 2 * (a * (a * b)) + a * (b * b) := by ring
  omega

private lemma bd_dd {a b d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hd : d ≤ b) :
    a * d + b * d ≤ a * (a + b) ^ 2 + b := by
  have h1 : a * d ≤ a * b := Nat.mul_le_mul_left a hd
  have h2 : b * d ≤ b * (a + b) := Nat.mul_le_mul_left b (by omega)
  exact le_trans (by omega) (bd_dv ha hab)

private lemma bd_22_0 {a b : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) :
    a * (a + b + b) + b * (a + b) ≤ a * (a + b) ^ 2 + b := by
  have hkey : ((a + b) ^ 2 + a * b) + (a - 1) * (a ^ 2 + a * b + b ^ 2 + (a - 1) * b) =
      a * (a + b) ^ 2 + b := by
    zify [ha]; ring
  have hlhs : a * (a + b + b) + b * (a + b) = (a + b) ^ 2 + a * b := by ring
  omega

private lemma bd_h23 {a b i off : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) (hia : i + 1 ≤ a)
    (hoff : off ≤ a * (a + b)) :
    (i + 1) * b * (a + b - 1) + a * b + b + off ≤ a * (a + b) ^ 2 + b := by
  have h1 : (i + 1) * b * (a + b - 1) ≤ a * b * (a + b - 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right b hia)
  have h2 : a * b * (a + b - 1) + a * b = a * b * (a + b) := by
    calc a * b * (a + b - 1) + a * b = a * b * (a + b - 1 + 1) := by ring
      _ = a * b * (a + b) := by rw [Nat.sub_add_cancel (by omega)]
  have h3 : a * (a + b) ≤ a * (a * (a + b)) := by
    simpa using Nat.mul_le_mul_right (a * (a + b)) ha
  have h4 : a * b * (a + b) + a * (a * (a + b)) = a * (a + b) ^ 2 := by ring
  omega

private lemma bd_case0_sum2 {a b : ℕ} (ha : 2 ≤ a) (_hab : a ≤ b) :
    a * (a * (a + b) - b) + b * (a * (a + b) + a + 1) = a * (a + b) ^ 2 + b := by
  have hle : b ≤ a * (a + b) := by
    calc b ≤ a + b := Nat.le_add_left _ _
      _ = 1 * (a + b) := (one_mul _).symm
      _ ≤ a * (a + b) := Nat.mul_le_mul_right _ (by omega)
  have hsub : a * (a * (a + b) - b) + a * b = a * (a * (a + b)) := by
    calc a * (a * (a + b) - b) + a * b = a * (a * (a + b) - b + b) := by ring
      _ = a * (a * (a + b)) := by rw [Nat.sub_add_cancel hle]
  have hkey : a * (a * (a + b)) + b * (a * (a + b) + a + 1) = a * (a + b) ^ 2 + b + a * b := by
    ring
  omega

private lemma bd_case0_down {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * b + a * (a * (a + b) - b) ≤ a * (a + b) ^ 2 + b := by
  have hle : b ≤ a * (a + b) := by
    calc b ≤ a + b := Nat.le_add_left _ _
      _ = 1 * (a + b) := (one_mul _).symm
      _ ≤ a * (a + b) := Nat.mul_le_mul_right _ (by omega)
  have hsub : a * (a * (a + b) - b) + a * b = a * (a * (a + b)) := by
    calc a * (a * (a + b) - b) + a * b = a * (a * (a + b) - b + b) := by ring
      _ = a * (a * (a + b)) := by rw [Nat.sub_add_cancel hle]
  have hbb : b * b ≤ a * (b * b) := by simpa using Nat.mul_le_mul_right (b * b) (by omega : 1 ≤ a)
  have hexp : a * (a + b) ^ 2 = a * (a * (a + b)) + a * (a * b) + a * (b * b) := by ring
  have hkey : b * b + a * (a * (a + b)) ≤ a * (a + b) ^ 2 + a * b + b := by omega
  omega

/-! ### Basic coloring helpers for `a x + b y = z` -/

private def Avoids (a b n : ℕ) (Δ : ℕ → Bool) : Prop :=
  ∀ x y z : ℕ, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n → 1 ≤ z → z ≤ n →
    a * x + b * y = z → Δ x = Δ y → Δ z ≠ Δ x

private lemma avoids_symm {a b n : ℕ} {Δ : ℕ → Bool} (h : Avoids a b n Δ) :
    Avoids b a n Δ := by
  intro x y z hx1 hxn hy1 hyn hz1 hzn heq hcol
  rw [add_comm] at heq
  exact (h y x z hy1 hyn hx1 hxn hz1 hzn heq hcol.symm).trans_eq (by rw [hcol])

private lemma avoids_not {a b n : ℕ} {Δ : ℕ → Bool} (h : Avoids a b n Δ) :
    Avoids a b n (fun k => !Δ k) := by
  intro x y z hx1 hxn hy1 hyn hz1 hzn heq hcol
  have hcol' : Δ x = Δ y := by
    cases hx : Δ x <;> cases hy : Δ y <;> simp_all
  have hne := h x y z hx1 hxn hy1 hyn hz1 hzn heq hcol'
  cases hx : Δ x <;> cases hz : Δ z <;> simp_all

private lemma avoids_step_down {k l n u w : ℕ} {Δ : ℕ → Bool} {δ : Bool}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (h : Avoids k l n Δ)
    (hu1 : 1 ≤ u) (hdu : Δ u = δ) (hdul : Δ (u + l) = !δ)
    (hw1 : 1 ≤ w) (hw_bd : k * u + l * w ≤ n) (hdw : Δ w = δ) :
    ∀ t : ℕ, k * t < w → Δ (w - k * t) = δ := by
  intro t
  induction t with
  | zero => intro _; simpa using hdw
  | succ t ih =>
    intro hlt
    have hkt_lt : k * t < w := by
      have : k * t ≤ k * (t + 1) := Nat.mul_le_mul_left k (Nat.le_succ t)
      omega
    have hprev : Δ (w - k * t) = δ := ih hkt_lt
    have hsub_pos : 1 ≤ w - k * (t + 1) := by omega
    have hw_sub_le : w - k * t ≤ w := Nat.sub_le _ _
    have heq1 : k * u + l * (w - k * t) ≤ n :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left l hw_sub_le) _) hw_bd
    have hku_ge : 1 ≤ k * u := Nat.mul_pos hk hu1
    have hu_le_n : u ≤ n := by
      calc u = 1 * u := (one_mul u).symm
        _ ≤ k * u := Nat.mul_le_mul_right u hk
        _ ≤ k * u + l * w := Nat.le_add_right _ _
        _ ≤ n := hw_bd
    have hwt_pos : 1 ≤ w - k * t := by omega
    have hwt_le_n : w - k * t ≤ n := by
      calc w - k * t = 1 * (w - k * t) := (one_mul _).symm
        _ ≤ l * (w - k * t) := Nat.mul_le_mul_right _ hl
        _ ≤ k * u + l * (w - k * t) := Nat.le_add_left _ _
        _ ≤ n := heq1
    have hz1 : 1 ≤ k * u + l * (w - k * t) := by omega
    have hduw : Δ (k * u + l * (w - k * t)) ≠ δ := by
      have := h u (w - k * t) (k * u + l * (w - k * t))
        hu1 hu_le_n hwt_pos hwt_le_n hz1 heq1 rfl (hdu.trans hprev.symm)
      rwa [hdu] at this
    have hduw_eq : Δ (k * u + l * (w - k * t)) = !δ := by
      cases hx : Δ (k * u + l * (w - k * t)) <;> cases δ <;> simp_all
    have hstep_eq : k * (u + l) + l * (w - k * (t + 1)) = k * u + l * (w - k * t) := by
      have hkt1 : k * (t + 1) = k * t + k := by ring
      have : w - k * t = w - k * (t + 1) + k := by omega
      rw [this]; ring
    have hul_le_n : u + l ≤ n := by
      calc u + l = 1 * u + l * 1 := by ring
        _ ≤ k * u + l * w := Nat.add_le_add (Nat.mul_le_mul_right u hk) (Nat.mul_le_mul_left l hw1)
        _ ≤ n := hw_bd
    have hsub_le_n : w - k * (t + 1) ≤ n :=
      le_trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left k (Nat.le_succ t)) w) hwt_le_n
    by_contra hne
    have hnew : Δ (w - k * (t + 1)) = !δ := by
      cases hx : Δ (w - k * (t + 1)) <;> cases δ <;> simp_all
    have hbad := h (u + l) (w - k * (t + 1)) (k * u + l * (w - k * t))
      (by omega) hul_le_n hsub_pos hsub_le_n hz1 heq1 hstep_eq (hdul.trans hnew.symm)
    rw [hdul] at hbad
    exact hbad hduw_eq

private lemma avoids_step_up {k l n u w : ℕ} {Δ : ℕ → Bool} {δ : Bool}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (h : Avoids k l n Δ)
    (hu1 : 1 ≤ u) (hdu : Δ u = δ) (hdul : Δ (u + l) = !δ)
    (hw1 : 1 ≤ w) (hdw : Δ w = !δ) :
    ∀ t : ℕ, k * u + l * (w + k * t) ≤ n → Δ (w + k * t) = !δ := by
  intro t
  induction t with
  | zero => intro _; simpa using hdw
  | succ t ih =>
    intro hbd
    have hle_wt : w + k * t ≤ w + k * (t + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.le_succ t)) w
    have hprev : Δ (w + k * t) = !δ :=
      ih (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left l hle_wt) _) hbd)
    have hsum_eq : k * (u + l) + l * (w + k * t) = k * u + l * (w + k * (t + 1)) := by ring
    have hku_ge : 1 ≤ k * u := Nat.mul_pos hk hu1
    have hz1 : 1 ≤ k * u + l * (w + k * (t + 1)) := by omega
    have hu_le_n : u ≤ n := by
      calc u = 1 * u := (one_mul u).symm
        _ ≤ k * u := Nat.mul_le_mul_right u hk
        _ ≤ k * u + l * (w + k * (t + 1)) := Nat.le_add_right _ _
        _ ≤ n := hbd
    have hul_le_n : u + l ≤ n := by
      calc u + l = 1 * u + l * 1 := by ring
        _ ≤ k * u + l * (w + k * (t + 1)) :=
            Nat.add_le_add (Nat.mul_le_mul_right u hk) (Nat.mul_le_mul_left l (by omega))
        _ ≤ n := hbd
    have hwt1_le_n : w + k * (t + 1) ≤ n := by
      calc w + k * (t + 1) = 1 * (w + k * (t + 1)) := (one_mul _).symm
        _ ≤ l * (w + k * (t + 1)) := Nat.mul_le_mul_right _ hl
        _ ≤ k * u + l * (w + k * (t + 1)) := Nat.le_add_left _ _
        _ ≤ n := hbd
    have hwt_le_n : w + k * t ≤ n := le_trans hle_wt hwt1_le_n
    have hduw : Δ (k * u + l * (w + k * (t + 1))) ≠ !δ := by
      have := h (u + l) (w + k * t) (k * u + l * (w + k * (t + 1)))
        (by omega) hul_le_n (by omega) hwt_le_n hz1 hbd hsum_eq
        (hdul.trans hprev.symm)
      rwa [hdul] at this
    have hduw_eq : Δ (k * u + l * (w + k * (t + 1))) = δ := by
      cases hx : Δ (k * u + l * (w + k * (t + 1))) <;> cases δ <;> simp_all
    by_contra hne
    have hnew : Δ (w + k * (t + 1)) = δ := by
      cases hx : Δ (w + k * (t + 1)) <;> cases δ <;> simp_all
    have hbad := h u (w + k * (t + 1)) (k * u + l * (w + k * (t + 1)))
      hu1 hu_le_n (by omega) hwt1_le_n hz1 hbd rfl (hdu.trans hnew.symm)
    rw [hdu] at hbad
    exact hbad hduw_eq

private lemma exists_flip_step (Δ : ℕ → Bool) (w step : ℕ) (δ : Bool) :
    ∀ h : ℕ, Δ w = δ → Δ (w + step * h) = !δ →
      ∃ j : ℕ, j < h ∧ Δ (w + step * j) = δ ∧ Δ (w + step * (j + 1)) = !δ := by
  intro h
  induction h with
  | zero =>
    intro h0 h1
    simp only [mul_zero, add_zero] at h1
    rw [h0] at h1
    cases δ <;> simp at h1
  | succ h ih =>
    intro h0 h1
    by_cases hm : Δ (w + step * h) = δ
    · exact ⟨h, Nat.lt_succ_self h, hm, h1⟩
    · have hm' : Δ (w + step * h) = !δ := by
        cases hx : Δ (w + step * h) <;> cases δ <;> simp_all
      obtain ⟨j, hj, hj0, hj1⟩ := ih h0 hm'
      exact ⟨j, Nat.lt_succ_of_lt hj, hj0, hj1⟩

private lemma ne_bool_eq_not {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

private lemma avoids_force {a b n x y : ℕ} {Δ : ℕ → Bool} {δ : Bool}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Avoids a b n Δ)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hbd : a * x + b * y ≤ n)
    (hdx : Δ x = δ) (hdy : Δ y = δ) : Δ (a * x + b * y) = !δ := by
  have hax : x ≤ a * x := by simpa using Nat.mul_le_mul_right x ha
  have hby : y ≤ b * y := by simpa using Nat.mul_le_mul_right y hb
  have hne := h x y (a * x + b * y) hx1 (by omega) hy1 (by omega)
    (by omega) hbd rfl (hdx.trans hdy.symm)
  rw [hdx] at hne
  exact ne_bool_eq_not hne

private lemma avoids_force_arg {a b n x y z : ℕ} {Δ : ℕ → Bool} {δ : Bool}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Avoids a b n Δ)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hbd : z ≤ n) (heq : a * x + b * y = z)
    (hdx : Δ x = δ) (hdz : Δ z = δ) : Δ y = !δ := by
  by_contra hne
  have hdy : Δ y = δ := by cases hy : Δ y <;> cases δ <;> simp_all
  have hbad := avoids_force ha hb h hx1 hy1 (by omega) hdx hdy
  rw [heq, hdz] at hbad
  cases δ <;> simp at hbad

private lemma coprime_inv_pair {a' b' : ℕ} (ha' : 2 ≤ a') (hb' : 2 ≤ b')
    (hcop : Nat.Coprime a' b') :
    ∃ s t : ℕ, 1 ≤ s ∧ s < b' ∧ 1 ≤ t ∧ t < a' ∧ a' * s = b' * t + 1 := by
  have hbez := Nat.gcd_eq_gcd_ab a' b'
  rw [hcop.gcd_eq_one] at hbez
  let sZ : ℤ := (a'.gcdA b' : ℤ) % (b' : ℤ)
  have hb'_posZ : (0 : ℤ) < b' := by omega
  have hsZ_nn : 0 ≤ sZ := Int.emod_nonneg _ (ne_of_gt hb'_posZ)
  have hsZ_lt : sZ < b' := Int.emod_lt_of_pos _ hb'_posZ
  have hmod : ((a' : ℤ) * sZ) % (b' : ℤ) = 1 := by
    have h1 : (a' : ℤ) * sZ ≡ (a' : ℤ) * a'.gcdA b' [ZMOD b'] :=
      Int.ModEq.mul_left _ (Int.mod_modEq _ _)
    have h2 : (a' : ℤ) * a'.gcdA b' ≡ 1 [ZMOD b'] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨a'.gcdB b', ?_⟩
      push_cast at hbez; linarith
    have h3 := h1.trans h2
    rw [Int.ModEq] at h3
    have h1m : (1 : ℤ) % b' = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    linarith
  have hsZ_pos : 1 ≤ sZ := by
    by_contra h; have : sZ = 0 := by omega
    rw [this, mul_zero, Int.zero_emod] at hmod; omega
  let s : ℕ := sZ.toNat
  have hs_eq : (s : ℤ) = sZ := Int.toNat_of_nonneg hsZ_nn
  have hdivZ : (b' : ℤ) ∣ (a' : ℤ) * s - 1 := by
    have h1m : (1 : ℤ) % b' = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hme : (a' : ℤ) * s ≡ 1 [ZMOD b'] := by rw [Int.ModEq, hs_eq, hmod, h1m]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hme
    exact ⟨-k, by linarith⟩
  obtain ⟨tZ, htZ⟩ := hdivZ
  have htZ_pos : 1 ≤ tZ := by
    have : (a' : ℤ) * s ≥ 2 := by nlinarith [show (2 : ℤ) ≤ a' by exact_mod_cast ha', show (1 : ℤ) ≤ s by omega]
    nlinarith [show (0 : ℤ) < b' by omega]
  have htZ_lt : tZ < a' := by
    have : (a' : ℤ) * s < (a' : ℤ) * b' := by nlinarith [show (0 : ℤ) < a' by omega, show (s : ℤ) < b' by omega]
    nlinarith [show (0 : ℤ) < b' by omega]
  let t : ℕ := tZ.toNat
  have ht_eq : (t : ℤ) = tZ := Int.toNat_of_nonneg (by omega)
  refine ⟨s, t, by omega, by omega, by omega, by omega, ?_⟩
  have : (a' : ℤ) * s = b' * t + 1 := by rw [ht_eq]; linarith
  exact_mod_cast this

/-! ### Section 3: Theorem 1.2 with δ = 0 -/

private lemma thm12_delta0 {a b n : ℕ} {Δ : ℕ → Bool}
    (ha : 1 ≤ a) (hab : a ≤ b) (hn : a * (a + b) ^ 2 + b ≤ n)
    (hndvd : ¬ a ∣ b * (b - 1))
    (hΔ : Avoids a b n Δ)
    (hd1 : Δ 1 = false) (hda : Δ a = false) (hdb : Δ b = false) : False := by
  have hb : 1 ≤ b := le_trans ha hab
  have hdv : Δ (a + b) = true :=
    avoids_force ha hb hΔ le_rfl le_rfl (le_trans (bd_1_1 ha hab) hn) hd1 hd1 |> fun h => by
      simpa using h
  have hdv2 : Δ ((a + b) ^ 2) = false := by
    have := avoids_force ha hb hΔ (by omega) (by omega) (le_trans (bd_vv ha hab) hn) hdv hdv
    have heq : a * (a + b) + b * (a + b) = (a + b) ^ 2 := by ring
    simpa [heq] using this
  have hd_av2b : Δ (a * (a + b) ^ 2 + b) = true := by
    have hv_ge1 : 1 ≤ a + b := by omega
    have hx_pos : 1 ≤ (a + b) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hv_ge1 hv_ge1
    have := avoids_force ha hb hΔ hx_pos le_rfl (le_trans bd_v2_1 hn) hdv2 hd1
    simpa using this
  have ha_ge2 : 2 ≤ a := by
    by_contra h; have : a = 1 := by omega
    subst this; exact hndvd (one_dvd _)
  have ha_ndvd_b : ¬ a ∣ b := fun hd => hndvd (dvd_mul_of_dvd_left hd _)
  have hab_lt : a < b := lt_of_le_of_ne hab (fun heq => ha_ndvd_b (heq ▸ dvd_refl a))
  -- Claim 3.1
  have hclaim31 : ∀ i j : ℕ, 1 ≤ i → i ≤ a → 1 ≤ j → j ≤ a → Δ (a * i + b * j) = true := by
    intro i j hi1 hia hj1 hja
    have hstep1 : Δ (a * i + b) = true := by
      have h := avoids_step_up ha hb hΔ ha hda hdv (by omega) hdv (i - 1)
        (le_trans (bd_claim31_1 ha hab hi1 hia) hn)
      have heq : a + b + a * (i - 1) = a * i + b := by
        calc a + b + a * (i - 1) = a * (1 + (i - 1)) + b := by ring
          _ = a * i + b := by rw [show 1 + (i - 1) = i by omega]
      rwa [heq] at h
    have h2 := avoids_step_up hb ha (avoids_symm hΔ) hb hdb (by rw [add_comm]; exact hdv)
      (Nat.add_pos_right _ hb) hstep1 (j - 1) (le_trans (bd_claim31_2 ha hab hia hj1 hja) hn)
    have heq2 : a * i + b + b * (j - 1) = a * i + b * j := by
      calc a * i + b + b * (j - 1) = a * i + b * (1 + (j - 1)) := by ring
        _ = a * i + b * j := by rw [show 1 + (j - 1) = j by omega]
    rwa [heq2] at h2
  -- Claim 3.2
  have hclaim32_hi : ∀ c : ℕ, b + 1 ≤ c → c < a + b → Δ c = false := by
    intro c hc1 hc2
    by_contra hne
    have hdc : Δ c = true := ne_bool_eq_not hne
    have h1 : Δ (a * (a + b) + b * c) = false :=
      avoids_force ha hb hΔ (by omega) (by omega) (le_trans (bd_claim32_1 ha hab hc2) hn) hdv hdc
    have h2 : Δ (a * (a * (a + b) + b * c) + b * a) = true :=
      avoids_force ha hb hΔ (Nat.add_pos_left (Nat.mul_pos ha (by omega)) _) ha
        (le_trans (bd_claim32_2 ha hab hc2) hn) h1 hda
    have hL : Δ (a * a + b * (c - b + 1)) = true :=
      hclaim31 a (c - b + 1) ha le_rfl (by omega) (by omega)
    have hR : Δ (a * a + b * a) = true := hclaim31 a a ha le_rfl ha le_rfl
    have heq : a * (a * a + b * (c - b + 1)) + b * (a * a + b * a) =
        a * (a * (a + b) + b * c) + b * a := by
      have hsub : b * (c - b + 1) + b * b = b * c + b := by
        calc b * (c - b + 1) + b * b = b * (c - b + b + 1) := by ring
          _ = b * (c + 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = b * c + b := by ring
      have hlin : a * (b * (c - b + 1)) + a * (b * b) = a * (b * c) + a * b := by
        calc a * (b * (c - b + 1)) + a * (b * b) = a * (b * (c - b + 1) + b * b) := by ring
          _ = a * (b * c + b) := by rw [hsub]
          _ = a * (b * c) + a * b := by ring
      linarith
    have hbd_tot := le_trans (bd_claim32_2 ha hab hc2) hn
    have hbad := hΔ (a * a + b * (c - b + 1)) (a * a + b * a)
      (a * (a * (a + b) + b * c) + b * a)
      (Nat.add_pos_left (Nat.mul_pos ha ha) _) (by
        have hax : a * a + b * (c - b + 1) ≤ a * (a * a + b * (c - b + 1)) :=
          by simpa using Nat.mul_le_mul_right _ ha
        omega)
      (Nat.add_pos_left (Nat.mul_pos ha ha) _) (by
        have hby : a * a + b * a ≤ b * (a * a + b * a) :=
          by simpa using Nat.mul_le_mul_right _ hb
        omega)
      (Nat.add_pos_right _ (Nat.mul_pos hb ha)) hbd_tot heq (hL.trans hR.symm)
    rw [hL] at hbad
    exact hbad h2
  have hclaim32 : ∀ c : ℕ, 1 ≤ c → c < a + b → Δ c = false := by
    intro c hc1 hc2
    by_cases hhi : b + 1 ≤ c
    · exact hclaim32_hi c hhi hc2
    · by_cases heqb : c = b
      · exact heqb ▸ hdb
      · by_cases hmod0 : (b - c) % a = 0
        · let h := (b - c) / a
          have hdm := Nat.div_add_mod (b - c) a
          have hcb : b - a * h = c := by dsimp only [h]; omega
          have hd := avoids_step_down ha hb hΔ ha hda hdv
            hb (le_trans (bd_claim32_down ha hab (by omega)) hn) hdb h (by dsimp only [h]; omega)
          rwa [hcb] at hd
        · let h := (b - c) / a + 1
          let cbar := c + a * h
          have hdm := Nat.div_add_mod (b - c) a
          have hml := Nat.mod_lt (b - c) (by omega : 0 < a)
          have hcbar_lo : b + 1 ≤ cbar := by
            dsimp only [cbar, h]; rw [mul_add, mul_one]; omega
          have hcbar_hi : cbar < a + b := by
            dsimp only [cbar, h]; rw [mul_add, mul_one]; omega
          have hdcbar : Δ cbar = false := hclaim32_hi cbar hcbar_lo hcbar_hi
          have hd := avoids_step_down ha hb hΔ ha hda hdv
            (by omega) (le_trans (bd_claim32_down ha hab hcbar_hi) hn) hdcbar h
            (by dsimp only [cbar]; omega)
          have hsub : cbar - a * h = c := by dsimp only [cbar]; omega
          rwa [hsub] at hd
  -- Claim 3.3
  have hclaim33 : ∀ i j : ℕ, 1 ≤ i → i < a + b → 1 ≤ j → j < a + b → Δ (a * i + b * j) = true :=
    fun i j hi1 hiv hj1 hjv =>
      avoids_force ha hb hΔ hi1 hj1 (le_trans (bd_claim33 ha hab hiv hjv) hn)
        (hclaim32 i hi1 hiv) (hclaim32 j hj1 hjv)
  -- GCD step
  set d := Nat.gcd a b
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left b (by omega)
  have hda_dvd : d ∣ a := Nat.gcd_dvd_left a b
  have hdb_dvd : d ∣ b := Nat.gcd_dvd_right a b
  set a' := a / d
  set b' := b / d
  have ha_eq : a = d * a' := (Nat.mul_div_cancel' hda_dvd).symm
  have hb_eq : b = d * b' := (Nat.mul_div_cancel' hdb_dvd).symm
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd (by omega : 0 < d)
  have hd_lt_a : d < a := by
    by_contra h
    have : d = a := le_antisymm (Nat.le_of_dvd (by omega) hda_dvd) (not_lt.mp h)
    exact ha_ndvd_b (this ▸ hdb_dvd)
  have ha'_ge2 : 2 ≤ a' := by
    by_contra h
    have : a' ≤ 1 := by omega
    rw [ha_eq] at hd_lt_a
    have := Nat.mul_le_mul_left d this
    omega
  have hb'_gt_a' : a' < b' := by
    by_contra h
    have : b' ≤ a' := not_lt.mp h
    rw [ha_eq, hb_eq] at hab_lt
    have := Nat.mul_le_mul_left d this
    omega
  have hb'_ge3 : 3 ≤ b' := by omega
  obtain ⟨s, t, hs1, hsb', ht1, hta', hst⟩ := coprime_inv_pair ha'_ge2 (by omega) hcop
  have hb'_le_b : b' ≤ b := by
    rw [hb_eq]; simpa using Nat.mul_le_mul_right b' hd_pos
  have ha'_le_a : a' ≤ a := by
    rw [ha_eq]; simpa using Nat.mul_le_mul_right a' hd_pos
  have hs_le_b : s ≤ b := by omega
  have hb't_lt_av : b' * t < a * (a + b) := by
    have h1 : b' * t ≤ b * (a - 1) := Nat.mul_le_mul hb'_le_b (by omega)
    have h2 : b * (a - 1) < a * b := by
      have : b * (a - 1) + b = a * b := by
        calc b * (a - 1) + b = b * (a - 1 + 1) := by ring
          _ = b * a := by rw [Nat.sub_add_cancel ha]
          _ = a * b := mul_comm b a
      omega
    have h3 : a * b < a * (a + b) := by
      calc a * b < a * b + a * a := Nat.lt_add_of_pos_right (Nat.mul_pos ha ha)
        _ = a * (a + b) := by ring
    omega
  have habs_eq : a * (b' * s) = b * (b' * t) + b := by
    rw [ha_eq, hb_eq]
    calc d * a' * (b' * s) = d * b' * (a' * s) := by ring
      _ = d * b' * (b' * t + 1) := by rw [hst]
      _ = d * b' * (b' * t) + d * b' := by ring
  have hsum31 : a * (a * (a + b) + b' * s) + b * (a * (a + b) - b' * t) =
      a * (a + b) ^ 2 + b := by
    have hsub : b * (a * (a + b) - b' * t) + b * (b' * t) = b * (a * (a + b)) := by
      calc b * (a * (a + b) - b' * t) + b * (b' * t)
          = b * (a * (a + b) - b' * t + b' * t) := by ring
        _ = b * (a * (a + b)) := by rw [Nat.sub_add_cancel (le_of_lt hb't_lt_av)]
    have hkey : a * (a * (a + b)) + b * (a * (a + b)) = a * (a + b) ^ 2 := by ring
    rw [mul_add, habs_eq]; omega
  have hor31 : Δ (a * (a + b) + b' * s) = false ∨ Δ (a * (a + b) - b' * t) = false := by
    by_contra h
    push Not at h
    have h1 : Δ (a * (a + b) + b' * s) = true := ne_bool_eq_not h.1
    have h2 : Δ (a * (a + b) - b' * t) = true := ne_bool_eq_not h.2
    have hbad := hΔ (a * (a + b) + b' * s) (a * (a + b) - b' * t) (a * (a + b) ^ 2 + b)
      (Nat.add_pos_left (Nat.mul_pos ha (by omega)) _)
      (by
        have hax : a * (a + b) + b' * s ≤ a * (a * (a + b) + b' * s) :=
          by simpa using Nat.mul_le_mul_right _ ha
        omega)
      (by omega)
      (by
        have hby : a * (a + b) - b' * t ≤ b * (a * (a + b) - b' * t) := by
          simpa using Nat.mul_le_mul_right (a * (a + b) - b' * t) hb
        omega)
      (Nat.add_pos_right _ hb) hn hsum31 (h1.trans h2.symm)
    rw [h1] at hbad; exact hbad hd_av2b
  have hd_ge2 : 2 ≤ d := by
    by_contra h
    have hd1_eq : d = 1 := by omega
    have hb'_eq : b' = b := by rw [hb_eq, hd1_eq, one_mul]
    have ha'_eq : a' = a := by rw [ha_eq, hd1_eq, one_mul]
    have hpos_t : Δ (a * (a + b) + b' * s) = true := by
      have heq : a * (a + b) + b' * s = a * a + b * (a + s) := by rw [hb'_eq]; ring
      rw [heq]; exact hclaim33 a (a + s) ha (by omega) (by omega) (by omega)
    have hneg_t : Δ (a * (a + b) - b' * t) = true := by
      have hle_t : t < a := by omega
      have heq : a * (a + b) - b' * t = a * a + b * (a - t) := by
        rw [hb'_eq]
        have : b * (a - t) + b * t = b * a := by
          calc b * (a - t) + b * t = b * (a - t + t) := by ring
            _ = b * a := by rw [Nat.sub_add_cancel (le_of_lt hle_t)]
        have : a * (a + b) = a * a + b * a := by ring
        omega
      rw [heq]; exact hclaim33 a (a - t) ha (by omega) (by omega) (by omega)
    rcases hor31 with h1 | h2
    · rw [h1] at hpos_t; exact Bool.false_ne_true hpos_t
    · rw [h2] at hneg_t; exact Bool.false_ne_true hneg_t
  have ha'_lt_a : a' < a := by
    have : 2 * a' ≤ d * a' := Nat.mul_le_mul_right a' hd_ge2
    omega
  rcases hor31 with hcase1 | hcase2
  · -- Case 3.1
    let s1 := b' * t / a + 1
    have hdm := Nat.div_add_mod (b' * t) a
    have hml := Nat.mod_lt (b' * t) (by omega : 0 < a)
    have hs1_lo : b' * t + 1 ≤ a * s1 := by dsimp only [s1]; rw [mul_add, mul_one]; omega
    have hs1_hi : a * s1 ≤ b' * t + a := by dsimp only [s1]; rw [mul_add, mul_one]; omega
    have hbt_bd : b' * t ≤ b * (a - 1) := Nat.mul_le_mul hb'_le_b (by omega)
    have hba_eq : b * (a - 1) + b = a * b := by
      calc b * (a - 1) + b = b * (a - 1 + 1) := by ring
        _ = b * a := by rw [Nat.sub_add_cancel ha]
        _ = a * b := by ring
    have hs1_bd : a * s1 + b ≤ a * b + a := by omega
    have hs1_le_b : s1 ≤ b := by
      have h3 : a * s1 ≤ a * b := by omega
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    have hs1_pos : 1 ≤ s1 := Nat.succ_pos _
    have hL : Δ (a * a + b * a) = true := hclaim31 a a ha le_rfl ha le_rfl
    have hR : Δ (a * s1 + b * 1) = true := hclaim33 s1 1 hs1_pos (by omega) le_rfl (by omega)
    have hbd := le_trans (bd_case31_sum ha hab hs1_bd) hn
    have hsum_zero : Δ (a * (a * a + b * a) + b * (a * s1 + b * 1)) = false :=
      avoids_force ha hb hΔ (Nat.add_pos_left (Nat.mul_pos ha ha) _)
        (Nat.add_pos_right _ (by omega)) hbd hL hR
    have harg_lo : 1 ≤ a * s1 - b' * t + b - 1 := by omega
    have harg_hi : a * s1 - b' * t + b - 1 < a + b := by omega
    have harg_col : Δ (a * s1 - b' * t + b - 1) = false := hclaim32 _ harg_lo harg_hi
    have heq_31 : a * (a * (a + b) + b' * s) + b * (a * s1 - b' * t + b - 1) =
        a * (a * a + b * a) + b * (a * s1 + b * 1) := by
      have h1 : b * (a * s1 - b' * t + b - 1) + b * (b' * t) + b = b * (a * s1 + b * 1) := by
        calc b * (a * s1 - b' * t + b - 1) + b * (b' * t) + b
            = b * (a * s1 - b' * t + b - 1 + b' * t + 1) := by ring
          _ = b * (a * s1 + b) := by congr 1; omega
          _ = b * (a * s1 + b * 1) := by ring
      have h2 : a * (a * (a + b)) = a * (a * a + b * a) := by ring
      rw [mul_add, habs_eq, ← h2]; linarith
    have hbad := hΔ (a * (a + b) + b' * s) (a * s1 - b' * t + b - 1)
      (a * (a * a + b * a) + b * (a * s1 + b * 1))
      (Nat.add_pos_left (Nat.mul_pos ha (by omega)) _)
      (le_trans (bd_sum31_rhs ha hab hs_le_b hb'_le_b) hn |> fun hh => by
        have hax : a * (a + b) + b' * s ≤ a * (a * (a + b) + b' * s) := by
          simpa using Nat.mul_le_mul_right (a * (a + b) + b' * s) ha
        omega)
      harg_lo (by
        have hby : a * s1 - b' * t + b - 1 ≤ b * (a * s1 - b' * t + b - 1) := by
          simpa using Nat.mul_le_mul_right (a * s1 - b' * t + b - 1) hb
        omega)
      (Nat.add_pos_right _ (Nat.mul_pos hb (Nat.add_pos_right _ (by omega)))) hbd
      heq_31 (hcase1.trans harg_col.symm)
    rw [hcase1] at hbad; exact hbad hsum_zero
  · -- Case 3.2
    let s2 := a' * t / a
    have hdm := Nat.div_add_mod (a' * t) a
    have hml := Nat.mod_lt (a' * t) (by omega : 0 < a)
    have hs2_lo : a * s2 ≤ a' * t := Nat.mul_div_le (a' * t) a
    have hs2_lt : s2 + 1 < a := by
      have h1 : a' * t ≤ a * (a - 2) := Nat.mul_le_mul ha'_le_a (by omega)
      have h2 : a * s2 ≤ a * (a - 2) := le_trans hs2_lo h1
      have h3 : s2 ≤ a - 2 := Nat.le_of_mul_le_mul_left h2 (by omega)
      omega
    have hrem_lt : a' * t - a * s2 < a := by dsimp only [s2]; omega
    have harg_lo : 1 ≤ a' * t - a * s2 + b := by omega
    have harg_hi : a' * t - a * s2 + b < a + b := by omega
    have harg_col : Δ (a' * t - a * s2 + b) = false := hclaim32 _ harg_lo harg_hi
    have heq_32 : a * (a * (a + b) - b' * t) + b * (a' * t - a * s2 + b) =
        a * (a * a + b) + b * (a * (a - 1 - s2) + b) := by
      have hsub1 : a * (a * (a + b) - b' * t) + a * (b' * t) = a * (a * (a + b)) := by
        calc a * (a * (a + b) - b' * t) + a * (b' * t)
            = a * (a * (a + b) - b' * t + b' * t) := by ring
          _ = a * (a * (a + b)) := by rw [Nat.sub_add_cancel (le_of_lt hb't_lt_av)]
      have hsub2 : b * (a' * t - a * s2 + b) + b * (a * s2) = b * (a' * t) + b * b := by
        calc b * (a' * t - a * s2 + b) + b * (a * s2)
            = b * (a' * t - a * s2 + a * s2 + b) := by ring
          _ = b * (a' * t + b) := by rw [Nat.sub_add_cancel hs2_lo]
          _ = b * (a' * t) + b * b := by ring
      have hcancel : a * (b' * t) = b * (a' * t) := by rw [ha_eq, hb_eq]; ring
      have hR : a * (a * a + b) + b * (a * (a - 1 - s2) + b) + b * (a * s2) =
          a * (a * (a + b)) + b * b := by
        calc a * (a * a + b) + b * (a * (a - 1 - s2) + b) + b * (a * s2)
            = a * a * a + a * b * (1 + (a - 1 - s2 + s2)) + b * b := by ring
          _ = a * a * a + a * b * a + b * b := by
              rw [show 1 + (a - 1 - s2 + s2) = a by omega]
          _ = a * (a * (a + b)) + b * b := by ring
      omega
    have hbd := le_trans (bd_case32_sum ha hab hs2_lt) hn
    have hz_true : Δ (a * (a * a + b) + b * (a * (a - 1 - s2) + b)) = true := by
      have := avoids_force ha hb hΔ (by omega) harg_lo (by rwa [heq_32]) hcase2 harg_col
      rwa [heq_32] at this
    have hL : Δ (a * a + b * 1) = true := hclaim33 a 1 ha (by omega) le_rfl (by omega)
    have hR : Δ (a * (a - 1 - s2) + b * 1) = true :=
      hclaim33 (a - 1 - s2) 1
        (Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by linarith [hs2_lt])))
        (lt_of_lt_of_le (lt_of_le_of_lt (Nat.sub_le (a - 1) s2) (Nat.sub_lt ha Nat.one_pos)) (Nat.le_add_right a b)) le_rfl (by omega)
    have hL' : Δ (a * a + b) = true := by simpa using hL
    have hR' : Δ (a * (a - 1 - s2) + b) = true := by simpa using hR
    have hbad := hΔ (a * a + b) (a * (a - 1 - s2) + b)
      (a * (a * a + b) + b * (a * (a - 1 - s2) + b))
      (Nat.add_pos_right _ hb)
      (by
        have hax : a * a + b ≤ a * (a * a + b) := by simpa using Nat.mul_le_mul_right _ ha
        omega)
      (Nat.add_pos_right _ hb)
      (by
        have hby : a * (a - 1 - s2) + b ≤ b * (a * (a - 1 - s2) + b) :=
          by simpa using Nat.mul_le_mul_right _ hb
        omega)
      (Nat.add_pos_right _ (Nat.mul_pos hb (Nat.add_pos_right _ hb))) hbd
      rfl (hL'.trans hR'.symm)
    rw [hL'] at hbad; exact hbad hz_true

/-! ### Section 4: Theorem 1.2 with δ = 1 -/

private lemma thm12_delta1 {a b n : ℕ} {Δ : ℕ → Bool}
    (ha : 1 ≤ a) (hab : a ≤ b) (hn : a * (a + b) ^ 2 + b ≤ n)
    (hndvd : ¬ a ∣ b * (b - 1))
    (hΔ : Avoids a b n Δ)
    (hd1 : Δ 1 = false) (hda : Δ a = true) (hdb : Δ b = true) : False := by
  have hb : 1 ≤ b := le_trans ha hab
  have ha_ndvd_b : ¬ a ∣ b := fun hd => hndvd (dvd_mul_of_dvd_left hd _)
  have hab_lt : a < b := lt_of_le_of_ne hab (fun heq => ha_ndvd_b (heq ▸ dvd_refl a))
  set q := b / a
  set r := b % a
  have hb_qr : b = a * q + r := (Nat.div_add_mod b a).symm
  have hr_lt : r < a := Nat.mod_lt b (by omega)
  have hq_pos : 1 ≤ q := Nat.div_pos (le_of_lt hab_lt) (by omega)
  have hr_ge2 : 2 ≤ r := by
    by_contra h
    rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
    · rw [hr0, add_zero] at hb_qr; exact ha_ndvd_b ⟨q, hb_qr⟩
    · have hb1 : b - 1 = a * q := by rw [hb_qr, hr1]; omega
      exact hndvd (dvd_mul_of_dvd_right ⟨q, hb1⟩ _)
  have ha_ge3 : 3 ≤ a := by omega
  have hb_ge4 : 4 ≤ b := by omega
  have hd_av : Δ (a * (a + b)) = false := by
    have := avoids_force ha hb hΔ ha ha (le_trans (bd_aa_ab ha hab) hn) hda hda
    have heq : a * a + b * a = a * (a + b) := by ring
    simpa [heq] using this
  have hd_bv : Δ (b * (a + b)) = false := by
    have := avoids_force ha hb hΔ hb hb (le_trans (bd_ab_bb ha hab) hn) hdb hdb
    have heq : a * b + b * b = b * (a + b) := by ring
    simpa [heq] using this
  have hex_u1 : ∃ u1 : ℕ, 1 ≤ u1 ∧ u1 ≤ b * (a + b - 1) ∧ Δ u1 = true ∧ Δ (u1 + b) = false := by
    have hbv : b + b * (a + b - 1) = b * (a + b) := by
      calc b + b * (a + b - 1) = b * (1 + (a + b - 1)) := by ring
        _ = b * (a + b) := by rw [show 1 + (a + b - 1) = a + b by omega]
    obtain ⟨j, hj, hj0, hj1⟩ := exists_flip_step Δ b b true (a + b - 1) hdb
      (by rwa [hbv])
    refine ⟨b + b * j, by omega, ?_, hj0, ?_⟩
    · calc b + b * j = b * (1 + j) := by ring
        _ ≤ b * (a + b - 1) := Nat.mul_le_mul_left b (by omega)
    · rwa [show b + b * j + b = b + b * (j + 1) by ring]
  obtain ⟨u1, hu1_pos, hu1_le, hdu1, hdu1b⟩ := hex_u1
  have hex_u2 : ∃ u2 : ℕ, 1 ≤ u2 ∧ u2 ≤ a * (a + b - 1) ∧ Δ u2 = true ∧ Δ (u2 + a) = false := by
    have hav : a + a * (a + b - 1) = a * (a + b) := by
      calc a + a * (a + b - 1) = a * (1 + (a + b - 1)) := by ring
        _ = a * (a + b) := by rw [show 1 + (a + b - 1) = a + b by omega]
    obtain ⟨j, hj, hj0, hj1⟩ := exists_flip_step Δ a a true (a + b - 1) hda
      (by rwa [hav])
    refine ⟨a + a * j, by omega, ?_, hj0, ?_⟩
    · calc a + a * j = a * (1 + j) := by ring
        _ ≤ a * (a + b - 1) := Nat.mul_le_mul_left a (by omega)
    · rwa [show a + a * j + a = a + a * (j + 1) by ring]
  obtain ⟨u2, hu2_pos, hu2_le, hdu2, hdu2a⟩ := hex_u2
  -- (4.2)
  have hd_1a : Δ (1 + a) = false := by
    have h := avoids_step_up ha hb hΔ hu1_pos hdu1 hdu1b le_rfl hd1 1
      (le_trans (bd_4_1a ha hab hu1_le) hn)
    simpa using h
  have hd_avv : Δ (a * (a + b) + (a + b)) = true := by
    have h := avoids_force ha hb hΔ (by omega) (by omega)
      (le_trans (bd_4_avv ha hab) hn) hd_1a hd_1a
    have heq : a * (1 + a) + b * (1 + a) = a * (a + b) + (a + b) := by ring
    simpa [heq] using h
  -- Claim 4.1
  have hclaim41_gen : ∀ h : ℕ, h ≤ a → Δ (a * a + a) = true → Δ (a * a + a - a * h) = true := by
    intro h hha hda2a
    exact avoids_step_down ha hb hΔ hu1_pos hdu1 hdu1b
      (Nat.add_pos_right _ ha) (le_trans (bd_4_a2a ha hab hu1_le) hn) hda2a h
      (by
        have : a * h ≤ a * a := Nat.mul_le_mul_left a hha
        omega)
  -- Claim 4.2
  have hclaim42 : ∀ w h : ℕ, 1 ≤ w → w + b * h ≤ a * (a + b) + b → Δ w = false →
      Δ (w + b * h) = false := fun w h hw1 hle hdw =>
    avoids_step_up hb ha (avoids_symm hΔ) hu2_pos hdu2 hdu2a hw1 hdw h
      (le_trans (bd_claim42 ha hab hu2_le hle) hn)
  -- Claim 4.3
  have hclaim43 : Δ r = false → Δ (a * a) = false := by
    intro hdr
    obtain ⟨j, hj, hj0, hj1⟩ := exists_flip_step Δ r a false q hdr (by rwa [add_comm, ← hb_qr])
    let u3 := r + a * j
    have hu3_le : u3 ≤ b - a := by
      have h1 : a * j + a ≤ a * q := by
        calc a * j + a = a * (j + 1) := by ring
          _ ≤ a * q := Nat.mul_le_mul_left a hj
      dsimp only [u3]; omega
    have hu3_pos : 1 ≤ u3 := by dsimp only [u3]; omega
    have res := avoids_step_down hb ha (avoids_symm hΔ) hu3_pos hj0
      (by rwa [show u3 + a = r + a * (j + 1) by dsimp only [u3]; ring])
      (Nat.mul_pos ha (by omega)) (le_trans (bd_claim43 ha hab hu3_le) hn) hd_av a
      (by
        have : b * a < a * (a + b) := by
          calc b * a = a * b := by ring
            _ < a * b + a * a := Nat.lt_add_of_pos_right (Nat.mul_pos ha ha)
            _ = a * (a + b) := by ring
        exact this)
    have heq : a * (a + b) - b * a = a * a := by
      have : a * (a + b) = a * a + b * a := by ring
      omega
    rwa [heq] at res
  -- Claim 4.4
  have hclaim44 : Δ r = true → Δ (a * r) = true → Δ (a * (a + b) + a) = false := by
    intro hdr hdar
    have hdvr : Δ ((a + b) * r) = false := by
      have := avoids_force ha hb hΔ (by omega) (by omega)
        (le_trans (bd_claim44_vr ha hab hr_lt) hn) hdr hdr
      have heq : a * r + b * r = (a + b) * r := by ring
      simpa [heq] using this
    obtain ⟨j, hj, hj0, hj1⟩ := exists_flip_step Δ (a * r) b true r hdar
      (by rwa [show a * r + b * r = (a + b) * r by ring])
    let u4 := a * r + b * j
    have hu4_le : u4 + b ≤ (a + b) * r := by
      have h1 : b * j + b ≤ b * r := by
        calc b * j + b = b * (j + 1) := by ring
          _ ≤ b * r := Nat.mul_le_mul_left b hj
      have h2 : a * r + b * r = (a + b) * r := by ring
      dsimp only [u4]; omega
    have h := avoids_step_up ha hb hΔ (Nat.add_pos_left (Nat.mul_pos ha (by omega)) _) hj0
      (by rwa [show u4 + b = a * r + b * (j + 1) by dsimp only [u4]; ring])
      (Nat.mul_pos ha (by omega)) hd_av 1 (le_trans (bd_claim44 ha hab hr_lt hu4_le) hn)
    simpa using h
  -- Claim 4.5
  have hclaim45 : Δ (a * (a + b) + a) = false := by
    by_cases hda2a : Δ (a * a + a) = false
    · have hle : a * a + a + b * a ≤ a * (a + b) + b := by
        have : a * a + a + b * a = a * (a + b) + a := by ring
        omega
      have res := hclaim42 (a * a + a) a (Nat.add_pos_right _ ha) hle hda2a
      rwa [show a * a + a + b * a = a * (a + b) + a by ring] at res
    · have hda2a' : Δ (a * a + a) = true := ne_bool_eq_not hda2a
      have hda2 : Δ (a * a) = true := by
        have h := hclaim41_gen 1 (by omega) hda2a'
        rwa [show a * a + a - a * 1 = a * a by omega] at h
      have hdr : Δ r = true := by
        by_contra hne
        have := hclaim43 (ne_bool_eq_not hne)
        rw [this] at hda2; exact Bool.false_ne_true hda2
      have hdar : Δ (a * r) = true := by
        have h := hclaim41_gen (a + 1 - r) (by omega) hda2a'
        have heq : a * a + a - a * (a + 1 - r) = a * r := by
          have : a * (a + 1 - r) + a * r = a * a + a := by
            calc a * (a + 1 - r) + a * r = a * (a + 1 - r + r) := by ring
              _ = a * (a + 1) := by rw [Nat.sub_add_cancel (by omega)]
              _ = a * a + a := by ring
          omega
        rwa [heq] at h
      exact hclaim44 hdr hdar
  -- Claim 4.6
  have hclaim46 : ∃ u : ℕ, 1 ≤ u ∧ u ≤ a * b - a ∧ Δ u = true ∧ Δ (u + a) = false := by
    set d := Nat.gcd a b
    have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left b (by omega)
    have hda_dvd : d ∣ a := Nat.gcd_dvd_left a b
    have hdb_dvd : d ∣ b := Nat.gcd_dvd_right a b
    set a' := a / d
    set b' := b / d
    have ha_eq : a = d * a' := (Nat.mul_div_cancel' hda_dvd).symm
    have hb_eq : b = d * b' := (Nat.mul_div_cancel' hdb_dvd).symm
    have hd_lt_a : d < a := by
      by_contra h
      have : d = a := le_antisymm (Nat.le_of_dvd (by omega) hda_dvd) (not_lt.mp h)
      exact ha_ndvd_b (this ▸ hdb_dvd)
    have ha'_ge2 : 2 ≤ a' := by
      by_contra h
      have := Nat.mul_le_mul_left d (show a' ≤ 1 by omega)
      omega
    have hb'_gt_a' : a' < b' := by
      by_contra h
      have := Nat.mul_le_mul_left d (not_lt.mp h)
      omega
    by_cases hddb : Δ (d * b) = false
    · have hsum : d * b + b * (a - d) = a * b := by
        calc d * b + b * (a - d) = b * (d + (a - d)) := by ring
          _ = b * a := by rw [Nat.add_sub_cancel' (le_of_lt hd_lt_a)]
          _ = a * b := by ring
      have hle : d * b + b * (a - d) ≤ a * (a + b) + b := by
        rw [hsum]
        have : a * b ≤ a * (a + b) := Nat.mul_le_mul_left a (Nat.le_add_left _ _)
        omega
      have hdab : Δ (a * b) = false := by
        have := hclaim42 (d * b) (a - d) (Nat.mul_pos hd_pos hb) hle hddb
        rwa [hsum] at this
      have htop : a + a * (b - 1) = a * b := by
        calc a + a * (b - 1) = a * (1 + (b - 1)) := by ring
          _ = a * b := by rw [show 1 + (b - 1) = b by omega]
      obtain ⟨j, hj, hj0, hj1⟩ := exists_flip_step Δ a a true (b - 1) hda (by rwa [htop])
      refine ⟨a + a * j, by omega, ?_, hj0, ?_⟩
      · have h1 : a + a * j + a ≤ a * b := by
          calc a + a * j + a = a * (j + 1) + a := by ring
            _ ≤ a * (b - 1) + a := Nat.add_le_add_right (Nat.mul_le_mul_left a hj) a
            _ = a * b := by omega
        omega
      · rwa [show a + a * j + a = a + a * (j + 1) by ring]
    · have hddb' : Δ (d * b) = true := ne_bool_eq_not hddb
      by_cases hdd : Δ d = true
      · have hdd_le_b : d ≤ b := Nat.le_of_dvd (by omega) hdb_dvd
        have hddv : Δ (d * (a + b)) = false := by
          have := avoids_force ha hb hΔ hd_pos hd_pos (le_trans (bd_dd ha hab hdd_le_b) hn) hdd hdd
          have heq : a * d + b * d = d * (a + b) := by ring
          simpa [heq] using this
        have hstep_cnt : d * b + a * d = d * (a + b) := by ring
        obtain ⟨j, hj, hj0, hj1⟩ := exists_flip_step Δ (d * b) a true d hddb'
          (by rwa [hstep_cnt])
        have hdv_le_ab : d * (a + b) ≤ a * b := by
          have h1 : a' + b' ≤ a' * b' := by zify; nlinarith
          calc d * (a + b) = d * (d * a' + d * b') := by rw [ha_eq, hb_eq]
            _ = d * d * (a' + b') := by ring
            _ ≤ d * d * (a' * b') := Nat.mul_le_mul_left _ h1
            _ = a * b := by rw [ha_eq, hb_eq]; ring
        refine ⟨d * b + a * j, Nat.add_pos_left (Nat.mul_pos hd_pos hb) _, ?_, hj0, ?_⟩
        · have h1 : d * b + a * j + a ≤ d * (a + b) := by
            calc d * b + a * j + a = d * b + a * (j + 1) := by ring
              _ ≤ d * b + a * d := Nat.add_le_add_left (Nat.mul_le_mul_left a hj) _
              _ = d * (a + b) := hstep_cnt
          omega
        · rwa [show d * b + a * j + a = d * b + a * (j + 1) by ring]
      · have hdd0 : Δ d = false := ne_bool_eq_not hdd
        have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd (by omega : 0 < d)
        obtain ⟨s, t, hs1, hsb', ht1, hta', hst⟩ := coprime_inv_pair ha'_ge2 (by omega) hcop
        have hsum_eq : d + b * t = a * s := by
          rw [ha_eq, hb_eq]
          calc d + d * b' * t = d * (b' * t + 1) := by ring
            _ = d * (a' * s) := by rw [hst]
            _ = d * a' * s := by ring
        have hs_lt_b : s < b := by
          have : b' ≤ b := by rw [hb_eq]; simpa using Nat.mul_le_mul_right b' hd_pos
          omega
        have hs_ge2 : 2 ≤ s := by
          by_contra h; have : s = 1 := by omega
          rw [this, mul_one] at hsum_eq
          have : b ≤ b * t := by simpa using Nat.mul_le_mul_left b ht1
          omega
        have hle : d + b * t ≤ a * (a + b) + b := by
          rw [hsum_eq]
          have : a * s ≤ a * b := Nat.mul_le_mul_left a (le_of_lt hs_lt_b)
          have : a * b ≤ a * (a + b) := Nat.mul_le_mul_left a (Nat.le_add_left _ _)
          omega
        have hdas : Δ (a * s) = false := by
          have := hclaim42 d t hd_pos hle hdd0
          rwa [hsum_eq] at this
        have htop : a + a * (s - 1) = a * s := by
          calc a + a * (s - 1) = a * (1 + (s - 1)) := by ring
            _ = a * s := by rw [show 1 + (s - 1) = s by omega]
        obtain ⟨j, hj, hj0, hj1⟩ := exists_flip_step Δ a a true (s - 1) hda (by rwa [htop])
        refine ⟨a + a * j, by omega, ?_, hj0, ?_⟩
        · have h1 : a + a * j + a ≤ a * s := by
            calc a + a * j + a = a * (j + 1) + a := by ring
              _ ≤ a * (s - 1) + a := Nat.add_le_add_right (Nat.mul_le_mul_left a hj) a
              _ = a * s := by omega
          have h2 : a * s ≤ a * b := Nat.mul_le_mul_left a (le_of_lt hs_lt_b)
          omega
        · rwa [show a + a * j + a = a + a * (j + 1) by ring]
  obtain ⟨u, hu1, hule, hdu, hdua⟩ := hclaim46
  have hres := avoids_step_down hb ha (avoids_symm hΔ) hu1 hdu hdua
    (Nat.add_pos_right _ (by omega)) (le_trans (bd_claim46_final ha hab hule) hn) hd_avv 1
    (by
      have : b < a * (a + b) + (a + b) := by omega
      simpa using this)
  have heq : a * (a + b) + (a + b) - b * 1 = a * (a + b) + a := by omega
  rw [heq] at hres
  rw [hres] at hclaim45
  exact Bool.false_ne_true hclaim45.symm

/-! ### Theorem 1.1 upper bound for `a x + b y = z` -/

private lemma thm11_upper_two_false {a b n : ℕ} {Δ : ℕ → Bool}
    (ha : 1 ≤ a) (hab : a ≤ b) (hn : a * (a + b) ^ 2 + b ≤ n)
    (hΔ : Avoids a b n Δ) (hd1 : Δ 1 = false) : False := by
  have hb : 1 ≤ b := le_trans ha hab
  have hdv : Δ (a + b) = true := by
    have := avoids_force ha hb hΔ le_rfl le_rfl (le_trans (bd_1_1 ha hab) hn) hd1 hd1
    simpa using this
  have hdv2 : Δ ((a + b) ^ 2) = false := by
    have := avoids_force ha hb hΔ (by omega) (by omega) (le_trans (bd_vv ha hab) hn) hdv hdv
    have heq : a * (a + b) + b * (a + b) = (a + b) ^ 2 := by ring
    simpa [heq] using this
  have hd_av2b : Δ (a * (a + b) ^ 2 + b) = true := by
    have hv_ge1 : 1 ≤ a + b := by omega
    have hx_pos : 1 ≤ (a + b) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hv_ge1 hv_ge1
    have := avoids_force ha hb hΔ hx_pos le_rfl (le_trans bd_v2_1 hn) hdv2 hd1
    simpa using this
  have hd_av_ne : Δ (a * (a + b)) ≠ Δ a :=
    hΔ a a (a * (a + b)) ha
      (by
        have h := le_trans (bd_aa_ab ha hab) hn
        have h1 : a ≤ a * a := by simpa using Nat.mul_le_mul_right a ha
        omega)
      ha
      (by
        have h := le_trans (bd_aa_ab ha hab) hn
        have h1 : a ≤ b * a := by simpa using Nat.mul_le_mul_right a hb
        omega)
      (Nat.mul_pos ha (by omega))
      (by
        have h := le_trans (bd_aa_ab ha hab) hn
        have h1 : a * (a + b) = a * a + b * a := by ring
        omega)
      (by ring) rfl
  have hd_bv_ne : Δ (b * (a + b)) ≠ Δ b :=
    hΔ b b (b * (a + b)) hb
      (by
        have h := le_trans (bd_ab_bb ha hab) hn
        have h1 : b ≤ a * b := by simpa using Nat.mul_le_mul_right b ha
        omega)
      hb
      (by
        have h := le_trans (bd_ab_bb ha hab) hn
        have h1 : b ≤ b * b := by simpa using Nat.mul_le_mul_right b hb
        omega)
      (Nat.mul_pos hb (by omega))
      (by
        have h := le_trans (bd_ab_bb ha hab) hn
        have h1 : b * (a + b) = a * b + b * b := by ring
        omega)
      (by ring) rfl
  have hda_eq_db : Δ a = Δ b := by
    by_contra hne
    have h1 : Δ (a * (a + b)) = Δ b := by
      cases x : Δ a <;> cases y : Δ b <;> cases z : Δ (a * (a + b)) <;> simp_all
    have h2 : Δ (b * (a + b)) = Δ a := by
      cases x : Δ a <;> cases y : Δ b <;> cases z : Δ (b * (a + b)) <;> simp_all
    have h3 := avoids_force ha hb hΔ hb (Nat.mul_pos ha (by omega))
      (le_trans (bd_b_av ha hab) hn) rfl h1
    have h4 := avoids_force ha hb hΔ (Nat.mul_pos hb (by omega)) ha
      (by have heq : a * (b * (a + b)) + b * a = a * b + b * (a * (a + b)) := by ring
          rw [heq]; exact le_trans (bd_b_av ha hab) hn) h2 rfl
    have heq : a * b + b * (a * (a + b)) = a * (b * (a + b)) + b * a := by ring
    rw [heq] at h3; rw [h3] at h4
    cases x : Δ a <;> cases y : Δ b <;> simp_all
  by_cases hdvd : a ∣ b * (b - 1)
  · obtain ⟨q0, hq0⟩ := hdvd
    set δ := Δ a
    have h0b : Δ b = δ := hda_eq_db.symm
    have h0bv : Δ (b * (a + b)) = !δ := by rw [← h0b]; exact ne_bool_eq_not hd_bv_ne
    let off := if δ then 0 else a * (a + b)
    have h22 : Δ (a * b + b * (a + b) + off) = false := by
      cases hδ : δ
      · have hvb : Δ (a + b + b) = true := by
          have h := avoids_step_up hb ha (avoids_symm hΔ) hb (h0b.trans hδ)
            (by rw [add_comm]; exact hdv) (by omega) hdv 1
            (by
              have h1 : b * b + a * (a + b + b * 1) = (a + b) ^ 2 := by ring
              have h2 : (a + b) ^ 2 ≤ a * (a + b) ^ 2 := by
                simpa using Nat.mul_le_mul_right ((a + b) ^ 2) ha
              exact le_trans (by omega) hn)
          simpa using h
        have hbd : a * (a + b + b) + b * (a + b) ≤ a * (a + b) ^ 2 + b := bd_22_0 ha hab
        have := avoids_force ha hb hΔ (by omega) (by omega) (le_trans hbd hn) hvb hdv
        have heq : a * (a + b + b) + b * (a + b) = a * b + b * (a + b) + a * (a + b) := by ring
        simpa [off, hδ, heq] using this
      · have hbd : a * b + b * (a + b) ≤ a * (a + b) ^ 2 + b := bd_dv ha hab
        have := avoids_force ha hb hΔ hb (by omega) (le_trans hbd hn) (h0b.trans hδ) hdv
        simpa [off, hδ] using this
    have h23 : ∀ i : ℕ, 1 ≤ i → i ≤ a →
        Δ (i * b * (a + b - 1) + a * b + b + off) = false := by
      intro i
      induction i with
      | zero => intro h0'; omega
      | succ i ih =>
        intro _ hia
        by_cases hi0 : i = 0
        · subst hi0
          have heq : a * b + b * (a + b) + off = 1 * b * (a + b - 1) + a * b + b + off := by
            have : b * (a + b) = b * (a + b - 1) + b := by
              calc b * (a + b) = b * (a + b - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
                _ = b * (a + b - 1) + b := by ring
            rw [one_mul]; omega
          rwa [← heq]
        · have hprev := ih (by omega) (by omega)
          let w := i * q0 + (i + 1) * b + if δ then 0 else (a + b)
          have hbq : a * q0 = b * (b - 1) := hq0.symm
          have hoff : a * (if δ then 0 else (a + b)) = off := by
            dsimp only [off]; cases δ <;> simp
          have hw_prev : a * w + b * 1 = i * b * (a + b - 1) + a * b + b + off := by
            calc a * w + b * 1
                = i * (a * q0) + (i + 1) * a * b + a * (if δ then 0 else (a + b)) + b := by
                  dsimp only [w]; ring
              _ = i * (b * (b - 1)) + i * a * b + a * b + b + off := by
                  rw [hbq, hoff]; ring
              _ = i * b * (a + (b - 1)) + a * b + b + off := by ring
              _ = i * b * (a + b - 1) + a * b + b + off := by
                  rw [show a + (b - 1) = a + b - 1 by omega]
          have hw_next : a * w + b * (a + b) = (i + 1) * b * (a + b - 1) + a * b + b + off := by
            have hbv1 : b * (a + b) = b * (a + b - 1) + b := by
              calc b * (a + b) = b * (a + b - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
                _ = b * (a + b - 1) + b := by ring
            calc a * w + b * (a + b)
                = (a * w + b * 1) + b * (a + b - 1) := by omega
              _ = (i * b * (a + b - 1) + a * b + b + off) + b * (a + b - 1) := by rw [hw_prev]
              _ = (i + 1) * b * (a + b - 1) + a * b + b + off := by ring
          have hoff_le : off ≤ a * (a + b) := by dsimp only [off]; cases δ <;> simp
          have hw_bd : a * w + b * (a + b) ≤ n := by
            rw [hw_next]; exact le_trans (bd_h23 ha hab hia hoff_le) hn
          have hw_pos : 1 ≤ w := by
            have : b ≤ (i + 1) * b := by
              simpa using Nat.mul_le_mul_right b (Nat.succ_pos i)
            dsimp only [w]; omega
          have hw_prev_bd : i * b * (a + b - 1) + a * b + b + off ≤ n := by
            have h1 : b * 1 ≤ b * (a + b) := Nat.mul_le_mul_left b (by omega)
            omega
          have hw_col : Δ w = true :=
            avoids_force_arg hb ha (avoids_symm hΔ) le_rfl hw_pos hw_prev_bd
              (by rw [add_comm]; exact hw_prev) hd1 hprev
          have := avoids_force ha hb hΔ hw_pos (by omega) hw_bd hw_col hdv
          rwa [hw_next] at this
    have ha_res := h23 a ha le_rfl
    have hfinal_eq : a * b * (a + b - 1) + a * b + b + off = a * b * (a + b) + b + off := by
      have : a * b * (a + b - 1) + a * b = a * b * (a + b) := by
        calc a * b * (a + b - 1) + a * b = a * b * (a + b - 1 + 1) := by ring
          _ = a * b * (a + b) := by rw [Nat.sub_add_cancel (by omega)]
      omega
    rw [hfinal_eq] at ha_res
    cases hδ : δ
    · have h0a : Δ a = false := hδ
      have hsum_eq : a * a + b * (a * (a + b) + a + 1) = a * b * (a + b) + b + a * (a + b) := by ring
      have hd_big : Δ (a * (a + b) + a + 1) = true :=
        avoids_force_arg ha hb hΔ ha (by omega)
          (le_trans (by
            have : a * b * (a + b) + a * (a + b) ≤ a * (a + b) ^ 2 := by
              have h1 : a * (a + b) ≤ a * (a * (a + b)) := by
                simpa using Nat.mul_le_mul_right (a * (a + b)) ha
              have h2 : a * b * (a + b) + a * (a * (a + b)) = a * (a + b) ^ 2 := by ring
              omega
            omega) hn)
          hsum_eq h0a (by simpa [off, hδ, hsum_eq] using ha_res)
      by_cases ha1 : a = 1
      · subst ha1
        have heq1 : 1 * b * (1 + b) + b + 1 * (1 + b) = 1 * (1 + b) ^ 2 + b := by ring
        simp only [off, hδ, Bool.false_eq_true, ↓reduceIte] at ha_res
        rw [heq1] at ha_res
        rw [ha_res] at hd_av2b; exact Bool.false_ne_true hd_av2b
      · have ha2 : 2 ≤ a := by omega
        have hsum2 := bd_case0_sum2 ha2 hab
        have hpos_avb : 1 ≤ a * (a + b) - b := by
          have : b < a * (a + b) := by
            calc b < a + b := Nat.lt_add_of_pos_left (by omega)
              _ = 1 * (a + b) := (one_mul _).symm
              _ ≤ a * (a + b) := Nat.mul_le_mul_right _ ha
          omega
        have hd_avb : Δ (a * (a + b) - b) = false := by
          have := avoids_force_arg hb ha (avoids_symm hΔ) (by omega) hpos_avb
            hn (by rw [add_comm]; exact hsum2) hd_big hd_av2b
          simpa using this
        have hd_a2b := avoids_step_down hb ha (avoids_symm hΔ) hb (h0b.trans hδ)
          (by rw [add_comm]; exact hdv) hpos_avb (le_trans (bd_case0_down ha2 hab) hn) hd_avb
          (a - 2) (by
            have h1 : b * (a - 2) + 2 * b = b * a := by
              calc b * (a - 2) + 2 * b = b * (a - 2 + 2) := by ring
                _ = b * a := by rw [Nat.sub_add_cancel ha2]
            have h2 : a * (a + b) = a * a + b * a := by ring
            omega)
        have hsub_eq : a * (a + b) - b - b * (a - 2) = a * a + b := by
          have h1 : b * (a - 2) + 2 * b = b * a := by
            calc b * (a - 2) + 2 * b = b * (a - 2 + 2) := by ring
              _ = b * a := by rw [Nat.sub_add_cancel ha2]
          have h2 : a * (a + b) = a * a + b * a := by ring
          omega
        rw [hsub_eq] at hd_a2b
        have hd_a2b_t : Δ (a * a + b) = true := by
          have hbd : a * a + b * 1 ≤ a * (a + b) ^ 2 + b := by
            have : a ≤ (a + b) ^ 2 := le_trans (Nat.le_add_right a b) bd_sq_ge_self
            have : a * a ≤ a * (a + b) ^ 2 := Nat.mul_le_mul_left a this
            omega
          have := avoids_force ha hb hΔ ha le_rfl (le_trans hbd hn) h0a hd1
          simpa using this
        rw [hd_a2b] at hd_a2b_t; exact Bool.false_ne_true hd_a2b_t
    · have hsum_eq : a * (b * (a + b)) + b * 1 = a * b * (a + b) + b + 0 := by ring
      have hbd : a * b * (a + b) + b + 0 ≤ a * (a + b) ^ 2 + b := by
        have : a * b * (a + b) ≤ a * (a + b) ^ 2 := by
          have h1 : b ≤ a + b := Nat.le_add_left _ _
          have := Nat.mul_le_mul_left a (Nat.mul_le_mul_right (a + b) h1)
          simpa [sq, mul_assoc] using this
        omega
      have hbad := avoids_force_arg (δ := false) ha hb hΔ (Nat.mul_pos hb (by omega)) le_rfl
        (le_trans hbd hn) hsum_eq (h0bv.trans (by simp [hδ]))
        (by simpa [off, hδ] using ha_res)
      rw [hd1] at hbad; exact Bool.false_ne_true hbad
  · cases hδ : Δ a
    · exact thm12_delta0 ha hab hn hdvd hΔ hd1 hδ (hda_eq_db.symm.trans hδ)
    · exact thm12_delta1 ha hab hn hdvd hΔ hd1 hδ (hda_eq_db.symm.trans hδ)

private lemma thm11_upper_two_clean {a b n : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hn : a * (a + b) ^ 2 + b ≤ n) (Δ : ℕ → Bool) :
    ¬ Avoids a b n Δ := by
  intro hΔ
  by_cases h1 : Δ 1 = false
  · exact thm11_upper_two_false ha hab hn hΔ h1
  · exact thm11_upper_two_false ha hab hn (avoids_not hΔ) (by simp [ne_bool_eq_not h1])

/-! ### Lower bound coloring for `n < aMin * v^2 + v - aMin` -/

private lemma lower_bound_avoids (m : ℕ) (a : Fin m → ℕ) (aMin n : ℕ)
    (_ha : ∀ i, 1 ≤ a i) (hmin : ∀ i, aMin ≤ a i) (_haMin : 1 ≤ aMin)
    (hn : n < aMin * (∑ i : Fin m, a i) ^ 2 + (∑ i : Fin m, a i) - aMin) :
    let v := ∑ i : Fin m, a i
    ¬ HasMonoSol m a n (fun k => decide (v ≤ k ∧ k < v ^ 2)) := by
  intro v ⟨x₀, x, hx01, hx0n, hxb, hsum, hcol⟩
  have hn' : n < aMin * v ^ 2 + v - aMin := hn
  have hv_ge : 2 ≤ v := by
    by_contra h
    rcases (by omega : v = 0 ∨ v = 1) with hv0 | hv1
    · rw [hv0] at hn'; simp at hn'
    · rw [hv1] at hn'; simp at hn'; omega
  by_cases h0 : v ≤ x₀ ∧ x₀ < v ^ 2
  · have hx_ge : ∀ i : Fin m, v ≤ x i := fun i => by
      have := hcol i; simp [h0] at this; exact this.1
    have hsum_ge : v ^ 2 ≤ x₀ := by
      rw [← hsum]
      calc v ^ 2 = (∑ i : Fin m, a i) * v := by ring
        _ = ∑ i : Fin m, a i * v := Finset.sum_mul _ _ _
        _ ≤ ∑ i : Fin m, a i * x i :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hx_ge i)
    omega
  · have hx_out : ∀ i : Fin m, x i < v ∨ v ^ 2 ≤ x i := fun i => by
      have := hcol i; simp [h0] at this
      by_cases hlt : x i < v
      · exact Or.inl hlt
      · exact Or.inr (this (not_lt.mp hlt))
    by_cases hall : ∀ i : Fin m, x i < v
    · have hsum_lo : v ≤ x₀ := by
        rw [← hsum]
        calc v = ∑ i : Fin m, a i * 1 := by simp [v]
          _ ≤ ∑ i : Fin m, a i * x i :=
              Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hxb i).1
      have hsum_hi : x₀ ≤ v * (v - 1) := by
        rw [← hsum]
        calc ∑ i : Fin m, a i * x i
            ≤ ∑ i : Fin m, a i * (v - 1) :=
              Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by have := hall i; omega)
          _ = v * (v - 1) := (Finset.sum_mul _ _ _).symm
      have hv_lt : v * (v - 1) < v ^ 2 := by
        have : v * (v - 1) + v = v ^ 2 := by
          calc v * (v - 1) + v = v * (v - 1 + 1) := by ring
            _ = v * v := by rw [Nat.sub_add_cancel (by omega)]
            _ = v ^ 2 := by ring
        omega
      exact h0 ⟨hsum_lo, lt_of_le_of_lt hsum_hi hv_lt⟩
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hxj : v ^ 2 ≤ x j := (hx_out j).resolve_left (not_lt.mpr hj)
      have hrest : ∑ i ∈ Finset.univ.erase j, a i * 1 ≤
          ∑ i ∈ Finset.univ.erase j, a i * x i :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hxb i).1
      have hsplit1 : v = a j + ∑ i ∈ Finset.univ.erase j, a i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      have hsplit2 : x₀ = a j * x j + ∑ i ∈ Finset.univ.erase j, a i * x i := by
        rw [← hsum]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      have hge : a j * v ^ 2 + (v - a j) ≤ x₀ := by
        rw [hsplit2]
        have h1 : a j * v ^ 2 ≤ a j * x j := Nat.mul_le_mul_left _ hxj
        have h2 : v - a j = ∑ i ∈ Finset.univ.erase j, a i * 1 := by simp [hsplit1]
        omega
      have hmon : aMin * v ^ 2 + v - aMin ≤ a j * v ^ 2 + (v - a j) := by
        have hle_j : a j ≤ v := by omega
        have hmin_j : aMin ≤ a j := hmin j
        have hv1 : 1 ≤ v ^ 2 := by
          simpa [sq] using Nat.mul_le_mul (show 1 ≤ v by omega) (show 1 ≤ v by omega)
        have haMin_le : aMin ≤ aMin * v ^ 2 + v := by
          have : aMin ≤ aMin * v ^ 2 := by simpa using Nat.mul_le_mul_left aMin hv1
          omega
        have h1Z : (aMin : ℤ) ≤ a j := by exact_mod_cast hmin_j
        have hv1Z : (1 : ℤ) ≤ (v : ℤ) ^ 2 := by exact_mod_cast hv1
        zify [haMin_le, hle_j]
        nlinarith
      omega

private lemma thm11_general (m : ℕ) (hm : 2 ≤ m) (a : Fin m → ℕ)
    (ha : ∀ i, 1 ≤ a i) (aMin : ℕ) (hmin : ∀ i, aMin ≤ a i) (hex : ∃ i, a i = aMin) :
    let v := ∑ i : Fin m, a i
    IsTwoColorRado m a (aMin * v ^ 2 + v - aMin) ∧
    IsTwoColorRado 2 ![aMin, v - aMin] (aMin * v ^ 2 + v - aMin) := by
  intro v
  obtain ⟨i₀, hi₀⟩ := hex
  have haMin : 1 ≤ aMin := hi₀ ▸ ha i₀
  have hsum_split : v = aMin + ∑ i ∈ Finset.univ.erase i₀, a i := by
    have := (Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)).symm
    rwa [hi₀] at this
  have hb_ge : aMin ≤ v - aMin := by
    have hcard : 1 ≤ (Finset.univ.erase i₀).card := by
      have := Finset.card_erase_of_mem (Finset.mem_univ i₀)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
    have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hj
    have := hmin j
    omega
  have hR_pos : 1 ≤ aMin * v ^ 2 + v - aMin := by
    have : 2 ≤ v := by omega
    have hv1 : 1 ≤ v ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (show 1 ≤ v by omega) (show 1 ≤ v by omega)
    have h1 : aMin ≤ aMin * v ^ 2 := by simpa using Nat.mul_le_mul_left aMin hv1
    omega
  have hupper_two : ∀ n : ℕ, aMin * v ^ 2 + v - aMin ≤ n → ∀ color : ℕ → Bool,
      ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n ∧ 1 ≤ z ∧ z ≤ n ∧
        aMin * x + (v - aMin) * y = z ∧ color x = color y ∧ color z = color x := by
    intro n hn color
    have hn' : aMin * (aMin + (v - aMin)) ^ 2 + (v - aMin) ≤ n := by
      have heq1 : aMin + (v - aMin) = v := by omega
      have heq2 : aMin * v ^ 2 + (v - aMin) = aMin * v ^ 2 + v - aMin := by omega
      rw [heq1, heq2]; exact hn
    have hna := thm11_upper_two_clean haMin hb_ge hn' color
    unfold Avoids at hna
    push Not at hna
    exact hna
  have hR1 : IsTwoColorRado m a (aMin * v ^ 2 + v - aMin) := by
    refine ⟨hR_pos, ?_, ?_⟩
    · intro n hn color
      obtain ⟨x, y, z, hx1, hxn, hy1, hyn, hz1, hzn, heq, hxy, hzx⟩ := hupper_two n hn color
      refine ⟨z, fun i => if i = i₀ then x else y, hz1, hzn,
        fun i => by dsimp only; split_ifs <;> omega, ?_, ?_⟩
      · rw [← Finset.add_sum_erase Finset.univ (fun i => a i * if i = i₀ then x else y) (Finset.mem_univ i₀)]
        simp only [↓reduceIte, hi₀]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, a i * (if i = i₀ then x else y) =
            (∑ i ∈ Finset.univ.erase i₀, a i) * y := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [Finset.ne_of_mem_erase hi]
        rw [hrest, show ∑ i ∈ Finset.univ.erase i₀, a i = v - aMin by omega, heq]
      · intro i; dsimp only; split_ifs
        · exact hzx.symm
        · exact hxy.symm.trans hzx.symm
    · intro n _ hlt
      exact ⟨fun k => decide (v ≤ k ∧ k < v ^ 2), lower_bound_avoids m a aMin n ha hmin haMin hlt⟩
  have hR2 : IsTwoColorRado 2 ![aMin, v - aMin] (aMin * v ^ 2 + v - aMin) := by
    have hsum2 : ∑ i : Fin 2, ![aMin, v - aMin] i = v := by
      simp [Fin.sum_univ_two]; omega
    refine ⟨hR_pos, ?_, ?_⟩
    · intro n hn color
      obtain ⟨x, y, z, hx1, hxn, hy1, hyn, hz1, hzn, heq, hxy, hzx⟩ := hupper_two n hn color
      refine ⟨z, ![x, y], hz1, hzn, fun i => by fin_cases i <;> simp [hx1, hxn, hy1, hyn], ?_, ?_⟩
      · simpa [Fin.sum_univ_two] using heq
      · intro i; fin_cases i
        · exact hzx.symm
        · exact hxy.symm.trans hzx.symm
    · intro n _ hlt
      have hmin2 : ∀ i : Fin 2, aMin ≤ ![aMin, v - aMin] i := fun i => by
        fin_cases i
        · exact le_rfl
        · exact hb_ge
      have ha2 : ∀ i : Fin 2, 1 ≤ ![aMin, v - aMin] i := fun i => le_trans haMin (hmin2 i)
      refine ⟨fun k => decide (v ≤ k ∧ k < v ^ 2), ?_⟩
      have hlb := lower_bound_avoids 2 ![aMin, v - aMin] aMin n ha2 hmin2 haMin (by simpa [hsum2] using hlt)
      simpa [hsum2] using hlb
  exact ⟨hR1, hR2⟩

private lemma part1_parent :
    (∀ color : Fin 5 → Bool, ∃ x y z : Fin 5,
      (x.val + 1) + (y.val + 1) = z.val + 1 ∧
      color x = color y ∧ color y = color z) ∧
    (∃ color : Fin 4 → Bool, ∀ x y z : Fin 4,
      (x.val + 1) + (y.val + 1) = z.val + 1 →
      ¬ (color x = color y ∧ color y = color z)) := by
  have h := (thm11_general 2 le_rfl (fun _ => 1) (fun _ => le_rfl) 1 (fun _ => le_rfl) ⟨0, rfl⟩).1
  constructor
  · intro color
    let c : ℕ → Bool := fun k =>
      if hk : 1 ≤ k ∧ k ≤ 5 then color ⟨k - 1, by omega⟩ else false
    obtain ⟨x₀, x, hx01, hx05, hxb, hsum, hcol⟩ := h.2.1 5 (by norm_num) c
    have hx0b := hxb 0
    have hx1b := hxb 1
    refine ⟨⟨x 0 - 1, by omega⟩, ⟨x 1 - 1, by omega⟩, ⟨x₀ - 1, by omega⟩, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_two, one_mul] at hsum; dsimp only; omega
    · have h0 := hcol 0; have h1 := hcol 1
      simp only [c, hx01, hx05, and_self, ↓reduceDIte, hx0b.1, hx0b.2, hx1b.1, hx1b.2] at h0 h1
      exact h0.trans h1.symm
    · have h1 := hcol 1
      simp only [c, hx01, hx05, and_self, ↓reduceDIte, hx1b.1, hx1b.2] at h1
      exact h1
  · obtain ⟨c, hc⟩ := h.2.2 4 (by norm_num) (by norm_num)
    refine ⟨fun i => c (i.val + 1), fun x y z heq ⟨hxy, hyz⟩ => hc ?_⟩
    refine ⟨z.val + 1, ![x.val + 1, y.val + 1], by omega, by omega,
      fun i => by fin_cases i <;> simp, ?_, ?_⟩
    · simpa [Fin.sum_univ_two] using heq
    · intro i; fin_cases i
      · exact hxy.trans hyz
      · exact hyz

private lemma part3_bb (m : ℕ) (hm : 2 ≤ m) :
    IsTwoColorRado m (fun _ => 1) (m ^ 2 + m - 1) := by
  have h := (thm11_general m hm (fun _ => 1) (fun _ => le_rfl) 1
    (fun _ => le_rfl) ⟨⟨0, by omega⟩, rfl⟩).1
  have hv : ∑ _ : Fin m, 1 = m := by simp
  simpa [hv] using h

private lemma part4_abbott (m c : ℕ) (hm : 2 ≤ m) (hc : 1 ≤ c) :
    IsTwoColorRado m (fun _ => c) (c ^ 3 * m ^ 2 + c * m - c) := by
  have h := (thm11_general m hm (fun _ => c) (fun _ => hc) c
    (fun _ => le_rfl) ⟨⟨0, by omega⟩, rfl⟩).1
  have hv : ∑ _ : Fin m, c = m * c := by simp
  have heq : c * (m * c) ^ 2 + m * c - c = c ^ 3 * m ^ 2 + c * m - c := by
    have : c * (m * c) ^ 2 + m * c = c ^ 3 * m ^ 2 + c * m := by ring
    rw [this]
  simpa [hv, heq] using h

private lemma part5_js (m : ℕ) (hm : 2 ≤ m) (a : Fin m → ℕ)
    (ha : ∀ i : Fin m, 1 ≤ a i) (hex : ∃ i : Fin m, a i = 1) :
    let b := (∑ i : Fin m, a i) - 1
    IsTwoColorRado m a (b ^ 2 + 3 * b + 1) := by
  intro b
  have h := (thm11_general m hm a ha 1 ha hex).1
  obtain ⟨i₀, hi₀⟩ := hex
  have hv_ge : 1 ≤ ∑ i : Fin m, a i := by
    have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    omega
  have heq : 1 * (∑ i : Fin m, a i) ^ 2 + (∑ i : Fin m, a i) - 1 = b ^ 2 + 3 * b + 1 := by
    have hv : ∑ i : Fin m, a i = b + 1 := by omega
    rw [hv]
    have : 1 * (b + 1) ^ 2 + (b + 1) = b ^ 2 + 3 * b + 2 := by ring
    omega
  rw [heq] at h; exact h

end OMA.P_mo_39198_c2

open OMA.S_mo_39198_c2 OMA.P_mo_39198_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_39198_c2.main :=
  ⟨part1_parent, thm11_general, part3_bb, part4_abbott, part5_js⟩

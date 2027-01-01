import OMAStatements.S_mo_481819_c2
import Mathlib

namespace CountProof
open OMA.S_mo_481819_c2

/-- In a finite cyclic group the `n`-th powers are the elements killed by `|G| / gcd(n, |G|)`. -/
lemma range_eq_ker {G : Type} [CommGroup G] [IsCyclic G] [Finite G] (n : ℕ) :
    (powMonoidHom n : G →* G).range = (powMonoidHom (Nat.card G / (Nat.card G).gcd n) : G →* G).ker := by
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul]
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (Nat.card G) n
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_left (Nat.card G) n
    have hpos : 0 < (Nat.card G).gcd n := Nat.gcd_pos_of_pos_left _ Nat.card_pos
    have h1 : Nat.card G / (Nat.card G).gcd n = m := Nat.div_eq_of_eq_mul_right hpos hm
    have h2 : n * (Nat.card G / (Nat.card G).gcd n) = Nat.card G * k := by
      rw [h1]
      conv_lhs => rw [hk]
      conv_rhs => rw [hm]
      ring
    rw [h2, pow_mul, pow_card_eq_one', one_pow]
  · rw [IsCyclic.card_powMonoidHom_ker, IsCyclic.card_powMonoidHom_range]
    exact (Nat.gcd_eq_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))).le

variable {p : ℕ} [Fact p.Prime] {a : ℤ}

lemma card_units' : Nat.card (ZMod p)ˣ = p - 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

lemma ne_zero (ha : ¬ (p : ℤ) ∣ a) : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h)

lemma root_of_pow (ha : ¬ (p : ℤ) ∣ a) (n : ℕ) (h : (a : ZMod p) ^ ((p - 1) / n.gcd (p - 1)) = 1) :
    ∃ w : (ZMod p)ˣ, (w : ZMod p) ^ n = a := by
  let u : (ZMod p)ˣ := Units.mk0 _ (ne_zero ha)
  have hu : u ∈ (powMonoidHom (Nat.card (ZMod p)ˣ / (Nat.card (ZMod p)ˣ).gcd n) : (ZMod p)ˣ →* (ZMod p)ˣ).ker := by
    rw [MonoidHom.mem_ker, powMonoidHom_apply, card_units', Nat.gcd_comm]
    ext
    rw [Units.val_pow_eq_pow_val]
    simpa [u] using h
  rw [← range_eq_ker] at hu
  obtain ⟨w, hw⟩ := hu
  refine ⟨w, ?_⟩
  have := congrArg (Units.val) hw
  simpa [u] using this

lemma count_of_root (n : ℕ) (w : (ZMod p)ˣ) (hn : 1 ≤ n) (hw : (w : ZMod p) ^ n = a) :
    solutions n p a = n.gcd (p - 1) := by
  rw [Nat.gcd_comm, ← card_units' (p := p), ← IsCyclic.card_powMonoidHom_ker]
  unfold solutions
  rw [← Nat.card_coe_set_eq]
  symm
  refine Nat.card_eq_of_bijective
    (fun k : (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker => (⟨((k : (ZMod p)ˣ) : ZMod p) * w, ?_⟩ :
      {x : ZMod p | x ^ n = (a : ZMod p)})) ⟨?_, ?_⟩
  · have hk := k.2
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hk
    have hk' : ((k : (ZMod p)ˣ) : ZMod p) ^ n = 1 := by
      have := congrArg Units.val hk
      simpa using this
    change (((k : (ZMod p)ˣ) : ZMod p) * w) ^ n = a
    rw [mul_pow, hk', one_mul, hw]
  · intro k l h
    have h1 : ((k : (ZMod p)ˣ) : ZMod p) * w = ((l : (ZMod p)ˣ) : ZMod p) * w := congrArg Subtype.val h
    exact Subtype.ext (Units.ext (mul_right_cancel₀ w.ne_zero h1))
  · rintro ⟨x, hx⟩
    have hx' : x ^ n = a := hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hx'
      rw [← hx'] at hw
      exact (pow_ne_zero n w.ne_zero) hw
    refine ⟨⟨Units.mk0 x hx0 * w⁻¹, ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow, mul_inv_eq_one]
      ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_mk0, hx', hw]
    · apply Subtype.ext
      change x * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) * w = x
      rw [mul_assoc, Units.inv_mul, mul_one]

lemma count_zero (ha : ¬ (p : ℤ) ∣ a) (n : ℕ) (h : (a : ZMod p) ^ ((p - 1) / n.gcd (p - 1)) ≠ 1) :
    solutions n p a = 0 := by
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hemp : {x : ZMod p | x ^ n = (a : ZMod p)} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hx' : x ^ n = a := hx
    apply h
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left n (p - 1)
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_right n (p - 1)
    have hpos : 0 < n.gcd (p - 1) := Nat.gcd_pos_of_pos_right _ hp1
    have h1 : (p - 1) / n.gcd (p - 1) = m := Nat.div_eq_of_eq_mul_right hpos hm
    by_cases hx0 : x = 0
    · subst hx0
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [pow_zero] at hx'; rw [← hx', one_pow]
      · rw [zero_pow hn.ne'] at hx'; exact absurd hx'.symm (ne_zero ha)
    · rw [← hx', ← pow_mul, h1, show n * m = (p - 1) * k by
        conv_lhs => rw [hk]
        conv_rhs => rw [hm]
        ring, pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow]
  unfold solutions
  rw [hemp, Set.ncard_empty]

lemma count (ha : ¬ (p : ℤ) ∣ a) (n : ℕ) (hn : 1 ≤ n) :
    ((a : ZMod p) ^ ((p - 1) / n.gcd (p - 1)) = 1 → solutions n p a = n.gcd (p - 1)) ∧
      ((a : ZMod p) ^ ((p - 1) / n.gcd (p - 1)) ≠ 1 → solutions n p a = 0) := by
  refine ⟨fun h => ?_, count_zero ha n⟩
  obtain ⟨w, hw⟩ := root_of_pow ha n h
  exact count_of_root n w hn hw

lemma quartic (ha : ¬ (p : ℤ) ∣ a) (hp : p ≠ 2) :
    (solutions 4 p a : ℤ) = 1 + legendreSym p a + quarticPart p a := by
  have ha0 := ne_zero ha
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  unfold quarticPart
  by_cases h4 : p % 4 = 1
  · rw [if_pos h4]
    have hg : Nat.gcd 4 (p - 1) = 4 := Nat.gcd_eq_left (by omega)
    by_cases hy : ∃ y : ZMod p, y ^ 4 = (a : ZMod p)
    · rw [if_pos hy]
      obtain ⟨y, hy⟩ := hy
      have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow (by norm_num)] at hy; exact ha0 hy.symm
      have h1 := count_of_root (a := a) 4 (Units.mk0 y hy0) (by norm_num) (by simpa using hy)
      have h2 : legendreSym p a = 1 := (legendreSym.eq_one_iff p ha0).2 ⟨y ^ 2, by rw [← hy]; ring⟩
      rw [h1, hg, h2]; norm_num
    · rw [if_neg hy]
      have h0 : solutions 4 p a = 0 := by
        have hemp : {x : ZMod p | x ^ 4 = (a : ZMod p)} = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun x hx => hy ⟨x, hx⟩
        unfold solutions; rw [hemp, Set.ncard_empty]
      rw [h0]
      by_cases hs : ∃ y : ZMod p, y ^ 2 = (a : ZMod p)
      · rw [if_pos hs]
        obtain ⟨y, hy2⟩ := hs
        rw [(legendreSym.eq_one_iff p ha0).2 ⟨y, by rw [← hy2]; ring⟩]; norm_num
      · rw [if_neg hs]
        rw [(legendreSym.eq_neg_one_iff p).2 fun ⟨y, hy2⟩ => hs ⟨y, by rw [hy2]; ring⟩]; norm_num
  · rw [if_neg h4]
    have hg : Nat.gcd 4 (p - 1) = 2 := by
      have h5 : p - 1 = 2 + 4 * (p / 4) := by omega
      rw [h5, Nat.gcd_add_mul_left_right]; norm_num
    have hc := count ha 4 (by norm_num)
    rw [hg, show (p - 1) / 2 = p / 2 by omega, ← legendreSym.eq_pow] at hc
    rcases legendreSym.eq_one_or_neg_one p ha0 with h | h
    · rw [h] at hc ⊢
      rw [hc.1 (by simp)]; norm_num
    · rw [h] at hc ⊢
      have : Fact (2 < p) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
      rw [hc.2 (by simpa using ZMod.neg_one_ne_one)]; norm_num

end CountProof

theorem OMA.solution : type_of% @OMA.S_mo_481819_c2.main := by
  intro p _ a ha
  exact ⟨fun n hn => CountProof.count ha n hn, fun hp => CountProof.quartic ha hp⟩

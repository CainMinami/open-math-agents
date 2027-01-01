import OMAStatements.S_mo_358915_c2
import Mathlib

namespace P358915
open OMA.S_mo_358915_c2 Ordinal Cardinal

private lemma lt_iff (a : Ordinal.{0}) : a < Ordinal.omega 1 ↔ a.card ≤ ℵ₀ := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, ← Order.lt_succ_iff, Cardinal.succ_aleph0]

private lemma cof_W : Order.cof W ≠ ℵ₀ := by
  have h : Order.cof W = Cardinal.lift.{1} (Ordinal.omega 1 : Ordinal.{0}).cof := by
    rw [Ordinal.cof_Iio, Ordinal.lift_cof]
  rw [h, Cardinal.cof_omega_one]
  simp only [ne_eq, Cardinal.lift_eq_aleph0]
  exact Cardinal.aleph0_lt_aleph_one.ne'

/-- The even (e = 0) and odd (e = 1) codes of an ordinal. -/
private noncomputable def code (e : ℕ) (b : W) : W := ⟨2 * b.1 + e, by
  have := (lt_iff _).1 b.2
  refine (lt_iff _).2 ?_
  rw [Ordinal.card_add, Ordinal.card_mul]
  refine Cardinal.add_le_aleph0.2 ⟨?_, by simp⟩
  exact (mul_le_mul' (show Ordinal.card 2 ≤ ℵ₀ from by
    rw [show (2 : Ordinal) = ((2 : ℕ) : Ordinal) from rfl, Ordinal.card_nat]
    exact Cardinal.natCast_le_aleph0) this).trans
    (by rw [Cardinal.aleph0_mul_aleph0])⟩

private lemma mod2 (e : ℕ) (he : e < 2) (b : W) : (code e b).1 % 2 = e := by
  change (2 * b.1 + (e : Ordinal)) % 2 = e
  rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (by exact_mod_cast he)]

private lemma code_inj (e : ℕ) {b c : W} (h : code e b = code e c) : b = c := by
  have h' : 2 * b.1 + (e : Ordinal) = 2 * c.1 + e := congrArg Subtype.val h
  rw [Ordinal.add_right_cancel] at h'
  refine Subtype.ext ?_
  rcases lt_trichotomy b.1 c.1 with hl | hl | hl
  · exact absurd h' (mul_lt_mul_of_pos_left hl two_pos).ne
  · exact hl
  · exact absurd h' (mul_lt_mul_of_pos_left hl two_pos).ne'

/-- Ordinals closed under both codes. -/
private def T : Set W := {a | ∀ b < a, code 0 b < a ∧ code 1 b < a}

private lemma code_lt (e : ℕ) (b : W) (q : Ordinal) (h : b.1 < ω * q) :
    (code e b).1 < ω * q := by
  change 2 * b.1 + (e : Ordinal) < _
  have hq : b.1 / ω < q := (Ordinal.lt_mul_iff_div_lt omega0_ne_zero).1 h
  obtain ⟨r, hr⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt b.1 omega0_ne_zero)
  have h2 : (2 : Ordinal) * ω = ω := by exact_mod_cast Ordinal.natCast_mul_omega0 (n := 2) two_pos
  have hb : 2 * b.1 + (e : Ordinal) = ω * (b.1 / ω) + ((2 * r + e : ℕ) : Ordinal) := by
    conv_lhs => rw [← Ordinal.div_add_mod b.1 ω, hr]
    rw [mul_add, ← mul_assoc, h2, add_assoc]
    push_cast
    rfl
  rw [hb]
  calc _ < ω * (b.1 / ω) + ω := by
        exact (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 _)
    _ = ω * (b.1 / ω + 1) := by rw [mul_add, mul_one]
    _ ≤ ω * q := mul_le_mul_right (Order.add_one_le_of_lt hq) _

private lemma clubT : IsClub T := by
  constructor
  · intro t ht _ _ x hx b hb
    obtain ⟨y, hy, hby⟩ := (lt_isLUB_iff hx).1 hb
    exact ⟨((ht hy) b hby).1.trans_le (hx.1 hy), ((ht hy) b hby).2.trans_le (hx.1 hy)⟩
  · intro a
    refine ⟨⟨ω * a.1, ?_⟩, fun b hb => ⟨code_lt 0 b a.1 hb, code_lt 1 b a.1 hb⟩, ?_⟩
    · refine (lt_iff _).2 ?_
      rw [Ordinal.card_mul, Ordinal.card_omega0]
      exact (mul_le_mul' le_rfl ((lt_iff _).1 a.2)).trans (by rw [Cardinal.aleph0_mul_aleph0])
    · exact Ordinal.le_mul_right a.1 omega0_pos

private def dec (d : W → Set W) (e : ℕ) (a : W) : Set W := {b | b < a ∧ code e b ∈ d a}

open Classical in
private noncomputable def F (d : W → Set W) (X : Set W) (a : W) : Set W :=
  Equiv.swap (dec d 1 a) (dec d 0 a) (X ∩ Set.Iio a)

private lemma F_ne (d : W → Set W) {X Y : Set W} (h : X ≠ Y) : ∃ c : W, ∀ a, c < a → F d X a ≠ F d Y a := by
  obtain ⟨c, hc⟩ : ∃ c, ¬ (c ∈ X ↔ c ∈ Y) := by
    by_contra hcon; push Not at hcon; exact h (Set.ext hcon)
  refine ⟨c, fun a ha hF => hc ?_⟩
  have := Set.ext_iff.1 ((Equiv.swap _ _).injective hF) c
  simpa [ha] using this

private lemma F_diamond (d : W → Set W) (hd : Diamond d) (X : Set W) : Diamond (F d X) := by
  classical
  constructor
  · intro a
    have h : ∀ e, dec d e a ⊆ Set.Iio a := fun e b hb => hb.1
    unfold F
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact h 0
    · exact h 1
    · exact Set.inter_subset_right
  · intro A C hC
    let Z : Set W := code 0 '' A ∪ code 1 '' X
    obtain ⟨a, ha, haC, haT⟩ := hd.2 Z (hC.inter cof_W clubT)
    refine ⟨a, ?_, haC⟩
    change Z ∩ Set.Iio a = d a at ha
    have h0 : dec d 0 a = A ∩ Set.Iio a := by
      ext b
      simp only [dec, ← ha]
      constructor
      · rintro ⟨hb, ⟨c, hc, hcb⟩ | ⟨c, hc, hcb⟩, -⟩
        · exact ⟨code_inj 0 hcb ▸ hc, hb⟩
        · have := congrArg (fun z : W => z.1 % 2) hcb
          simp only [mod2 0 two_pos, mod2 1 one_lt_two] at this
          simp at this
      · rintro ⟨hb, hba⟩
        exact ⟨hba, Or.inl ⟨b, hb, rfl⟩, (haT b hba).1⟩
    have h1 : dec d 1 a = X ∩ Set.Iio a := by
      ext b
      simp only [dec, ← ha]
      constructor
      · rintro ⟨hb, ⟨c, hc, hcb⟩ | ⟨c, hc, hcb⟩, -⟩
        · have := congrArg (fun z : W => z.1 % 2) hcb
          simp only [mod2 0 two_pos, mod2 1 one_lt_two] at this
          simp at this
        · exact ⟨code_inj 1 hcb ▸ hc, hb⟩
      · rintro ⟨hb, hba⟩
        exact ⟨hba, Or.inr ⟨b, hb, rfl⟩, (haT b hba).2⟩
    change A ∩ Set.Iio a = F d X a
    unfold F
    rw [← h1, Equiv.swap_apply_left, h0]

private lemma not_stat {S : Set W} (c : W) (h : ∀ a, c < a → a ∉ S) : ¬ IsStationary S := by
  intro hS
  have hlt : Order.succ c.1 < Ordinal.omega 1 := (Cardinal.isSuccLimit_omega 1).succ_lt c.2
  have hclub : IsClub (Set.Ici (⟨Order.succ c.1, hlt⟩ : W)) := by
    constructor
    · rintro t ht ⟨y, hy⟩ _ x hx
      exact (ht hy).trans (hx.1 hy)
    · intro a; exact ⟨max a ⟨_, hlt⟩, Set.mem_Ici.2 (le_max_right _ _), le_max_left _ _⟩
  obtain ⟨a, haS, ha⟩ := hS hclub
  exact h a (lt_of_lt_of_le (Order.lt_succ c.1) ha) haS

end P358915

theorem OMA.solution : type_of% @OMA.S_mo_358915_c2.main := by
  intro d hd
  refine ⟨P358915.F d, P358915.F_diamond d hd, fun X Y h => P358915.F_ne d h, fun X Y h => ?_⟩
  obtain ⟨c, hc⟩ := P358915.F_ne d h
  exact P358915.not_stat c hc

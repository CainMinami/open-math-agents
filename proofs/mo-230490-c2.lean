import OMAStatements.S_mo_230490_c2
import Mathlib

open OMA.S_mo_230490_c2

namespace RejSamp

theorem decode_lt {n : ℕ} (v : Fin n → ZMod 2) : decodeNat v < 2 ^ n :=
  (finFunctionFinEquiv (m := 2) (n := n) v).2

theorem bits_decode {p n : ℕ} (v : Fin n → ZMod 2) (h : decodeNat v < p) :
    bits n ((decodeNat v : ℕ) : ZMod p) = v := by
  funext i
  have hv : ((decodeNat v : ℕ) : ZMod p).val = decodeNat v := ZMod.val_cast_of_lt h
  have e := congrFun ((finFunctionFinEquiv (m := 2) (n := n)).symm_apply_apply v) i
  unfold bits
  rw [hv]
  rw [← e]
  apply Fin.ext
  rw [finFunctionFinEquiv_symm_apply_val]
  change ((decodeNat v / 2 ^ (i : ℕ) : ℕ) : ZMod 2).val = _
  rw [ZMod.val_natCast]
  rfl

theorem decode_bits {p n : ℕ} [NeZero p] (hp : p ≤ 2 ^ n) (x : ZMod p) :
    ((decodeNat (bits n x) : ℕ) : ZMod p) = x ∧ decodeNat (bits n x) = x.val := by
  have hx : x.val < 2 ^ n := (ZMod.val_lt x).trans_le hp
  have key : decodeNat (bits n x) = x.val := by
    have e := (finFunctionFinEquiv (m := 2) (n := n)).apply_symm_apply ⟨x.val, hx⟩
    have e2 : (finFunctionFinEquiv.symm (⟨x.val, hx⟩ : Fin (2 ^ n)) : Fin n → Fin 2) = bits n x := by
      funext i
      apply Fin.ext
      rw [finFunctionFinEquiv_symm_apply_val]
      change _ = ((x.val / 2 ^ (i : ℕ) : ℕ) : ZMod 2).val
      rw [ZMod.val_natCast]
    rw [e2] at e
    exact congrArg Fin.val e
  exact ⟨by rw [key, ZMod.natCast_zmod_val], key⟩

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a : ZMod p} {V W : Submodule (ZMod 2) (Fin n → ZMod 2)}

theorem sound (v : Fin n → ZMod 2) (hv : v ∈ V) (s : ZMod p × ZMod p) (h : trial p a W v = some s) :
    s ∈ Solutions p a V W ∧ v = bits n s.1 := by
  unfold trial at h
  split_ifs at h with h1 h2
  cases h
  have hx : ((decodeNat v : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => h1.2 (Nat.eq_zero_of_dvd_of_lt hd h1.1)
  refine ⟨⟨mul_div_cancel₀ a hx, ?_, h2⟩, (bits_decode v h1.1).symm⟩
  simp only [bits_decode v h1.1]; exact hv

theorem complete (hp : p ≤ 2 ^ n) (s : ZMod p × ZMod p) (hs : s ∈ Solutions p a V W) (ha : a ≠ 0) :
    trial p a W (bits n s.1) = some s := by
  obtain ⟨h1, h2, h3⟩ := hs
  obtain ⟨d1, d2⟩ := decode_bits hp s.1
  have hx : s.1 ≠ 0 := by rintro h; rw [h, zero_mul] at h1; exact ha h1.symm
  have hy : a / s.1 = s.2 := by rw [← h1, mul_div_cancel_left₀ _ hx]
  unfold trial
  rw [d1, d2, hy, if_pos ⟨ZMod.val_lt _, (ZMod.val_ne_zero _).mpr hx⟩, if_pos h3]

end RejSamp

open RejSamp

theorem OMA.solution : type_of% @OMA.S_mo_230490_c2.main := by
  intro p _ n a V W hp ha
  have hu : ∀ s ∈ Solutions p a V W, ∃! v, v ∈ V ∧ trial p a W v = some s := fun s hs =>
    ⟨bits n s.1, ⟨hs.2.1, complete hp s hs ha⟩, fun v hv => (sound v hv.1 s hv.2).2⟩
  refine ⟨fun v hv s h => (sound v hv s h).1, hu, ?_⟩
  let f : {v : Fin n → ZMod 2 // v ∈ V ∧ (trial p a W v).isSome} → Solutions p a V W :=
    fun v => ⟨(trial p a W v.1).get v.2.2, (sound v.1 v.2.1 _ (Option.some_get v.2.2).symm).1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨v, hv, hs⟩ ⟨w, hw, ht⟩ h
      have h' : (trial p a W v).get hs = (trial p a W w).get ht := congrArg Subtype.val h
      apply Subtype.ext
      change v = w
      rw [(sound v hv _ (Option.some_get hs).symm).2, (sound w hw _ (Option.some_get ht).symm).2, h']
    · rintro ⟨s, hs⟩
      obtain ⟨v, ⟨hv, hvs⟩, -⟩ := hu s hs
      refine ⟨⟨v, hv, by rw [hvs]; rfl⟩, ?_⟩
      apply Subtype.ext
      simp [f, hvs]
  exact Nat.card_congr (Equiv.ofBijective f hf)

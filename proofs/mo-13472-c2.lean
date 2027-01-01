import OMAStatements.S_mo_13472_c2

open NumberField

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_13472_c2.main) := by
  intro hall
  have hroot : ∀ m : ℕ, 0 < m → (2 : 𝓞 ℚ) ^ m ≠ 1 := by
    intro m hm he
    have hh := congrArg Rat.ringOfIntegersEquiv he
    rw [map_pow, map_ofNat, map_one] at hh
    exact (one_lt_pow₀ (by norm_num : (1 : ℤ) < 2) hm.ne').ne' hh
  have hi := hall ℚ 2 (by norm_num) hroot 2 le_rfl 3 4 (by decide) (by decide)
  apply hi
  refine (Set.finite_singleton 3).subset ?_
  rintro p ⟨hp, ⟨k, hk⟩, hu, hs⟩
  let : Fact p.Prime := ⟨hp⟩
  let I : Ideal (𝓞 ℚ) := Ideal.span {(p : 𝓞 ℚ)}
  let f : 𝓞 ℚ →+* ZMod p := (Int.castRingHom (ZMod p)).comp Rat.ringOfIntegersEquiv.toRingHom
  have hI : I ≤ RingHom.ker f := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change f (p : 𝓞 ℚ) = 0
    rw [map_natCast, ZMod.natCast_self]
  let g := Ideal.Quotient.lift I f (fun _ hx => hI hx)
  let y := Ideal.Quotient.mk I 2
  have hg : g y = 2 := by
    change f 2 = 2
    exact map_ofNat f 2
  have hn : (2 : ZMod p) ≠ 0 := hg ▸ (hu.map g).ne_zero
  have hd : orderOf (2 : ZMod p) ∣ orderOf y := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← hg, ← map_pow, pow_orderOf_eq_one, map_one]
  -- p - 1 的奇数部分与该阶互素。
  have hc : Nat.Coprime (orderOf (2 : ZMod p)) (1 + k * 2) := by
    apply Nat.coprime_of_dvd
    intro q hq hdiv hodd
    have hle := hs q hq (hdiv.trans hd)
    have he : q = 2 := le_antisymm hle hq.two_le
    subst q
    omega
  have htwo : orderOf (2 : ZMod p) ∣ 2 := by
    apply hc.dvd_of_dvd_mul_right
    rw [show 2 * (1 + k * 2) = p - 1 by omega]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  have he : (2 : ZMod p) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp htwo
  have h3 : p ∣ 3 := by
    apply (ZMod.natCast_eq_zero_iff 3 p).mp
    calc
      _ = (2 : ZMod p) ^ 2 - 1 := by push_cast; ring
      _ = 0 := by rw [he, sub_self]
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hp.ne_one

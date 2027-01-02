import OMAStatements.S_mo_460712_c2

open MulAction
open scoped Pointwise

private theorem goodOrbit (G A : Type) [Group G] [Finite A] [MulAction G A]
    (p : ℕ) (h : ¬ p ∣ Nat.card A) :
    ∃ a : A, ¬ p ∣ Nat.card (orbit G a) := by
  classical
  let := Fintype.ofFinite A
  by_contra! bad
  apply h
  rw [Nat.card_eq_fintype_card, Fintype.card_congr
    (Equiv.sigmaFiberEquiv (@Quotient.mk'' _ (orbitRel G A))).symm, Fintype.card_sigma]
  apply Finset.dvd_sum
  intro q _
  induction q using Quotient.inductionOn with
  | _ a =>
    have key : Fintype.card { y // (Quotient.mk'' y : Quotient (orbitRel G A)) =
        Quotient.mk'' a } = Fintype.card (orbit G a) := by
      simp only [Quotient.eq'']; congr
    rw [key, ← Nat.card_eq_fintype_card]
    exact bad a

private def permRep (G X : Type) [Group G] [MulAction G X] (p : ℕ) :
    Representation (ZMod p) G (X → ZMod p) where
  toFun g :=
    { toFun := fun f y => f (g⁻¹ • y)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by
    ext f y
    change f ((1 : G)⁻¹ • y) = f y
    simp
  map_mul' g h := by
    ext f y
    change f ((g * h)⁻¹ • y) = f (h⁻¹ • g⁻¹ • y)
    rw [mul_inv_rev, mul_smul]

theorem OMA.solution : type_of% @OMA.S_mo_460712_c2.main := by
  classical
  intro G _ _ p hp
  let := Fintype.ofFinite G
  let n := Nat.card G
  let k := n.factorization p
  let m := n / p ^ k
  have hn : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out (Nat.card_pos (α := G)).ne'
  -- Translate subsets of size equal to the full p-part of the group order.
  let A := { s : Finset G // s.card = p ^ k }
  let act : MulAction G A :=
    { smul := fun g s => ⟨g • s.val, (Finset.card_smul_finset g s.val).trans s.property⟩
      one_smul := fun s => Subtype.ext (one_smul G s.val)
      mul_smul := fun g h s => Subtype.ext (mul_smul g h s.val) }
  have ha : ¬ p ∣ Nat.card A := by
    have hc := Choose.choose_pow_mul_pow_mul_modEq_choose_nat
      (p := p) (k := k) (a := m) (b := 1)
    rw [hn, mul_one, Nat.choose_one_right] at hc
    rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, ← Nat.card_eq_fintype_card]
    exact fun hd => hm (Nat.modEq_zero_iff_dvd.mp (hc.symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hd)))
  obtain ⟨s, hs⟩ := goodOrbit G A p ha
  let X := ↥(orbit G s)
  let x : X := ⟨s, mem_orbit_self s⟩
  let ρ := permRep G X p
  let v : X → ZMod p := fun y => if y = x then 1 else 0
  let c := fun g => ρ g v - v
  let P := stabilizer G s
  have ker : ∀ g, g ∈ P ↔ c g = 0 := by
    intro g
    change g • s = s ↔ ρ g v - v = 0
    rw [sub_eq_zero]
    constructor
    · intro hg
      have hx : g • x = x := Subtype.ext hg
      funext y
      change v (g⁻¹ • y) = v y
      simp only [v, inv_smul_eq_iff, hx]
    · intro hg
      have e := congrFun hg (g • x)
      change v (g⁻¹ • g • x) = v (g • x) at e
      have hx : g • x = x := by
        by_contra h
        simp [v, h] at e
      exact congrArg Subtype.val hx
  have hi : Nat.card X = P.index := Nat.card_congr (orbitEquivQuotientStabilizer G s)
  have hpi : ¬ p ∣ P.index := hi ▸ hs
  have hd : P.index ∣ m := Nat.dvd_ordCompl_of_dvd_not_dvd P.index_dvd_card hpi
  -- Evaluation at any element of the subset embeds the kernel into it.
  have hpos : 0 < p ^ k := pow_pos hp.out.pos _
  obtain ⟨a, ha'⟩ := Finset.card_pos.mp (s.property.symm ▸ hpos : 0 < s.val.card)
  have hb : Nat.card P ≤ p ^ k := by
    let f : P → ↥s.val := fun g => ⟨g.val * a, by
      have eq : g.val • s.val = s.val := congrArg Subtype.val
        (show g.val • s = s from g.property)
      exact eq ▸ (Finset.smul_mem_smul_finset (a := g.val) ha')⟩
    have h := Nat.card_le_card_of_injective f (fun i j e =>
      Subtype.ext (mul_right_cancel (show i.val * a = j.val * a from congrArg Subtype.val e)))
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, s.property] using h
  have hi' : P.index = m := by
    have hmp : 0 < m := Nat.pos_of_ne_zero (fun e => hm (e.symm ▸ dvd_zero p))
    apply le_antisymm (Nat.le_of_dvd hmp hd)
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [hn, mul_comm _ P.index]
    exact P.index_mul_card.ge.trans (Nat.mul_le_mul_left _ hb)
  have hc : Nat.card P = p ^ k := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < P.index from Nat.pos_of_ne_zero (fun e => hpi (e.symm ▸ dvd_zero p)))
    rw [P.index_mul_card, hi', mul_comm, hn]
  let := Fintype.ofFinite X
  refine ⟨X, inferInstance, inferInstance, x, ρ, c, P,
    fun y => exists_smul_eq G x y, fun _ _ _ => rfl, ?_, ?_, ?_,
    ker, IsPGroup.of_card hc, hpi⟩
  · rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, hi, hi']
  · intro g
    funext y
    by_cases h : y = x <;> by_cases h' : g⁻¹ • y = x <;> simp [c, v, ρ, permRep, h, h']
  · intro g h
    unfold c
    rw [map_mul, map_sub, Module.End.mul_apply]
    abel

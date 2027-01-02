import OMAStatements.S_oeis_a085430_c2

open Matrix Equiv Equiv.Perm OMA.S_oeis_a085430_c2

namespace BinaryOrder

/-- 按原置换的循环分组。被低一次幂移动的点只来自满长度循环。 -/
private theorem full_cycles {α : Type} [Fintype α] [DecidableEq α]
    {p e : ℕ} [Fact p.Prime] (σ : Perm α) (hσ : orderOf σ = p ^ (e + 1)) :
    p ^ (e + 1) ∣ (σ ^ (p ^ e)).support.card := by
  classical
  rw [Finset.card_eq_sum_card_image σ.cycleOf]
  apply Finset.dvd_sum
  intro c hc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  have hmove := mem_support.mp (support_pow_le σ (p ^ e) hx)
  have hcyc := isCycle_cycleOf σ hmove
  have hne : (σ.cycleOf x) ^ (p ^ e) ≠ 1 := by
    intro h
    apply mem_support.mp hx
    rw [← cycleOf_pow_apply_self, h, one_apply]
  have hord : orderOf (σ.cycleOf x) = p ^ (e + 1) := by
    apply orderOf_eq_prime_pow hne
    rw [← orderOf_dvd_iff_pow_eq_one, ← hσ]
    exact orderOf_cycleOf_dvd_orderOf σ x
  have hf : Finset.filter (fun y => σ.cycleOf y = σ.cycleOf x)
      (σ ^ (p ^ e)).support = (σ.cycleOf x).support := by
    ext y
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hy, heq⟩
      rw [← heq, mem_support, cycleOf_apply_self]
      exact mem_support.mp (support_pow_le σ _ hy)
    · intro hy
      have heq := (mem_support_cycleOf_iff.mp hy).1.cycleOf_eq
      refine ⟨mem_support.mpr ?_, heq.symm⟩
      intro h
      apply hne
      apply (hcyc.pow_eq_one_iff' (mem_support.mp hy)).mpr
      rw [heq, cycleOf_pow_apply_self, h]
  rw [hf, ← hcyc.orderOf, hord]

/-- 有限域的乘法群通过左乘忠实作用在自身的二元向量空间上。 -/
private theorem realize {n d : ℕ} (hd : d ≠ 0) (hn : n ∣ 2 ^ d - 1) :
    d ∈ dimensions n := by
  let K := GaloisField 2 d
  have hc : Nat.card Kˣ = 2 ^ d - 1 := by
    rw [Nat.card_units, GaloisField.card 2 d hd]
  obtain ⟨u, hu⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Kˣ)).mp inferInstance
  have hdu : n ∣ orderOf u := by rw [hu, hc]; exact hn
  let v := u ^ (orderOf u / n)
  have hv : orderOf v = n := orderOf_pow_orderOf_div (orderOf_pos u).ne' hdu
  let b := Module.finBasisOfFinrankEq (ZMod 2) K (GaloisField.finrank 2 hd)
  let f := Units.map (Algebra.lmul (ZMod 2) K).toMonoidHom
  have hi : Function.Injective f := Units.map_injective Algebra.lmul_injective
  refine ⟨(Matrix.GeneralLinearGroup.toLin' b).symm (f v), ?_⟩
  rw [MulEquiv.orderOf_eq, orderOf_injective f hi, hv]

private theorem least_upper {n : ℕ} [NeZero n] (hu : IsUnit (2 : ZMod n)) :
    orderOf (2 : ZMod n) ∈ dimensions n := by
  apply realize
  · obtain ⟨u, heq⟩ := hu
    rw [← heq, orderOf_units]
    exact (orderOf_pos u).ne'
  · apply (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)))).mp
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, pow_orderOf_eq_one]

/-- 低一次幂的不动空间有 2^k 个元素，其补集由满长度循环组成。 -/
private theorem bound {p e m : ℕ} [hp : Fact p.Prime]
    (hu : IsUnit (2 : ZMod (p ^ (e + 1)))) (g : GL (Fin m) (ZMod 2))
    (hg : orderOf g = p ^ (e + 1)) :
    orderOf (2 : ZMod (p ^ (e + 1))) ≤ m := by
  classical
  let V := Fin m → ZMod 2
  let L := LinearMap.GeneralLinearGroup (ZMod 2) V
  let ρ : L →* Perm V :=
    { toFun := fun a => a.toLinearEquiv.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hi : Function.Injective ρ := by
    intro a b h
    apply Units.ext
    exact LinearMap.ext fun x => DFunLike.congr_fun h x
  let a : L := Matrix.GeneralLinearGroup.toLin g
  have ha : orderOf (ρ a) = p ^ (e + 1) := by
    rw [orderOf_injective ρ hi]
    exact (Matrix.GeneralLinearGroup.toLin.orderOf_eq g).trans hg
  have hd := full_cycles (ρ a) ha
  have hn : ρ a ^ (p ^ e) ≠ 1 := by
    intro h
    have hle := orderOf_le_of_pow_eq_one (pow_pos hp.out.pos e) h
    rw [ha] at hle
    exact (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self e)).not_ge hle
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
    (mt support_eq_empty_iff.mp hn))
  let b := a ^ (p ^ e)
  let W := LinearMap.fixedSubmodule (b : Module.End (ZMod 2) V)
  let k := Module.finrank (ZMod 2) W
  have hcard : (ρ a ^ (p ^ e)).support.card = 2 ^ m - 2 ^ k := by
    rw [← map_pow]
    have heq : (ρ b).support = Finset.univ.filter (fun x : V => x ∉ W) := by
      ext x
      simp only [mem_support, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    change (ρ b).support.card = _
    rw [heq, ← Fintype.card_subtype, Fintype.card_subtype_compl]
    have hw : Fintype.card W = 2 ^ k := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    change Fintype.card V - Fintype.card W = _
    rw [hw, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hcard] at hd hpos
  have hlt := Nat.sub_pos_iff_lt.mp hpos
  have hkm : k < m := by
    by_contra! h
    exact hlt.not_ge (Nat.pow_le_pow_right (by decide) h)
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.modEq_iff_dvd' hlt.le).mpr hd)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hcast
  refine le_trans (orderOf_le_of_pow_eq_one (Nat.sub_pos_of_lt hkm) ?_) (Nat.sub_le m k)
  apply (hu.pow k).mul_left_cancel
  rw [← pow_add, Nat.add_sub_of_le hkm.le, mul_one, hcast]

end BinaryOrder

theorem OMA.solution : type_of% @OMA.S_oeis_a085430_c2.main := by
  intro p hp h2
  let : Fact p.Prime := ⟨hp⟩
  have hc : Nat.Coprime 2 p := ((Nat.coprime_primes hp Nat.prime_two).mpr h2).symm
  have hu : ∀ n : ℕ, Nat.Coprime 2 n → IsUnit (2 : ZMod n) := by
    intro n h
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr h
  have hleast : ∀ e : ℕ, IsLeast (dimensions (p ^ (e + 1)))
      (orderOf (2 : ZMod (p ^ (e + 1)))) := by
    intro e
    have h := hu _ (hc.pow_right (e + 1))
    refine ⟨BinaryOrder.least_upper h, ?_⟩
    rintro m ⟨g, hg⟩
    exact BinaryOrder.bound h g hg
  refine ⟨hleast, ?_⟩
  intro m hm
  have hprime : IsLeast (dimensions p) (orderOf (2 : ZMod p)) := by
    have h := hleast 0
    rw [Nat.zero_add, pow_one] at h
    exact h
  rw [hm.unique hprime]
  exact ZMod.orderOf_dvd_card_sub_one (hu p hc).ne_zero

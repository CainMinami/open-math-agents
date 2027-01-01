import OMAStatements.S_mo_21860_c2
open OMA.S_mo_21860_c2
open scoped ENNReal

namespace Solution21860
noncomputable section
variable {p n : ℕ}

private def label (x : Classes p n) : x.out.carrier ≃ Fin (p ^ n) := by
  let := Fintype.ofFinite x.out.carrier
  exact Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, x.out.order_eq])

private def table (x : Classes p n) (a b : Fin (p ^ n)) : Fin (p ^ n) :=
  label x ((label x).symm a * (label x).symm b)

private theorem finiteClasses (p n : ℕ) : Finite (Classes p n) := by
  apply Finite.of_injective (table (p := p) (n := n))
  intro x y h
  let e : x.out.carrier ≃* y.out.carrier :=
    { (label x).trans (label y).symm with
      map_mul' := by
        intro a b
        apply (label y).injective
        have t := congrFun (congrFun h (label x a)) (label x b)
        simpa [table] using t }
  exact x.out_eq.symm.trans ((Quotient.sound (s := iso p n)
    (a := x.out) (b := y.out) ⟨e⟩).trans y.out_eq)

private theorem invariant (G : Rep p n) :
    weight (Quotient.mk (iso p n) G) = (Nat.card (G.carrier ≃* G.carrier) : ℝ≥0∞)⁻¹ := by
  let x := Quotient.mk (iso p n) G
  have h : Nonempty (x.out.carrier ≃* G.carrier) := Quotient.exact x.out_eq
  obtain ⟨e⟩ := h
  let f : (x.out.carrier ≃* x.out.carrier) ≃ (G.carrier ≃* G.carrier) :=
    { toFun := fun a => (e.symm.trans a).trans e
      invFun := fun a => (e.trans a).trans e.symm
      left_inv := by intro a; ext b; simp
      right_inv := by intro a; ext b; simp }
  unfold weight
  rw [Nat.card_congr f]

private theorem cyclicLayer (hp : p.Prime) (n c : ℕ) (hc : 0 < c) :
    Nonempty (Layer p c n) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h : Nat.card (Multiplicative (ZMod (p ^ n))) = p ^ n :=
    (Nat.card_congr (Multiplicative.ofAdd : ZMod (p ^ n) ≃ _)).symm.trans (Nat.card_zmod _)
  let G : Rep p n := { carrier := Multiplicative (ZMod (p ^ n)), order_eq := h,
                        pg := IsPGroup.of_card h }
  exact ⟨⟨Quotient.mk (iso p n) G, G, rfl,
    inferInstanceAs (Group.IsNilpotent (Multiplicative (ZMod (p ^ n)))),
    (CommGroup.nilpotencyClass_le_one (G := Multiplicative (ZMod (p ^ n)))).trans hc⟩⟩

private theorem law {α : Type 1} [Finite α] [Nonempty α] (f : α → Classes p n) :
    ∃ μ : PMF α, ∀ x, 0 < μ x ∧ μ x = weight (f x) * (∑' y, weight (f y))⁻¹ := by
  let := Fintype.ofFinite α
  have pos (x : α) : 0 < weight (f x) := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have nz : (∑' y, weight (f y)) ≠ 0 := by
    intro h
    exact (pos (Classical.arbitrary α)).ne' (ENNReal.tsum_eq_zero.mp h _)
  have nt : (∑' y, weight (f y)) ≠ ∞ := by
    rw [tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro x _
    apply ENNReal.inv_ne_top.mpr
    exact_mod_cast (Nat.card_pos (α := (f x).out.carrier ≃* (f x).out.carrier)).ne'
  exact ⟨PMF.normalize (fun y => weight (f y)) nz nt, fun x =>
    ⟨bot_lt_iff_ne_bot.mpr (mul_ne_zero (pos x).ne' (ENNReal.inv_pos.mpr nt).ne'), rfl⟩⟩

private theorem restricted (P : Classes p n → Prop) (h : ∃ x, P x) :
    ∃ μ : PMF (Subtype P), inverseLaw P μ := by
  let := finiteClasses p n
  let : Nonempty (Subtype P) := nonempty_subtype.mpr h
  exact law (fun x : Subtype P => x.val)

private theorem zeroLaw (hp : p.Prime) :
    ∃ μ : PMF (Σ n, Layer p 0 n), ∀ x, μ x = 1 := by
  have ho : Nat.card Unit = p ^ 0 := by simp
  let T : Rep p 0 := { carrier := Unit, order_eq := ho, pg := IsPGroup.of_card ho }
  have ht : Group.nilpotencyClass Unit = 0 :=
    Group.nilpotencyClass_zero_iff_subsingleton.mpr inferInstance
  let z : Σ n, Layer p 0 n :=
    ⟨0, Quotient.mk (iso p 0) T, T, rfl, inferInstanceAs (Group.IsNilpotent Unit), ht.le⟩
  refine ⟨PMF.pure z, fun x => ?_⟩
  suffices x = z by rw [this, PMF.pure_apply_self]
  obtain ⟨n, x, G, rfl, hnil, hc⟩ := x
  have hs : Subsingleton G.carrier :=
    Group.nilpotencyClass_zero_iff_subsingleton.mp (Nat.eq_zero_of_le_zero hc)
  have hn : n = 0 := (pow_right_strictMono₀ hp.one_lt).injective
    (G.order_eq.symm.trans (by simp))
  subst n
  have e : G.carrier ≃* T.carrier :=
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => hs.elim _ _
      right_inv := fun _ => Subsingleton.elim (α := Unit) _ _
      map_mul' := fun _ _ => (one_mul _).symm }
  exact congrArg (Sigma.mk 0 : Layer p 0 0 → Σ n, Layer p 0 n)
    (Subtype.ext (Quotient.sound (s := iso p 0) (a := G) (b := T) ⟨e⟩))

private theorem total : (∑' n, prior n) = 1 := by
  unfold prior
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, ENNReal.mul_inv_cancel] <;> norm_num

end
end Solution21860

open Solution21860

theorem OMA.solution : type_of% @OMA.S_mo_21860_c2.main := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, fun _ => invariant, ?_, fun _ => restricted, zeroLaw hp, ?_⟩
  · intro G _ _ h
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp h
    exact ⟨n, hn, fun m hm => (pow_right_strictMono₀ hp.one_lt).injective (hm.symm.trans hn)⟩
  · intro n
    let := finiteClasses p n
    obtain ⟨x⟩ := cyclicLayer hp n 1 Nat.zero_lt_one
    let : Nonempty (Classes p n) := ⟨x.val⟩
    exact law (fun x : Classes p n => x)
  · intro c hc
    have layers (n : ℕ) : ∃ ν : PMF (Layer p c n), inverseLaw (bounded c) ν :=
      restricted _ (nonempty_subtype.mp (cyclicLayer hp n c hc))
    choose ν hν using layers
    let f : (Σ n, Layer p c n) → ℝ≥0∞ := fun x => prior x.1 * ν x.1 x.2
    have marginal (n : ℕ) : (∑' x : Layer p c n, f ⟨n, x⟩) = prior n := by
      simp only [f, ENNReal.tsum_mul_left]
      exact (congrArg (prior n * ·) (ν n).tsum_coe).trans (mul_one _)
    have ht : (∑' x, f x) = 1 := by
      rw [ENNReal.tsum_sigma']
      exact (tsum_congr marginal).trans total
    let μ : PMF (Σ n, Layer p c n) := ⟨f, by rw [← ht]; exact ENNReal.summable.hasSum⟩
    refine ⟨ν, μ, hν, marginal, fun n x => ⟨?_, rfl⟩⟩
    have hpos : 0 < prior n := by
      have h2 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := (ENNReal.inv_pos.mpr (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).ne'
      exact bot_lt_iff_ne_bot.mpr (mul_ne_zero (pow_ne_zero n h2) h2)
    exact bot_lt_iff_ne_bot.mpr (mul_ne_zero hpos.ne' (hν n x).1.ne')

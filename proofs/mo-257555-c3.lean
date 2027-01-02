import OMAStatements.S_mo_257555_c3

namespace OMA.S_mo_257555_c3.Proof

open Finset

private lemma translate_zero {k d : ℕ} (x : PrimitiveNecklace k d) :
    translate 0 x = x :=
  Quotient.inductionOn x fun _ => Quotient.sound ⟨0, fun i => by simp⟩

private lemma translate_add {k d : ℕ} (a b : ZMod k × ZMod k) (x : PrimitiveNecklace k d) :
    translate a (translate b x) = translate (b + a) x :=
  Quotient.inductionOn x fun _ => Quotient.sound ⟨0, fun i => by simp [add_assoc]⟩

private lemma horizStabCard_translate {k d : ℕ} [NeZero k] (b : ZMod k × ZMod k)
    (x : PrimitiveNecklace k d) :
    horizStabCard k d (translate b x) = horizStabCard k d x := by
  classical
  unfold horizStabCard
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    have h1 := congrArg (translate (-b)) h
    rw [translate_add, translate_add, translate_add,
      show b + ((a, (0 : ZMod k)) + -b) = (a, 0) by abel,
      add_neg_cancel, translate_zero] at h1
    exact h1
  · intro h
    rw [translate_add, add_comm b (a, 0), ← translate_add, h]

private lemma freeStep_translate {k d : ℕ} [NeZero k] (b : ZMod k × ZMod k)
    (x : PrimitiveNecklace k d) :
    freeStep k d (translate b x) = freeStep k d x := by
  unfold freeStep
  rw [horizStabCard_translate]

/-! ### Part 1: PrimitiveWord cardinality via period decomposition -/

private noncomputable def periodSubgroup {k d : ℕ} (w : ZMod d → ZMod k × ZMod k) :
    AddSubgroup (ZMod d) where
  carrier := { s : ZMod d | ∀ i : ZMod d, w (i + s) = w i }
  zero_mem' i := by simp
  add_mem' {s₁ s₂} h₁ h₂ i := by rw [← add_assoc, h₂, h₁]
  neg_mem' {s} h i := by simpa [sub_eq_add_neg, add_assoc] using (h (i - s)).symm

private lemma zmod_subgroup_dvd {d : ℕ} [NeZero d] (H : AddSubgroup (ZMod d)) :
    Nat.card H ∣ d := by
  have h := AddSubgroup.index_mul_card H
  rw [Nat.card_zmod] at h
  exact ⟨H.index, by rw [mul_comm, h]⟩

private lemma card_castHom_ker {d e : ℕ} [NeZero d] [NeZero e] (hed : e ∣ d) :
    Nat.card (ZMod.castHom hed (ZMod e)).toAddMonoidHom.ker = d / e := by
  classical
  set π := (ZMod.castHom hed (ZMod e)).toAddMonoidHom
  have hsurj : Function.Surjective π := ZMod.castHom_surjective hed
  have h1 := AddSubgroup.index_mul_card π.ker
  rw [Nat.card_zmod] at h1
  have h2 : π.ker.index = e :=
    (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj).toEquiv).trans
      (Nat.card_zmod e)
  have h3 : π.ker.index * Nat.card π.ker = d := h1
  rw [h2] at h3
  exact Nat.eq_div_of_mul_eq_right (NeZero.ne e) h3

private lemma periodSubgroup_eq_ker {k d : ℕ} [NeZero d] (w : ZMod d → ZMod k × ZMod k) :
    periodSubgroup w =
      (ZMod.castHom (Nat.div_dvd_of_dvd (zmod_subgroup_dvd (periodSubgroup w)))
        (ZMod (d / Nat.card (periodSubgroup w)))).toAddMonoidHom.ker := by
  classical
  set H := periodSubgroup w
  set m := Nat.card H
  have hm : m ∣ d := zmod_subgroup_dvd H
  set e := d / m
  have hed : e ∣ d := Nat.div_dvd_of_dvd hm
  have he_pos : 0 < e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hm) Nat.card_pos
  have : NeZero e := ⟨he_pos.ne'⟩
  set π := (ZMod.castHom hed (ZMod e)).toAddMonoidHom
  have hle : H ≤ π.ker := by
    intro s hs
    rw [AddMonoidHom.mem_ker]
    have hord : addOrderOf (⟨s, hs⟩ : H) ∣ m := addOrderOf_dvd_natCard _
    have hsm : m • s = 0 := by
      have h1 : m • (⟨s, hs⟩ : H) = 0 := by
        obtain ⟨c, hc⟩ := hord
        rw [hc, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
      simpa using congrArg Subtype.val h1
    rw [nsmul_eq_mul] at hsm
    have hd_dvd : d ∣ m * s.val := by
      have hcast := ZMod.natCast_eq_zero_iff (m * s.val) d
      rw [Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id] at hcast
      exact hcast.mp (by simpa using hsm)
    have he_dvd : e ∣ s.val := by
      have hmul : e * m = d := Nat.div_mul_cancel hm
      have hd_dvd' : m * e ∣ m * s.val := by rwa [mul_comm, hmul]
      exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp hd_dvd'
    change ZMod.castHom hed (ZMod e) s = 0
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    exact (ZMod.natCast_eq_zero_iff s.val e).mpr he_dvd
  have hcard_ker : Nat.card π.ker = m := by
    rw [card_castHom_ker hed]
    exact Nat.div_div_self hm (NeZero.ne d)
  exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard_ker])

private lemma sum_card_primitiveWord (k d : ℕ) [NeZero k] [NeZero d] :
    ∑ e ∈ d.divisors, Nat.card (PrimitiveWord k e) = k ^ (2 * d) := by
  classical
  let σ : Type := Σ e : { e : ℕ // e ∈ d.divisors }, PrimitiveWord k e.1
  let invFun : σ → (ZMod d → ZMod k × ZMod k) := fun ⟨⟨e, he⟩, u⟩ i =>
    u.1 (ZMod.castHom (Nat.dvd_of_mem_divisors he) (ZMod e) i)
  have hbij : Function.Bijective invFun := by
    constructor
    · rintro ⟨⟨e₁, he₁⟩, u₁⟩ ⟨⟨e₂, he₂⟩, u₂⟩ h
      have hed₁ : e₁ ∣ d := Nat.dvd_of_mem_divisors he₁
      have hed₂ : e₂ ∣ d := Nat.dvd_of_mem_divisors he₂
      have he₁_pos : 0 < e₁ := Nat.pos_of_mem_divisors he₁
      have he₂_pos : 0 < e₂ := Nat.pos_of_mem_divisors he₂
      have : NeZero e₁ := ⟨he₁_pos.ne'⟩
      have : NeZero e₂ := ⟨he₂_pos.ne'⟩
      have hper : ∀ (e : ℕ) [NeZero e] (hed : e ∣ d) (u : PrimitiveWord k e),
          periodSubgroup (fun i => u.1 (ZMod.castHom hed (ZMod e) i)) =
            (ZMod.castHom hed (ZMod e)).toAddMonoidHom.ker := by
        intro e _ hed u
        ext s
        rw [AddMonoidHom.mem_ker]
        change (∀ i, u.1 (ZMod.castHom hed (ZMod e) (i + s)) =
            u.1 (ZMod.castHom hed (ZMod e) i)) ↔ ZMod.castHom hed (ZMod e) s = 0
        constructor
        · intro hper_s
          by_contra hs
          obtain ⟨j, hj⟩ := u.2 (ZMod.castHom hed (ZMod e) s) hs
          obtain ⟨i, rfl⟩ := ZMod.castHom_surjective hed j
          have hi := hper_s i
          rw [map_add] at hi
          exact hj hi
        · intro hs i
          rw [map_add, hs, add_zero]
      have he_eq : e₁ = e₂ := by
        have h1 : d / Nat.card (periodSubgroup (invFun ⟨⟨e₁, he₁⟩, u₁⟩)) = e₁ := by
          rw [hper e₁ hed₁ u₁, card_castHom_ker hed₁]
          exact Nat.div_div_self hed₁ (NeZero.ne d)
        have h2 : d / Nat.card (periodSubgroup (invFun ⟨⟨e₂, he₂⟩, u₂⟩)) = e₂ := by
          rw [hper e₂ hed₂ u₂, card_castHom_ker hed₂]
          exact Nat.div_div_self hed₂ (NeZero.ne d)
        rw [← h1, ← h2, h]
      subst he_eq
      congr 1
      apply Subtype.ext
      funext j
      obtain ⟨i, rfl⟩ := ZMod.castHom_surjective hed₁ j
      exact congrFun h i
    · intro w
      set H := periodSubgroup w
      set m := Nat.card H
      have hm : m ∣ d := zmod_subgroup_dvd H
      set e := d / m
      have hed : e ∣ d := Nat.div_dvd_of_dvd hm
      have he_mem : e ∈ d.divisors := Nat.mem_divisors.mpr ⟨hed, NeZero.ne d⟩
      have he_pos : 0 < e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hm) Nat.card_pos
      have : NeZero e := ⟨he_pos.ne'⟩
      set π := ZMod.castHom hed (ZMod e)
      let f : ZMod e → ZMod k × ZMod k := fun j => w (j.val : ZMod d)
      have hker : ∀ x : ZMod d, x - ((π x).val : ZMod d) ∈ periodSubgroup w := by
        intro x
        rw [periodSubgroup_eq_ker w, AddMonoidHom.mem_ker]
        change π (x - ((π x).val : ZMod d)) = 0
        rw [map_sub, map_natCast, ZMod.natCast_val, ZMod.cast_id, sub_self]
      have hw_eq : ∀ x : ZMod d, w x = f (π x) := by
        intro x
        have hx := hker x ((π x).val : ZMod d)
        change w (((π x).val : ZMod d) + (x - ((π x).val : ZMod d))) = w ((π x).val : ZMod d) at hx
        rw [add_sub_cancel] at hx
        exact hx
      have hf_prim : ∀ t : ZMod e, t ≠ 0 → ∃ j : ZMod e, f (j + t) ≠ f j := by
        intro t ht
        by_contra hcon
        push Not at hcon
        have ht_mem : (t.val : ZMod d) ∈ periodSubgroup w := by
          intro i
          rw [hw_eq (i + (t.val : ZMod d)), hw_eq i, map_add, map_natCast,
            ZMod.natCast_val, ZMod.cast_id]
          exact hcon (π i)
        rw [periodSubgroup_eq_ker w, AddMonoidHom.mem_ker] at ht_mem
        change π (t.val : ZMod d) = 0 at ht_mem
        rw [map_natCast, ZMod.natCast_val, ZMod.cast_id] at ht_mem
        exact ht ht_mem
      refine ⟨⟨⟨e, he_mem⟩, ⟨f, hf_prim⟩⟩, funext fun x => (hw_eq x).symm⟩
  have h1 : Nat.card σ = Nat.card (ZMod d → ZMod k × ZMod k) :=
    Nat.card_congr (Equiv.ofBijective invFun hbij)
  have h2 : Nat.card (ZMod d → ZMod k × ZMod k) = k ^ (2 * d) := by
    rw [Nat.card_fun, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, ← pow_two, ← pow_mul, mul_comm]
  have : ∀ a : d.divisors, Finite (PrimitiveWord k a.1) := fun a => by
    let : Fintype (ZMod a.1) := @ZMod.fintype a.1 ⟨(Nat.pos_of_mem_divisors a.2).ne'⟩
    unfold PrimitiveWord
    exact @Subtype.finite _ (@Pi.finite _ _ (Finite.of_fintype _) inferInstance) _
  rw [h2, Nat.card_sigma, Finset.sum_coe_sort d.divisors (fun e => Nat.card (PrimitiveWord k e))] at h1
  exact h1

/-! ### Part 2: PrimitiveNecklace cardinality -/

private noncomputable def rotAct {k d : ℕ} (x : PrimitiveNecklace k d) (s : ZMod d) :
    PrimitiveWord k d :=
  ⟨fun i => x.out.1 (i + s), fun t ht => by
    obtain ⟨i, hi⟩ := x.out.2 t ht
    refine ⟨i - s, ?_⟩
    simpa [sub_add_cancel, add_right_comm] using hi⟩

private lemma card_primitiveWord_eq_mul_primitiveNecklace (k d : ℕ) :
    Nat.card (PrimitiveWord k d) = Nat.card (PrimitiveNecklace k d) * d := by
  let : Setoid (PrimitiveWord k d) := rotSetoid k d
  have hbij : Function.Bijective (fun p : PrimitiveNecklace k d × ZMod d => rotAct p.1 p.2) := by
    constructor
    · rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ h
      have hq : Quotient.mk (rotSetoid k d) (rotAct x₁ s₁) =
          Quotient.mk (rotSetoid k d) (rotAct x₂ s₂) :=
        congrArg (Quotient.mk (rotSetoid k d)) h
      have hrx : ∀ (x : PrimitiveNecklace k d) (s : ZMod d),
          Quotient.mk (rotSetoid k d) (rotAct x s) = x := fun x s => by
        conv_rhs => rw [← Quotient.out_eq x]
        exact Quotient.sound ⟨-s, fun i => by simp [rotAct, add_assoc]⟩
      rw [hrx, hrx] at hq
      subst hq
      have hfun : ∀ i : ZMod d, x₁.out.1 (i + s₁) = x₁.out.1 (i + s₂) := fun i =>
        congrFun (congrArg Subtype.val h) i
      have hs : s₁ - s₂ = 0 := by
        by_contra hne
        obtain ⟨i, hi⟩ := x₁.out.2 (s₁ - s₂) hne
        have h1 := hfun (i - s₂)
        rw [sub_add_cancel] at h1
        have h2 : i - s₂ + s₁ = i + (s₁ - s₂) := by abel
        rw [h2] at h1
        exact hi h1
      exact Prod.ext rfl (sub_eq_zero.mp hs)
    · intro w
      have hrel : rotSetoid k d (Quotient.mk (rotSetoid k d) w).out w :=
        Quotient.exact (Quotient.out_eq (Quotient.mk (rotSetoid k d) w))
      obtain ⟨s, hs⟩ := hrel
      refine ⟨(Quotient.mk (rotSetoid k d) w, s), Subtype.ext (funext fun i => (hs i).symm)⟩
  have hcard := Nat.card_congr (Equiv.ofBijective _ hbij)
  rw [Nat.card_prod, Nat.card_zmod] at hcard
  exact hcard.symm

/-! ### Part 3: ReducedNecklace cardinality -/

private noncomputable def stabSubgroup (k d : ℕ) (x : PrimitiveNecklace k d) :
    AddSubgroup (ZMod k × ZMod k) where
  carrier := { a | translate a x = x }
  zero_mem' := translate_zero x
  add_mem' {a b} ha hb := by
    change translate (a + b) x = x
    rw [add_comm, ← translate_add, hb, ha]
  neg_mem' {a} ha := by
    change translate (-a) x = x
    have h := congrArg (translate (-a)) ha
    rw [translate_add, add_neg_cancel, translate_zero] at h
    exact h.symm

private lemma zmod_mul_div_eq_imp {k p a b : ℕ} [NeZero k] (hp : p.Prime) (hpk : p ∣ k)
    (ha : a < p) (hb : b < p)
    (h : ((a * (k / p) : ℕ) : ZMod k) = ((b * (k / p) : ℕ) : ZMod k)) : a = b := by
  have hdiff : ∀ x y : ℕ, x < p → y < p → x ≤ y →
      ((x * (k / p) : ℕ) : ZMod k) = ((y * (k / p) : ℕ) : ZMod k) → x = y := by
    intro x y hx hy hxy hxy_eq
    have h0 : (((y - x) * (k / p) : ℕ) : ZMod k) = 0 := by
      rw [Nat.mul_sub_right_distrib, Nat.cast_sub (Nat.mul_le_mul_right _ hxy), hxy_eq, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hk_mul : p * (k / p) = k := Nat.mul_div_cancel' hpk
    have hk_pos : 0 < k / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos k) hpk) hp.pos
    have h1 : p ∣ y - x := (Nat.mul_dvd_mul_iff_right hk_pos).mp (by rwa [hk_mul])
    have h2 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
    omega
  rcases le_total a b with hab | hba
  · exact hdiff a b ha hb hab h
  · exact (hdiff b a hb ha hba h.symm).symm

private lemma stabSubgroup_no_both_p {k d p : ℕ} [NeZero k] [NeZero d] (hp : p.Prime)
    (hpk : p ∣ k) (x : PrimitiveNecklace k d) :
    ¬ (((((k / p : ℕ) : ZMod k), (0 : ZMod k)) ∈ stabSubgroup k d x) ∧
       (((0 : ZMod k), ((k / p : ℕ) : ZMod k)) ∈ stabSubgroup k d x)) := by
  classical
  let : Setoid (PrimitiveWord k d) := rotSetoid k d
  rintro ⟨hu, hv⟩
  set w := x.out
  have hshift : ∀ a ∈ stabSubgroup k d x, ∃! s : ZMod d, ∀ i : ZMod d, w.1 i + a = w.1 (i + s) := by
    intro a ha
    have hq : Quotient.mk (rotSetoid k d) w = translate a (Quotient.mk (rotSetoid k d) w) := by
      rw [Quotient.out_eq x]
      exact ha.symm
    obtain ⟨s, hs⟩ := Quotient.exact hq
    refine ⟨s, hs, fun s' hs' => ?_⟩
    by_contra hne
    have hne' : s' - s ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨i, hi⟩ := w.2 (s' - s) hne'
    have h1 := hs (i - s)
    have h2 := hs' (i - s)
    have heq : w.1 (i - s + s') = w.1 (i - s + s) := by rw [← h2, ← h1]
    rw [sub_add_cancel] at heq
    have h3 : i - s + s' = i + (s' - s) := by abel
    rw [h3] at heq
    exact hi heq
  let φ : stabSubgroup k d x → ZMod d := fun a => Classical.choose (hshift a.1 a.2)
  have hφ_spec : ∀ (a : stabSubgroup k d x) (i : ZMod d), w.1 i + a.1 = w.1 (i + φ a) :=
    fun a => (Classical.choose_spec (hshift a.1 a.2)).1
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have h1 := hφ_spec a 0
    have h2 := hφ_spec b 0
    rw [hab, ← h2] at h1
    exact Subtype.ext (add_left_cancel h1)
  have hφ_add : ∀ a b : stabSubgroup k d x, φ (a + b) = φ a + φ b := by
    intro a b
    refine ((Classical.choose_spec (hshift (a + b).1 (a + b).2)).2 (φ a + φ b) fun i => ?_).symm
    have h1 := hφ_spec a i
    have h2 := hφ_spec b (i + φ a)
    calc w.1 i + (a + b).1
        = (w.1 i + a.1) + b.1 := by simp [add_assoc]
      _ = w.1 (i + φ a) + b.1 := by rw [h1]
      _ = w.1 (i + φ a + φ b) := h2
      _ = w.1 (i + (φ a + φ b)) := by rw [add_assoc]
  have hφ_zero : φ 0 = 0 := by
    refine ((Classical.choose_spec (hshift 0 (zero_mem _))).2 0 fun i => by simp).symm
  have hφ_nsmul : ∀ (n : ℕ) (a : stabSubgroup k d x), φ (n • a) = n • φ a := by
    intro n a
    induction n with
    | zero => simp [hφ_zero]
    | succ n ih => rw [succ_nsmul, hφ_add, ih, succ_nsmul]
  let u : stabSubgroup k d x := ⟨(((k / p : ℕ) : ZMod k), 0), hu⟩
  let v : stabSubgroup k d x := ⟨(0, ((k / p : ℕ) : ZMod k)), hv⟩
  have hu_order : p • u = 0 := by
    ext
    · simp [u, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hpk]
    · simp [u]
  have hv_order : p • v = 0 := by
    ext
    · simp [v]
    · simp [v, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hpk]
  let g : Fin p × Fin p → { s : ZMod d // p • s = 0 } := fun ⟨c₁, c₂⟩ =>
    ⟨φ (c₁.val • u + c₂.val • v), by
      rw [← hφ_nsmul, smul_add, smul_comm p c₁.val u, hu_order, smul_zero,
          smul_comm p c₂.val v, hv_order, smul_zero, add_zero, hφ_zero]⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨c₁, c₂⟩ ⟨d₁, d₂⟩ h
    have h1 : φ (c₁.val • u + c₂.val • v) = φ (d₁.val • u + d₂.val • v) := congrArg Subtype.val h
    have h2 := hφ_inj h1
    have hfst := congrArg (fun z : stabSubgroup k d x => z.1.1) h2
    have hsnd := congrArg (fun z : stabSubgroup k d x => z.1.2) h2
    simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add] at hfst hsnd
    have hfst' : ((c₁.val * (k / p) : ℕ) : ZMod k) = ((d₁.val * (k / p) : ℕ) : ZMod k) := by
      simpa [u, v, nsmul_eq_mul, Nat.cast_mul] using hfst
    have hsnd' : ((c₂.val * (k / p) : ℕ) : ZMod k) = ((d₂.val * (k / p) : ℕ) : ZMod k) := by
      simpa [u, v, nsmul_eq_mul, Nat.cast_mul] using hsnd
    exact Prod.ext
      (Fin.ext (zmod_mul_div_eq_imp hp hpk c₁.isLt d₁.isLt hfst'))
      (Fin.ext (zmod_mul_div_eq_imp hp hpk c₂.isLt d₂.isLt hsnd'))
  let ψ : { s : ZMod d // p • s = 0 } → Fin p := fun s =>
    ⟨(s.1.val * p) / d, Nat.div_lt_of_lt_mul (mul_comm p d ▸ Nat.mul_lt_mul_of_pos_right s.1.val_lt hp.pos)⟩
  have hψ_inj : Function.Injective ψ := by
    intro s₁ s₂ hs
    have h1 : (s₁.1.val * p) / d = (s₂.1.val * p) / d := congrArg Fin.val hs
    have hd₁ : d ∣ s₁.1.val * p := (ZMod.natCast_eq_zero_iff (s₁.1.val * p) d).mp (by
      simpa [nsmul_eq_mul, mul_comm, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id] using s₁.2)
    have hd₂ : d ∣ s₂.1.val * p := (ZMod.natCast_eq_zero_iff (s₂.1.val * p) d).mp (by
      simpa [nsmul_eq_mul, mul_comm, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id] using s₂.2)
    have hmul : s₁.1.val * p = s₂.1.val * p := by
      rw [← Nat.div_mul_cancel hd₁, ← Nat.div_mul_cancel hd₂, h1]
    have hval : s₁.1.val = s₂.1.val := Nat.eq_of_mul_eq_mul_right hp.pos hmul
    exact Subtype.ext (ZMod.val_injective d hval)
  have hcard : Fintype.card (Fin p × Fin p) ≤ Fintype.card (Fin p) :=
    Fintype.card_le_of_injective (ψ ∘ g) (hψ_inj.comp hg_inj)
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

private lemma horizStab_mem_of_dvd {k d p : ℕ} [NeZero k] (hp : p.Prime)
    (hpk : p ∣ k) (x : PrimitiveNecklace k d) (hpm : p ∣ horizStabCard k d x) :
    (((k / p : ℕ) : ZMod k), (0 : ZMod k)) ∈ stabSubgroup k d x := by
  classical
  let H : AddSubgroup (ZMod k) :=
    { carrier := { a : ZMod k | translate (a, 0) x = x }
      zero_mem' := translate_zero x
      add_mem' := fun {a b} ha hb => by
        change translate (a + b, 0) x = x
        rw [show (a + b, (0 : ZMod k)) = (b, 0) + (a, 0) by ext <;> simp [add_comm],
          ← translate_add, hb, ha]
      neg_mem' := fun {a} ha => by
        change translate (-a, 0) x = x
        have h := congrArg (translate (-a, 0)) ha
        rw [translate_add, show (a, (0 : ZMod k)) + (-a, 0) = 0 by ext <;> simp,
          translate_zero] at h
        exact h.symm }
  have hcard : Fintype.card H = horizStabCard k d x := by
    unfold horizStabCard
    exact Fintype.card_of_finset' (univ.filter fun a : ZMod k => translate (a, 0) x = x) fun a => by
      simp [H]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨a, ha⟩, hord⟩ := exists_prime_addOrderOf_dvd_card p (hcard ▸ hpm)
  have hord_a : addOrderOf a = p := by simpa using hord
  have hpa : p • a = 0 := hord_a ▸ addOrderOf_nsmul_eq_zero a
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hord_a
    exact hp.ne_one hord_a.symm
  have hdvd : k / p ∣ a.val := by
    have hk_dvd : k ∣ p * a.val := by
      have hcast := ZMod.natCast_eq_zero_iff (p * a.val) k
      rw [Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id] at hcast
      exact hcast.mp (by simpa [nsmul_eq_mul] using hpa)
    have hk_mul : p * (k / p) = k := Nat.mul_div_cancel' hpk
    have hk_dvd' : p * (k / p) ∣ p * a.val := by rwa [hk_mul]
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hk_dvd'
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    exact ha_ne (ZMod.val_injective k (by simp [hq]))
  have hq_lt : q < p := by
    have ha_lt : a.val < k := ZMod.val_lt a
    rw [hq] at ha_lt
    nlinarith [Nat.mul_div_cancel' hpk]
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq_pos hq_lt
  set t : ℕ := ((q : ZMod p)⁻¹).val
  have htq : ((t * q : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id, inv_mul_cancel₀ hq_ne0]
  have hdvd_tq : p ∣ t * q - 1 := by
    have htq_pos : 1 ≤ t * q := by
      by_contra h0
      have hzero : t * q = 0 := by omega
      rw [hzero, Nat.cast_zero] at htq
      exact zero_ne_one htq
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub htq_pos, htq, Nat.cast_one, sub_self]
  obtain ⟨r, hr⟩ := hdvd_tq
  have ha_eq : a = (q : ZMod k) * ((k / p : ℕ) : ZMod k) := by
    rw [← Nat.cast_mul, mul_comm q, ← hq, ZMod.natCast_val, ZMod.cast_id]
  have hta_mem : t • a ∈ H := nsmul_mem ha t
  have hta_eq : t • a = ((k / p : ℕ) : ZMod k) := by
    rw [nsmul_eq_mul, ha_eq, ← mul_assoc, ← Nat.cast_mul]
    have htq_eq : t * q = 1 + p * r := by
      have : 1 ≤ t * q := by
        by_contra h0
        have hzero : t * q = 0 := by omega
        rw [hzero, Nat.cast_zero] at htq
        exact zero_ne_one htq
      omega
    rw [htq_eq, Nat.cast_add, add_mul, Nat.cast_one, one_mul,
      show ((p * r : ℕ) : ZMod k) * ((k / p : ℕ) : ZMod k) =
        (r : ZMod k) * ((p * (k / p) : ℕ) : ZMod k) by push_cast; ring,
      Nat.mul_div_cancel' hpk, ZMod.natCast_self, mul_zero, add_zero]
  rw [← hta_eq]
  exact hta_mem

private lemma zmod_mul_inv_scale {k p w : ℕ} [NeZero k] (hp : p.Prime) (hpk : p ∣ k)
    (hpw : ¬ p ∣ w) :
    ∃ t : ℕ, ((t * ((k / p) * w) : ℕ) : ZMod k) = ((k / p : ℕ) : ZMod k) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hw_ne : (w : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpw
  set t : ℕ := ((w : ZMod p)⁻¹).val
  have htw : ((t * w : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id, inv_mul_cancel₀ hw_ne]
  have htw_pos : 1 ≤ t * w := by
    by_contra h0
    have hzero : t * w = 0 := by omega
    rw [hzero, Nat.cast_zero] at htw
    exact zero_ne_one htw
  have hdvd : p ∣ t * w - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub htw_pos, htw, Nat.cast_one, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have htw_eq : t * w = 1 + p * q := by omega
  refine ⟨t, ?_⟩
  rw [show t * ((k / p) * w) = (t * w) * (k / p) by ring, htw_eq, add_mul, one_mul,
    Nat.cast_add,
    show ((p * q * (k / p) : ℕ) : ZMod k) = (q : ZMod k) * ((p * (k / p) : ℕ) : ZMod k) by
      push_cast; ring,
    Nat.mul_div_cancel' hpk, ZMod.natCast_self, mul_zero, add_zero]

private lemma freeStep_free {k d : ℕ} [NeZero k] [NeZero d] (x : PrimitiveNecklace k d)
    (r : ZMod k) (hr : translate (r • freeStep k d x) x = x) : r = 0 := by
  classical
  by_contra hr0
  have hmem : r • freeStep k d x ∈ stabSubgroup k d x := hr
  set m := horizStabCard k d x
  set d₁ := ∏ p ∈ k.primeFactors.filter (· ∣ m), p ^ k.factorization p
  set d₂ := ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ m), p ^ k.factorization p
  have hfree : freeStep k d x = ((d₁ : ZMod k), (d₂ : ZMod k)) := rfl
  rw [hfree] at hmem
  have hr_val_ne : r.val ≠ 0 := by
    intro h0
    exact hr0 (ZMod.val_injective k (by simp [h0]))
  have hnot_dvd : ¬ k ∣ r.val := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr_val_ne) (ZMod.val_lt r)
  have hnot_le : ¬ k.factorization ≤ r.val.factorization := by
    intro hle
    exact hnot_dvd ((Nat.factorization_le_iff_dvd (NeZero.ne k) hr_val_ne).mp hle)
  rw [Finsupp.le_def] at hnot_le
  push Not at hnot_le
  obtain ⟨p, hp_lt⟩ := hnot_le
  have hv_pos : 0 < k.factorization p := Nat.zero_lt_of_lt hp_lt
  have hp_mem_k : p ∈ k.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr hv_pos.ne'
  have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp_mem_k
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem_k
  set a := r.val.factorization p
  have hpa_dvd : p ^ a ∣ r.val := Nat.ordProj_dvd r.val p
  set u := r.val / p ^ a
  have hr_eq : r.val = p ^ a * u := (Nat.mul_div_cancel' hpa_dvd).symm
  have hpu : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hr_val_ne
  have hpa1_dvd : p ^ (a + 1) ∣ k := by
    have : p ^ (a + 1) ∣ p ^ k.factorization p := Nat.pow_dvd_pow p hp_lt
    exact this.trans (Nat.ordProj_dvd k p)
  set c := k / p ^ (a + 1)
  have hkc : c * p ^ a = k / p := by
    have h1 : p ^ (a + 1) * c = k := Nat.mul_div_cancel' hpa1_dvd
    have h2 : p * (c * p ^ a) = p * (k / p) := by
      calc p * (c * p ^ a) = (p ^ a * p) * c := by ring
        _ = p ^ (a + 1) * c := by rw [pow_succ]
        _ = k := h1
        _ = p * (k / p) := (Nat.mul_div_cancel' hpk).symm
    exact Nat.eq_of_mul_eq_mul_left hp.pos h2
  have hcr : c * r.val = (k / p) * u := by
    rw [hr_eq, ← mul_assoc, hkc]
  have hmem' : ((((k / p) * u * d₁ : ℕ) : ZMod k), (((k / p) * u * d₂ : ℕ) : ZMod k)) ∈
      stabSubgroup k d x := by
    have h1 := nsmul_mem hmem c
    have hcr' : (c : ZMod k) * r = (((k / p) * u : ℕ) : ZMod k) := by
      rw [← ZMod.natCast_zmod_val r, ← Nat.cast_mul, hcr]
    simpa [nsmul_eq_mul, ← mul_assoc, hcr', ← Nat.cast_mul] using h1
  have hmem_k : ∀ s : ℕ, s • ((((k / p) * u * d₁ : ℕ) : ZMod k), (((k / p) * u * d₂ : ℕ) : ZMod k)) ∈
      stabSubgroup k d x := fun s => nsmul_mem hmem' s
  by_cases hpm : p ∣ m
  · have hpd₁ : p ∣ d₁ := by
      have hp_mem : p ∈ k.primeFactors.filter (· ∣ m) :=
        mem_filter.mpr ⟨hp_mem_k, hpm⟩
      have h1 : p ^ k.factorization p ∣ d₁ := dvd_prod_of_mem _ hp_mem
      exact (dvd_pow_self p hv_pos.ne').trans h1
    have hpd₂ : ¬ p ∣ d₂ := by
      rw [Prime.dvd_finsetProd_iff hp.prime]
      rintro ⟨q, hq_mem, hqd⟩
      rw [mem_filter] at hq_mem
      have hq_prime := Nat.prime_of_mem_primeFactors hq_mem.1
      have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hqd)
      exact hq_mem.2 (hqp ▸ hpm)
    have hpu_d₂ : ¬ p ∣ u * d₂ := hp.dvd_mul.not.mpr (not_or.mpr ⟨hpu, hpd₂⟩)
    obtain ⟨t, ht⟩ := zmod_mul_inv_scale hp hpk hpu_d₂
    have h1 : (((t * ((k / p) * u * d₁) : ℕ) : ZMod k)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      have hk_dvd : k ∣ (k / p) * d₁ := by
        obtain ⟨q₁, hq₁⟩ := hpd₁
        rw [hq₁, ← mul_assoc, Nat.div_mul_cancel hpk]
        exact dvd_mul_right k q₁
      exact hk_dvd.trans ⟨t * u, by ring⟩
    have h2 : (((t * ((k / p) * u * d₂) : ℕ) : ZMod k)) = ((k / p : ℕ) : ZMod k) := by
      rw [show t * ((k / p) * u * d₂) = t * ((k / p) * (u * d₂)) by ring]
      exact ht
    have hv_mem : (((0 : ZMod k), ((k / p : ℕ) : ZMod k))) ∈ stabSubgroup k d x := by
      have hm_t := hmem_k t
      simpa [nsmul_eq_mul, ← Nat.cast_mul, h1, h2] using hm_t
    have hu_mem := horizStab_mem_of_dvd hp hpk x hpm
    exact stabSubgroup_no_both_p hp hpk x ⟨hu_mem, hv_mem⟩
  · have hpd₂ : p ∣ d₂ := by
      have hp_mem : p ∈ k.primeFactors.filter (fun q => ¬ q ∣ m) :=
        mem_filter.mpr ⟨hp_mem_k, hpm⟩
      have h1 : p ^ k.factorization p ∣ d₂ := dvd_prod_of_mem _ hp_mem
      exact (dvd_pow_self p hv_pos.ne').trans h1
    have hpd₁ : ¬ p ∣ d₁ := by
      rw [Prime.dvd_finsetProd_iff hp.prime]
      rintro ⟨q, hq_mem, hqd⟩
      rw [mem_filter] at hq_mem
      have hq_prime := Nat.prime_of_mem_primeFactors hq_mem.1
      have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hqd)
      exact hpm (hqp ▸ hq_mem.2)
    have hpu_d₁ : ¬ p ∣ u * d₁ := hp.dvd_mul.not.mpr (not_or.mpr ⟨hpu, hpd₁⟩)
    obtain ⟨t, ht⟩ := zmod_mul_inv_scale hp hpk hpu_d₁
    have h2 : (((t * ((k / p) * u * d₂) : ℕ) : ZMod k)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      have hk_dvd : k ∣ (k / p) * d₂ := by
        obtain ⟨q₂, hq₂⟩ := hpd₂
        rw [hq₂, ← mul_assoc, Nat.div_mul_cancel hpk]
        exact dvd_mul_right k q₂
      exact hk_dvd.trans ⟨t * u, by ring⟩
    have h1 : (((t * ((k / p) * u * d₁) : ℕ) : ZMod k)) = ((k / p : ℕ) : ZMod k) := by
      rw [show t * ((k / p) * u * d₁) = t * ((k / p) * (u * d₁)) by ring]
      exact ht
    have hu_mem : (((k / p : ℕ) : ZMod k), (0 : ZMod k)) ∈ stabSubgroup k d x := by
      have hm_t := hmem_k t
      simpa [nsmul_eq_mul, ← Nat.cast_mul, h1, h2] using hm_t
    let H : AddSubgroup (ZMod k) :=
      { carrier := { a : ZMod k | translate (a, 0) x = x }
        zero_mem' := translate_zero x
        add_mem' := fun {a b} ha hb => by
          change translate (a + b, 0) x = x
          rw [show (a + b, (0 : ZMod k)) = (b, 0) + (a, 0) by ext <;> simp [add_comm],
            ← translate_add, hb, ha]
        neg_mem' := fun {a} ha => by
          change translate (-a, 0) x = x
          have h := congrArg (translate (-a, 0)) ha
          rw [translate_add, show (a, (0 : ZMod k)) + (-a, 0) = 0 by ext <;> simp,
            translate_zero] at h
          exact h.symm }
    have ha₀_mem : ((k / p : ℕ) : ZMod k) ∈ H := hu_mem
    have ha₀_ne : ((k / p : ℕ) : ZMod k) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      have hk_pos : 0 < k / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos k) hpk) hp.pos
      have hk_lt : k / p < k := Nat.div_lt_self (NeZero.pos k) hp.one_lt
      exact Nat.not_dvd_of_pos_of_lt hk_pos hk_lt
    have hp_a₀ : p • (⟨((k / p : ℕ) : ZMod k), ha₀_mem⟩ : H) = 0 := by
      ext
      simp [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hpk]
    have hord_dvd : addOrderOf (⟨((k / p : ℕ) : ZMod k), ha₀_mem⟩ : H) ∣ p :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp_a₀
    have hord_ne1 : addOrderOf (⟨((k / p : ℕ) : ZMod k), ha₀_mem⟩ : H) ≠ 1 := by
      intro h1
      have h0 := addOrderOf_nsmul_eq_zero (⟨((k / p : ℕ) : ZMod k), ha₀_mem⟩ : H)
      rw [h1, one_nsmul] at h0
      exact ha₀_ne (congrArg Subtype.val h0)
    have hord_eq : addOrderOf (⟨((k / p : ℕ) : ZMod k), ha₀_mem⟩ : H) = p :=
      (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
    have hcard_H : Nat.card H = m := by
      unfold m horizStabCard
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_finset' (univ.filter fun a : ZMod k => translate (a, 0) x = x) fun a => by
        simp [H]
    have hdvd_m : p ∣ m := by
      rw [← hord_eq, ← hcard_H]
      exact addOrderOf_dvd_natCard _
    exact hpm hdvd_m

private lemma card_primitiveNecklace_eq_mul_reducedNecklace (k d : ℕ) [NeZero k] [NeZero d] :
    Nat.card (PrimitiveNecklace k d) = Nat.card (ReducedNecklace k d) * k := by
  let : Setoid (PrimitiveNecklace k d) := reducedSetoid k d
  let redAct (y : ReducedNecklace k d) (r : ZMod k) : PrimitiveNecklace k d :=
    translate (r • freeStep k d y.out) y.out
  have hbij : Function.Bijective (fun p : ReducedNecklace k d × ZMod k => redAct p.1 p.2) := by
    constructor
    · rintro ⟨y₁, r₁⟩ ⟨y₂, r₂⟩ h
      have hq : Quotient.mk (reducedSetoid k d) (redAct y₁ r₁) =
          Quotient.mk (reducedSetoid k d) (redAct y₂ r₂) :=
        congrArg (Quotient.mk (reducedSetoid k d)) h
      have hry : ∀ (y : ReducedNecklace k d) (r : ZMod k),
          Quotient.mk (reducedSetoid k d) (redAct y r) = y := fun y r => by
        conv_rhs => rw [← Quotient.out_eq y]
        exact Quotient.sound ⟨-r, by
          dsimp only [redAct]
          rw [freeStep_translate, translate_add, ← add_smul, add_neg_cancel, zero_smul,
            translate_zero]⟩
      rw [hry, hry] at hq
      subst hq
      have htr : translate ((r₁ - r₂) • freeStep k d y₁.out) y₁.out = y₁.out := by
        have h' := congrArg (translate (-(r₂ • freeStep k d y₁.out))) h
        simp only [redAct] at h'
        rw [translate_add, translate_add, add_neg_cancel, translate_zero, ← sub_eq_add_neg,
          ← sub_smul] at h'
        exact h'
      have hr : r₁ - r₂ = 0 := freeStep_free y₁.out (r₁ - r₂) htr
      exact Prod.ext rfl (sub_eq_zero.mp hr)
    · intro x
      have hrel : reducedSetoid k d (Quotient.mk (reducedSetoid k d) x).out x :=
        Quotient.exact (Quotient.out_eq (Quotient.mk (reducedSetoid k d) x))
      obtain ⟨r, hr⟩ := hrel
      exact ⟨(Quotient.mk (reducedSetoid k d) x, r), hr.symm⟩
  have hcard := Nat.card_congr (Equiv.ofBijective _ hbij)
  rw [Nat.card_prod, Nat.card_zmod] at hcard
  exact hcard.symm

private lemma sum_mul_card_reducedNecklace (k d : ℕ) [NeZero k] [NeZero d] :
    ∑ e ∈ d.divisors, e * Nat.card (ReducedNecklace k e) = k ^ (2 * d - 1) := by
  have hsum := sum_card_primitiveWord k d
  have hterm : ∀ e ∈ d.divisors,
      Nat.card (PrimitiveWord k e) = k * (e * Nat.card (ReducedNecklace k e)) := by
    intro e he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have : NeZero e := ⟨he_pos.ne'⟩
    rw [card_primitiveWord_eq_mul_primitiveNecklace, card_primitiveNecklace_eq_mul_reducedNecklace]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hsum
  have hd_pos : 1 ≤ 2 * d := by have := NeZero.pos d; omega
  have hpow : k ^ (2 * d) = k * k ^ (2 * d - 1) := by
    conv_lhs => rw [show 2 * d = (2 * d - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow] at hsum
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos k) hsum

/-! ### Part 4: NecklaceMultiset finiteness and PowerSeries generating function -/

private lemma finite_reducedNecklace (k d : ℕ) [NeZero k] [NeZero d] : Finite (ReducedNecklace k d) := by
  have : Finite (ZMod d → ZMod k × ZMod k) := inferInstance
  have : Finite (PrimitiveWord k d) := by unfold PrimitiveWord; exact Subtype.finite
  have : Finite (PrimitiveNecklace k d) := by unfold PrimitiveNecklace; exact Quotient.finite _
  unfold ReducedNecklace
  exact Quotient.finite _

private lemma multiset_count_le_sum {α : Type*} [DecidableEq α] (w : α → ℕ) (hw : ∀ x, 1 ≤ w x)
    (M : Multiset α) (x : α) : M.count x ≤ (M.map w).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons]
    split_ifs with h
    · subst h; linarith [hw x]
    · linarith [hw a]

private lemma finite_multisetSum {α : Type*} [DecidableEq α] [Finite α]
    (w : α → ℕ) (hw : ∀ x, 1 ≤ w x) (s : Finset α) (m : ℕ) :
    Finite { M : Multiset α // (∀ x ∈ M, x ∈ s) ∧ (M.map w).sum = m } := by
  let f : { M : Multiset α // (∀ x ∈ M, x ∈ s) ∧ (M.map w).sum = m } → (α → Fin (m + 1)) :=
    fun M x => ⟨M.1.count x, Nat.lt_succ_of_le (by
      have h1 := multiset_count_le_sum w hw M.1 x
      rw [M.2.2] at h1
      exact h1)⟩
  have hf_inj : Function.Injective f := by
    intro M₁ M₂ h
    apply Subtype.ext
    ext x
    exact congrArg Fin.val (congrFun h x)
  exact Finite.of_injective f hf_inj

private lemma finite_necklaceMultiset (k n : ℕ) [NeZero k] : Finite (NecklaceMultiset k n) := by
  classical
  let α := Σ j : Fin n, ReducedNecklace k (j.val + 1)
  have : ∀ j : Fin n, Finite (ReducedNecklace k (j.val + 1)) := fun j =>
    finite_reducedNecklace k (j.val + 1)
  have : Finite α := inferInstance
  let f : NecklaceMultiset k n → (α → Fin (n + 1)) := fun M x =>
    ⟨M.1.count x, Nat.lt_succ_of_le (by
      have h1 := multiset_count_le_sum (fun y : α => y.1.val + 1) (fun y => Nat.succ_pos _) M.1 x
      rw [M.2] at h1
      exact h1)⟩
  have hf_inj : Function.Injective f := by
    intro M₁ M₂ h
    apply Subtype.ext
    ext x
    exact congrArg Fin.val (congrFun h x)
  exact Finite.of_injective f hf_inj

private noncomputable def geomSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if d ∣ m then 1 else 0

private lemma coeff_geomSeries (d m : ℕ) :
    PowerSeries.coeff m (geomSeries d) = if d ∣ m then 1 else 0 :=
  PowerSeries.coeff_mk m _

private lemma one_sub_X_pow_mul_geomSeries (d : ℕ) (hd : 1 ≤ d) :
    (1 - PowerSeries.X ^ d) * geomSeries d = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, coeff_geomSeries]
  by_cases hm : m = 0
  · subst hm
    have hd0 : d ≠ 0 := by omega
    simp [PowerSeries.coeff_X_pow_mul', hd0]
  · rw [PowerSeries.coeff_X_pow_mul', coeff_geomSeries]
    by_cases hdm : d ≤ m
    · simp only [hdm, ↓reduceIte, hm]
      have hdvd : (d ∣ m - d) ↔ (d ∣ m) :=
        ⟨fun ⟨q, hq⟩ => ⟨q + 1, by rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel hdm]⟩,
         fun h => Nat.dvd_sub h dvd_rfl⟩
      split_ifs with h1 h2 <;> simp_all
    · have hndvd : ¬ d ∣ m := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm) (not_le.mp hdm)
      simp [hm, hdm, hndvd]

private lemma derivative_geomSeries (d : ℕ) (hd : 1 ≤ d) :
    PowerSeries.derivative ℚ (geomSeries d) =
      (d : ℚ) • (PowerSeries.X ^ (d - 1) * geomSeries d * geomSeries d) := by
  have h1 := congrArg (PowerSeries.derivative ℚ) (one_sub_X_pow_mul_geomSeries d hd)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h1
  have hd_sub : PowerSeries.derivative ℚ (1 - PowerSeries.X ^ d) =
      -(PowerSeries.C (d : ℚ) * PowerSeries.X ^ (d - 1)) := by
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub,
      PowerSeries.derivative_pow (PowerSeries.X : PowerSeries ℚ) d,
      PowerSeries.derivative_X (R := ℚ), mul_one]
    simp
  rw [hd_sub, smul_eq_mul, smul_eq_mul] at h1
  have h2 := congrArg (fun z => geomSeries d * z) h1
  rw [mul_zero, mul_add, ← mul_assoc,
    show geomSeries d * (1 - PowerSeries.X ^ d) = 1 by
      rw [mul_comm]; exact one_sub_X_pow_mul_geomSeries d hd,
    one_mul] at h2
  have h3 := eq_neg_of_add_eq_zero_left h2
  rw [h3]
  simp only [mul_neg, neg_neg, Algebra.smul_def, map_natCast]
  change geomSeries d * (geomSeries d * (PowerSeries.C (d : ℚ) * PowerSeries.X ^ (d - 1))) =
    PowerSeries.C (d : ℚ) * (PowerSeries.X ^ (d - 1) * geomSeries d * geomSeries d)
  ring

private lemma coeff_prod_geomSeries_eq_card (k n : ℕ) [NeZero k] :
    PowerSeries.coeff n (∏ j : Fin n,
      (geomSeries (j.val + 1)) ^ (Nat.card (ReducedNecklace k (j.val + 1)))) =
      (Nat.card (NecklaceMultiset k n) : ℚ) := by
  classical
  let α := Σ j : Fin n, ReducedNecklace k (j.val + 1)
  let : ∀ j : Fin n, Fintype (ReducedNecklace k (j.val + 1)) := fun j =>
    @Fintype.ofFinite _ (finite_reducedNecklace k (j.val + 1))
  let MultisetSum (s : Finset α) (m : ℕ) : Type :=
    { M : Multiset α // (∀ x ∈ M, x ∈ s) ∧ (M.map fun x => x.1.val + 1).sum = m }
  have hfin_ms : ∀ (s : Finset α) (m : ℕ), Finite (MultisetSum s m) := fun s m =>
    finite_multisetSum (fun x : α => x.1.val + 1) (fun _ => Nat.succ_pos _) s m
  have hgen : ∀ (s : Finset α) (m : ℕ),
      PowerSeries.coeff m (∏ x ∈ s, geomSeries (x.1.val + 1)) = (Nat.card (MultisetSum s m) : ℚ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m
      rw [Finset.prod_empty, PowerSeries.coeff_one]
      by_cases hm : m = 0
      · subst hm
        have : Unique (MultisetSum ∅ 0) :=
          { default := ⟨0, fun _ h => absurd h (Multiset.notMem_zero _), by simp⟩
            uniq := fun ⟨M, hM, _⟩ => Subtype.ext (Multiset.eq_zero_iff_forall_notMem.mpr
              (fun a ha => Finset.notMem_empty a (hM a ha))) }
        simp
      · have : IsEmpty (MultisetSum ∅ m) :=
          ⟨fun ⟨M, hM, hsum⟩ => by
            have : M = 0 := Multiset.eq_zero_iff_forall_notMem.mpr
              (fun a ha => Finset.notMem_empty a (hM a ha))
            subst this; simp at hsum; exact hm hsum.symm⟩
        simp [hm, Nat.card_of_isEmpty]
    | insert a s ha ih =>
      intro m
      rw [Finset.prod_insert ha, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (geomSeries (a.1.val + 1)) *
            PowerSeries.coeff j (∏ x ∈ s, geomSeries (x.1.val + 1)))]
      simp_rw [coeff_geomSeries, ih]
      set d := a.1.val + 1
      have hd_pos : 0 < d := Nat.succ_pos _
      let equiv : MultisetSum (insert a s) m ≃
          Σ c : { c : ℕ // c * d ≤ m }, MultisetSum s (m - c.1 * d) :=
        { toFun := fun ⟨M, hM, hsum⟩ =>
            let c := M.count a
            let M' := M.filter (· ≠ a)
            have hM_eq : M = Multiset.replicate c a + M' := by
              ext y
              by_cases hy : y = a
              · subst hy; simp [c, M']
              · simp only [M', Multiset.count_add, Multiset.count_replicate, Multiset.count_filter,
                  if_neg (Ne.symm hy), if_pos hy, zero_add]
            have hsum' : c * d + (M'.map fun x => x.1.val + 1).sum = m := by
              conv_rhs => rw [← hsum, hM_eq]
              simp [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
                Multiset.sum_replicate, smul_eq_mul, d]
            ⟨⟨c, Nat.le_of_add_right_le hsum'.le⟩, ⟨M', fun y hy => by
              have hyM := Multiset.mem_of_mem_filter hy
              have hne := (Multiset.mem_filter.mp hy).2
              exact (Finset.mem_insert.mp (hM y hyM)).resolve_left hne,
              Nat.eq_sub_of_add_eq' hsum'⟩⟩
          invFun := fun ⟨⟨c, hc⟩, ⟨M', hM', hsum'⟩⟩ =>
            ⟨Multiset.replicate c a + M', fun y hy => by
              rcases Multiset.mem_add.mp hy with hy1 | hy2
              · rw [Multiset.eq_of_mem_replicate hy1]; exact Finset.mem_insert_self a s
              · exact Finset.mem_insert_of_mem (hM' y hy2),
              by
                simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
                  Multiset.sum_replicate, smul_eq_mul]
                change c * d + (M'.map fun x => x.1.val + 1).sum = m
                rw [hsum', Nat.add_sub_cancel' hc]⟩
          left_inv := fun ⟨M, hM, hsum⟩ => by
            apply Subtype.ext
            ext y
            by_cases hy : y = a
            · subst hy; simp
            · simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter,
                if_neg (Ne.symm hy), if_pos hy, zero_add]
          right_inv := fun ⟨⟨c, hc⟩, ⟨M', hM', hsum'⟩⟩ => by
            have haM' : a ∉ M' := fun h => ha (hM' a h)
            have hc_eq : (Multiset.replicate c a + M').count a = c := by
              simp [Multiset.count_eq_zero.mpr haM']
            have hM'_eq : (Multiset.replicate c a + M').filter (· ≠ a) = M' := by
              ext y
              by_cases hy : y = a
              · subst hy; simp [Multiset.count_eq_zero.mpr haM']
              · simp only [Multiset.filter_add, Multiset.count_add, Multiset.count_filter,
                  Multiset.count_replicate, if_neg (Ne.symm hy), if_pos hy, zero_add]
            have hsub : ∀ {x y : ℕ} (h : x = y) (u : MultisetSum s x) (v : MultisetSum s y),
                u.1 = v.1 → HEq u v := by
              rintro x _ rfl ⟨u, _⟩ ⟨v, _⟩ huv
              exact heq_of_eq (Subtype.ext huv)
            exact Sigma.ext (Subtype.ext hc_eq) (hsub (by dsimp only; rw [hc_eq]) _ _ hM'_eq) }
      have hfin_c : Finite { c : ℕ // c * d ≤ m } :=
        Finite.of_injective (fun c : { c : ℕ // c * d ≤ m } =>
          (⟨c.1, Nat.lt_succ_of_le (le_trans (Nat.le_mul_of_pos_right c.1 hd_pos) c.2)⟩ : Fin (m + 1)))
          (fun c₁ c₂ h => Subtype.ext (congrArg Fin.val h))
      let : Fintype { c : ℕ // c * d ≤ m } := @Fintype.ofFinite _ hfin_c
      have : ∀ c : { c : ℕ // c * d ≤ m }, Finite (MultisetSum s (m - c.1 * d)) := fun c => hfin_ms s _
      have hcard := Nat.card_congr equiv
      rw [Nat.card_sigma] at hcard
      rw [hcard, Nat.cast_sum]
      have hsum_range : (∑ r ∈ Finset.range (m + 1),
          (if d ∣ r then (1 : ℚ) else 0) * (Nat.card (MultisetSum s (m - r)) : ℚ)) =
          ∑ c : { c : ℕ // c * d ≤ m }, (Nat.card (MultisetSum s (m - c.1 * d)) : ℚ) := by
        simp_rw [ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter (p := fun r => d ∣ r)]
        have hsum_eq : ∑ r ∈ (Finset.range (m + 1)).filter (d ∣ ·),
            (Nat.card (MultisetSum s (m - r)) : ℚ) =
            ∑ c ∈ Finset.range (m / d + 1), (Nat.card (MultisetSum s (m - c * d)) : ℚ) := by
          refine Finset.sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter, Finset.mem_range] at hr
            rw [Finset.mem_range, Nat.lt_succ_iff]
            exact Nat.div_le_div_right (Nat.le_of_lt_succ hr.1)
          · intro r₁ hr₁ r₂ hr₂ h
            rw [Finset.mem_filter] at hr₁ hr₂
            rw [← Nat.div_mul_cancel hr₁.2, ← Nat.div_mul_cancel hr₂.2, h]
          · intro c hc
            rw [Finset.mem_range, Nat.lt_succ_iff] at hc
            refine ⟨c * d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),
              dvd_mul_left d c⟩, Nat.mul_div_cancel c hd_pos⟩
            calc c * d ≤ (m / d) * d := Nat.mul_le_mul_right d hc
              _ ≤ m := Nat.div_mul_le_self m d
          · intro r hr
            rw [Finset.mem_filter] at hr
            rw [Nat.div_mul_cancel hr.2]
        rw [hsum_eq, ← Finset.sum_coe_sort (Finset.range (m / d + 1))]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun c => by
          rw [Finset.mem_range, Nat.lt_succ_iff]
          exact ⟨fun h => Nat.le_div_iff_mul_le hd_pos |>.mp h,
                 fun h => Nat.le_div_iff_mul_le hd_pos |>.mpr h⟩) _ _ fun _ => rfl
      exact hsum_range
  have hprod_eq : (∏ j : Fin n,
      (geomSeries (j.val + 1)) ^ (Nat.card (ReducedNecklace k (j.val + 1)))) =
      ∏ x ∈ (Finset.univ : Finset α), geomSeries (x.1.val + 1) := by
    change _ = ∏ x : Σ j : Fin n, ReducedNecklace k (j.val + 1), geomSeries (x.1.val + 1)
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [hprod_eq, hgen Finset.univ n]
  congr 1
  exact Nat.card_congr
    { toFun := fun ⟨M, _, hsum⟩ => ⟨M, hsum⟩
      invFun := fun ⟨M, hsum⟩ => ⟨M, fun x _ => Finset.mem_univ x, hsum⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private lemma main_aux (k n : ℕ) [NeZero k] :
    (n.factorial : ℚ) * (Nat.card (NecklaceMultiset k n) : ℚ) =
      ((k ^ n * ∏ m ∈ Finset.range n, (1 + k * m) : ℕ) : ℚ) := by
  classical
  let α := Σ j : Fin n, ReducedNecklace k (j.val + 1)
  let : ∀ j : Fin n, Fintype (ReducedNecklace k (j.val + 1)) := fun j =>
    @Fintype.ofFinite _ (finite_reducedNecklace k (j.val + 1))
  let F : PowerSeries ℚ := ∏ x ∈ (Finset.univ : Finset α), geomSeries (x.1.val + 1)
  let L : PowerSeries ℚ := ∑ j : Fin n,
    ((Nat.card (ReducedNecklace k (j.val + 1)) * (j.val + 1) : ℕ) : ℚ) •
      (PowerSeries.X ^ j.val * geomSeries (j.val + 1))
  have hderiv_s : ∀ s : Finset α,
      PowerSeries.derivative ℚ (∏ x ∈ s, geomSeries (x.1.val + 1)) =
        (∏ x ∈ s, geomSeries (x.1.val + 1)) *
          ∑ x ∈ s, ((x.1.val + 1 : ℕ) : ℚ) • (PowerSeries.X ^ x.1.val * geomSeries (x.1.val + 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Derivation.map_one_eq_zero]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, ih, derivative_geomSeries (a.1.val + 1) (Nat.succ_pos _),
        Finset.sum_insert ha]
      simp only [Nat.add_sub_cancel, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
      ring
  have hderiv : PowerSeries.derivative ℚ F = F * L := by
    rw [hderiv_s Finset.univ]
    congr 1
    change (∑ x : Σ j : Fin n, ReducedNecklace k (j.val + 1), _) = L
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Nat.cast_mul]
  have hcoeff_L : ∀ m < n, PowerSeries.coeff m L = (k : ℚ) * ((k : ℚ) ^ 2) ^ m := by
    intro m hm
    rw [map_sum]
    have hterm : ∀ j : Fin n,
        PowerSeries.coeff m (((Nat.card (ReducedNecklace k (j.val + 1)) * (j.val + 1) : ℕ) : ℚ) •
          (PowerSeries.X ^ j.val * geomSeries (j.val + 1))) =
          if j.val + 1 ∣ m + 1 then ((Nat.card (ReducedNecklace k (j.val + 1)) * (j.val + 1) : ℕ) : ℚ)
          else 0 := by
      intro j
      rw [map_smul, PowerSeries.coeff_X_pow_mul', coeff_geomSeries, smul_eq_mul]
      by_cases hj : j.val ≤ m
      · simp only [hj, ↓reduceIte]
        have hdvd : (j.val + 1 ∣ m - j.val) ↔ (j.val + 1 ∣ m + 1) := by
          have : m - j.val = (m + 1) - (j.val + 1) := by omega
          rw [this]
          exact ⟨fun ⟨q, hq⟩ => ⟨q + 1, by rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel (by omega)]⟩,
                 fun h => Nat.dvd_sub h dvd_rfl⟩
        split_ifs with h1 h2 <;> simp_all
      · have hndvd : ¬ (j.val + 1 ∣ m + 1) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) (by omega)
        simp [hj, hndvd]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hsum_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val + 1 ∣ m + 1),
        ((Nat.card (ReducedNecklace k (j.val + 1)) * (j.val + 1) : ℕ) : ℚ)) =
        ((∑ e ∈ (m + 1).divisors, e * Nat.card (ReducedNecklace k e) : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_bij (fun j _ => j.val + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Nat.mem_divisors.mpr ⟨hj.2, Nat.succ_ne_zero m⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by omega)
      · intro e he
        have he_dvd := Nat.dvd_of_mem_divisors he
        have he_pos := Nat.pos_of_mem_divisors he
        have he_le : e ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) he_dvd
        refine ⟨⟨e - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rwa [Nat.sub_add_cancel he_pos]⟩, Nat.sub_add_cancel he_pos⟩
      · intro j _
        rw [mul_comm]
    rw [hsum_eq, sum_mul_card_reducedNecklace k (m + 1)]
    have hpow : k ^ (2 * (m + 1) - 1) = k * (k ^ 2) ^ m := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ', pow_mul]
    rw [hpow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hmul_L : ∀ r < n, PowerSeries.coeff r ((1 - (k : ℚ) ^ 2 • PowerSeries.X) * L) =
      if r = 0 then (k : ℚ) else 0 := by
    intro r hr
    rw [sub_mul, one_mul, smul_mul_assoc, map_sub, map_smul, smul_eq_mul]
    by_cases hr0 : r = 0
    · subst hr0
      rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']
      simp [hcoeff_L 0 hr]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']
      simp [hcoeff_L (m + 1) hr, hcoeff_L m (Nat.lt_of_succ_lt hr)]
      ring
  have hrecur : ∀ m < n, ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 1) F =
      (k : ℚ) * (1 + (k : ℚ) * (m : ℚ)) * PowerSeries.coeff m F := by
    intro m hm
    have heq := congrArg (fun z => PowerSeries.coeff m ((1 - (k : ℚ) ^ 2 • PowerSeries.X) * z)) hderiv
    rw [mul_left_comm] at heq
    have hlhs : PowerSeries.coeff m ((1 - (k : ℚ) ^ 2 • PowerSeries.X) * PowerSeries.derivative ℚ F) =
        ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 1) F -
          (k : ℚ) ^ 2 * (m : ℚ) * PowerSeries.coeff m F := by
      rw [sub_mul, one_mul, smul_mul_assoc, map_sub, map_smul, smul_eq_mul,
        PowerSeries.coeff_derivative]
      by_cases hm0 : m = 0
      · subst hm0; rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']; simp
      · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']
        simp only [PowerSeries.coeff_derivative]
        rw [if_pos (Nat.le_add_left 1 p), Nat.succ_eq_add_one, Nat.add_sub_cancel]
        push_cast
        ring
    have hrhs : PowerSeries.coeff m (F * ((1 - (k : ℚ) ^ 2 • PowerSeries.X) * L)) =
        (k : ℚ) * PowerSeries.coeff m F := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j ((1 - (k : ℚ) ^ 2 • PowerSeries.X) * L))]
      have hsum_r : (∑ r ∈ Finset.range (m + 1),
          PowerSeries.coeff r F * PowerSeries.coeff (m - r) ((1 - (k : ℚ) ^ 2 • PowerSeries.X) * L)) =
          ∑ r ∈ Finset.range (m + 1),
          PowerSeries.coeff r F * (if m - r = 0 then (k : ℚ) else 0) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hmr : m - r < n := lt_of_le_of_lt (Nat.sub_le m r) hm
        rw [hmul_L (m - r) hmr]
      rw [hsum_r, Finset.sum_eq_single m]
      · simp [mul_comm]
      · intro r hr hrm
        have hmr0 : m - r ≠ 0 := by
          have := Finset.mem_range.mp hr
          omega
        simp [hmr0]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h0
    rw [hlhs, hrhs] at heq
    linarith
  have hcoeff0 : PowerSeries.coeff 0 F = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
    refine Finset.prod_eq_one fun x _ => ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_geomSeries]
    simp
  have hind : ∀ m ≤ n, ((m.factorial : ℕ) : ℚ) * PowerSeries.coeff m F =
      ((k ^ m * ∏ i ∈ Finset.range m, (1 + k * i) : ℕ) : ℚ) := by
    intro m hm
    induction m with
    | zero => simp [hcoeff0]
    | succ m ih =>
      have hm_lt : m < n := hm
      have ih' := ih (Nat.le_of_lt hm_lt)
      rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
      push_cast
      calc ((m : ℚ) + 1) * (m.factorial : ℚ) * PowerSeries.coeff (m + 1) F
          = (m.factorial : ℚ) * (((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 1) F) := by
              push_cast; ring
        _ = (m.factorial : ℚ) * ((k : ℚ) * (1 + (k : ℚ) * (m : ℚ)) * PowerSeries.coeff m F) := by
            rw [hrecur m hm_lt]
        _ = (k : ℚ) * (1 + (k : ℚ) * (m : ℚ)) * ((m.factorial : ℚ) * PowerSeries.coeff m F) := by ring
        _ = (k : ℚ) * (1 + (k : ℚ) * (m : ℚ)) *
            ((k : ℚ) ^ m * ∏ i ∈ Finset.range m, (1 + (k : ℚ) * (i : ℚ))) := by
            rw [ih']
            push_cast
            rfl
        _ = ((k : ℚ) ^ m * (k : ℚ)) *
            ((∏ i ∈ Finset.range m, (1 + (k : ℚ) * (i : ℚ))) * (1 + (k : ℚ) * (m : ℚ))) := by ring
  have hfinal := hind n le_rfl
  have hprod_eq : F = ∏ j : Fin n,
      (geomSeries (j.val + 1)) ^ (Nat.card (ReducedNecklace k (j.val + 1))) := by
    change ∏ x : Σ j : Fin n, ReducedNecklace k (j.val + 1), geomSeries (x.1.val + 1) = _
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rwa [hprod_eq, coeff_prod_geomSeries_eq_card] at hfinal

end OMA.S_mo_257555_c3.Proof

theorem OMA.solution : type_of% @OMA.S_mo_257555_c3.main := by
  intro k n hk
  refine ⟨OMA.S_mo_257555_c3.Proof.finite_necklaceMultiset k n, ?_⟩
  exact_mod_cast OMA.S_mo_257555_c3.Proof.main_aux k n

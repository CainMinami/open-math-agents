import OMAStatements.S_mo_240470_c2

open MulAction OMA.S_mo_240470_c2

private lemma cube_le_three_pow (k : ℕ) : k ^ 3 ≤ 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k < 3
    · interval_cases k <;> decide
    rw [pow_succ]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
    apply le_trans _ (Nat.mul_le_mul_right 3 ih)
    ring_nf
    gcongr <;> omega

/- 每个轨道只需记录代表元的像。去掉已指定的固定点后，各纤维的大小之和为 n-m。
代表元的选择沿用 mo-240470 中的轨道方法。 -/
private lemma encode_bound {m n : ℕ} (a : Fin m ↪ Fin n) (G : Subgroup (Equiv.Perm (Fin n)))
    (H : Subgroup G) [Fintype H] (fixes : ∀ g : H, ∀ i, g.1.1 (a i) = a i)
    (comm : ∀ g h : H, g * h = h * g) : Fintype.card H ^ 3 ≤ 3 ^ (n-m) := by
  classical
  let D := (Set.range a)ᶜ
  have hD : Fintype.card D = n - m := by
    rw [Fintype.card_compl_set, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Nat.card_range_of_injective a.injective, Nat.card_fin]
  let act (g : H) (x : D) : D := ⟨g • x.val, by
    rintro ⟨i, hi⟩
    exact x.property ⟨i, MulAction.injective g ((fixes g i).trans hi)⟩⟩
  let q (x : D) := Quotient.mk (orbitRel H (Fin n)) x.val
  let I := Set.range q
  let p : D → I := Set.rangeFactorization q
  choose r hr using (show ∀ i : I, ∃ x : D, q x = i.val from fun i => i.property)
  let F (i : I) := {x : D // p x = i}
  let f (g : H) (i : I) : F i := ⟨act g (r i), by
    apply Subtype.ext
    exact (show q (act g (r i)) = q (r i) from Quotient.sound ⟨g, rfl⟩).trans (hr i)⟩
  have inj : Function.Injective f := by
    intro g h e
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hx
      exact (fixes g i).trans (fixes h i).symm
    let y : D := ⟨x, hx⟩
    let i := p y
    have eqr : g • (r i).val = h • (r i).val :=
      congrArg (fun z : F i => z.val.val) (congrFun e i)
    obtain ⟨u, hu⟩ := Quotient.exact (show q y = q (r i) from (hr i).symm)
    change u • (r i).val = x at hu
    change g • x = h • x
    calc
      g • x = (g*u) • (r i).val := by rw [mul_smul,hu]
      _ = u • (g • (r i).val) := by rw [comm g u,mul_smul]
      _ = u • (h • (r i).val) := by rw [eqr]
      _ = (h*u) • (r i).val := by rw [comm h u,mul_smul]
      _ = h • x := by rw [mul_smul,hu]
  have hb := Fintype.card_le_of_injective f inj
  rw [Fintype.card_pi] at hb
  have hs : (∑ i : I, Fintype.card (F i)) = n - m := by
    rw [← Fintype.card_sigma, ← hD]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv p)
  apply le_trans (Nat.pow_le_pow_left hb 3)
  rw [← Finset.prod_pow, ← hs, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => cube_le_three_pow _)

private lemma upper (m n : ℕ) (hmn : m < n) (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : Admissible m G) : Nat.card G ^ 3 ≤ n.descFactorial m ^ 3 * 3 ^ (n - m) := by
  classical
  let a := Fin.castLEEmb hmn.le
  let b : Fin m → Fin n := a
  let H := stabilizer G b
  have fixes (g : H) (i : Fin m) : g.1.1 (a i) = a i := congrFun (mem_stabilizer_iff.mp g.2) i
  have hb := encode_bound a G H fixes (fun g h => Subtype.ext (hG a g.1 h.1 (fixes g) (fixes h)))
  let j (x : orbit G b) : Fin m ↪ Fin n := ⟨x.val, by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp x.property
    rw [← hg]
    exact g.val.injective.comp a.injective⟩
  have hj : Function.Injective j := fun _ _ e => Subtype.ext (congrArg DFunLike.coe e)
  have ho := Fintype.card_le_of_injective j hj
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at ho
  rw [Nat.card_eq_fintype_card, ← card_orbit_mul_card_stabilizer_eq_card_group G b, mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left ho 3) hb

/- 在块指标上作平移，在每个块内独立加上一个偏移量，多余的点保持不动。 -/
private lemma blocks {m n r d : ℕ} [NeZero d] (I S : Type) [Fintype I] [Fintype S]
    [AddGroup S] (shift : S → I → I)
    (hz : ∀ i, shift 0 i = i)
    (ha : ∀ s t i, shift (s + t) i = shift s (shift t i))
    (faith : ∀ s t, (∀ i, shift s i = shift t i) → s = t)
    (force : ∀ s, (0 < m → r = 0 → ∃ i, shift s i = i) → s = 0)
    (size : Fintype.card I * d + r = n) :
    ∃ G : Subgroup (Equiv.Perm (Fin n)), Admissible m G ∧
      Nat.card G = Fintype.card S * d ^ Fintype.card I := by
  classical
  let X := (I × ZMod d) ⊕ Fin r
  let e : X ≃ Fin n := Fintype.equivOfCardEq (by
    simp only [X, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin, size])
  let P := S × (I → ZMod d)
  let T (p : P) : Equiv.Perm X :=
    Equiv.sumCongr
      (show Equiv.Perm (I × ZMod d) from
        { toFun := fun x => (shift p.1 x.1, p.2 x.1 + x.2)
          invFun := fun x => (shift (-p.1) x.1, x.2 - p.2 (shift (-p.1) x.1))
          left_inv := by rintro ⟨i,x⟩; simp [← ha, hz]
          right_inv := by rintro ⟨i,x⟩; simp [← ha, hz] })
      (Equiv.refl _)
  let L (i : I) (x : ZMod d) := e (Sum.inl (i,x))
  let R (j : Fin r) := e (Sum.inr j)
  let f (p : P) := e.permCongr (T p)
  have fl (p : P) (i : I) (x : ZMod d) :
      f p (L i x) = L (shift p.1 i) (p.2 i + x) := by
    change e (T p (e.symm (e _))) = _
    rw [e.symm_apply_apply]
    rfl
  have fr (p : P) (j : Fin r) : f p (R j) = R j := by
    change e (T p (e.symm (e _))) = _
    rw [e.symm_apply_apply]
    rfl
  have extn (g h : Equiv.Perm (Fin n)) (hl : ∀ i x, g (L i x) = h (L i x))
      (hr : ∀ j, g (R j) = h (R j)) : g = h := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨i,y⟩ | j, rfl⟩ := e.surjective x
    · exact hl i y
    · exact hr j
  have inj : Function.Injective f := by
    intro p q hpq
    have he (i : I) : shift p.1 i = shift q.1 i ∧ p.2 i = q.2 i := by
      have h := congrArg (fun g : Equiv.Perm (Fin n) => g (L i 0)) hpq
      change f p (L i 0) = f q (L i 0) at h
      rw [fl, fl, add_zero, add_zero] at h
      exact Prod.mk.inj (Sum.inl.inj (e.injective h))
    exact Prod.ext (faith _ _ (fun i => (he i).1)) (funext fun i => (he i).2)
  let G : Subgroup (Equiv.Perm (Fin n)) :=
    { carrier := Set.range f
      one_mem' := by
        refine ⟨(0, fun _ => 0), extn _ _ ?_ ?_⟩
        · intro i x
          rw [fl]
          simp [hz]
        · exact fr _
      mul_mem' := by
        rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
        refine ⟨(p.1 + q.1, fun i => p.2 (shift q.1 i) + q.2 i), extn _ _ ?_ ?_⟩
        · intro i x
          simp only [Equiv.Perm.mul_apply, fl, ha, add_assoc]
        · intro j
          simp only [Equiv.Perm.mul_apply, fr]
      inv_mem' := by
        rintro _ ⟨p,rfl⟩
        refine ⟨(-p.1, fun i => -p.2 (shift (-p.1) i)), ?_⟩
        apply eq_inv_of_mul_eq_one_left
        apply extn
        · intro i x
          simp [Equiv.Perm.mul_apply, fl, ← ha, hz]
        · intro j
          simp [Equiv.Perm.mul_apply, fr] }
  refine ⟨G, ?_, ?_⟩
  · intro a g h hg hh
    have kill (p : P) (hp : ∀ i, f p (a i) = a i) : p.1 = 0 := by
      apply force
      intro hm hr
      let i : Fin m := ⟨0,hm⟩
      obtain ⟨⟨b,x⟩ | j, hj⟩ := e.surjective (a i)
      · change L b x = a i at hj
        have he := hp i
        rw [← hj, fl] at he
        exact ⟨b, (Prod.mk.inj (Sum.inl.inj (e.injective he))).1⟩
      · exact False.elim (by have := j.isLt; omega)
    apply Subtype.ext
    change g.val * h.val = h.val * g.val
    obtain ⟨p,hp⟩ := (show g.val ∈ Set.range f from g.property)
    obtain ⟨q,hq⟩ := (show h.val ∈ Set.range f from h.property)
    rw [← hp] at hg
    rw [← hq] at hh
    rw [← hp, ← hq]
    apply extn
    · intro i x
      simp only [Equiv.Perm.mul_apply, fl, kill p hg, kill q hh, hz, add_left_comm]
    · intro j
      simp only [Equiv.Perm.mul_apply, fr]
  · change Nat.card (Set.range f) = _
    rw [Nat.card_range_of_injective inj, Nat.card_eq_fintype_card]
    simp [P, ZMod.card]

theorem OMA.solution : type_of% @OMA.S_mo_240470_c2.main := by
  intro m n hmn
  refine ⟨upper m n hmn, ?_, ?_⟩
  · have h := blocks (m := m) (n := n) (r := n % 3) (d := 3)
      (Fin (n / 3)) (ZMod 1) (fun _ i => i)
      (fun _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
      (by rw [Fintype.card_fin]; omega)
    simpa only [ZMod.card, one_mul, Fintype.card_fin] using h
  · intro hm k d hkd
    haveI : NeZero k := ⟨by intro h; rw [h, zero_mul] at hkd; omega⟩
    haveI : NeZero d := ⟨by intro h; rw [h, mul_zero] at hkd; omega⟩
    have h := blocks (m := m) (n := n) (r := 0) (d := d)
      (ZMod k) (ZMod k) (· + ·)
      zero_add add_assoc
      (fun s t he => add_right_cancel (he 0))
      (by
        intro s hs
        obtain ⟨i,hi⟩ := hs hm rfl
        exact add_right_cancel (hi.trans (zero_add i).symm))
      (by rw [ZMod.card, add_zero, hkd])
    simpa only [ZMod.card] using h

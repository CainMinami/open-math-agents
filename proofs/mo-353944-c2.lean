import OMAStatements.S_mo_353944_c2

open Cardinal Set OMA.S_mo_353944_c2

private theorem boundedSeq (v : ℕ → W₁) : ∃ b, ∀ n, v n < b := by
  by_contra! h
  have hc : IsCofinal (range v) := by
    intro b
    obtain ⟨n, hn⟩ := h b
    exact ⟨v n, mem_range_self n, hn⟩
  have he := (Order.cof_le hc).trans mk_range_le
  rw [Ordinal.cof_toType, isRegular_aleph_one.cof_ord, mk_nat] at he
  exact aleph0_lt_aleph_one.not_ge he

private theorem codes (b : W₁) : Nonempty (Iio b ↪ ℕ) := by
  change #(Iio b) ≤ #ℕ
  rw [mk_nat, ← lt_aleph_one_iff]
  simpa [W₁] using mk_Iio_lt b (by simp [W₁])

-- 𝔟 > ℵ₁ 时，每一步都能严格支配此前的所有函数。
private theorem largeBounding
    (h : ∀ u : W₁ → ℕ → ℕ, ∃ g : ℕ → ℕ, ∀ i, {n | g n < u i n}.Finite) :
    ∃ (s : Set W₂) (A : s → Set (ℕ × ℕ)), ℵ₁ < #s ∧
      ∀ a b : s, a < b → (A a \ A b).Finite ∧ (A b \ A a).Infinite := by
  classical
  have step (a : W₂) (v : ∀ b : W₂, b < a → ℕ → ℕ) :
      ∃ g : ℕ → ℕ, ∀ b (hb : b < a), {n | g n ≤ v b hb n}.Finite := by
    have he : #(Iio a) ≤ #W₁ := by
      rw [mk_ord_toType, ← Order.lt_succ_iff, succ_aleph]
      simpa [W₂, show (1 : Ordinal) + 1 = 2 by norm_num] using mk_Iio_lt a (by simp [W₂])
    obtain ⟨e⟩ := he
    let w (b : Iio a) (n : ℕ) := v b.val b.property n + 1
    obtain ⟨g, hg⟩ := h (Function.extend e w (fun _ _ => 0))
    refine ⟨g, fun b hb => ?_⟩
    have ht := hg (e ⟨b, hb⟩)
    rw [e.injective.extend_apply] at ht
    simpa only [w, Nat.lt_succ_iff] using ht
  choose nextFn hnext using step
  let F := wellFounded_lt.fix nextFn
  have strict (a b : W₂) (hab : a < b) : {n | F b n ≤ F a n}.Finite := by
    have eq : F b = nextFn b (fun x _ => F x) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact hnext b _ a hab
  let A (a : W₂) : Set (ℕ × ℕ) := {p | p.2 < F a p.1}
  refine ⟨univ, fun a => A a.val, ?_, ?_⟩
  · rw [mk_univ, mk_ord_toType]
    exact aleph_lt_aleph.mpr (by norm_num)
  intro a b hab
  have bad := strict a.val b.val hab
  constructor
  · refine (bad.biUnion (fun n _ => (finite_Iio (F a.val n)).image (Prod.mk n))).subset ?_
    rintro ⟨n,k⟩ ⟨ha,hb⟩
    change k < F a.val n at ha
    change ¬ k < F b.val n at hb
    exact mem_iUnion₂.mpr ⟨n, (le_of_not_gt hb).trans (le_of_lt ha), k, ha, rfl⟩
  · intro hfin
    apply infinite_univ (α := ℕ)
    refine (bad.union (hfin.image Prod.fst)).subset ?_
    intro n _
    by_cases hn : F b.val n ≤ F a.val n
    · exact Or.inl hn
    · exact Or.inr ⟨(n, F a.val n), ⟨lt_of_not_ge hn, lt_irrefl (F a.val n)⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_353944_c2.main := by
  classical
  intro f hf
  by_cases h : ∀ u : W₁ → ℕ → ℕ, ∃ g : ℕ → ℕ, ∀ i, {n | g n < u i n}.Finite
  · exact largeBounding h
  -- 𝔟 = ℵ₁ 时用无界族截取序数初段的有限部分。

  push Not at h
  obtain ⟨u, hu⟩ := h
  have he : #ℕ ≤ #W₁ := by
    rw [mk_nat, mk_ord_toType]
    exact aleph0_lt_aleph_one.le
  obtain ⟨e⟩ := he
  let v (a : W₂) (n : ℕ) := f a (e n)
  choose b hb using fun a => boundedSeq (v a)
  let c (t : W₁) := Classical.choice (codes t)
  let g (a : W₂) (n : ℕ) := c (b a) ⟨v a n, hb a n⟩
  choose i hi using fun a => hu (g a)
  let color (a : W₂) := (b a, i a)
  have hm : #(W₁ × W₁) = ℵ₁ := by
    rw [mk_prod, mk_ord_toType, lift_id, mul_eq_self aleph0_lt_aleph_one.le]
  have hl : #(W₁ × W₁) < #W₂ := by
    rw [hm, mk_ord_toType]
    exact aleph_lt_aleph.mpr (by norm_num)
  obtain ⟨⟨t, j⟩, hs⟩ := infinite_pigeonhole_card_lt color hl
    (aleph0_lt_aleph_one.le.trans (hm.ge.trans hl.le))
  rw [hm] at hs
  let s := color ⁻¹' {(t, j)}
  have eqs (a : s) : b a.val = t ∧ i a.val = j :=
    Prod.mk.inj (show color a.val = (t, j) from a.property)
  let A (a : s) : Set (ℕ × ℕ) :=
    {p | p.2 < u j p.1 ∧ ∃ x : Iio t, c t x = p.2 ∧ x.val < v a.val p.1}
  refine ⟨s, A, hs, ?_⟩
  intro a d had
  have bad : {n | v d.val n ≤ v a.val n}.Finite :=
    (hf a.val d.val had).preimage e.injective.injOn
  constructor
  · -- 例外坐标只有有限多个，每一行也只有有限多个编码。
    refine (bad.biUnion (fun n _ => (finite_Iio (u j n)).image (Prod.mk n))).subset ?_
    rintro ⟨n, k⟩ ⟨⟨hk, x, hx, hxa⟩, hn⟩
    have hn' : v d.val n ≤ v a.val n := by
      by_contra! hlt
      exact hn ⟨hk, x, hx, hxa.trans hlt⟩
    exact mem_iUnion₂.mpr ⟨n, hn', k, hk, rfl⟩
  · -- 在无穷多个非例外坐标上，较小函数的值本身见证严格性。
    have hit := hi a.val
    rw [(eqs a).2] at hit
    intro hfin
    apply (hit.sdiff bad)
    refine (hfin.image Prod.fst).subset ?_
    rintro n ⟨hn, hgood⟩
    have hv : v a.val n < v d.val n := lt_of_not_ge hgood
    have witness : ∃ x : Iio t, c t x = g a.val n ∧ x.val = v a.val n := by
      rw [← (eqs a).1]
      exact ⟨⟨_, hb a.val n⟩, rfl, rfl⟩
    obtain ⟨x, hx, hval⟩ := witness
    refine ⟨(n, g a.val n), ⟨⟨hn, x, hx, hval.trans_lt hv⟩, ?_⟩, rfl⟩
    rintro ⟨_, y, hy, hya⟩
    have hyx : y = x := (c t).injective (hy.trans hx.symm)
    subst y
    exact (ne_of_lt hya) hval

import OMAStatements.S_oeis_a159769_c2

open OMA.S_oeis_a159769_c2
open PowerSeries

namespace A159769

open BTree

private theorem positive (t : BTree) : 0 < t.leaves := by
  induction t with
  | leaf => decide
  | node l r hl hr => exact Nat.add_pos_left hl _

private instance finiteSlice (n : ℕ) : Finite {t : BTree // t.leaves = n} := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let D := Σ i : Fin n, {t : BTree // t.leaves = i.val} ×
      (Σ j : Fin n, {t : BTree // t.leaves = j.val})
    haveI (i : Fin n) : Finite {t : BTree // t.leaves = i.val} := ih _ i.isLt
    haveI : Finite D := inferInstance
    let f : {t : BTree // t.leaves = n} → Unit ⊕ D
      | ⟨leaf, _⟩ => Sum.inl ()
      | ⟨node l r, h⟩ =>
        Sum.inr ⟨⟨l.leaves, by change l.leaves + r.leaves = n at h; have := positive r; omega⟩,
          ⟨⟨l, rfl⟩, ⟨⟨r.leaves, by change l.leaves + r.leaves = n at h; have := positive l; omega⟩,
          ⟨r, rfl⟩⟩⟩⟩
    refine Finite.of_injective f ?_
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    apply Subtype.ext
    cases x <;> cases y <;> simp_all [f]
    exact congrArg (fun d : D => node d.2.1.val d.2.2.2.val) h |> BTree.node.inj

private def Good (t : BTree) : Prop := ¬ Contains pat t
private def Fork (t : BTree) : Prop := t ≠ leaf
private def Left (t : BTree) : Prop :=
  match t with
  | leaf => False
  | node l _ => Fork l
private def Right (t : BTree) : Prop :=
  match t with
  | leaf => False
  | node _ r => Fork r

private theorem goodNode (l r : BTree) :
    Good (node l r) ↔ Good l ∧ Good r ∧ ¬ (Left l ∧ Right r) := by
  have h : Matches pat (node l r) ↔ Left l ∧ Right r := by
    cases l with
    | leaf => simp [pat, Matches, Left]
    | node ll lr =>
      cases r with
      | leaf => simp [pat, Matches, Right]
      | node rl rr => cases ll <;> cases rr <;> simp [pat, Matches, Left, Right, Fork]
  simp only [Good, Contains, h]
  tauto

private abbrev Slice (P : BTree → Prop) (n : ℕ) :=
  {t : BTree // t.leaves = n ∧ P t}

private instance (P : BTree → Prop) (n : ℕ) : Finite (Slice P n) :=
  Finite.of_injective (fun t => (⟨t.val, t.property.1⟩ : {t : BTree // t.leaves = n}))
    (fun _ _ h => Subtype.ext (congrArg (fun t : {t : BTree // t.leaves = n} => t.val) h))

private noncomputable def series (P : BTree → Prop) : PowerSeries ℚ :=
  PowerSeries.mk fun n => Nat.card (Slice P n)

private theorem split (P Q : BTree → Prop) :
    series P = series (fun t => P t ∧ Q t) + series (fun t => P t ∧ ¬ Q t) := by
  classical
  ext n
  rw [map_add]
  simp only [series, PowerSeries.coeff_mk]
  norm_cast
  let e : Slice P n ≃ Slice (fun t => P t ∧ Q t) n ⊕ Slice (fun t => P t ∧ ¬ Q t) n :=
    { toFun := fun t => if h : Q t.val then
        Sum.inl ⟨t.val, t.property.1, t.property.2, h⟩
      else Sum.inr ⟨t.val, t.property.1, t.property.2, h⟩
      invFun := fun t => t.elim (fun x => ⟨x.val, x.property.1, x.property.2.1⟩)
        (fun x => ⟨x.val, x.property.1, x.property.2.1⟩)
      left_inv := fun t => by by_cases h : Q t.val <;> simp [h]
      right_inv := by
        intro t
        cases t with
        | inl t => simp [t.property.2.2]
        | inr t => simp [t.property.2.2] }
  rw [Nat.card_congr e, Nat.card_sum]

private def Nodes (P Q : BTree → Prop) : BTree → Prop
  | leaf => False
  | node l r => P l ∧ Q r

private theorem nodes (P Q : BTree → Prop) :
    series (Nodes P Q) = series P * series Q := by
  classical
  ext n
  rw [coeff_mul]
  simp only [series, PowerSeries.coeff_mk]
  let D := (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ))
  let e : Slice (Nodes P Q) n ≃ Σ p : D, Slice P p.val.1 × Slice Q p.val.2 :=
    { toFun := fun
        | ⟨leaf, _, h⟩ => False.elim h
        | ⟨node l r, h, hpq⟩ =>
          ⟨⟨(l.leaves, r.leaves), Finset.HasAntidiagonal.mem_antidiagonal.mpr h⟩, ⟨l, rfl, hpq.1⟩, ⟨r, rfl, hpq.2⟩⟩
      invFun := fun ⟨p, l, r⟩ => ⟨node l.val r.val,
        show l.val.leaves + r.val.leaves = n by
          rw [l.property.1, r.property.1]
          exact Finset.HasAntidiagonal.mem_antidiagonal.mp p.property, l.property.2, r.property.2⟩
      left_inv := by
        rintro ⟨t, h, ht⟩
        cases t with
        | leaf => exact False.elim ht
        | node l r => rfl
      right_inv := by
        rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨l, hl, hp⟩, ⟨r, hr, hq⟩⟩
        dsimp at hl hr
        subst i
        subst j
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_prod, Nat.cast_sum, Nat.cast_mul]
  exact Finset.sum_coe_sort D (fun p => (Nat.card (Slice P p.1) : ℚ) * Nat.card (Slice Q p.2))

private theorem leafSeries : series (· = leaf) = X := by
  ext n
  rw [series, coeff_mk, coeff_X]
  by_cases h : n = 1
  · subst n
    letI : Nonempty (Slice (· = leaf) 1) := ⟨⟨leaf, rfl, rfl⟩⟩
    letI : Subsingleton (Slice (· = leaf) 1) :=
      ⟨fun x y => Subtype.ext (x.property.2.trans y.property.2.symm)⟩
    simp [Nat.card_unique]
  · letI : IsEmpty (Slice (· = leaf) n) := ⟨fun t => by
      have ht : t.val = leaf := t.property.2
      exact h (t.property.1.symm.trans (congrArg BTree.leaves ht))⟩
    simp [h]

private theorem Fquad :
    (X - 2) * X * series Good ^ 2 + (2 * X ^ 2 - 2 * X + 1) * series Good
      + (X - 1) * X = 0 := by
  let G := Good
  let N := fun t => G t ∧ Fork t
  let L := fun t => G t ∧ Left t
  let U := fun t => G t ∧ Right t
  let Bad := Nodes L U
  have hleaf : (fun t => G t ∧ t = leaf) = (· = leaf) := by
    funext t
    apply propext
    exact ⟨And.right, fun h => ⟨h ▸ (show Good leaf from by simp [Good, Contains, pat, Matches]), h⟩⟩
  have hN : series G = X + series N := by
    simpa only [hleaf, leafSeries, N, Fork, ne_eq] using split G (· = leaf)
  have decomp (P Q W : BTree → Prop)
      (hw : (fun t => Nodes P Q t ∧ Bad t) = Bad)
      (hg : (fun t => Nodes P Q t ∧ ¬ Bad t) = W) :
      series P * series Q = series L * series U + series W := by
    simpa only [hw, hg, nodes, Bad] using split (Nodes P Q) Bad
  have cut (P Q : BTree → Prop) (hl : ∀ t, L t → P t) (hr : ∀ t, U t → Q t) :
      (fun t => Nodes P Q t ∧ Bad t) = Bad := by
    funext t
    apply propext
    cases t with
    | leaf => simp [Bad, Nodes]
    | node l r => exact ⟨And.right, fun h => ⟨⟨hl l h.1, hr r h.2⟩, h⟩⟩
  have hg (P Q : BTree → Prop) (W : BTree → Prop)
      (h0 : ¬ W leaf) (h1 : ∀ l r, W (node l r) ↔
        (P l ∧ Q r) ∧ ¬ (L l ∧ U r)) :
      (fun t => Nodes P Q t ∧ ¬ Bad t) = W := by
    funext t
    apply propext
    cases t with
    | leaf => simp [Nodes, h0]
    | node l r => exact (h1 l r).symm
  have root (l r : BTree) : Good (node l r) ↔
      (G l ∧ G r) ∧ ¬ (L l ∧ U r) := by
    simp only [G, L, U, goodNode l r]
    tauto
  have hA := decomp G G N (cut G G (fun _ h => h.1) (fun _ h => h.1))
    (hg G G N (by simp [N, Fork]) (by intro l r; simp [N, Fork, G, root]))
  have hL := decomp N G L (cut N G
    (by intro t h; cases t with | leaf => exact h.2.elim | node l r => exact ⟨h.1, by simp [Fork]⟩)
    (fun _ h => h.1))
    (hg N G L (by simp [L, Left]) (by
      intro l r
      change Good (node l r) ∧ Fork l ↔ ((G l ∧ Fork l) ∧ G r) ∧ ¬ (L l ∧ U r)
      rw [root]
      tauto))
  have hU := decomp G N U (cut G N (fun _ h => h.1)
    (by intro t h; cases t with | leaf => exact h.2.elim | node l r => exact ⟨h.1, by simp [Fork]⟩))
    (hg G N U (by simp [U, Right]) (by
      intro l r
      change Good (node l r) ∧ Fork r ↔ (G l ∧ (G r ∧ Fork r)) ∧ ¬ (L l ∧ U r)
      rw [root]
      tauto))
  have hL' : series L = (1 - X) * series G - X := by
    linear_combination hA - hL - (series G + 1) * hN
  have hU' : series U = (1 - X) * series G - X := by
    linear_combination hA - hU - (series G + 1) * hN
  rw [hL', hU'] at hA
  change _ * _ * series G ^ 2 + _ * series G + _ * _ = 0
  linear_combination hN - hA

private lemma sqrtR : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← subst_pow u, pow_two, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
  ring

private lemma sqrtConstant : constantCoeff S = 1 := by
  have c : constantCoeff (R - 1) = 0 := by simp [R]
  have h : HasSubst (R - 1) := .of_constantCoeff_zero' c
  change MvPowerSeries.constantCoeff S = 1
  rw [S, constantCoeff_subst h, finsum_eq_single _ 0]
  · simp
  · intro n hn
    change _ • constantCoeff ((R - 1) ^ n) = _
    simp [c, zero_pow hn]

private noncomputable abbrev F := series Good
private noncomputable abbrev A : PowerSeries ℚ :=
  (2 * X - 5 * X ^ 2 + 6 * X ^ 3 - 2 * X ^ 4 + (-2 * X + X ^ 2) * S)
    * (8 - 8 * X + 2 * X ^ 2)⁻¹

private theorem shifted : A = F * X ^ 2 := by
  let q : PowerSeries ℚ := (X - 2) * X
  let b : PowerSeries ℚ := 2 * X ^ 2 - 2 * X + 1
  let H := 2 * q * F + b
  have hH : H ^ 2 = R := by
    dsimp [H, q, b, R]
    linear_combination 4 * ((X - 2) * X) * Fquad
  have hS : H = S := by
    have h : (H - S) * (H + S) = 0 := by linear_combination hH - sqrtR
    refine sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ?_)
    intro z
    have hz := congrArg constantCoeff z
    norm_num [H, q, b, sqrtConstant, map_ofNat] at hz
  have hi : (8 - 8 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹ *
      (8 - 8 * X + 2 * X ^ 2) = 1 := by
    apply PowerSeries.inv_mul_cancel
    simp [map_ofNat]
  apply mul_right_cancel₀ (b := (8 - 8 * X + 2 * X ^ 2 : PowerSeries ℚ))
  · intro z
    have hz := congrArg constantCoeff z
    norm_num [map_ofNat] at hz
  · rw [show A * (8 - 8 * X + 2 * X ^ 2) =
        2 * X - 5 * X ^ 2 + 6 * X ^ 3 - 2 * X ^ 4 + (-2 * X + X ^ 2) * S by
        dsimp only [A]; rw [mul_assoc, hi, mul_one]]
    dsimp [H, q, b] at hS
    linear_combination -((X - 2) * X) * hS

noncomputable abbrev D := d⁄dX ℚ

private lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

private lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

private theorem recur (n : ℕ) (hn : 5 ≤ n) :
    (2 * (n : ℚ) + 2) * gf n + (-9 * (n : ℚ) + 3) * gf (n - 1)
      + (4 * (n : ℚ) - 2) * gf (n - 2) + (8 * (n : ℚ) - 28) * gf (n - 3)
      + (-4 * (n : ℚ) + 14) * gf (n - 4) = 0 := by
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold gf
  set A := (2 * X - 5 * X ^ 2 + 6 * X ^ 3 - 2 * X ^ 4 + (-2 * X + X ^ 2) * S) * (8 - 8 * X + 2 * X ^ 2)⁻¹ with e
  have q : C 8 * D A * X - C 36 * D A * X ^ 2 + C 16 * D A * X ^ 3 + C 32 * D A * X ^ 4 - C 16 * D A * X ^ 5 - C 8 * A + C 48 * A * X - C 8 * A * X ^ 2 - C 80 * A * X ^ 3 + C 24 * A * X ^ 4 =
      C 16 * X ^ 3 - C 36 * X ^ 4 + C 8 * X ^ 5 + C 8 * X ^ 6 := mul_left_cancel₀ (a := (4 - 4 * X + X ^ 2 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-2 * X + X ^ 2) (A * (8 - 8 * X + 2 * X ^ 2) - (2 * X - 5 * X ^ 2 + 6 * X ^ 3 - 2 * X ^ 4)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [sqrtR, R, d] at h
    simp only [map_ofNat, map_one]
    linear_combination (-1) * h)
  have c := congrArg (coeff (k + 7)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

end A159769

theorem OMA.solution : type_of% @OMA.S_oeis_a159769_c2.main := by
  have ha (n : ℕ) : (a n : ℚ) = gf n := by
    change (a n : ℚ) = coeff (n + 2) A159769.A
    rw [A159769.shifted, coeff_mul_X_pow]
    simp [A159769.series, a]
    rfl
  exact ⟨ha, fun n hn => by simpa only [ha] using A159769.recur n hn⟩

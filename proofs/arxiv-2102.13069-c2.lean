import OMAStatements.S_arxiv_2102_13069_c2

open OMA.S_arxiv_2102_13069_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069_c2.main := by
  classical
  intro m n κ
  let good (r : SignVector n) : Prop :=
    |∑ i : Fin n, sign (r i)| ≤ κ * Real.sqrt n
  have hsign (a b : Bool) : sign (if b then a else !a) = sign a * sign b := by
    cases a <;> cases b <;> norm_num [sign]
  have hinv (a b : Bool) : (if b then (if b then a else !a)
      else !(if b then a else !a)) = a := by
    cases a <;> cases b <;> rfl
  have fixedCount (x : SignVector n)
      (d : DecidablePred (fun G : SignMatrix m n => satisfies κ G x)) :
      (Finset.univ.filter (fun G : SignMatrix m n => satisfies κ G x)).card =
        rowCount n κ ^ m := by
    let T (r : SignVector n) : SignVector n := fun i => if x i then r i else !(r i)
    have hT (r : SignVector n) : T (T r) = r := by
      funext i
      exact hinv (r i) (x i)
    have hgood (G : SignMatrix m n) : satisfies κ G x ↔ ∀ j, good (T (G j)) := by
      simp only [satisfies, good, T, hsign]
    let e : {G : SignMatrix m n // satisfies κ G x} ≃
        (Fin m → {r : SignVector n // good r}) :=
      { toFun := fun G j => ⟨T (G.val j), (hgood G.val).mp G.property j⟩
        invFun := fun f => ⟨fun j => T (f j).val, (hgood _).mpr fun j => by
          rw [hT]
          exact (f j).property⟩
        left_inv := fun G => Subtype.ext (funext fun j => hT (G.val j))
        right_inv := fun f => funext fun j => Subtype.ext (hT (f j).val) }
    calc
      _ = Fintype.card {G : SignMatrix m n // satisfies κ G x} :=
        (Fintype.card_subtype _).symm
      _ = Fintype.card (Fin m → {r : SignVector n // good r}) :=
        Fintype.card_congr e
      _ = rowCount n κ ^ m := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
        rfl
  refine ⟨fixedCount, ?_⟩
  have sumIndicator {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
      (∑ a : α, if p a then (1 : ℝ) else 0) =
        ((Finset.univ.filter p).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ G : SignMatrix m n, ∑ x : SignVector n,
          if satisfies κ G x then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro G _
      exact (sumIndicator (satisfies κ G)).symm
    _ = ∑ x : SignVector n, ∑ G : SignMatrix m n,
          if satisfies κ G x then (1 : ℝ) else 0 := Finset.sum_comm
    _ = ∑ _x : SignVector n, (rowCount n κ : ℝ) ^ m := by
      apply Finset.sum_congr rfl
      intro x _
      rw [sumIndicator, fixedCount, Nat.cast_pow]
    _ = _ := by
      simp [SignVector, Fintype.card_fun, nsmul_eq_mul]

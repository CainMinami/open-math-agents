import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R3_H2_R1

/-!
# Step R3.H2.R1.H1: a Latin-square certificate gives 139 lines

Points (157): the 121 cells of the square, the three vertices of a triangle, and on the side
opposite vertex `d` the eleven points `(d, a)`, one for each value `a` of coordinate `d`
(row, column or symbol).

Lines (139): the 103 certificate lines (the ten cells of `B i` together with the three side
points of the values that `B i` omits), the three sides, and the 33 lines through a vertex
(vertex `d`, side point `(d, a)` and the eleven cells whose coordinate `d` equals `a`).

The three coordinates are handled uniformly: the only property of the Latin square that is
used is that any two coordinates determine the cell.
-/

open Finset in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R3_H2_R1.H1 := by
  intro s B c rows cols hB hmeet
  -- any two coordinates determine the cell
  have hc : ∀ d e, d ≠ e → Function.Injective fun x => (c d x, c e x) := by
    rintro d e h ⟨r, k⟩ ⟨r', k'⟩ h'
    injection h' with h1 h2
    fin_cases d <;> fin_cases e <;> simp_all [c, Prod.ext_iff, (rows _).eq_iff, (cols _).eq_iff]
  let q d e h := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hc d e h))
  -- `m i d` is the value of coordinate `d` omitted by `B i`
  choose m hm using fun i d => card_eq_one.1 (show ((B i).image (c d))ᶜ.card = 1 by
    simp [card_compl, card_image_of_injOn ((hB i).2 d), (hB i).1])
  have hm' i d : (B i).image (c d) = {m i d}ᶜ := by rw [← hm, compl_compl]
  have hS (f : Fin 3 → Fin 11) (T) : (univ.image (fun d => (d, f d)) ∩ T).card =
      (univ.filter fun d => (d, f d) ∈ T).card := by
    rw [← filter_mem_eq_inter, filter_image, card_image_of_injective]
    exact fun _ _ h => congrArg Prod.fst h
  let J (a : Finset (Fin 11 × Fin 11)) (b : Finset (Fin 3)) (c : Finset (Fin 3 × Fin 11)) :=
    a.disjSum (b.disjSum c)
  have hI a b c a' b' c' : (J a b c ∩ J a' b' c').card =
      (a ∩ a').card + ((b ∩ b').card + (c ∩ c').card) := by
    rw [← card_disjSum, ← card_disjSum]; congr 1; ext (_|_|_) <;> simp [J]
  let L : Fin 103 ⊕ (Fin 3 ⊕ (Fin 3 × Fin 11)) → _ := Sum.elim
    (fun i => J (B i) ∅ (univ.image fun d => (d, m i d)))
    (Sum.elim (fun d => J ∅ (univ.erase d) ({d} ×ˢ univ))
      fun p => J (univ.filter (c p.1 · = p.2)) {p.1} {p})
  have h11 d a : (univ.filter (c d · = a)).card = 11 :=
    (card_equiv (q d (d + 1) (by simp)) (t := {a} ×ˢ univ) (by simp [q, eq_comm])).trans (by simp)
  have hcs i d : (L (.inl i) ∩ L (.inr (.inl d))).card = 1 := by
    simp [L, hI, hS, filter_eq', -singleton_product]
  have hcv i d a : (L (.inl i) ∩ L (.inr (.inr (d, a)))).card = 1 := by
    have : ((B i).filter (c d · = a)).card + (if m i d = a then 1 else 0) = 1 := by
      rw [← card_image_of_injOn (((hB i).2 d).mono (filter_subset _ _)),
        ← filter_image (p := (· = a)), filter_eq', hm']
      split_ifs <;> simp_all
    simpa [L, hI, inter_filter, inter_singleton, apply_ite card] using this
  have hsv d e b : (L (.inr (.inl d)) ∩ L (.inr (.inr (e, b)))).card = 1 := by
    by_cases h : e = d <;> simp [L, hI, h, -singleton_product]
  have meet k l (h : k ≠ l) : (L k ∩ L l).card = 1 := by
    rcases k with i | d | ⟨d, a⟩ <;> rcases l with j | e | ⟨e, b⟩
    · simpa [L, hI, hS, hm', eq_comm] using hmeet i j fun h' => h (h' ▸ rfl)
    · exact hcs i e
    · exact hcv i e b
    · rw [inter_comm]; exact hcs j d
    · have : d ≠ e := fun h' => h (h' ▸ rfl)
      simp [L, hI, erase_inter, product_inter_product, this, -singleton_product]
    · exact hsv d e b
    · rw [inter_comm]; exact hcv j d a
    · rw [inter_comm]; exact hsv e d a
    · obtain rfl | h' := eq_or_ne d e
      · have : a ≠ b := fun h' => h (h' ▸ rfl)
        simp only [L, Sum.elim_inr, hI, ← filter_and]
        rw [filter_false_of_mem fun _ _ h => this (h.1.symm.trans h.2)]
        simp [this]
      · have := card_equiv (q d e h') (s := univ.filter (c d · = a) ∩ univ.filter (c e · = b))
          (t := {(a, b)}) (by simp [q, Prod.ext_iff])
        simp [L, hI, h', this]
  refine ⟨fun i => (L ((Fintype.equivFinOfCardEq (by simp)).symm i)).map
    (Fintype.equivFinOfCardEq (by simp)).toEmbedding, fun i => ?_, fun i j h => ?_⟩
  · rw [card_map]
    obtain k | d | p := (Fintype.equivFinOfCardEq _).symm i <;> simp [L, J, h11, (hB _).1]
    rw [← inter_self (image _ _), hS]; simp
  · simpa only [← mem_inter, ← map_inter, ← card_eq_one_iff_existsUnique, card_map] using
      meet _ _ ((Equiv.injective _).ne h)

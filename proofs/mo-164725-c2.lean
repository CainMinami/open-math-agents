import OMAStatements.S_mo_164725_c2

/-! 因子编码部分改编自 open-math-agents 的 proofs/mo-164725.lean。 -/
section
open OMA.S_mo_164725_c2
open Polynomial Finset UniqueFactorizationMonoid

private theorem encode {K : Type} [Field K] (S : Finset (Polynomial K))
    (h : ∀ f ∈ S, f.Monic) :
    ∃ w : Polynomial K → ℕ, Set.InjOn w S ∧
      ∀ a b : Polynomial K, a ≠ 0 → b ≠ 0 → w (a*b) = w a + w b := by
  classical
  let L := S.biUnion fun f => (normalizedFactors f).toFinset
  let B := S.sup (fun f => (normalizedFactors f).card) + 1
  let c (f : Polynomial K) (i : Fin L.card) := (normalizedFactors f).count (L.equivFin.symm i).1
  have bound : ∀ f ∈ S, ∀ i, c f i < B := fun f hf i => Nat.lt_succ_of_le <|
    (Multiset.count_le_card _ _).trans (le_sup (f := fun f => (normalizedFactors f).card) hf)
  refine ⟨fun f => ∑ i, c f i * B ^ (i : ℕ), fun a ha b hb e => ?_, fun a b ha hb => by
    simp [c, normalizedFactors_mul ha hb, add_mul, sum_add_distrib]⟩
  have := finFunctionFinEquiv.injective (a₁ := fun i => ⟨_, bound a ha i⟩)
    (a₂ := fun i => ⟨_, bound b hb i⟩) (Fin.ext e)
  apply eq_of_monic_of_associated (h a ha) (h b hb)
  rw [associated_iff_normalizedFactors_eq_normalizedFactors (h a ha).ne_zero (h b hb).ne_zero]
  ext q
  by_cases hq : q ∈ L
  · simpa [c] using congr_arg Fin.val (congrFun this (L.equivFin ⟨q, hq⟩))
  · rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem] <;>
      exact fun h => hq (mem_biUnion.2 ⟨_, ‹_›, Multiset.mem_toFinset.2 h⟩)

private theorem transfer {α β : Type*} [DecidableEq α] [DecidableEq β] {F : Finset α} {g : α → β}
    {p : α × α → α} {r : β × β → β} (hg : Set.InjOn g F)
    (h : ∀ a ∈ F, ∀ b ∈ F, g (p (a, b)) = r (g a, g b)) :
    (F.image g).offDiag.image r = (F.offDiag.image p).image g := by
  ext
  simp only [mem_image, mem_offDiag, Prod.exists]
  grind [Set.InjOn]

private theorem forward {K : Type} [Field K] (F : Finset (Polynomial K)) (h : ∀ f ∈ F, f.Monic)
    (hs : ∀ f ∈ F, f ^ 2 ∉ products F) :
    ∃ A : Finset ℕ, A.card = F.card ∧ (∀ a ∈ A, a + a ∉ sums A) ∧
      (sums A).card = (products F).card := by
  classical
  obtain ⟨w, hp, hadd⟩ := encode (F ∪ image₂ (· * ·) F F) (forall_mem_union.2
    ⟨h, forall_mem_image₂.2 fun a ha b hb => (h a ha).mul (h b hb)⟩)
  have hi : Set.InjOn w F := hp.mono (coe_subset.2 subset_union_left)
  have hm : Set.InjOn w (image₂ (· * ·) F F) := hp.mono (coe_subset.2 subset_union_right)
  have sub : products F ⊆ image₂ (· * ·) F F := image_subset_iff.2 fun x hx =>
    mem_image₂_of_mem (mem_offDiag.1 hx).1 (mem_offDiag.1 hx).2.1
  have he : sums (F.image w) = (products F).image w :=
    transfer hi fun a ha b hb => hadd a b (h a ha).ne_zero (h b hb).ne_zero
  refine ⟨F.image w, card_image_of_injOn hi, forall_mem_image.2 fun a ha hz => ?_, by
    rw [he]; exact card_image_of_injOn (hm.mono sub)⟩
  rw [he, ← hadd a a (h a ha).ne_zero (h a ha).ne_zero] at hz
  obtain ⟨p, hmem, e⟩ := mem_image.1 hz
  rw [hm (sub hmem) (mem_image₂_of_mem ha ha) e, ← sq] at hmem
  exact hs a ha hmem

private theorem backward (K : Type) [Field K] (A : Finset ℕ)
    (hs : ∀ a ∈ A, a + a ∉ sums A) :
    ∃ F : Finset (Polynomial K), F.card = A.card ∧ (∀ f ∈ F, f.Monic) ∧
      (∀ f ∈ F, f ^ 2 ∉ products F) ∧ (products F).card = (sums A).card := by
  classical
  let g := fun a : ℕ => (X : Polynomial K) ^ a
  have hi : Function.Injective g := fun a b e => by simpa [g] using congrArg natDegree e
  have he : products (A.image g) = (sums A).image g :=
    transfer hi.injOn fun a _ b _ => pow_add X a b
  refine ⟨A.image g, card_image_of_injective _ hi, forall_mem_image.2 fun a _ => monic_X_pow a,
    forall_mem_image.2 fun a ha hz => hs a ha <| hi.mem_finset_image.1 ?_,
    by rw [he, card_image_of_injective _ hi]⟩
  rwa [he, sq, ← show g (a+a) = g a * g a from pow_add X a a] at hz

private theorem lower (A : Finset ℕ) : 2 * A.card - 3 ≤ (sums A).card := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · simp
  have hl := A.min'_mem h
  have hu := A.max'_mem h
  have sub : (A.erase (A.min' h)).image (A.min' h + ·) ∪
      ((A.erase (A.min' h)).erase (A.max' h)).image (· + A.max' h) ⊆ sums A := by
    simp only [union_subset_iff, image_subset_iff, mem_erase, sums, mem_image, Prod.exists, mem_offDiag]
    exact ⟨fun x hx => ⟨_, x, ⟨hl, hx.2, hx.1.symm⟩, rfl⟩,
      fun x hx => ⟨x, _, ⟨hx.2.2, hu, hx.1⟩, rfl⟩⟩
  have := card_le_card sub
  rw [card_union_of_disjoint, card_image_of_injective _ (add_right_injective _),
    card_image_of_injective _ (add_left_injective _)] at this
  · have := card_erase_of_mem hl
    have := pred_card_le_card_erase (s := A.erase (A.min' h)) (a := A.max' h)
    omega
  simp only [disjoint_left, mem_image, mem_erase]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  have := A.le_max' x hx.2
  have := A.min'_lt_of_mem_erase_min' h (mem_erase.2 hy.2)
  omega

private theorem upper (A : Finset ℕ) : (sums A).card ≤ A.card.choose 2 := by
  rw [← Sym2.card_image_offDiag]
  refine le_of_eq_of_le ?_ (card_image_le (f := Sym2.lift ⟨(· + ·), add_comm⟩))
  rw [image_image]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_164725_c2.main := by
  intro K _ n m
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨F, rfl, h, hs, rfl⟩
    exact forward F h hs
  · rintro ⟨A, rfl, hs, rfl⟩
    exact backward K A hs
  · intro F hn h hs
    obtain ⟨A, hc, _, he⟩ := forward F h hs
    rw [← hn, ← hc, ← he]
    exact ⟨lower A, upper A⟩
end

import OMAStatements.S_mo_164725_c2

/-! 因子编码部分改编自 open-math-agents 的 proofs/mo-164725.lean。 -/
open OMA.S_mo_164725_c2
open Polynomial Finset UniqueFactorizationMonoid

private theorem digit_add {α : Type*} (B : ℕ) (L : List α) (f g : α → ℕ) :
    Nat.ofDigits B (L.map fun q => f q + g q) =
      Nat.ofDigits B (L.map f) + Nat.ofDigits B (L.map g) := by
  induction L <;> simp [Nat.ofDigits_cons, *]
  ring

open Classical in
private theorem encode {K : Type} [Field K] (F : Finset (Polynomial K))
    (h : ∀ f ∈ F, f.Monic) :
    ∃ w : Polynomial K → ℕ, Set.InjOn w (F : Set (Polynomial K)) ∧
      Set.InjOn w (↑(image₂ (· * ·) F F) : Set (Polynomial K)) ∧
      ∀ a ∈ F, ∀ b ∈ F, w (a*b) = w a + w b := by
  classical
  let S := F ∪ image₂ (· * ·) F F
  let L := (S.biUnion fun f => (normalizedFactors f).toFinset).toList
  let M := S.sup fun f => (normalizedFactors f).card
  let B := M + 2
  let w (f : Polynomial K) := Nat.ofDigits B (L.map (normalizedFactors f).count)
  have inc {a} (ha : a ∈ F) : a ∈ S := mem_union_left _ ha
  have prod {a b} (ha : a ∈ F) (hb : b ∈ F) : a*b ∈ S :=
    mem_union_right _ (mem_image₂_of_mem ha hb)
  have bound {a} (ha : a ∈ S) : ∀ j ∈ L.map (normalizedFactors a).count, j < B := by
    rintro j hj
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hj
    have hm : (normalizedFactors a).card ≤ M :=
      le_sup (f := fun f => (normalizedFactors f).card) ha
    have := Multiset.count_le_card q (normalizedFactors a)
    dsimp [B]
    omega
  have absent {a q} (ha : a ∈ S) (hq : q ∉ L) : (normalizedFactors a).count q = 0 :=
    Multiset.count_eq_zero_of_notMem fun h => hq (by
      simp only [L, mem_toList, mem_biUnion, Multiset.mem_toFinset]
      exact ⟨a, ha, h⟩)
  have decode {a b} (ha : a ∈ S) (hb : b ∈ S) (hm : a.Monic) (hn : b.Monic)
      (hw : w a = w b) : a = b := by
    have ds := Nat.ofDigits_inj_of_len_eq (by dsimp [B]; omega) (by simp) (bound ha) (bound hb) hw
    apply eq_of_monic_of_associated hm hn
    rw [associated_iff_normalizedFactors_eq_normalizedFactors hm.ne_zero hn.ne_zero]
    refine Multiset.ext.mpr fun q => ?_
    by_cases hq : q ∈ L
    · exact List.map_inj_left.1 ds q hq
    · rw [absent ha hq, absent hb hq]
  have add {a b} (ha : a ∈ F) (hb : b ∈ F) : w (a*b) = w a + w b := by
    dsimp [w]
    rw [normalizedFactors_mul (h a ha).ne_zero (h b hb).ne_zero]
    simp_rw [Multiset.count_add]
    exact digit_add B L _ _
  refine ⟨w, fun a ha b hb => decode (inc ha) (inc hb) (h a ha) (h b hb), ?_,
    fun _ ha _ hb => add ha hb⟩
  intro x hx y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_image₂.mp hx
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_image₂.mp hy
  exact decode (prod ha hb) (prod hc hd) ((h a ha).mul (h b hb)) ((h c hc).mul (h d hd))

private theorem mem_sum' {A : Finset ℕ} {z : ℕ} :
    z ∈ sums A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = z := by
  simp only [sums, mem_image, Prod.exists, mem_offDiag]
  grind

variable {K : Type} [Field K]

private theorem mem_product' {F : Finset (Polynomial K)} {z : Polynomial K} :
    z ∈ products F ↔ ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ a * b = z := by
  classical
  simp only [products, mem_image, Prod.exists, mem_offDiag]
  grind

private theorem forward (F : Finset (Polynomial K)) (h : ∀ f ∈ F, f.Monic)
    (hs : ∀ f ∈ F, f ^ 2 ∉ products F) :
    ∃ A : Finset ℕ, A.card = F.card ∧ (∀ a ∈ A, a + a ∉ sums A) ∧
      (sums A).card = (products F).card := by
  classical
  obtain ⟨w, hi, hp, hadd⟩ := encode F h
  have sub : (↑(products F) : Set (Polynomial K)) ⊆ ↑(image₂ (· * ·) F F) := by
    intro z hz
    obtain ⟨a, ha, b, hb, _, rfl⟩ := mem_product'.mp hz
    exact mem_image₂_of_mem ha hb
  have he : sums (F.image w) = (products F).image w := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, y, hy, hn, rfl⟩ := mem_sum'.mp hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨a*b, mem_product'.mpr ⟨a, ha, b, hb, mt (congrArg w) hn, rfl⟩,
        hadd a ha b hb⟩
    · intro hz
      obtain ⟨p, hp', rfl⟩ := mem_image.mp hz
      obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_product'.mp hp'
      exact mem_sum'.mpr ⟨_, mem_image_of_mem w ha, _, mem_image_of_mem w hb,
        fun e => hn (hi ha hb e), (hadd a ha b hb).symm⟩
  refine ⟨F.image w, card_image_of_injOn hi, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    rw [he, ← hadd a ha a ha]
    intro hz
    obtain ⟨p, hmem, eq⟩ := mem_image.mp hz
    have e : p = a*a := hp (sub hmem) (mem_image₂_of_mem ha ha) eq
    exact hs a ha (by rw [sq, ← e]; exact hmem)
  · rw [he]; exact card_image_of_injOn (hp.mono sub)

private theorem backward (K : Type) [Field K] (A : Finset ℕ)
    (hs : ∀ a ∈ A, a + a ∉ sums A) :
    ∃ F : Finset (Polynomial K), F.card = A.card ∧ (∀ f ∈ F, f.Monic) ∧
      (∀ f ∈ F, f ^ 2 ∉ products F) ∧ (products F).card = (sums A).card := by
  classical
  let g := fun a : ℕ => (X : Polynomial K) ^ a
  have hi : Function.Injective g := by
    intro a b e
    simpa [g] using congrArg Polynomial.natDegree e
  have he : products (A.image g) = (sums A).image g := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, y, hy, hn, rfl⟩ := mem_product'.mp hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨a+b, mem_sum'.mpr ⟨a, ha, b, hb, mt (congrArg g) hn, rfl⟩,
        pow_add X a b⟩
    · intro hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_sum'.mp hp
      exact mem_product'.mpr ⟨_, mem_image_of_mem g ha, _, mem_image_of_mem g hb,
        fun e => hn (hi e), (pow_add X a b).symm⟩
  refine ⟨A.image g, card_image_of_injective _ hi, ?_, ?_, by rw [he, card_image_of_injective _ hi]⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact monic_X_pow a
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    rw [he, sq, show g a * g a = g (a+a) from (pow_add X a a).symm]
    intro hz
    obtain ⟨b, hb, e⟩ := mem_image.mp hz
    exact hs a ha ((hi e) ▸ hb)

private theorem lower (A : Finset ℕ) : 2 * A.card - 3 ≤ (sums A).card := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · simp
  let l := A.min' h
  let u := A.max' h
  have hl : l ∈ A := A.min'_mem h
  have hu : u ∈ A := A.max'_mem h
  let L := (A.erase l).image (fun x => l + x)
  let U := ((A.erase l).erase u).image (fun x => u + x)
  have dis : Disjoint L U := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, e⟩ := mem_image.mp hw
    have hxu : x ≤ u := A.le_max' x (mem_of_mem_erase hx)
    have hly : l < y := A.min'_lt_of_mem_erase_min' h (mem_of_mem_erase hy)
    omega
  have sub : L ∪ U ⊆ sums A := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_sum'.mpr ⟨l, hl, x, mem_of_mem_erase hx, (mem_erase.mp hx).1.symm, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact mem_sum'.mpr ⟨u, hu, y, mem_of_mem_erase (mem_of_mem_erase hy),
        (mem_erase.mp hy).1.symm, rfl⟩
  apply le_trans _ (card_le_card sub)
  rw [card_union_of_disjoint dis]
  have cL : L.card = (A.erase l).card := card_image_of_injective _ (add_right_injective l)
  have cU : U.card = ((A.erase l).erase u).card :=
    card_image_of_injective _ (add_right_injective u)
  rw [cL, cU]
  have hU : ((A.erase l).erase u).card ≥ (A.erase l).card - 1 := by
    by_cases hm : u ∈ A.erase l
    · rw [card_erase_of_mem hm]
    · rw [erase_eq_of_notMem hm]; omega
  have := card_erase_of_mem hl
  omega

private theorem upper (A : Finset ℕ) : (sums A).card ≤ A.card.choose 2 := by
  induction A using Finset.induction_on with
  | empty => simp [sums]
  | @insert x A hx ih =>
    have sub : sums (insert x A) ⊆ sums A ∪ A.image (fun a => x + a) := by
      intro z hz
      obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_sum'.mp hz
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with e | hb
      · exact (hn e.symm).elim
      · exact mem_union_right _ (mem_image_of_mem _ hb)
      · exact mem_union_right _ (mem_image.mpr ⟨a, ha, by rw [e, add_comm]⟩)
      · exact mem_union_left _ (mem_sum'.mpr ⟨a, ha, b, hb, hn, rfl⟩)
    rw [card_insert_of_notMem hx, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ih card_image_le))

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

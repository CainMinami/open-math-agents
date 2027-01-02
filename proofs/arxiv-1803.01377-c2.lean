import OMAStatements.S_arxiv_1803_01377_c2

/-!
# A sequence distinguishing two full transformation semigroups

Hyde, Jonušas, Mitchell and Péresse, arXiv:1803.01377, Question 3.1.
The same four families of positive words work on a set of size (2^aleph0)^+
and fail on the natural numbers. We use the composition convention of Lean.
The words, displayed in mathematical application order, are

    q p q       t d q t       a q p b       c t t d b.

Only a, c and b are common to all indices. On the natural numbers, prescribe
a point-transitive family of permutations, the identity, and two distinct
constants. Cancellation forces the constants to agree.

On the larger set choose the input codes a and c, then disjoint positions
for two readings by b. The first pair of words leaves the two readings
compatible even for arbitrary non-injective and non-surjective targets.
This uses only elementary cardinal arithmetic and choice.
-/

namespace OMA.P_arxiv_1803_01377_c2

open Set Function Cardinal Order
open scoped Cardinal

variable {X : Type}

/-! ## Distinct representatives by recursion in an initial well-order -/

theorem distinct_choices {I : Type} (S : I → Set X)
    (hS : ∀ i, #I ≤ #(S i)) : ∃ m : I → X, Injective m ∧ ∀ i, m i ∈ S i := by
  obtain ⟨lo, wf, ho⟩ := exists_ord_eq_type_lt I
  have step (i : I) (u : ∀ j : I, j < i → X) : ∃ x ∈ S i, ∀ j (h : j < i), x ≠ u j h := by
    by_contra! hn
    have sub : S i ⊆ range (fun j : Iio i ↦ u j.1 j.2) := by
      intro x hx
      obtain ⟨j, hj, e⟩ := hn x hx
      exact ⟨⟨j, hj⟩, e.symm⟩
    exact (mk_Iio_lt i ho).not_ge ((hS i).trans ((mk_le_mk_of_subset sub).trans mk_range_le))
  let F := fun (i : I) (u : ∀ j : I, j < i → X) ↦ (step i u).choose
  let m := wellFounded_lt.fix (C := fun _ : I ↦ X) F
  have eqn (i : I) : m i = F i (fun j _ ↦ m j) := WellFounded.fix_eq _ _ _
  have sep (i j : I) (h : j < i) : m i ≠ m j := by
    rw [eqn i]
    exact (step i (fun j _ ↦ m j)).choose_spec.2 j h
  refine ⟨m, ?_, fun i ↦ (eqn i).symm ▸ (step i (fun j _ ↦ m j)).choose_spec.1⟩
  intro i j h
  exact le_antisymm (le_of_not_gt fun k ↦ sep i j k h) (le_of_not_gt fun k ↦ sep j i k h.symm)

lemma prod_bound {I J : Type} (hx : ℵ₀ ≤ #X) (hi : #I ≤ #X) (hj : #J ≤ #X) :
    #(I × J) ≤ #X := by
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' hi hj).trans_eq (mul_eq_self hx)

lemma sum_bound {I J : Type} (hx : ℵ₀ ≤ #X) (hi : #I ≤ #X) (hj : #J ≤ #X) :
    #(I ⊕ J) ≤ #X := by
  rw [mk_sum, lift_id, lift_id]
  exact (add_le_add hi hj).trans_eq (add_eq_self hx)

lemma allocate {I : Type} (hx : ℵ₀ ≤ #X) (hi : #I ≤ #X)
    (S : I → Set X) (hS : ∀ i, #X ≤ #(S i)) :
    ∃ m : I → X → X, (∀ i, Injective (m i)) ∧
      (∀ i j x y, m i x = m j y → i = j) ∧ ∀ i x, m i x ∈ S i := by
  obtain ⟨v, inj, hv⟩ := distinct_choices (fun i : I × X ↦ S i.1)
    (fun i ↦ (prod_bound hx hi le_rfl).trans (hS i.1))
  exact ⟨fun i x ↦ v (i, x), fun i _ _ e ↦ congrArg Prod.snd (inj e),
    fun i j x y e ↦ congrArg Prod.fst (inj e), fun i x ↦ hv (i, x)⟩

lemma large_inj {s : Set X} (h : #X ≤ #s) :
    ∃ u : X → X, Injective u ∧ ∀ x, u x ∈ s := by
  obtain ⟨u⟩ := (le_def _ _).mp h
  exact ⟨fun x ↦ u x, Subtype.val_injective.comp u.injective, fun x ↦ (u x).property⟩

lemma inj_large {s : Set X} {u : X → X} (hu : Injective u) (mem : ∀ x, u x ∈ s) :
    #X ≤ #s := by
  exact mk_le_of_injective (f := fun x ↦ (⟨u x, mem x⟩ : s))
    (fun _ _ e ↦ hu (congrArg Subtype.val e))

lemma inf_size (hX : #X = succ 𝔠) : ℵ₀ ≤ #X := by
  exact aleph0_le_continuum.trans ((le_succ _).trans_eq hX.symm)

/-! ## Thinning and reserving sets for countably many maps -/

lemma mono_block {I : Type} (hX : #X = succ 𝔠) (t : X → I) (hi : #I ≤ 𝔠) :
    ∃ u : X → X, Injective u ∧ ∃ i, ∀ x, t (u x) = i := by
  have hs : #I < (#X).ord.cof := by
    rw [hX, (isRegular_succ aleph0_le_continuum).cof_ord]
    exact hi.trans_lt (lt_succ _)
  obtain ⟨i, h⟩ := infinite_pigeonhole t (inf_size hX) hs
  obtain ⟨u, hu, hm⟩ := large_inj h.ge
  exact ⟨u, hu, i, hm⟩

lemma avoid {I : Type} (hX : #X = succ 𝔠) (hi : #I ≤ #X) (f : ℕ → X → X)
    (S : I → Set X) (hS : ∀ i, #X ≤ #(S i)) :
    ∃ (u : X → X) (w : I → X → X), Injective u ∧ (∀ i, Injective (w i)) ∧
      (∀ i j x y, w i x = w j y → i = j) ∧ (∀ i x, w i x ∈ S i) ∧
      ∀ n x i y, f n (u x) ≠ w i y := by
  have hc : #(Set ℕ) ≤ #X := mk_set_nat.le.trans ((le_succ _).trans_eq hX.symm)
  obtain ⟨v, hv, sep, mem⟩ := allocate (inf_size hX) (prod_bound (inf_size hX) hi hc)
    (fun z ↦ S z.1) (fun z ↦ hS z.1)
  have free (x : X) : ∃ j : Set ℕ, ∀ n i y, f n x ≠ v (i, j) y := by
    by_contra! hn
    choose m i y e using hn
    have hm : Injective m := by
      intro j j' h
      have hvv : v (i j, j) (y j) = v (i j', j') (y j') := by
        rw [← e, ← e, h]
      exact congrArg Prod.snd (sep _ _ _ _ hvv)
    exact aleph0_lt_continuum.not_ge (mk_set_nat.ge.trans ((mk_le_of_injective hm).trans_eq mk_nat))
  choose t ht using free
  obtain ⟨u, hu, j, hj⟩ := mono_block hX t mk_set_nat.le
  refine ⟨u, fun i ↦ v (i, j), hu, fun i ↦ hv _, ?_, fun i ↦ mem (i, j), ?_⟩
  · exact fun i i' x y e ↦ congrArg Prod.fst (sep _ _ x y e)
  · intro n x i y
    rw [← hj x]
    exact ht (u x) n i y

lemma small_codes (hX : #X = succ 𝔠) (f : X → X) :
    ∃ t : X → Set ℕ, ∀ x y, f x = f y → t x = t y → x = y ∨ #X ≤ #(f ⁻¹' {f x}) := by
  have step (z : X) : ∃ u : (f ⁻¹' {z} : Set X) → Set ℕ, Injective u ∨ #X ≤ #(f ⁻¹' {z}) := by
    rcases lt_or_ge #(f ⁻¹' {z}) #X with h | h
    · obtain ⟨u⟩ := (le_def _ _).mp ((le_of_lt_succ (h.trans_eq hX)).trans_eq mk_set_nat.symm)
      exact ⟨u, Or.inl u.injective⟩
    · exact ⟨fun _ ↦ ∅, Or.inr h⟩
  choose u hu using step
  refine ⟨fun x ↦ u (f x) ⟨x, rfl⟩, ?_⟩
  intro x y e h
  rcases hu (f x) with inj | big
  · left
    have hy : ∀ z : X, ∀ hz : f y = z, u (f y) ⟨y, rfl⟩ = u z ⟨y, hz⟩ := by
      rintro _ rfl
      rfl
    exact congrArg Subtype.val (inj (h.trans (hy (f x) e.symm)))
  · exact Or.inr big

lemma thin (hX : #X = succ 𝔠) (f : ℕ → X → X) :
    ∃ s : X → X, Injective s ∧ ∀ n x y, f n (s x) = f n (s y) →
      s x = s y ∨ #X ≤ #(f n ⁻¹' {f n (s x)}) := by
  choose t ht using fun n ↦ small_codes hX (f n)
  have hs : #(ℕ → Set ℕ) ≤ 𝔠 := by
    rw [mk_arrow, lift_id, lift_id, mk_set_nat, mk_nat, continuum_power_aleph0]
  obtain ⟨s, hi, z, hz⟩ := mono_block hX (fun x n ↦ t n x) hs
  exact ⟨s, hi, fun n x y e ↦ ht n _ _ e (congrFun ((hz x).trans (hz y).symm) n)⟩

/-! ## Extension across two large complements and compatible lifts -/

lemma fill {I : Type} (u v : I → X) (hu : Injective u)
    (h₁ : #X ≤ #((range u)ᶜ : Set X)) (h₂ : #X ≤ #((range v)ᶜ : Set X)) :
    ∃ q : X → X, Surjective q ∧ (∀ i, q (u i) = v i) ∧
      ∀ x y, q x = q y → x = y ∨ ∃ i j, x = u i ∧ y = u j ∧ v i = v j := by
  classical
  obtain ⟨e⟩ := Cardinal.eq.mp (((mk_set_le _).antisymm h₁).trans ((mk_set_le _).antisymm h₂).symm)
  let q : X → X := fun x ↦ if h : x ∈ range u then extend u v id x else (e ⟨x, h⟩).val
  have he (i : I) : q (u i) = v i := by
    dsimp only [q]
    simp only [mem_range_self, ↓reduceDIte, hu.extend_apply]
  have hc (x : X) (h : x ∉ range u) : q x = (e ⟨x, h⟩).val := by
    simp only [q, h, ↓reduceDIte]
  have sub (x : X) (h : x ∉ range u) : q x ∉ range v := (hc x h).symm ▸ (e ⟨x, h⟩).property
  refine ⟨q, ?_, he, ?_⟩
  · intro y
    by_cases h : y ∈ range v
    · obtain ⟨i, rfl⟩ := h
      exact ⟨u i, he i⟩
    · obtain ⟨x, hx⟩ := e.surjective ⟨y, h⟩
      exact ⟨x, (hc x x.property).trans (congrArg Subtype.val hx)⟩
  · intro x y h
    by_cases hx : x ∈ range u
    · obtain ⟨i, rfl⟩ := hx
      by_cases hy : y ∈ range u
      · obtain ⟨j, rfl⟩ := hy
        exact Or.inr ⟨i, j, rfl, rfl, (he i).symm.trans (h.trans (he j))⟩
      · exact (sub y hy ⟨i, (he i).symm.trans h⟩).elim
    · by_cases hy : y ∈ range u
      · obtain ⟨j, rfl⟩ := hy
        exact (sub x hx ⟨j, (h.trans (he j)).symm⟩).elim
      · rw [hc x hx, hc y hy] at h
        exact Or.inl (congrArg Subtype.val (e.injective (Subtype.ext h)))

lemma join_inj {I J : Type} {u : I → X} {v : J → X}
    (hu : Injective u) (hv : Injective v) (hne : ∀ i j, u i ≠ v j) :
    Injective (Sum.elim u v) := by
  rintro (i | i) (j | j) e
  · exact congrArg Sum.inl (hu e)
  · exact (hne i j e).elim
  · exact (hne j i e.symm).elim
  · exact congrArg Sum.inr (hv e)

lemma complement {I J : Type} {u : I → X} {v : J → X} {w : X → X}
    (hw : Injective w) (hu : ∀ i x, u i ≠ w x) (hv : ∀ j x, v j ≠ w x) :
    #X ≤ #((range (Sum.elim u v))ᶜ : Set X) := by
  apply inj_large hw
  rintro x ⟨i | i, e⟩
  · exact hu i x e
  · exact hv i x e

lemma fill_perm {I : Type} (u v : I → X) (hu : Injective u) (hv : Injective v)
    (h₁ : #X ≤ #((range u)ᶜ : Set X)) (h₂ : #X ≤ #((range v)ᶜ : Set X)) :
    ∃ t : X ≃ X, ∀ i, t (u i) = v i := by
  obtain ⟨t, h, e, k⟩ := fill u v hu h₁ h₂
  have hti : Injective t := by
    intro x y he
    rcases k _ _ he with heq | ⟨i, j, rfl, rfl, eqij⟩
    · exact heq
    · exact congrArg u (hv eqij)
  exact ⟨Equiv.ofBijective t ⟨hti, h⟩, e⟩

lemma lift_values (u v f z r : X → X) (hu : Surjective u) (hv : Surjective v)
    (hk : ∀ x y, u x = u y → f x = f y) (hi : Injective (u ∘ z))
    (he : ∀ x, v (r x) = f (z x)) :
    ∃ p : X → X, (∀ x, v (p (u x)) = f x) ∧ ∀ x, p (u (z x)) = r x := by
  let w := surjInv hv ∘ f ∘ surjInv hu
  let p := extend (u ∘ z) r w
  have hp (x : X) : p (u (z x)) = r x := hi.extend_apply r w x
  refine ⟨p, ?_, hp⟩
  intro x
  by_cases h : ∃ y, (u ∘ z) y = u x
  · obtain ⟨y, hy⟩ := h
    change u (z y) = u x at hy
    rw [← hy, hp, he, hk _ _ hy]
  · have e : p (u x) = w (u x) := extend_apply' _ _ _ h
    rw [e]
    exact (rightInverse_surjInv hv _).trans (hk _ _ (rightInverse_surjInv hu _))

/-! ## The second word, according to the size of the range of its target -/

structure Second (g c : X → X) where
  t : X → X
  u : X → X
  onto : Surjective t
  fibers : ∀ x y, t x = t y → g x = g y
  ti : Injective (t ∘ t ∘ c)
  ui : Injective u
  link : ∀ x, t (u x) = g (t (c x))

lemma large_rank (hX : #X = succ 𝔠) (g c b : X → X)
    (hg : #X ≤ #(range g)) (hc : Injective c) (hb : Injective b)
    (sep : ∀ x y, c x ≠ b y) :
    ∃ s : Second g c, ∀ x, s.u x ∈ range c ∪ range b := by
  obtain ⟨v, hv, hm⟩ := large_inj hg
  choose y hy using hm
  have hgy : Injective (g ∘ y) := fun x z e ↦ hv ((hy x).symm.trans (e.trans (hy z)))
  let f : ℕ → X → X := fun n ↦ if n = 0 then y else g ∘ y
  obtain ⟨l, w, hl, hw, hs, _, ha⟩ := avoid hX (mk_nat.le.trans (inf_size hX)) f
    (fun _ ↦ univ) (fun _ ↦ mk_univ.ge)
  let a := y ∘ l
  have hga : Injective (g ∘ a) := hgy.comp hl
  have ya (x i z) : a x ≠ w i z := ha 0 x i z
  have ga (x i z) : g (a x) ≠ w i z := ha 1 x i z
  let D := (range c ∪ range b)ᶜ
  let d : D → X := Subtype.val
  have cd (x) (z : D) : c x ≠ d z := fun e ↦ z.property (Or.inl ⟨x, e⟩)
  have db (z : D) (x) : d z ≠ b x := fun e ↦ z.property (Or.inr ⟨x, e.symm⟩)
  have hd : Injective d := Subtype.val_injective
  have h01 (x z) : w 0 (d x) ≠ w 1 z := fun e ↦ Nat.zero_ne_one (hs _ _ _ _ e)
  obtain ⟨t, ht⟩ := fill_perm (Sum.elim c d) (Sum.elim a (w 0 ∘ d))
    (join_inj hc hd cd) (join_inj hga.of_comp ((hw 0).comp hd) (fun x z ↦ ya x 0 (d z)))
    (complement hb sep db) (complement (hw 1) (fun x z ↦ ya x 1 z) h01)
  have tc (x : X) : t (c x) = a x := ht (Sum.inl x)
  let u := t.symm ∘ g ∘ a
  have tu (x) : t (u x) = g (t (c x)) := (t.apply_symm_apply _).trans (congrArg g (tc x).symm)
  refine ⟨⟨t, u, t.surjective, fun _ _ e ↦ congrArg g (t.injective e),
    t.injective.comp (t.injective.comp hc), t.symm.injective.comp hga, tu⟩, ?_⟩
  intro x
  change u x ∈ range c ∪ range b
  by_contra h
  have e : t (u x) = w 0 (u x) := ht (Sum.inr ⟨u x, h⟩)
  exact ga x 0 (u x) ((t.apply_symm_apply _).symm.trans e)

lemma big_fiber (hX : #X = succ 𝔠) (g c b : X → X) (z : X)
    (hg : ∀ x, g (b x) = z) (hc : Injective c) (hb : Injective b)
    (sep : ∀ x y, c x ≠ b y) :
    ∃ s : Second g c, ∀ x, s.u x ∈ range b := by
  obtain ⟨_, w, _, hw, hs, hm, ha⟩ := avoid hX (mk_nat.le.trans (inf_size hX))
    (fun _ _ ↦ z) (fun _ ↦ range b) (fun _ ↦ (mk_range_eq b hb).ge)
  have cw (x i y) : c x ≠ w i y := by
    obtain ⟨v, e⟩ := hm i y
    exact fun h ↦ sep x v (h.trans e.symm)
  have gw (i y) : g (w i y) = z := by
    obtain ⟨v, e⟩ := hm i y
    exact (congrArg g e.symm).trans (hg v)
  have zw (i y) : z ≠ w i y := ha 0 z i y
  have sepw (i j : ℕ) (h : i ≠ j) (x y) : w i x ≠ w j y := fun e ↦ h (hs _ _ _ _ e)
  let v : X → X := fun _ ↦ z
  obtain ⟨t, onto, he, ker⟩ := fill (Sum.elim c (w 0)) (Sum.elim (w 1) v)
    (join_inj hc (hw 0) (fun x y ↦ cw x 0 y))
    (complement (hw 2) (fun x y ↦ cw x 2 y) (sepw 0 2 (by decide)))
    (complement (hw 2) (sepw 1 2 (by decide)) (fun _ y ↦ zw 2 y))
  have tc (x : X) : t (c x) = w 1 x := he (Sum.inl x)
  have tu (x : X) : t (w 0 x) = z := he (Sum.inr x)
  have coll (x y) (e : t x = t y) : x = y ∨ (x ∈ range (w 0) ∧ y ∈ range (w 0)) := by
    rcases ker x y e with h | ⟨i, j, rfl, rfl, hij⟩
    · exact Or.inl h
    · rcases i with i | i <;> rcases j with j | j
      · exact Or.inl (congrArg c (hw 1 hij))
      · exact (zw 1 i hij.symm).elim
      · exact (zw 1 j hij).elim
      · exact Or.inr ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  refine ⟨⟨t, w 0, onto, ?_, ?_, hw 0, ?_⟩, hm 0⟩
  · intro x y e
    rcases coll _ _ e with h | ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    · exact congrArg g h
    · exact (gw 0 i).trans (gw 0 j).symm
  · intro x y h
    change t (t (c x)) = t (t (c y)) at h
    rw [tc, tc] at h
    rcases coll _ _ h with e | ⟨⟨i, hi⟩, _⟩
    · exact hw 1 e
    · exact (sepw 0 1 Nat.zero_ne_one i x hi).elim
  · intro x
    rw [tc, tu, gw]

lemma reserve (hX : #X = succ 𝔠) (g : X → X) :
    ∃ S : Set X, #X ≤ #S ∧ ∀ c b : X → X, Injective c → Injective b →
      (∀ x y, c x ≠ b y) → (∀ x, b x ∈ S) →
        ∃ s : Second g c, ∀ x, s.u x ∈ range c ∪ range b := by
  rcases le_or_gt #X #(range g) with hg | hg
  · exact ⟨univ, mk_univ.ge, fun c b hc hb sep _ ↦ large_rank hX g c b hg hc hb sep⟩
  · obtain ⟨v, hv, z, hz⟩ := mono_block hX (rangeFactorization g) (le_of_lt_succ (hg.trans_eq hX))
    refine ⟨range v, (mk_range_eq v hv).ge, ?_⟩
    intro c b hc hb sep hm
    have h (x) : g (b x) = z.val := by
      obtain ⟨y, hy⟩ := hm x
      exact (congrArg g hy.symm).trans (congrArg Subtype.val (hz y))
    obtain ⟨s, hs⟩ := big_fiber hX g c b z h hc hb sep
    exact ⟨s, fun x ↦ Or.inr (hs x)⟩

/-! ## Positioning the two readings and assembling the equations -/

lemma positions (hX : #X = succ 𝔠) (f : ℕ → X → X) :
    ∃ m : (ℕ ⊕ ℕ) × X → X, Injective m ∧ ∀ n x y,
      f n (m (.inl 0, x)) = f n (m (.inl 0, y)) →
      f n (m (.inr n, m (.inl 0, x))) = f n (m (.inr n, m (.inl 0, y))) := by
  classical
  obtain ⟨s, hs, ht⟩ := thin hX f
  let L (n : ℕ) (x : X) := f n ⁻¹' {f n x}
  let S : (ℕ ⊕ ℕ) × X → Set X := fun z ↦
    Sum.elim (fun _ ↦ range s) (fun n ↦ if #X ≤ #(L n z.2) then L n z.2 else univ) z.1
  have hx := inf_size hX
  have hn := mk_nat.le.trans hx
  have hI := prod_bound hx (sum_bound hx hn hn) (le_refl (#X))
  have hS (i) : #X ≤ #(S i) := by
    rcases i with ⟨j | j, x⟩
    · exact (mk_range_eq s hs).ge
    · dsimp only [S, Sum.elim_inr]
      split
      · assumption
      · exact mk_univ.ge
  obtain ⟨m, hm, mem⟩ := distinct_choices S (fun i ↦ hI.trans (hS i))
  have keep (n x) (h : #X ≤ #(L n x)) : f n (m (.inr n, x)) = f n x := by
    have e := mem (.inr n, x)
    dsimp only [S, Sum.elim_inr] at e
    simp only [h, ↓reduceIte] at e
    exact e
  refine ⟨m, hm, ?_⟩
  intro n x y e
  have hx' : m (.inl 0, x) ∈ range s := mem (.inl 0, x)
  have hy' : m (.inl 0, y) ∈ range s := mem (.inl 0, y)
  obtain ⟨z, ez⟩ := hx'
  obtain ⟨w, ew⟩ := hy'
  rw [← ez, ← ew] at e ⊢
  rcases ht n z w e with h | h
  · rw [h]
  · have hw : #X ≤ #(L n (s w)) := by
      unfold L
      rw [← e]
      exact h
    exact (keep n _ h).trans (e.trans (keep n _ hw).symm)

lemma assemble_one (a c f g H K r : X → X) (s : Second g c)
    (ha : Injective a) (hi : Injective H) (hj : Injective K)
    (hk : ∀ x y, H x ≠ K y) (hh : ∀ x y, H x ≠ a y) (hj' : ∀ x y, K x ≠ a y)
    (hm : ∀ x y, f (a x) = f (a y) → f (H x) = f (H y))
    (hr : Injective r) (h₁ : ∀ x y, f (a x) ≠ r y)
    (h₂ : ∀ x y, s.u x ≠ r y) (h₃ : ∀ x y, f (a x) ≠ s.u y) :
    ∃ q p d : X → X, (∀ x, q (p (q x)) = f x) ∧
      (∀ x, s.t (q (d (s.t x))) = g x) ∧ (∀ x, p (q (a x)) = H x) ∧
      ∀ x, d (s.t (s.t (c x))) = K x := by
  obtain ⟨q, onto, he, ker⟩ := fill (Sum.elim H K) (Sum.elim (f ∘ a) s.u)
    (join_inj hi hj hk) (complement ha hh hj') (complement hr h₁ h₂)
  have lift (x y) (e : q x = q y) : f x = f y := by
    rcases ker x y e with h | ⟨i, j, rfl, rfl, hij⟩
    · exact congrArg f h
    · rcases i with i | i <;> rcases j with j | j
      · exact hm _ _ hij
      · exact (h₃ i j hij).elim
      · exact (h₃ j i hij.symm).elim
      · exact congrArg (f ∘ K) (s.ui hij)
  have qa : Injective (q ∘ a) := by
    intro x y h
    rcases ker _ _ h with e | ⟨i, j, e, _⟩
    · exact ha e
    · rcases i with i | i
      · exact (hh i x e.symm).elim
      · exact (hj' i x e.symm).elim
  obtain ⟨p, hp, ep⟩ := lift_values q q f a H onto onto lift qa (fun x ↦ he (Sum.inl x))
  have link (x) : s.t (q (K x)) = g (s.t (c x)) :=
    (congrArg s.t (he (Sum.inr x))).trans (s.link x)
  obtain ⟨d, hd, ed⟩ := lift_values s.t (s.t ∘ q) g (s.t ∘ c) K
    s.onto (s.onto.comp onto) s.fibers s.ti link
  exact ⟨q, p, d, hp, hd, ep, ed⟩

lemma reserve_many (hX : #X = succ 𝔠) (F g : ℕ → X → X) :
    ∃ l c r : X → X, Injective l ∧ Injective r ∧ ∀ n,
      ∃ s : Second (g n) c, (∀ x y, F n (l x) ≠ r y) ∧
        (∀ x y, s.u x ≠ r y) ∧ ∀ x y, F n (l x) ≠ s.u y := by
  choose S hS h using fun n ↦ reserve hX (g n)
  obtain ⟨l, w, hl, hw, hs, hm, ha⟩ :=
    avoid hX (mk_nat.le.trans (inf_size hX)) F (fun i ↦ S (i - 2)) (fun i ↦ hS (i - 2))
  refine ⟨l, w 0, w 1, hl, hw 1, ?_⟩
  intro n
  have hsep (x y) : w 0 x ≠ w (n + 2) y := fun e ↦ Nat.zero_ne_add_one _ (hs _ _ _ _ e)
  have hmem (x) : w (n + 2) x ∈ S n := by
    simpa only [Nat.add_sub_cancel] using hm (n + 2) x
  obtain ⟨s, hu⟩ := h n (w 0) (w (n + 2)) (hw 0) (hw _) hsep hmem
  refine ⟨s, fun x y ↦ ha n x 1 y, ?_, ?_⟩
  · intro x y e
    rcases hu x with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact Nat.zero_ne_one (hs _ _ _ _ (hz.trans e))
    · exact Nat.succ_ne_zero _ (Nat.succ.inj (hs _ _ _ _ (hz.trans e)))
  · intro x y e
    rcases hu y with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ha n x 0 z (e.trans hz.symm)
    · exact ha n x _ z (e.trans hz.symm)

theorem arbitrary_targets (hX : #X = succ 𝔠) (f g h k : ℕ → X → X) :
    ∃ a c b : X → X, ∀ n, ∃ q p t d : X → X, (∀ x, q (p (q x)) = f n x) ∧
      (∀ x, t (q (d (t x))) = g n x) ∧ (∀ x, b (p (q (a x))) = h n x) ∧
      ∀ x, b (d (t (t (c x)))) = k n x := by
  obtain ⟨m, hm, hpos⟩ := positions hX f
  let F := fun n x ↦ f n (m (.inl 0, x))
  obtain ⟨l, c, r, hl, hr, hres⟩ := reserve_many hX F g
  let a := fun x ↦ m (.inl 0, l x)
  have ha : Injective a := fun _ _ e ↦ hl (congrArg Prod.snd (hm e))
  let V : (ℕ ⊕ ℕ) × X → X := fun i ↦
    Sum.elim (fun n ↦ k n.pred i.2) (fun n ↦ extend a (h n) id i.2) i.1
  let b := extend m V id
  refine ⟨a, c, b, ?_⟩
  intro n
  obtain ⟨s, h₁, h₂, h₃⟩ := hres n
  let H := fun x ↦ m (.inr n, a x)
  let K := fun x ↦ m (.inl (n + 1), x)
  have hi : Injective H := fun _ _ e ↦ ha (congrArg Prod.snd (hm e))
  have hj : Injective K := fun _ _ e ↦ congrArg Prod.snd (hm e)
  have hk (x y) : H x ≠ K y := by
    intro e
    cases hm e
  have hh (x y) : H x ≠ a y := by
    intro e
    cases hm e
  have hj' (x y) : K x ≠ a y := by
    intro e
    cases hm e
  obtain ⟨q, p, d, hp, hd, ep, ed⟩ := assemble_one a c (f n) (g n) H K r s
    ha hi hj hk hh hj' (fun x y ↦ hpos n (l x) (l y)) hr h₁ h₂ h₃
  refine ⟨q, p, s.t, d, hp, hd, ?_, ?_⟩
  · intro x
    rw [ep]
    exact (hm.extend_apply V id (.inr n, a x)).trans (ha.extend_apply (h n) id x)
  · intro x
    rw [ed]
    exact hm.extend_apply V id (.inl (n + 1), x)

/-! ## A countable obstruction -/

def exchange (n : ℕ) : ℕ ≃ ℕ := Equiv.swap (Nat.unpair n).1 (Nat.unpair n).2

theorem obstruction (a c b : ℕ → ℕ)
    (sol : ∀ n, ∃ q p t d : ℕ → ℕ, (∀ x, q (p (q x)) = exchange n x) ∧
      (∀ x, t (q (d (t x))) = x) ∧ (∀ x, b (p (q (a x))) = 0) ∧
      ∀ x, b (d (t (t (c x)))) = 1) : False := by
  let n := Nat.pair (a 0) (c 0)
  have send : exchange n (a 0) = c 0 := by
    simp only [exchange, n, Nat.unpair_pair, Equiv.swap_apply_left]
  obtain ⟨q, p, t, d, f, g, h, k⟩ := sol n
  have qi : Injective q := by
    intro x y e
    apply (exchange n).injective
    rw [← f x, ← f y, e]
  have ti : Injective t := by
    intro x y e
    exact (g x).symm.trans ((congrArg (fun z ↦ t (q (d z))) e).trans (g y))
  have eq : p (q (a 0)) = d (t (t (c 0))) :=
    qi (((f _).trans send).trans (ti (g (t (c 0)))).symm)
  exact Nat.zero_ne_one ((h 0).symm.trans ((congrArg b eq).trans (k 0)))

/-! ## One sequence in the free semigroup, with the order of composition reversed -/

open FreeSemigroup

abbrev Slot := (ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ)

abbrev Symbol := ℕ ⊕ Slot

def A : Symbol := .inl 0
def C : Symbol := .inl 1
def B : Symbol := .inl 2
def Q (n : ℕ) : Symbol := .inr (.inl (.inl n))
def P (n : ℕ) : Symbol := .inr (.inl (.inr n))
def T (n : ℕ) : Symbol := .inr (.inr (.inl n))
def D (n : ℕ) : Symbol := .inr (.inr (.inr n))

def strings : Slot → FreeSemigroup Symbol
  | .inl (.inl n) => of (Q n) * of (P n) * of (Q n)
  | .inl (.inr n) => of (T n) * of (Q n) * of (D n) * of (T n)
  | .inr (.inl n) => of B * of (P n) * of (Q n) * of A
  | .inr (.inr n) => of B * of (D n) * of (T n) * of (T n) * of C

def words : ℕ → FreeSemigroup Symbol := strings ∘ (Denumerable.eqv Slot).symm

theorem realizes (hX : #X = succ 𝔠) (v : ℕ → Function.End X) :
    ∃ eval : FreeSemigroup Symbol →ₙ* Function.End X, ∀ n, eval (words n) = v n := by
  let val := v ∘ Denumerable.eqv Slot
  obtain ⟨a, c, b, sol⟩ := arbitrary_targets hX
    (fun n ↦ val (.inl (.inl n))) (fun n ↦ val (.inl (.inr n)))
    (fun n ↦ val (.inr (.inl n))) (fun n ↦ val (.inr (.inr n)))
  choose q p t d hq ht hp hd using sol
  let letters : Symbol → Function.End X
    | .inl 0 => a
    | .inl 1 => c
    | .inl (_ + 2) => b
    | .inr (.inl (.inl n)) => q n
    | .inr (.inl (.inr n)) => p n
    | .inr (.inr (.inl n)) => t n
    | .inr (.inr (.inr n)) => d n
  refine ⟨FreeSemigroup.lift letters, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := (Denumerable.eqv Slot).surjective i
  rw [words, comp_apply, Equiv.symm_apply_apply]
  funext x
  rcases j with (n | n) | (n | n) <;> simp only [strings, map_mul, lift_of]
  · exact hq n x
  · exact ht n x
  · exact hp n x
  · exact hd n x

theorem fails : ¬ (∀ v : ℕ → Function.End ℕ,
    ∃ eval : FreeSemigroup Symbol →ₙ* Function.End ℕ, ∀ n, eval (words n) = v n) := by
  let test : Slot → Function.End ℕ
    | .inl (.inl n) => fun x ↦ exchange n x
    | .inl (.inr _) => id
    | .inr (.inl _) => fun _ ↦ 0
    | .inr (.inr _) => fun _ ↦ 1
  intro h
  obtain ⟨m, hm⟩ := h (test ∘ (Denumerable.eqv Slot).symm)
  have e (j : Slot) : m (strings j) = test j := by
    simpa only [words, comp_apply, Equiv.symm_apply_apply] using hm (Denumerable.eqv Slot j)
  apply obstruction (m (of A)) (m (of C)) (m (of B))
  intro n
  refine ⟨m (of (Q n)), m (of (P n)), m (of (T n)), m (of (D n)), ?_, ?_, ?_, ?_⟩
  · have r := e (.inl (.inl n))
    simp only [strings, map_mul] at r
    exact fun x ↦ congrFun r x
  · have r := e (.inl (.inr n))
    simp only [strings, map_mul] at r
    exact fun x ↦ congrFun r x
  · have r := e (.inr (.inl n))
    simp only [strings, map_mul] at r
    exact fun x ↦ congrFun r x
  · have r := e (.inr (.inr n))
    simp only [strings, map_mul] at r
    exact fun x ↦ congrFun r x

end OMA.P_arxiv_1803_01377_c2

open OMA.P_arxiv_1803_01377_c2 Cardinal Order
open scoped Cardinal

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1803_01377_c2.main) := by
  intro h
  let Y := Quotient.out (succ 𝔠 : Cardinal.{0})
  have hY : #Y = succ 𝔠 := mk_out _
  have : Infinite Y := Cardinal.infinite_iff.mpr (inf_size hY)
  exact fails ((h Y ℕ Symbol words).mp (realizes hY))

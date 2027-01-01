import OMAReductions.R_mo_60011_R1

-- Credit: @djinyus
-- Source: https://mathoverflow.net/questions/60011/trees-in-groups-of-exponential-growth
-- The matching and root construction adapt tree_of_nonAmen and tree_of_injective from
-- @cj-55m's parent reduction
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-60011.R1.lean

namespace OMA.R_mo_60011_R1_H2_R3

open OMA.S_mo_60011
open scoped Pointwise

/-- Finite feasibility. The step set and the bound must be fixed before seeing the
test region D. Only weights on D, D * K and {1} enter this finite system.
Zero weights are essential, since doubling on the entire group is excluded. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G], Group.FG G → ExponentialGrowth G → ¬ IsMulTorsion G →
    ¬ (∃ K : Finset G, ∃ c : ℝ, 1 < c ∧ ∀ F : Finset G, c * (F.card : ℝ) ≤ ((F * K).card : ℝ)) →
    (¬ ∃ a b : G, Function.Injective
      (fun l : List Bool => (l.map (fun t => if t then a else b)).prod)) →
    ∃ (K : Finset G) (M : ℕ), ∀ D : Finset G, ∃ w : G → Fin (M + 1),
      0 < (w 1).val ∧ ∀ F : Finset G, F ⊆ D →
        2 * (∑ x ∈ F, (w x).val) ≤ ∑ y ∈ F * K, (w y).val

/-- Compactness of bounded integer weight systems, independent of growth or amenability.
Each constraint involves finitely many coordinates in a product of finite spaces. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (K : Finset G) (M : ℕ),
    (∀ D : Finset G, ∃ w : G → Fin (M + 1),
      0 < (w 1).val ∧ ∀ F : Finset G, F ⊆ D →
        2 * (∑ x ∈ F, (w x).val) ≤ ∑ y ∈ F * K, (w y).val) →
    ∃ w : G → Fin (M + 1), 0 < (w 1).val ∧ ∀ F : Finset G,
      2 * (∑ x ∈ F, (w x).val) ≤ ∑ y ∈ F * K, (w y).val

variable {G : Type} [Group G] [DecidableEq G]

/-- Passing to a power of K compensates for all variation in the positive weights. -/
theorem support_tripling (K : Finset G) (M : ℕ) (w : G → ℕ) (hb : ∀ x, w x ≤ M)
    (hd : ∀ F : Finset G, 2 * (∑ x ∈ F, w x) ≤ ∑ y ∈ F * K, w y) :
    ∃ L : Finset G, ∀ F : Finset G, (∀ x ∈ F, 0 < w x) →
      3 * F.card ≤ ((F * L).filter (fun y => 0 < w y)).card := by
  have iter (n : ℕ) (F : Finset G) :
      2 ^ n * (∑ x ∈ F, w x) ≤ ∑ y ∈ F * K ^ n, w y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, pow_succ, ← mul_assoc F]
      exact (Nat.mul_le_mul_left 2 ih).trans (hd _)
  let n := 3 * M
  refine ⟨K ^ n, fun F hF => ?_⟩
  let T := (F * K ^ n).filter (fun y => 0 < w y)
  by_cases hm : M = 0
  · have he : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := hb x
      have := hF x hx
      omega
    simp [he]
  have low : F.card ≤ ∑ x ∈ F, w x := by
    simpa using (Finset.sum_le_sum (s := F) (f := fun _ => 1) (g := w) hF)
  have heq : ∑ y ∈ F * K ^ n, w y = ∑ y ∈ T, w y := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx h
    exact Nat.eq_zero_of_not_pos fun p => h (Finset.mem_filter.mpr ⟨hx, p⟩)
  have hpow : 3 * M ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hm)
  calc
    3 * F.card * M = 3 * M * F.card := by ring
    _ ≤ 2 ^ n * (∑ x ∈ F, w x) := Nat.mul_le_mul hpow low
    _ ≤ ∑ y ∈ F * K ^ n, w y := iter n F
    _ = ∑ y ∈ T, w y := heq
    _ ≤ ∑ _y ∈ T, M := Finset.sum_le_sum fun y _ => hb y
    _ = T.card * M := by simp

/-- Use a third label at the root, so no child can return there. -/
private theorem grow {A : Type} (a : A) (h : A × Fin 3 → A) (hinj : Function.Injective h) :
    ∃ f : List Bool → A, Function.Injective f ∧
      ∀ b l, f (b :: l) = h (f l, if b then 0 else 1) := by
  refine ⟨fun l => List.rec (motive := fun _ => A) (h (a, 2))
    (fun b _ r => h (r, if b then 0 else 1)) l, ?_, fun _ _ => rfl⟩
  intro l
  induction l with
  | nil =>
    intro l' he
    cases l' with
    | nil => rfl
    | cons b m =>
      have := (Prod.ext_iff.mp (hinj (he : h (a, 2) = h _))).2
      cases b <;> simp at this
  | cons b m ih =>
    intro l' he
    cases l' with
    | nil =>
      have := (Prod.ext_iff.mp (hinj (he : h _ = h (a, 2)))).2
      cases b <;> simp at this
    | cons b' m' =>
      have e := Prod.ext_iff.mp (hinj (he : h _ = h _))
      have em : m = m' := ih e.1
      have eb : b = b' := by
        have := e.2
        cases b <;> cases b' <;> simp_all
      rw [em, eb]

/-- Hall's matching must land inside the support, since it is used recursively. -/
theorem weighted_tree (K : Finset G) (M : ℕ) (w : G → ℕ) (hb : ∀ x, w x ≤ M)
    (h1 : 0 < w 1) (hd : ∀ F : Finset G, 2 * (∑ x ∈ F, w x) ≤ ∑ y ∈ F * K, w y) :
    ∃ L : Finset G, ContainsBinaryTree (L : Set G) := by
  obtain ⟨L, hL⟩ := support_tripling K M w hb hd
  let A := {x : G // 0 < w x}
  let t : A × Fin 3 → Finset G :=
    fun p => (({p.1.val} : Finset G) * L).filter (fun y => 0 < w y)
  have hall : ∀ s : Finset (A × Fin 3), s.card ≤ (s.biUnion t).card := by
    intro s
    let B := s.image Prod.fst
    let F := B.image (fun a : A => a.val)
    have hcard : F.card = B.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hs : s ⊆ B ×ˢ (Finset.univ : Finset (Fin 3)) := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    have hpos : ∀ x ∈ F, 0 < w x := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact a.property
    have hsub : (F * L).filter (fun y => 0 < w y) ⊆ s.biUnion t := by
      intro y hy
      obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, hx, k, hk, rfl⟩ := Finset.mem_mul.mp hmem
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_biUnion.mpr ⟨p, hp', Finset.mem_filter.mpr
        ⟨Finset.mem_mul.mpr ⟨p.1.val, by simp, k, hk, rfl⟩, hp⟩⟩
    calc s.card ≤ (B ×ˢ (Finset.univ : Finset (Fin 3))).card := Finset.card_le_card hs
      _ = 3 * F.card := by simp [Finset.card_product, hcard, mul_comm]
      _ ≤ _ := (hL F hpos).trans (Finset.card_le_card hsub)
  obtain ⟨h, hi, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  let g : A × Fin 3 → A := fun p => ⟨h p, (Finset.mem_filter.mp (hm p)).2⟩
  have gi : Function.Injective g := fun _ _ e => hi (congrArg Subtype.val e)
  obtain ⟨f, fi, hf⟩ := grow (⟨1, h1⟩ : A) g gi
  refine ⟨L, fun l => (f l).val, Subtype.val_injective.comp fi, fun b l => ?_⟩
  dsimp only
  rw [hf]
  obtain ⟨x, hx, k, hk, he⟩ := Finset.mem_mul.mp
    (Finset.mem_filter.mp (hm (f l, if b then 0 else 1))).1
  rw [Finset.mem_singleton] at hx
  subst x
  exact ⟨k, Or.inl hk, he.symm⟩

/-- Conversely even binary weights suffice, by translating the root to the identity
and counting both children of every vertex of the tree in F. -/
theorem tree_weights (S : Finset G) (ht : ContainsBinaryTree (S : Set G)) :
    ∃ (K : Finset G) (w : G → Fin 2), 0 < (w 1).val ∧ ∀ F : Finset G,
      2 * (∑ x ∈ F, (w x).val) ≤ ∑ y ∈ F * K, (w y).val := by
  classical
  obtain ⟨f, hi, he⟩ := ht
  let g : List Bool → G := fun l => (f [])⁻¹ * f l
  have gi : Function.Injective g := fun _ _ h => hi (mul_left_cancel h)
  let r := Function.invFun g
  have hr (x : G) (hx : x ∈ Set.range g) : g (r x) = x :=
    Function.invFun_eq hx
  let K := S ∪ S.image (fun x => x⁻¹)
  have step (b : Bool) (l : List Bool) : ∃ k ∈ K, g (b :: l) = g l * k := by
    obtain ⟨k, hk, ek⟩ := he b l
    refine ⟨k, Finset.mem_union.mpr ?_, by simp only [g, ek, mul_assoc]⟩
    rcases hk with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_image.mpr ⟨k⁻¹, h, inv_inv _⟩)
  let w : G → Fin 2 := fun x => if x ∈ Set.range g then 1 else 0
  have root : (1 : G) ∈ Set.range g := ⟨[], by simp [g]⟩
  have wt (T : Finset G) :
      (∑ x ∈ T, (w x).val) = (T.filter fun x => x ∈ Set.range g).card := by
    simp [w, apply_ite Fin.val, Finset.sum_boole]
  refine ⟨K, w, by simp only [w, if_pos root]; decide, fun F => ?_⟩
  rw [wt, wt]
  let B := F.filter fun x => x ∈ Set.range g
  let D := (Finset.univ : Finset Bool) ×ˢ B
  have dc : 2 * B.card = D.card := by simp [D, Finset.card_product]
  rw [show 2 * (F.filter fun x => x ∈ Set.range g).card = D.card from dc]
  apply Finset.card_le_card_of_injOn (fun p : Bool × G => g (p.1 :: r p.2))
  · intro p hp
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
    obtain ⟨k, hk, ek⟩ := step p.1 (r p.2)
    rw [hr p.2 hx'] at ek
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_mul.mpr ⟨p.2, hx, k, hk, ek.symm⟩, ⟨_, rfl⟩⟩
  · intro p hp q hq h
    obtain ⟨e, e'⟩ := List.cons.inj (gi h)
    have px := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have qx := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
    exact Prod.ext e ((hr p.2 px).symm.trans ((congrArg g e').trans (hr q.2 qx)))

theorem main : H1 → H2 → OMA.R_mo_60011_R1.H2 := by
  intro h1 h2 G _ _ hfg hex ht ha hf
  obtain ⟨K, M, h⟩ := h1 G hfg hex ht ha hf
  obtain ⟨w, hw, hd⟩ := h2 G K M h
  obtain ⟨L, hL⟩ := weighted_tree K M (fun x => (w x).val)
    (fun x => Nat.le_of_lt_succ (w x).isLt) hw hd
  exact OMA.R_mo_60011_R1.of_finite_tree hfg L hL

end OMA.R_mo_60011_R1_H2_R3

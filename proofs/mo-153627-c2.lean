import OMAStatements.S_mo_153627_c2

namespace OMA.S_mo_153627_c2
open Set Pointwise Matrix
open Computability
variable {ι : Type} [DecidableEq ι]

private theorem counts_zero : counts (0 : RegularExpression ι) = ∅ := by
  ext v
  simp [counts]

private theorem counts_one : counts (1 : RegularExpression ι) = {0} := by
  ext v
  simp [counts, eq_comm, Pi.zero_def]

private theorem counts_char (a : ι) :
    counts (.char a) = {(fun i => [a].count i)} := by
  ext v
  change (∃ w : List ι, w = [a] ∧ (fun i => w.count i) = v) ↔ v = _
  simp [eq_comm]

private theorem counts_plus (p q : RegularExpression ι) :
    counts (p + q) = counts p ∪ counts q := by
  ext v
  simp only [counts, RegularExpression.matches'_add, Language.mem_add, mem_ofPred_eq, mem_union]
  grind

private theorem counts_comp (p q : RegularExpression ι) :
    counts (p * q) = counts p + counts q := by
  ext v
  simp only [counts, RegularExpression.matches'_mul, Language.mem_mul, mem_ofPred_eq, mem_add]
  constructor
  · rintro ⟨_, ⟨w, hw, u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, _, ⟨u, hu, rfl⟩, by funext i; simp⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, hw, u, hu, rfl⟩, by funext i; simp⟩

private theorem counts_star (p : RegularExpression ι) :
    counts p.star = (AddSubmonoid.closure (counts p) : Set (ι → ℕ)) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨ws, rfl, hws⟩ := Language.mem_kstar.mp hw
    clear hw
    induction ws with
    | nil => exact (AddSubmonoid.closure (counts p)).zero_mem
    | cons u us ih =>
      have hu := AddSubmonoid.subset_closure (s := counts p)
        (show (fun i => u.count i) ∈ counts p from ⟨u, hws u (by simp), rfl⟩)
      have ht := ih (fun w hw => hws w (by simp [hw]))
      rw [show (fun i => (u :: us).flatten.count i) =
          (fun i => u.count i) + (fun i => us.flatten.count i) by funext i; simp]
      exact (AddSubmonoid.closure (counts p)).add_mem hu ht
  · intro hv
    change v ∈ AddSubmonoid.closure (counts p) at hv
    induction hv using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact ⟨w, Language.mem_kstar.mpr ⟨[w], by simp, by simpa using hw⟩, rfl⟩
    | zero => exact ⟨[], Language.nil_mem_kstar _, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨u, hu, rfl⟩ := hy
      obtain ⟨ws, rfl, hws⟩ := Language.mem_kstar.mp hw
      obtain ⟨us, rfl, hus⟩ := Language.mem_kstar.mp hu
      refine ⟨ws.flatten ++ us.flatten, Language.mem_kstar.mpr ⟨ws ++ us, by simp, ?_⟩,
        by funext i; simp⟩
      intro t ht
      exact (List.mem_append.mp ht).elim (hws t) (hus t)

private theorem counts_semi (r : RegularExpression ι) : IsSemilinearSet (counts r) := by
  induction r with
  | zero => rw [RegularExpression.zero_def, counts_zero]; exact .empty
  | epsilon => rw [RegularExpression.one_def, counts_one]; exact .singleton _
  | char a => rw [counts_char]; exact .singleton _
  | plus p q hp hq => rw [RegularExpression.plus_def, counts_plus]; exact hp.union hq
  | comp p q hp hq => rw [RegularExpression.comp_def, counts_comp]; exact hp.add hq
  | star p hp => rw [counts_star]; exact hp.closure

variable [Fintype ι]

private theorem singleton_counts (v : ι → ℕ) :
    ∃ r : RegularExpression ι, counts r = {v} := by
  have part (s : Finset ι) :
      ∃ r : RegularExpression ι, counts r = {(fun i => if i ∈ s then v i else 0)} := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp [counts_one, Pi.zero_def]⟩
    | @insert a s ha ih =>
      obtain ⟨r, hr⟩ := ih
      have rep (n : ℕ) :
          ∃ p : RegularExpression ι, counts p = {(fun i => if i = a then n else 0)} := by
        induction n with
        | zero => exact ⟨1, by simp [counts_one, Pi.zero_def]⟩
        | succ n ih =>
          obtain ⟨p, hp⟩ := ih
          refine ⟨p * .char a, ?_⟩
          rw [counts_comp, hp, counts_char, singleton_add_singleton]
          congr 1
          funext i
          by_cases e : i = a
          · simp [e]
          · simp [e, Ne.symm e]
      obtain ⟨p, hp⟩ := rep (v a)
      refine ⟨p * r, ?_⟩
      rw [counts_comp, hp, hr, singleton_add_singleton]
      congr 1
      funext i
      by_cases e : i = a
      · simp [e, ha]
      · simp [e]
  simpa using part Finset.univ

private theorem finite_counts {s : Set (ι → ℕ)} (hs : s.Finite) :
    ∃ r : RegularExpression ι, counts r = s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, counts_zero⟩
  | @insert v s _ _ ih =>
    obtain ⟨p, hp⟩ := singleton_counts v
    obtain ⟨q, hq⟩ := ih
    exact ⟨p + q, by rw [counts_plus, hp, hq, singleton_union]⟩

private theorem semi_counts {s : Set (ι → ℕ)} (hs : IsSemilinearSet s) :
    ∃ r : RegularExpression ι, counts r = s := by
  obtain ⟨S, hS, ht, rfl⟩ := hs
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp [counts_zero]⟩
  | @insert t S _ _ ih =>
    obtain ⟨a, b, hb, rfl⟩ := ht t (by simp)
    obtain ⟨p, hp⟩ := singleton_counts a
    obtain ⟨q, hq⟩ := finite_counts hb
    obtain ⟨r, hr⟩ := ih (fun u hu => ht u (by simp [hu]))
    refine ⟨p * q.star + r, ?_⟩
    rw [counts_plus, counts_comp, counts_star, hp, hq, hr, singleton_add, sUnion_insert]
    rfl

private theorem linear_iff {s : Set (ι → ℕ)} : LinearDioph s ↔ IsSemilinearSet s := by
  constructor
  · rintro ⟨S, hS, rfl, ht⟩
    apply IsSemilinearSet.sUnion hS
    intro t h
    obtain ⟨n, ρ, hρ, a, b, A, B, rfl⟩ := ht t h
    exact (Nat.isSemilinearSet_setOfPred_mulVec_eq a b A B).proj
  · rintro ⟨S, hS, ht, rfl⟩
    refine ⟨S, hS, rfl, ?_⟩
    intro t h
    obtain ⟨a, n, A, rfl⟩ := Nat.isLinearSet_iff_exists_matrix.mp (ht t h)
    refine ⟨n, ι, inferInstance, a, 0, fromCols 0 A, fromCols 1 0, ?_⟩
    ext v
    simp only [mem_ofPred_eq, fromCols_mulVec_sumElim, zero_mulVec, one_mulVec, zero_add, add_zero]

open Dioph in
private theorem linear_dioph {s : Set (ι → ℕ)} (hs : IsLinearSet s) : Dioph s := by
  classical
  obtain ⟨a, n, A, rfl⟩ := Nat.isLinearSet_iff_exists_matrix.mp hs
  let T : Set (ι ⊕ Fin n → ℕ) :=
    {w | ∀ i, a i + ∑ j, A i j * w (.inr j) = w (.inl i)}
  have dT : Dioph T := by
    have aux (I : Finset ι) :
        Dioph {w : ι ⊕ Fin n → ℕ | ∀ i ∈ I, a i + ∑ j, A i j * w (.inr j) = w (.inl i)} := by
      induction I using Finset.induction_on with
      | empty => exact (eq_dioph (const_dioph 0) (const_dioph 0)).ext (by simp)
      | @insert i I _ ih =>
        have dp (J : Finset (Fin n)) :
            DiophFn (fun w : ι ⊕ Fin n → ℕ => ∑ j ∈ J, A i j * w (.inr j)) := by
          induction J using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact const_dioph 0
          | @insert j J hj ih =>
            simp only [Finset.sum_insert hj]
            exact add_dioph (mul_dioph (const_dioph _) (proj_dioph _)) ih
        exact ((eq_dioph (add_dioph (const_dioph (a i)) (dp Finset.univ))
          (proj_dioph (.inl i))).inter ih).ext (by simp)
    simpa [T] using aux Finset.univ
  apply (ex_dioph dT).ext
  intro v
  simp [T, funext_iff, Matrix.mulVec, dotProduct]

private theorem semi_dioph {s : Set (ι → ℕ)} (hs : IsSemilinearSet s) : Dioph s := by
  obtain ⟨S, hS, ht, rfl⟩ := hs
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    exact (Dioph.eq_dioph (Dioph.const_dioph 0) (Dioph.const_dioph 1)).ext (by simp [Function.const])
  | @insert t S _ _ ih =>
    rw [sUnion_insert]
    exact (linear_dioph (ht t (by simp))).union (ih fun u hu => ht u (by simp [hu]))

section Search

variable {α : Type} [Primcodable α]

private theorem primCoords {n : ℕ} {g : α → Fin n → ℕ}
    (h : ∀ i, Primrec fun x => g x i) : Primrec g := by
  apply Primrec.fin_curry.mpr
  exact ((Primrec.fin_curry₁ (f := fun i x => g x i)).mpr h).swap

private theorem primSum {δ : Type} (I : Finset δ) (g : δ → α → ℕ)
    (h : ∀ i, Primrec (g i)) : Primrec fun x => ∑ i ∈ I, g i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact Primrec.nat_add.comp (h i) ih

private theorem primAll {δ : Type} [Fintype δ] (P : δ → α → Prop)
    (h : ∀ i, PrimrecPred (P i)) : PrimrecPred fun x => ∀ i, P i x := by
  classical
  have aux (I : Finset δ) : PrimrecPred fun x => ∀ i ∈ I, P i x := by
    induction I using Finset.induction_on with
    | empty => exact (Primrec.eq.comp (.const (0 : ℕ)) (.const 0)).of_eq (by simp)
    | insert i I _ ih => exact ((h i).and ih).of_eq (by simp)
  simpa using aux Finset.univ

private theorem boundedVec (n : ℕ) (b : α → ℕ) (hb : Primrec b)
    (P : (Fin n → ℕ) → α → Prop) (hp : PrimrecRel P) :
    PrimrecPred fun x => ∃ z : Fin n → ℕ, (∀ j, z j ≤ b x) ∧ P z x := by
  induction n generalizing α with
  | zero =>
    refine (hp.comp (.const 0) .id).of_eq fun x => ?_
    exact ⟨fun h => ⟨0, fun j => j.elim0, h⟩, fun ⟨z, _, h⟩ => Subsingleton.elim z 0 ▸ h⟩
  | succ n ih =>
    let Q (z : Fin n → ℕ) (x : ℕ × α) := P (Fin.cons x.1 z) x.2
    have hQ : PrimrecRel Q := by
      apply PrimrecRel.comp hp _ (Primrec.snd.comp Primrec.snd)
      apply primCoords
      intro i
      cases i using Fin.cases with
      | zero => exact Primrec.fst.comp Primrec.snd
      | succ j =>
        simp only [Fin.cons_succ]
        exact Primrec.fin_app.comp .fst (.const j)
    have h : PrimrecRel (fun (t : ℕ) (x : α) =>
        ∃ z : Fin n → ℕ, (∀ j, z j ≤ b x) ∧ P (Fin.cons t z) x) :=
      ih _ (hb.comp .snd) Q hQ
    refine (h.exists_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp hb)) .id).of_eq ?_
    intro x
    simp only [List.mem_range, Nat.lt_succ_iff, id_eq]
    constructor
    · rintro ⟨t, ht, z, hz, hpz⟩
      refine ⟨Fin.cons t z, ?_, hpz⟩
      intro i
      cases i using Fin.cases with
      | zero => exact ht
      | succ j => exact hz j
    · rintro ⟨z, hz, hpz⟩
      exact ⟨z 0, hz 0, Fin.tail z, fun i => hz i.succ, by simpa using hpz⟩

end Search

variable {k m : ℕ} {f : (Fin k → ℕ) → Fin m → ℕ}

private def size (x : Fin k → ℕ) := ∑ i, x i

private theorem size_prim : Primrec (@size k) :=
  primSum Finset.univ (fun i (x : Fin k → ℕ) => x i) (fun i => Primrec.fin_app.comp .id (.const i))

private def fiber (s : Set (Fin k ⊕ Fin m → ℕ)) (j : Fin m) (x : Fin k → ℕ) (y : ℕ) :=
  ∃ v ∈ s, v ∘ Sum.inl = x ∧ v (.inr j) = y

/-- 将系数截断到输入总长度不会改变输入。所有输入分量均为零的列也不能改变输出，
因为同一输入对应唯一输出。 -/
private theorem truncate_input {n : ℕ} (a : Fin k ⊕ Fin m → ℕ)
    (A : Matrix (Fin k ⊕ Fin m) (Fin n) ℕ) (z : Fin n → ℕ) (x : Fin k → ℕ)
    (h : (a + A *ᵥ z) ∘ Sum.inl = x) :
    (a + A *ᵥ (fun l => min (z l) (size x))) ∘ Sum.inl = x := by
  refine Eq.trans ?_ h
  funext i
  simp only [Function.comp_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  by_cases e : A (.inl i) l = 0
  · simp [e]
  have le : z l ≤ size x := calc
    z l ≤ A (.inl i) l * z l := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero e)
    _ ≤ ∑ t, A (.inl i) t * z t := Finset.single_le_sum
      (f := fun t => A (.inl i) t * z t) (fun _ _ => Nat.zero_le _) hl
    _ ≤ x i := by
      rw [← h]
      exact Nat.le_add_left _ _
    _ ≤ size x := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [min_eq_left le]

private theorem fiber_unique {s : Set (Fin k ⊕ Fin m → ℕ)} (hs : s ⊆ graph f)
    {j x y} (h : fiber s j x y) : f x j = y := by
  obtain ⟨v, hv, rfl, rfl⟩ := h
  exact congrFun (show f (v ∘ Sum.inl) = v ∘ Sum.inr from hs hv) j

private theorem linear_fiber {s : Set (Fin k ⊕ Fin m → ℕ)}
    (hs : IsLinearSet s) (hsub : s ⊆ graph f) (j : Fin m) :
    PrimrecRel (fiber s j) ∧
      ∃ C : ℕ, ∀ x y, fiber s j x y → y ≤ C * (1 + size x) := by
  obtain ⟨a, n, A, rfl⟩ := Nat.isLinearSet_iff_exists_matrix.mp hs
  let V (z : Fin n → ℕ) := a + A *ᵥ z
  let P (z : Fin n → ℕ) (p : (Fin k → ℕ) × ℕ) :=
    (∀ i, V z (.inl i) = p.1 i) ∧ V z (.inr j) = p.2
  have spec (x : Fin k → ℕ) (y : ℕ) :
      fiber (range V) j x y ↔ ∃ z, (∀ l, z l ≤ size x) ∧ P z (x, y) := by
    constructor
    · intro h
      have he := fiber_unique hsub h
      obtain ⟨_, ⟨z, rfl⟩, hx, _⟩ := h
      let z' := fun l => min (z l) (size x)
      have hx' : V z' ∘ Sum.inl = x := truncate_input a A z x hx
      have hy' := fiber_unique (s := range V) hsub (j := j)
        (y := V z' (.inr j)) ⟨V z', ⟨z', rfl⟩, hx', rfl⟩
      exact ⟨z', fun _ => min_le_right _ _, fun i => congrFun hx' i, hy'.symm.trans he⟩
    · rintro ⟨z, _, hx, hy⟩
      exact ⟨V z, ⟨z, rfl⟩, funext hx, hy⟩
  constructor
  · have pv (i : Fin k ⊕ Fin m) : Primrec fun z => V z i :=
      Primrec.nat_add.comp (.const (a i))
        (primSum Finset.univ (fun l (z : Fin n → ℕ) => A i l * z l)
          fun l => Primrec.nat_mul.comp (.const _) (Primrec.fin_app.comp .id (.const l)))
    have pp : PrimrecRel P := by
      apply PrimrecPred.and
      · exact primAll (fun i (t : (Fin n → ℕ) × (Fin k → ℕ) × ℕ) => V t.1 (.inl i) = t.2.1 i)
          fun i => Primrec.eq.comp ((pv _).comp .fst)
            (Primrec.fin_app.comp (Primrec.fst.comp .snd) (.const i))
      · exact Primrec.eq.comp ((pv _).comp .fst) (Primrec.snd.comp .snd)
    exact (boundedVec n _ (size_prim.comp .fst) P pp).of_eq fun p => (spec p.1 p.2).symm
  · refine ⟨a (.inr j) + ∑ l, A (.inr j) l, ?_⟩
    intro x y h
    obtain ⟨z, hz, _, hy⟩ := (spec x y).mp h
    change V z (.inr j) = y at hy
    rw [← hy]
    change a (.inr j) + ∑ l, A (.inr j) l * z l ≤ _
    rw [add_mul, Finset.sum_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
      (Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ ((hz l).trans (Nat.le_add_left _ _)))


private theorem semi_fiber {s : Set (Fin k ⊕ Fin m → ℕ)}
    (hs : IsSemilinearSet s) (hsub : s ⊆ graph f) (j : Fin m) :
    PrimrecRel (fiber s j) ∧
      ∃ C : ℕ, ∀ x y, fiber s j x y → y ≤ C * (1 + size x) := by
  obtain ⟨S, hS, ht, rfl⟩ := hs
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    refine ⟨?_, 0, by simp [fiber]⟩
    exact (Primrec.eq.comp (.const (0 : ℕ)) (.const 1)).of_eq (by simp [fiber])
  | @insert t S _ _ ih =>
    rw [sUnion_insert] at hsub ⊢
    obtain ⟨p, C, hc⟩ := linear_fiber (ht t (by simp)) (subset_union_left.trans hsub) j
    obtain ⟨q, D, hd⟩ := ih (fun u hu => ht u (by simp [hu])) (subset_union_right.trans hsub)
    have spec (x y) : fiber (t ∪ ⋃₀ S) j x y ↔ fiber t j x y ∨ fiber (⋃₀ S) j x y := by
      simp only [fiber, mem_union]
      grind
    refine ⟨(PrimrecPred.or p q).of_eq fun v => (spec v.1 v.2).symm, max C D, ?_⟩
    intro x y h
    rcases (spec x y).mp h with h | h
    · exact (hc x y h).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact (hd x y h).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

private theorem semi_function (hs : IsSemilinearSet (graph f)) :
    Primrec f ∧ ∃ C : ℕ, ∀ x j, f x j ≤ C * (1 + size x) := by
  have spec (j : Fin m) (x : Fin k → ℕ) (y : ℕ) :
      fiber (graph f) j x y ↔ f x j = y :=
    ⟨fiber_unique (Subset.refl _), fun h => ⟨Sum.elim x (f x), rfl, rfl, h⟩⟩
  have aux (j : Fin m) :
      Primrec (fun x => f x j) ∧ ∃ C : ℕ, ∀ x, f x j ≤ C * (1 + size x) := by
    obtain ⟨hp, C, hc⟩ := semi_fiber hs (Subset.refl _) j
    have hb (x) := hc x _ ((spec j x _).mpr rfl)
    exact ⟨Primrec.of_graph ⟨_, Primrec.nat_mul.comp (.const C)
      (Primrec.nat_add.comp (.const 1) size_prim), hb⟩ (hp.of_eq (spec j)), C, hb⟩
  choose c hc using fun j => (aux j).2
  exact ⟨primCoords fun i => (aux i).1, ∑ j, c j, fun x j =>
    (hc j x).trans (Nat.mul_le_mul_right _ (Finset.single_le_sum (f := c)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))⟩

end OMA.S_mo_153627_c2

open OMA.S_mo_153627_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_153627_c2.main := by
  intro k m f
  have h : UnaryRational f ↔ IsSemilinearSet (graph f) := by
    constructor
    · rintro ⟨r, hr⟩
      rw [← hr]
      exact counts_semi r
    · exact semi_counts
  refine ⟨h.trans linear_iff.symm,
    h.trans FirstOrder.Language.presburger.definable_iff_isSemilinearSet.symm, ?_⟩
  intro hr
  exact ⟨semi_dioph (h.mp hr), semi_function (h.mp hr)⟩

import OMAStatements.S_mo_336379_c2

namespace BNInference
open Finset OMA.S_mo_336379_c2
noncomputable section

variable {V : Type} [DecidableEq V] {X : V → Type} [∀ i, Fintype (X i)]

/- 在互不相交的坐标集上选取状态，等价于在并集上作一次选择。 -/
private def splitStates (X : V → Type) {s t : Finset V} (h : Disjoint s t) :
    ((i : ↥(s ∪ t : Finset V)) → X i) ≃
      ((i : ↥s) → X i) × ((i : ↥t) → X i) where
  toFun a := (fun i => a ⟨i, mem_union.mpr (.inl i.property)⟩,
              fun i => a ⟨i, mem_union.mpr (.inr i.property)⟩)
  invFun p i := if hi : i.val ∈ s then p.1 ⟨i, hi⟩
    else p.2 ⟨i, (mem_union.mp i.property).resolve_left hi⟩
  left_inv a := by
    funext i
    by_cases hi : i.val ∈ s <;> simp [hi]
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      have hi : i.val ∉ s := fun hs => disjoint_left.mp h hs i.property
      simp [hi]

private lemma sum_union_eq {s t : Finset V} (h : Disjoint s t)
    (f : State X → ℝ) (x : State X) :
    sumOut (s ∪ t) f x = sumOut s (sumOut t f) x := by
  unfold sumOut
  let g := fun p : ((i : ↥s) → X i) × ((i : ↥t) → X i) =>
    f (patch t p.2 (patch s p.1 x))
  refine (Fintype.sum_equiv (splitStates X h) _ g ?_).trans (Fintype.sum_prod_type g)
  intro a
  apply congrArg f
  funext i
  by_cases ht : i ∈ t
  · simp [patch, ht, splitStates]
  · by_cases hs : i ∈ s <;> simp [patch, ht, hs, splitStates]

private lemma sum_single (i : V) (f : State X → ℝ) (x : State X) :
    sumOut {i} f x = ∑ a : X i, f (Function.update x i a) := by
  let e : ((j : ↥({i} : Finset V)) → X j) ≃ X i :=
    { toFun := fun a => a ⟨i, by simp⟩
      invFun := fun a j => Function.update x i a j
      left_inv := by
        intro a
        funext ⟨j, hj⟩
        obtain rfl := mem_singleton.mp hj
        simp
      right_inv := fun a => by simp }
  apply Fintype.sum_equiv e
  intro a
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j
    simp [patch, e]
  · simp [patch, hj]

private lemma sum_all [Fintype V] (f : State X → ℝ) (x : State X) :
    sumOut univ f x = ∑ a, f a := by
  let e : ((j : ↥(univ : Finset V)) → X j) ≃ State X :=
    { toFun := fun a j => a ⟨j, mem_univ _⟩
      invFun := fun a j => a j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Fintype.sum_equiv e
  intro a
  apply congrArg f
  funext i
  simp [patch, e]

private lemma sum_empty_eq (f : State X → ℝ) (x : State X) : sumOut ∅ f x = f x := by
  unfold sumOut
  rw [Fintype.sum_unique]
  apply congrArg f
  funext i
  simp [patch]

private lemma sum_mul_right {s t : Finset V} {g : State X → ℝ} (hg : depends t g)
    (h : Disjoint s t) (f : State X → ℝ) (x : State X) :
    sumOut s (fun y => f y * g y) x = sumOut s f x * g x := by
  unfold sumOut
  rw [Finset.sum_mul]
  apply Fintype.sum_congr
  intro a
  dsimp only
  rw [hg (patch s a x) x (by
    intro i hi
    have hn : i ∉ s := fun hs => disjoint_left.mp h hs hi
    simp [patch, hn])]

private lemma sum_dep {s : Finset V} {f : State X → ℝ} (hf : depends s f) (t : Finset V) :
    depends (s \ t) (sumOut t f) := by
  intro x y hxy
  apply Fintype.sum_congr
  intro a
  apply hf
  intro i hi
  by_cases ht : i ∈ t
  · simp [patch, ht]
  · simpa [patch, ht] using hxy i (mem_sdiff.mpr ⟨hi, ht⟩)

variable (B : Network V X) (e : Obs X)

private def weight (s : Finset V) (x : State X) : ℝ := ∏ j ∈ s, factor B e j x

private lemma mem_scope {s : Finset V} {i : V} :
    i ∈ scope B s ↔ ∃ j ∈ s, i = j ∨ i ∈ B.pa j := by
  simp [scope]

private lemma self_scope {s : Finset V} {i : V} (hi : i ∈ s) : i ∈ scope B s :=
  (mem_scope B).mpr ⟨i, hi, Or.inl rfl⟩

private lemma weight_dep (s : Finset V) : depends (scope B s) (weight B e s) := by
  intro x y h
  apply prod_congr rfl
  intro j hj
  have hp : (fun i : ↥(B.pa j) => x i) = (fun i : ↥(B.pa j) => y i) := by
    funext i
    exact h i ((mem_scope B).mpr ⟨j, hj, Or.inr i.property⟩)
  unfold factor
  rw [hp, h j (self_scope B hj)]

private lemma scope_mono {s t : Finset V} (h : s ⊆ t) : scope B s ⊆ scope B t := by
  intro i hi
  obtain ⟨j, hj, h'⟩ := (mem_scope B).mp hi
  exact (mem_scope B).mpr ⟨j, h hj, h'⟩

variable [Fintype V]

private lemma inner_sub (s : Finset V) : interior B s ⊆ s := by
  intro i hi
  by_contra hn
  exact (mem_compl.mp hi) (self_scope B (mem_compl.mpr hn))

private lemma inner_mono {s t : Finset V} (h : s ⊆ t) : interior B s ⊆ interior B t :=
  compl_le_compl (scope_mono B (compl_le_compl h))

private lemma avoid {s t : Finset V} (h : Disjoint s t) :
    Disjoint (interior B s) (scope B t) := by
  apply disjoint_left.mpr
  intro i hi ht
  have sub : t ⊆ sᶜ := fun _ hj => mem_compl.mpr (fun hs => disjoint_left.mp h hs hj)
  exact mem_compl.mp hi (scope_mono B sub ht)

private lemma sep_eq (s : Finset V) :
    scope B s \ interior B s = boundary B s := by
  ext i
  simp [OMA.S_mo_336379_c2.interior, boundary]

omit [Fintype V] in
private lemma weight_join {s t : Finset V} (h : Disjoint s t) :
    weight B e (s ∪ t) = fun x => weight B e s x * weight B e t x := by
  funext x
  exact prod_union h

/- 两组私有变量可分别消去，因为它们不出现在对侧因子中。 -/
private lemma separate {s t : Finset V} (h : Disjoint s t) (x : State X) :
    sumOut (interior B s ∪ interior B t) (weight B e (s ∪ t)) x =
      sumOut (interior B s) (weight B e s) x * sumOut (interior B t) (weight B e t) x := by
  have hd := h.mono (inner_sub B s) (inner_sub B t)
  rw [sum_union_eq hd, weight_join B e h]
  have step : sumOut (interior B t) (fun y => weight B e s y * weight B e t y) =
      fun y => weight B e s y * sumOut (interior B t) (weight B e t) y := by
    funext y
    simp_rw [mul_comm (weight B e s _)]
    exact sum_mul_right (weight_dep B e s) (avoid B h.symm) _ _
  rw [step]
  exact sum_mul_right (sum_dep (weight_dep B e t) _)
    ((avoid B h).mono_right sdiff_subset) _ _

private lemma pass_eq (t : Plan V) (ht : t.valid) :
    pass B e t = sumOut (interior B t.nodes) (weight B e t.nodes) := by
  induction t with
  | empty =>
    have he : interior B ∅ = ∅ := Subset.antisymm (inner_sub B ∅) (empty_subset _)
    funext x
    simp only [OMA.S_mo_336379_c2.pass, Plan.nodes, he, sum_empty_eq]
    simp [weight]
  | leaf j =>
    have hw : weight B e {j} = factor B e j := by funext y; simp [weight]
    rw [OMA.S_mo_336379_c2.pass, Plan.nodes, hw]
  | join l r il ir =>
    obtain ⟨hl, hr, hd⟩ := ht
    have sub : interior B l.nodes ∪ interior B r.nodes ⊆ interior B (l.nodes ∪ r.nodes) :=
      union_subset (inner_mono B subset_union_left) (inner_mono B subset_union_right)
    have dis : Disjoint (interior B (l.nodes ∪ r.nodes) \
        (interior B l.nodes ∪ interior B r.nodes)) (interior B l.nodes ∪ interior B r.nodes) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
    funext x
    rw [OMA.S_mo_336379_c2.pass, Plan.nodes, il hl, ir hr]
    simp_rw [← separate B e hd]
    rw [← sum_union_eq dis, sdiff_union_of_subset sub]

private lemma pass_dep (t : Plan V) (ht : t.valid) :
    depends (boundary B t.nodes) (pass B e t) := by
  rw [pass_eq B e t ht, ← sep_eq]
  exact sum_dep (weight_dep B e _) _

private lemma pass_all (t : Plan V) (ht : t.valid) (hs : t.nodes = univ) (x : State X) :
    pass B e t x = mass B e := by
  have hu : interior B univ = univ := by simp [OMA.S_mo_336379_c2.interior, scope]
  rw [pass_eq B e t ht, hs, hu, sum_all]
  rfl

omit [Fintype V] in
private lemma build (s : Finset V) : ∃ t : Plan V, t.valid ∧ t.nodes = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.empty, trivial, rfl⟩
  | @insert i s hi ih =>
    obtain ⟨t, ht, he⟩ := ih
    refine ⟨.join (.leaf i) t, ⟨trivial, ht, ?_⟩, ?_⟩ <;> simp [Plan.nodes, he, hi]

/- 对祖先封闭的节点集，逆拓扑消去秩最大的节点。该节点的条件分布和为一。 -/
omit [Fintype V] in
private lemma row_sum (i : V) (x : State X) :
    sumOut {i} (weight B (fun _ _ => true) {i}) x = 1 := by
  rw [sum_single, ← B.norm i (fun j => x j)]
  apply Fintype.sum_congr
  intro a
  have hu : (fun j : ↥(B.pa i) => Function.update x i a j) = (fun j : ↥(B.pa i) => x j) := by
    funext j
    have hji : j.val ≠ i := ne_of_apply_ne B.rank (ne_of_lt (B.dag j i j.property))
    exact Function.update_of_ne hji _ _
  simp only [weight, prod_singleton, factor, if_true, Function.update_self, hu]

omit [Fintype V] in
private lemma normalized (s : Finset V) (hs : ∀ j ∈ s, B.pa j ⊆ s) (x : State X) :
    sumOut s (weight B (fun _ _ => true) s) x = 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hn
    · subst s
      rw [sum_empty_eq]
      simp [weight]
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image B.rank hn
    have noChild : ∀ j ∈ s, i ∉ B.pa j :=
      fun j hj hp => (not_lt_of_ge (hmax j hj)) (B.dag i j hp)
    have ha : ∀ j ∈ s.erase i, B.pa j ⊆ s.erase i := by
      intro j hj k hk
      have hj' := (mem_erase.mp hj).2
      exact mem_erase.mpr ⟨fun hki => noChild j hj' (hki ▸ hk), hs j hj' hk⟩
    have hd : Disjoint ({i} : Finset V) (scope B (s.erase i)) := by
      rw [disjoint_singleton_left]
      intro hm
      obtain ⟨j, hj, he | hp⟩ := (mem_scope B).mp hm
      · exact (mem_erase.mp hj).1 he.symm
      · exact noChild j (mem_erase.mp hj).2 hp
    have hdis : Disjoint ({i} : Finset V) (s.erase i) := by simp
    have heq : s.erase i ∪ {i} = s := by rw [union_comm, singleton_union, insert_erase hi]
    have step : sumOut {i} (weight B (fun _ _ => true) s) =
        weight B (fun _ _ => true) (s.erase i) := by
      have hw := weight_join B (fun _ _ => true) hdis
      rw [union_comm, heq] at hw
      funext y
      rw [hw, sum_mul_right (weight_dep B _ _) hd, row_sum, one_mul]
    have he := sum_union_eq hdis.symm (weight B (fun _ _ => true) s) x
    rw [heq, step] at he
    exact he.trans (ih _ (erase_ssubset hi) ha)

private lemma total [∀ i, Nonempty (X i)] : mass B (fun _ _ => true) = 1 := by
  classical
  have h := normalized B univ (fun _ _ => subset_univ _) (fun i => Classical.arbitrary (X i))
  rw [sum_all] at h
  exact h

/- 分界坐标恰好是跨割有向边的起点。 -/
private lemma mem_boundary {s : Finset V} {i : V} :
    i ∈ boundary B s ↔ ∃ j, crosses B s i j := by
  constructor
  · intro hi
    obtain ⟨hl, hr⟩ := mem_inter.mp hi
    by_cases hs : i ∈ s
    · obtain ⟨j, hj, he | hp⟩ := (mem_scope B).mp hr
      · exact False.elim (mem_compl.mp hj (he ▸ hs))
      · exact ⟨j, hp, fun h => mem_compl.mp hj (h.mp hs)⟩
    · obtain ⟨j, hj, he | hp⟩ := (mem_scope B).mp hl
      · exact False.elim (hs (he.symm ▸ hj))
      · exact ⟨j, hp, fun h => hs (h.mpr hj)⟩
  · rintro ⟨j, hp, hn⟩
    by_cases hs : i ∈ s
    · have hj : j ∈ sᶜ := mem_compl.mpr fun hj => hn (iff_of_true hs hj)
      exact mem_inter.mpr ⟨self_scope B hs, (mem_scope B).mpr ⟨j, hj, .inr hp⟩⟩
    · have hj : j ∈ s := by
        by_contra h
        exact hn (iff_of_false hs h)
      exact mem_inter.mpr ⟨(mem_scope B).mpr ⟨j, hj, .inr hp⟩, self_scope B (mem_compl.mpr hs)⟩

private lemma cut_mass (s : Finset V) (l r : Plan V) (hl : l.valid) (hr : r.valid)
    (sl : l.nodes = s) (sr : r.nodes = sᶜ) (x : State X) :
    mass B e = sumOut (boundary B s) (fun y => pass B e l y * pass B e r y) x := by
  have hd : Disjoint l.nodes r.nodes := by rw [sl, sr]; exact disjoint_compl_right
  have hu : (Plan.join l r).nodes = univ := by rw [Plan.nodes, sl, sr, union_compl]
  have hc : interior B univ \ (interior B s ∪ interior B sᶜ) = boundary B s := by
    have hall : interior B univ = univ := by simp [OMA.S_mo_336379_c2.interior, scope]
    rw [hall]
    ext i
    simp [OMA.S_mo_336379_c2.interior, boundary, and_comm]
  rw [← pass_all B e (.join l r) ⟨hl, hr, hd⟩ hu x, OMA.S_mo_336379_c2.pass, sl, sr, union_compl, hc]

/- 三角形中，第二个变量以 3/4 的概率复制或翻转第一个变量。
末节点为带噪声的逻辑与，两张网络共用这张条件表。 -/
private def chance (copyBit : Bool) (j : Fin 3) (a : ↥(triangle j) → Bool) : ℝ :=
  if h : j = 0 then 1 / 2
  else if k : j = 1 then
    if a ⟨0, by simp [triangle, k]⟩ = copyBit then 3 / 4 else 1 / 4
  else
    if a ⟨0, by simp [triangle, h, k]⟩ && a ⟨1, by simp [triangle, h, k]⟩
    then 3 / 4 else 1 / 4

private def exampleBN (d : Bool) : Network (Fin 3) (fun _ => Bool) where
  pa := triangle
  rank := Fin.val
  dag := by decide
  cpt j a b := if b then chance d j a else 1 - chance d j a
  nonneg := by
    intro j a b
    have hc : 0 ≤ chance d j a ∧ chance d j a ≤ 1 := by
      unfold chance
      split_ifs <;> norm_num
    cases b <;> simp [hc.1, sub_nonneg.mpr hc.2]
  norm := by
    intro j a
    simp

private lemma cycle (d : Bool) : ¬ polytree (exampleBN d) := by
  intro h
  obtain ⟨s, h0, h1, he⟩ := h.2 0 1 (show 0 ∈ triangle 1 by decide)
  by_cases h2 : (2 : Fin 3) ∈ s
  · have hne : (1 : Fin 3) ≠ 0 := by decide
    exact hne (he 1 2 ⟨show 1 ∈ triangle 2 by decide, fun h' => h1 (h'.mpr h2)⟩).1
  · have hne : (2 : Fin 3) ≠ 1 := by decide
    exact hne (he 0 2 ⟨show 0 ∈ triangle 2 by decide, fun h' => h2 (h'.mp h0)⟩).2

private lemma enumerate (d : Bool) (o : Obs (fun _ : Fin 3 => Bool)) :
    mass (exampleBN d) o =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        factor (exampleBN d) o 0 ![a,b,c] *
        factor (exampleBN d) o 1 ![a,b,c] *
        factor (exampleBN d) o 2 ![a,b,c] := by
  let eqv : State (fun _ : Fin 3 => Bool) ≃ (Bool × Bool × Bool) :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := by intro x; funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  let F := fun p : Bool × Bool × Bool => ∏ j, factor (exampleBN d) o j (eqv.symm p)
  unfold mass
  rw [Fintype.sum_equiv eqv _ F (fun x => by simp [F]), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, F, Fin.prod_univ_succ, Finset.univ_eq_empty,
    prod_empty, mul_one, mul_assoc]
  rfl

private lemma bitWeight (d : Bool) (o : Obs (fun _ : Fin 3 => Bool)) (a b c : Bool) :
    factor (exampleBN d) o 0 ![a,b,c] * factor (exampleBN d) o 1 ![a,b,c] *
      factor (exampleBN d) o 2 ![a,b,c] =
    (if o 0 a then (if a then (1 : ℝ) / 2 else 1 - 1 / 2) else 0) *
    (if o 1 b then
       (if b then (if a = d then 3 / 4 else 1 / 4)
        else 1 - (if a = d then 3 / 4 else 1 / 4)) else 0) *
    (if o 2 c then
       (if c then (if a && b then 3 / 4 else 1 / 4)
        else 1 - (if a && b then 3 / 4 else 1 / 4)) else 0) := by
  rfl

set_option maxHeartbeats 1000000 in
private lemma ambiguity : marginalAmbiguity := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨exampleBN true, exampleBN false, rfl, rfl, cycle _, cycle _, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro j hj a
    have hj' : j = 0 ∨ j = 1 := by simpa [triangle] using hj
    rcases hj' with rfl | rfl <;> cases a <;>
      simp only [enumerate, bitWeight, Fintype.sum_bool] <;> norm_num [observe, h20, h21]
  · simp only [enumerate, bitWeight, Fintype.sum_bool]
    norm_num [both, observe, h20.symm, h21.symm]

end
end BNInference

open BNInference OMA.S_mo_336379_c2

theorem OMA.solution : type_of% @OMA.S_mo_336379_c2.main := by
  refine ⟨?_, ambiguity⟩
  intro V _ _ X _ _ B
  refine ⟨total B, build, ?_, ?_, ?_, ?_⟩
  · intro e t ht
    exact ⟨pass_dep B e t ht, pass_all B e t ht⟩
  · intro e q _ t ht hs x
    rw [pass_all B _ t ht hs, pass_all B _ t ht hs]
  · intro s
    exact ⟨fun _ => mem_boundary B, fun e => cut_mass B e s⟩
  · intro htree i j hij
    obtain ⟨s, hi, hj, hbridge⟩ := htree.2 i j hij
    have hsep : boundary B s = {i} := by
      ext u
      rw [mem_boundary, Finset.mem_singleton]
      constructor
      · rintro ⟨v, h⟩
        exact (hbridge u v h).1
      · rintro rfl
        exact ⟨j, hij, fun h => hj (h.mp hi)⟩
    have hrev : boundary B sᶜ = boundary B s := by simp [boundary, Finset.inter_comm]
    refine ⟨s, hi, hj, hsep, hrev.trans hsep, ?_⟩
    intro e l r hl hr sl sr x
    rw [cut_mass B e s l r hl hr sl sr x, hsep, sum_single]

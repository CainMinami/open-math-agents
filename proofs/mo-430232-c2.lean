import OMAStatements.S_mo_430232_c2

open Computability OMA.S_mo_430232_c2

namespace KleeneApplication

variable {α Q : Type}

private def Expressible (L : Language α) : Prop :=
  ∃ r : RegularExpression α, r.matches' = L

private theorem eZero : Expressible (0 : Language α) := ⟨0, rfl⟩
private theorem eOne : Expressible (1 : Language α) := ⟨1, rfl⟩
private theorem eChar (a : α) : Expressible ({[a]} : Language α) :=
  ⟨.char a, rfl⟩

private theorem eAdd {L K : Language α} (h : Expressible L) (g : Expressible K) :
    Expressible (L + K) := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨s, rfl⟩ := g
  exact ⟨r + s, rfl⟩

private theorem eMul {L K : Language α} (h : Expressible L) (g : Expressible K) :
    Expressible (L * K) := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨s, rfl⟩ := g
  exact ⟨r * s, rfl⟩

private theorem eStar {L : Language α} (h : Expressible L) : Expressible L∗ := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r.star, rfl⟩

private theorem eSum (s : Finset Q) (f : Q → Language α) (h : ∀ i, Expressible (f i)) :
    Expressible (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact eZero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact eAdd (h i) ih

private theorem inSum (s : Finset Q) (f : Q → Language α) (w : List α) :
    w ∈ ∑ i ∈ s, f i ↔ ∃ i ∈ s, w ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, Language.mem_add, ih,
      Finset.mem_insert]; grind

/- 每次消去一个未知语言。系数都不含空词，因此可用 Arden 引理求解自环。 -/
private theorem eliminate (X : Q → Language α) (s : Finset Q)
    (A : Q → Q → Language α) (B : Q → Language α)
    (ha : ∀ i j, Expressible (A i j)) (hb : ∀ i, Expressible (B i))
    (hp : ∀ i j, [] ∉ A i j)
    (eqn : ∀ i, X i = (∑ j ∈ s, A i j * X j) + B i) :
    ∀ i, Expressible (X i) := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    intro i
    rw [eqn i, Finset.sum_empty, zero_add]
    exact hb i
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk, add_assoc] at eqn
    have loop := (Language.self_eq_mul_add_iff (hp k k)).mp (eqn k)
    let C := fun i => A i k * (A k k)∗
    have hc (i) : Expressible (C i) := eMul (ha i k) (eStar (ha k k))
    refine ih (fun i j => C i * A k j + A i j) (fun i => C i * B k + B i)
      (fun i j => eAdd (eMul (hc i) (ha k j)) (ha i j))
      (fun i => eAdd (eMul (hc i) (hb k)) (hb i)) ?_ ?_
    · intro i j
      simp only [C, Language.mem_add, Language.mem_mul, List.append_eq_nil_iff]
      grind
    · intro i
      calc
        X i = A i k * ((A k k)∗ * ((∑ j ∈ s, A k j * X j) + B k)) +
            ((∑ j ∈ s, A i j * X j) + B i) := by
              exact (eqn i).trans (congrArg (fun z => A i k * z +
                ((∑ j ∈ s, A i j * X j) + B i)) loop)
        _ = _ := by
          simp only [C, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
          exact add_add_add_comm _ _ _ _

private theorem toRegex [Finite α] [Finite Q] (N : NFA α Q) : Expressible N.accepts := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite Q
  let D := N.toDFA
  let edges := fun (i j : Set Q) => Finset.univ.filter (fun a => D.step i a = j)
  let A := fun i j => ∑ a ∈ edges i j, ({[a]} : Language α)
  let B := fun i => if i ∈ D.accept then (1 : Language α) else 0
  have edge (i j : Set Q) (w : List α) : w ∈ A i j ↔ ∃ a, D.step i a = j ∧ w = [a] := by
    unfold A
    rw [inSum]
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have eqn (i : Set Q) : D.acceptsFrom i =
      (∑ j, A i j * D.acceptsFrom j) + B i := by
    apply Language.ext
    intro w
    rw [Language.mem_add, inSum]
    cases w with
    | nil =>
      simp only [Language.mem_mul, edge, List.append_eq_nil_iff]
      by_cases hi : i ∈ D.accept <;> simp [B, hi, DFA.mem_acceptsFrom]
    | cons a w =>
      simp only [Language.mem_mul, edge, Finset.mem_univ, true_and,
        DFA.mem_acceptsFrom, DFA.evalFrom_cons]
      have hn : a :: w ∉ B i := by unfold B; split <;> simp
      constructor
      · intro h
        exact Or.inl ⟨D.step i a, [a], ⟨a, rfl, rfl⟩, w, h, rfl⟩
      · rintro (⟨j, u, ⟨b, rfl, rfl⟩, v, hv, he⟩ | h)
        · simp at he
          obtain ⟨rfl, rfl⟩ := he
          exact hv
        · exact (hn h).elim
  rw [← N.toDFA_correct]
  exact eliminate D.acceptsFrom Finset.univ A B
    (fun i j => eSum (edges i j) _ eChar)
    (fun i => by unfold B; split; exact eOne; exact eZero)
    (fun i j => by simp [edge]) eqn D.start

/- 反向构造。有限族中的每个语言是一个状态，读一个字母后的剩余语言
可写成族内若干语言的并。 -/
private def StepIn (S : Set (Language α)) (L : Language α) : Prop :=
  ∀ (a : α) (x : List α), a :: x ∈ L →
    ∃ K ∈ S, x ∈ K ∧ ∀ y ∈ K, a :: y ∈ L

private def BasisFor (L : Language α) : Prop :=
  ∃ S : Set (Language α), S.Finite ∧ L ∈ S ∧ ∀ K ∈ S, StepIn S K

private theorem extendStep {S T : Set (Language α)} {L : Language α}
    (h : StepIn S L) (hst : S ⊆ T) : StepIn T L := by
  intro a x hx
  obtain ⟨K, hk, hx, hy⟩ := h a x hx
  exact ⟨K, hst hk, hx, hy⟩

private theorem prodStep {S T : Set (Language α)} {L R : Language α}
    (h : StepIn S L) (hin : ∀ K ∈ S, K * R ∈ T)
    (g : StepIn T R) : StepIn T (L * R) := by
  intro a x hx
  obtain ⟨u, hu, v, hv, he⟩ := Language.mem_mul.mp hx
  cases u with
  | nil =>
    change v = a :: x at he
    subst v
    obtain ⟨K, hk, hx, hy⟩ := g a x hv
    exact ⟨K, hk, hx, fun y h' => Language.append_mem_mul hu (hy y h')⟩
  | cons b u =>
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨K, hk, hx, hy⟩ := h b u hu
    refine ⟨K * R, hin K hk, Language.append_mem_mul hx hv, ?_⟩
    intro y h'
    obtain ⟨p, hp, q, hq, rfl⟩ := Language.mem_mul.mp h'
    exact Language.append_mem_mul (hy p hp) hq

private theorem starStep {S T : Set (Language α)} {L : Language α}
    (h : StepIn S L) (hin : ∀ K ∈ S, K * L∗ ∈ T) : StepIn T L∗ := by
  intro a x hx
  obtain ⟨l, he, hl⟩ := Language.mem_kstar_iff_exists_nonempty.mp hx
  cases l with
  | nil => simp at he
  | cons u us =>
    obtain ⟨hu, hne⟩ := hl u (by simp)
    have hv : us.flatten ∈ L∗ := Language.join_mem_kstar fun y hy =>
      (hl y (List.mem_cons_of_mem _ hy)).1
    cases u with
    | nil => contradiction
    | cons b u =>
      simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨K, hk, hx, hy⟩ := h a u hu
      refine ⟨K * L∗, hin K hk, Language.append_mem_mul hx hv, ?_⟩
      intro y h'
      obtain ⟨p, hp, q, hq, rfl⟩ := Language.mem_mul.mp h'
      rw [← Language.one_add_self_mul_kstar_eq_kstar]
      exact Or.inr (Language.append_mem_mul (hy p hp) hq)

private theorem regexBasis (r : RegularExpression α) : BasisFor r.matches' := by
  induction r with
  | zero =>
    refine ⟨{0}, Set.finite_singleton _, rfl, ?_⟩
    rintro K (rfl : K = 0) a x hx
    exact (Language.notMem_zero _ hx).elim
  | epsilon =>
    refine ⟨{1}, Set.finite_singleton _, rfl, ?_⟩
    rintro K (rfl : K = 1) a x hx
    simp at hx
  | char b =>
    let L : Language α := {[b]}
    refine ⟨{L, 1}, (Set.finite_singleton _).insert _, Set.mem_insert _ _, ?_⟩
    intro K hk a x hx
    rcases Set.mem_insert_iff.mp hk with rfl | h
    · change a :: x = [b] at hx
      obtain ⟨rfl, rfl⟩ := List.cons.inj hx
      refine ⟨1, by simp, Language.nil_mem_one, ?_⟩
      intro y hy
      rw [Language.mem_one] at hy
      subst y
      rfl
    · obtain rfl : K = 1 := h
      simp at hx
  | plus r t hr ht =>
    obtain ⟨S, fs, hs, ds⟩ := hr
    obtain ⟨T, ft, ht, dt⟩ := ht
    let U := insert (r.matches' + t.matches') (S ∪ T)
    have inclS : S ⊆ U := fun _ h => Set.mem_insert_of_mem _ (Or.inl h)
    have it : T ⊆ U := fun _ h => Set.mem_insert_of_mem _ (Or.inr h)
    refine ⟨U, (fs.union ft).insert _, Set.mem_insert _ _, ?_⟩
    intro K hk
    rcases Set.mem_insert_iff.mp hk with rfl | (h | h)
    · intro a x hx
      rcases Language.mem_add _ _ _ |>.mp hx with h | h
      · obtain ⟨P, hp, hx, hy⟩ := ds _ hs a x h
        exact ⟨P, inclS hp, hx, fun y h' => Or.inl (hy y h')⟩
      · obtain ⟨P, hp, hx, hy⟩ := dt _ ht a x h
        exact ⟨P, it hp, hx, fun y h' => Or.inr (hy y h')⟩
    · exact extendStep (ds _ h) inclS
    · exact extendStep (dt _ h) it
  | comp r t hr ht =>
    obtain ⟨S, fs, hs, ds⟩ := hr
    obtain ⟨T, ft, ht, dt⟩ := ht
    let U := (fun P => P * t.matches') '' S ∪ T
    have hin (P) (hp : P ∈ S) : P * t.matches' ∈ U := Or.inl ⟨P, hp, rfl⟩
    have incl : T ⊆ U := fun _ h => Or.inr h
    refine ⟨U, (fs.image _).union ft, hin _ hs, ?_⟩
    rintro K (⟨P, hp, rfl⟩ | h)
    · exact prodStep (ds P hp) hin (extendStep (dt _ ht) incl)
    · exact extendStep (dt _ h) incl
  | star r hr =>
    obtain ⟨S, fs, hs, ds⟩ := hr
    let U := insert (r.matches'∗) ((fun P => P * r.matches'∗) '' S)
    have hin (P) (hp : P ∈ S) : P * r.matches'∗ ∈ U :=
      Set.mem_insert_of_mem _ ⟨P, hp, rfl⟩
    have g := starStep (ds _ hs) hin
    refine ⟨U, (fs.image _).insert _, Set.mem_insert _ _, ?_⟩
    intro K hk
    rcases Set.mem_insert_iff.mp hk with rfl | ⟨P, hp, rfl⟩
    · exact g
    · exact prodStep (ds P hp) hin g

private theorem toNFA (r : RegularExpression α) :
    ∃ (Q : Type) (_ : Finite Q) (A : NFA α Q), A.accepts = r.matches' := by
  obtain ⟨S, fs, hs, ds⟩ := regexBasis r
  let A : NFA α S := {
    step := fun i a => {j | ∀ y ∈ j.val, a :: y ∈ i.val}
    start := {⟨r.matches', hs⟩}
    accept := {i | [] ∈ i.val} }
  have runs (w : List α) (U : Set S) :
      w ∈ A.acceptsFrom U ↔ ∃ i ∈ U, w ∈ i.val := by
    induction w generalizing U with
    | nil => exact A.nil_mem_acceptsFrom
    | cons a x ih =>
      rw [A.cons_mem_acceptsFrom, ih]
      constructor
      · rintro ⟨j, hj, hx⟩
        obtain ⟨i, hi, h⟩ := NFA.mem_stepSet.mp hj
        exact ⟨i, hi, h x hx⟩
      · rintro ⟨i, hi, hx⟩
        obtain ⟨K, hk, hx, hy⟩ := ds i i.property a x hx
        exact ⟨⟨K, hk⟩, NFA.mem_stepSet.mpr ⟨i, hi, hy⟩, hx⟩
  refine ⟨S, fs, A, Language.ext fun w => ?_⟩
  rw [A.accepts_eq_acceptsFrom_start, runs]
  simp [A]

variable {M F : Type} [Monoid M] [Monoid F]

/-- 词语言在给定生成元求值下的像。 -/
private def values (π : FreeMonoid α →* M) (L : Language α) : Set M :=
  {m | ∃ w ∈ L, π (FreeMonoid.ofList w) = m}

private theorem valuesMul (π : FreeMonoid α →* M) (L R : Language α) :
    values π (L * R) = Set.image2 (· * ·) (values π L) (values π R) := by
  ext m
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
    exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, (map_mul π _ _).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ++ v, Language.append_mem_mul hu hv, map_mul π _ _⟩

private theorem valuesStar (π : FreeMonoid α →* M) (L : Language α) :
    values π L∗ = (Submonoid.closure (values π L) : Set M) := by
  ext m
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨ws, rfl, hws⟩ := Language.mem_kstar.mp hw
    clear hw
    change π (FreeMonoid.ofList ws.flatten) ∈ Submonoid.closure (values π L)
    induction ws with
    | nil => simp
    | cons u us ih =>
      rw [List.flatten_cons, FreeMonoid.ofList_append, map_mul]
      exact mul_mem (Submonoid.subset_closure ⟨u, hws u (by simp), rfl⟩)
        (ih fun v hv => hws v (List.mem_cons_of_mem _ hv))
  · intro hm
    change m ∈ Submonoid.closure (values π L) at hm
    induction hm using Submonoid.closure_induction_left with
    | one => exact ⟨[], Language.nil_mem_kstar _, map_one π⟩
    | mul_left x hx y _ ih =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := ih
      refine ⟨u ++ v, ?_, map_mul π _ _⟩
      rw [← Language.one_add_self_mul_kstar_eq_kstar]
      exact Or.inr (Language.append_mem_mul hu hv)

private theorem rationalValues (π : FreeMonoid α →* M) (r : RegularExpression α) :
    RationalSet (values π r.matches') := by
  induction r with
  | zero => exact .finite ((Set.finite_empty : (∅ : Set (List α)).Finite).image
      (fun w => π (FreeMonoid.ofList w)))
  | epsilon => exact .finite ((Set.finite_singleton ([] : List α)).image
      (fun w => π (FreeMonoid.ofList w)))
  | char a => exact .finite ((Set.finite_singleton [a]).image
      (fun w => π (FreeMonoid.ofList w)))
  | plus r t hr ht =>
    have he : values π (r.matches' + t.matches') =
        values π r.matches' ∪ values π t.matches' :=
      Set.image_union (fun w => π (FreeMonoid.ofList w)) _ _
    rw [RegularExpression.plus_def, RegularExpression.matches'_add, he]
    exact .union hr ht
  | comp r t hr ht =>
    rw [RegularExpression.comp_def, RegularExpression.matches'_mul, valuesMul]
    exact .product hr ht
  | star r hr =>
    rw [RegularExpression.matches'_star, valuesStar]
    exact .star hr

/- 有理运算不会引入生成元集合以外的新字母。 -/
private theorem finiteSupport {T : Set M} (h : RationalSet T) :
    ∃ S : Set M, S.Finite ∧ T ⊆ Submonoid.closure S := by
  induction h with
  | finite hf => exact ⟨_, hf, Submonoid.subset_closure⟩
  | union _ _ ih ig =>
    obtain ⟨S, fs, hs⟩ := ih
    obtain ⟨R, fr, hr⟩ := ig
    refine ⟨S ∪ R, fs.union fr, Set.union_subset ?_ ?_⟩
    · exact fun _ h => Submonoid.closure_mono Set.subset_union_left (hs h)
    · exact fun _ h => Submonoid.closure_mono Set.subset_union_right (hr h)
  | product _ _ ih ig =>
    obtain ⟨S, fs, hs⟩ := ih
    obtain ⟨R, fr, hr⟩ := ig
    refine ⟨S ∪ R, fs.union fr, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mul_mem (Submonoid.closure_mono Set.subset_union_left (hs hx))
      (Submonoid.closure_mono Set.subset_union_right (hr hy))
  | star _ ih =>
    obtain ⟨S, fs, hs⟩ := ih
    exact ⟨S, fs, fun _ h => Submonoid.closure_le.mpr hs h⟩

/-- 有限幺半群以右乘读入生成元。Kleene 定理给出整个原像语言的表达式。 -/
private theorem ofFG (fg : Monoid.FG M) [Finite F] (φ : M →* F) (T : Set F) :
    RationalSet (φ ⁻¹' T) := by
  obtain ⟨β, hf, π, onto⟩ := Monoid.fg_iff_exists_freeGroup_hom_surjective_finite.mp fg
  let D : DFA β F := {
    step := fun q b => q * φ (π (FreeMonoid.of b))
    start := 1
    accept := T }
  have run (w : List β) (q : F) : D.evalFrom q w = q * φ (π (FreeMonoid.ofList w)) := by
    induction w generalizing q with
    | nil => simp
    | cons b w ih =>
      rw [DFA.evalFrom_cons, ih, FreeMonoid.ofList_cons, map_mul, map_mul, ← mul_assoc]
  have accepts (w : List β) : w ∈ D.accepts ↔ φ (π (FreeMonoid.ofList w)) ∈ T := by
    change D.evalFrom 1 w ∈ T ↔ _
    rw [run, one_mul]
  obtain ⟨r, hr⟩ := toRegex D.toNFA
  rw [D.toNFA_correct] at hr
  have he : values π r.matches' = φ ⁻¹' T := by
    rw [hr]
    ext m
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (accepts w).mp hw
    · intro hm
      obtain ⟨w, rfl⟩ := onto m
      exact ⟨w.toList, (accepts _).mpr hm, rfl⟩
  rw [← he]
  exact rationalValues π r

end KleeneApplication

open KleeneApplication

theorem OMA.solution : type_of% @OMA.S_mo_430232_c2.main := by
  constructor
  · intro α _ L
    constructor
    · rintro ⟨Q, hQ, A, rfl⟩
      exact toRegex A
    · rintro ⟨r, rfl⟩
      exact KleeneApplication.toNFA r
  · intro M _
    constructor
    · intro h F _ _ φ T
      exact ofFG h φ T
    · intro h
      obtain ⟨S, fs, hs⟩ := finiteSupport (h Unit (1 : M →* Unit) Set.univ)
      exact Monoid.fg_iff.mpr ⟨S, top_unique (fun x _ => hs (Set.mem_univ _)), fs⟩

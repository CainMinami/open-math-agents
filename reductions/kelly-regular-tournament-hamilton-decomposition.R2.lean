import OMAStatements.S_kelly_regular_tournament_hamilton_decomposition
import Mathlib

/-! Double inclusion-exclusion for directed Hamilton decompositions.
All walks in the input expression may repeat vertices and arcs. -/
-- Credit: @kumagi
namespace OMA.R_kelly_regular_tournament_hamilton_decomposition_R2
open Finset Equiv OMA.S_kelly_regular_tournament_hamilton_decomposition
open scoped Classical


lemma cover {A B : Type} [Finite A] (s : Finset B) (R : A → B → Prop) :
    (Nat.card {a : A // ∀ b ∈ s, R a b} : ℤ) =
      ∑ t ∈ s.powerset, (-1 : ℤ)^t.card * Nat.card {a : A // ∀ b ∈ t, ¬ R a b} := by
  let := Fintype.ofFinite A
  let f := fun b : B => univ.filter fun a : A => ¬ R a b
  have e : s.inf (fun b => (f b)ᶜ) = univ.filter (fun a => ∀ b ∈ s, R a b) := by
    ext a
    simp [mem_inf, f]
  have d (t : Finset B) : t.inf f = univ.filter (fun a => ∀ b ∈ t, ¬ R a b) := by
    ext a
    simp [mem_inf, f]
  simpa only [e,d,Nat.card_eq_fintype_card,Fintype.card_subtype] using
    inclusion_exclusion_card_inf_compl s f

/-- The k-th signed moment counts ordered covering families exactly. -/
def H1 : Prop :=
  ∀ (A B : Type) [Finite A] (s : Finset B) (R : A → B → Prop) (k : ℕ),
    (Nat.card {g : Fin k → A // ∀ b ∈ s, ∃ i, R (g i) b} : ℤ) =
    ∑ t ∈ s.powerset, (-1 : ℤ)^t.card *
      (Nat.card {a : A // ∀ b ∈ t, ¬ R a b} : ℤ)^k

theorem moment : H1 := by
  intro A B inst s R k
  rw [cover s (fun g : Fin k → A => fun b => ∃ i, R (g i) b)]
  refine sum_congr rfl fun t _ => congrArg (fun z : ℤ => (-1)^t.card * z) ?_
  let e : {g : Fin k → A // ∀ b ∈ t, ¬ ∃ i, R (g i) b} ≃
      (Fin k → {a : A // ∀ b ∈ t, ¬ R a b}) :=
    { toFun := fun g i => ⟨g.val i, fun b hb h => g.property b hb ⟨i,h⟩⟩
      invFun := fun g => ⟨fun i => (g i).val, fun b hb ⟨i,h⟩ => (g i).property b hb h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.cast_pow]


/-- Each selected object must meet every requirement in U. Requirements
in E need only be met by the tuple as a whole. No independence is assumed
between individual requirements. -/
theorem double_count (h : H1) {A B C : Type} [Finite A] (E : Finset B) (U : Finset C)
    (R : A → B → Prop) (S : A → C → Prop) (k : ℕ) :
    (Nat.card {g : Fin k → {a : A // ∀ c ∈ U, S a c} //
        ∀ b ∈ E, ∃ i, R (g i).val b} : ℤ) =
    ∑ t ∈ E.powerset, (-1 : ℤ)^t.card *
      (∑ u ∈ U.powerset, (-1 : ℤ)^u.card *
        Nat.card {a : A // (∀ b ∈ t, ¬ R a b) ∧ (∀ c ∈ u, ¬ S a c)})^k := by
  rw [h {a : A // ∀ c ∈ U, S a c} B E (fun a b => R a.val b) k]
  refine sum_congr rfl fun t _ => ?_
  let L := {a : A // ∀ b ∈ t, ¬ R a b}
  let e : {a : {a : A // ∀ c ∈ U, S a c} // ∀ b ∈ t, ¬ R a.val b} ≃
      {a : L // ∀ c ∈ U, S a.val c} :=
    { toFun := fun a => ⟨⟨a.val.val,a.property⟩,a.val.property⟩
      invFun := fun a => ⟨⟨a.val.val,a.property⟩,a.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, cover U (fun a : L => fun c => S a.val c)]
  congr 2
  refine sum_congr rfl fun u _ => ?_
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun a => ∀ b ∈ t, ¬ R a b) (fun a => ∀ c ∈ u, ¬ S a c))]

lemma row_card {V : Type} [Fintype V] {T : Digraph V} (h : IsRegularTournament T) (x : V) :
    {y | T.Adj x y}.ncard = (Fintype.card V - 1) / 2 := by
  have d : Disjoint {y | T.Adj x y} {y | T.Adj y x} :=
    Set.disjoint_left.mpr fun y a b => h.1.1 x y a b
  have u : {y | T.Adj x y} ∪ {y | T.Adj y x} = Set.univ \ {x} := by
    ext y
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ,
      true_and, Set.mem_singleton_iff]
    constructor
    · rintro (a|a) rfl <;> exact h.1.1 _ _ a a
    exact fun ne => h.1.2 x y (Ne.symm ne)
  have eq := Set.ncard_union_eq d
  rw [u, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ x), Set.ncard_univ,
    Nat.card_eq_fintype_card, ← h.2 x] at eq
  omega

lemma rotate_hamilton {V : Type} [Fintype V] {T : Digraph V} (h : IsTournament T)
    (hn : 2 ≤ Fintype.card V) (e : Fin (Fintype.card V) ≃ V)
    (a : ∀ j, T.Adj (e j) (e (finRotate _ j))) :
    IsHamiltonCycle T (e.permCongr (finRotate _)) := by
  let r := finRotate (Fintype.card V)
  have arc (x : V) : T.Adj x (e.permCongr r x) := by
    simpa [permCongr_apply, r] using a (e.symm x)
  have ne (x : V) : e.permCongr r x ≠ x := by
    intro eq
    have b := arc x
    rw [eq] at b
    exact h.1 _ _ b b
  have nr (j) : r j ≠ j := fun eq => ne (e j) (by simp [permCongr_apply, eq])
  let x := e ⟨0,by omega⟩
  refine ⟨⟨x,ne x,?_⟩,ne,arc⟩
  intro y _
  obtain ⟨i,hi⟩ := (isCycle_finRotate_of_le hn).exists_zpow_eq (nr (e.symm x)) (nr (e.symm y))
  refine ⟨i,?_⟩
  change (e.permCongrHom r ^ i) x = y
  rw [← map_zpow]
  change e ((r ^ i) (e.symm x)) = y
  rw [hi, e.apply_symm_apply]


/-- Nonvanishing of a single integer built out of unrestricted closed
walk counts on arc- and vertex-deleted subgraphs. No permutations,
disjointness constraints, or conditions on visits enter these counts. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (T : Digraph V), IsRegularTournament T →
    2 ≤ Fintype.card V →
    let n := Fintype.card V
    let E := (univ : Finset (V × V)).filter fun b => T.Adj b.1 b.2
    let W := {w : Fin n → V // ∀ i, T.Adj (w i) (w (finRotate n i))}
    let R := fun (w : W) (b : V × V) => ∃ i, (w.val i, w.val (finRotate n i)) = b
    let S := fun (w : W) (x : V) => ∃ i, w.val i = x
    let k := (n-1)/2
    (∑ t ∈ E.powerset, (-1 : ℤ)^t.card *
      (∑ u ∈ (univ : Finset V).powerset, (-1 : ℤ)^u.card *
        Nat.card {w : W // (∀ b ∈ t, ¬ R w b) ∧ (∀ x ∈ u, ¬ S w x)})^k) ≠ 0

lemma cover_rows {V : Type} [Fintype V] {T : Digraph V} (h : IsRegularTournament T)
    {k : ℕ} (C : Fin k → Perm V) (ha : ∀ i, IsHamiltonCycle T (C i))
    (hc : ∀ x y, T.Adj x y → ∃ i, C i x = y) (x : V) :
    (Fintype.card V-1)/2 ≤ k ∧
      (k = (Fintype.card V-1)/2 → ∀ y, T.Adj x y → ∃! i, C i x = y) := by
  let O := {y | T.Adj x y}
  let f : Fin k → O := fun i => ⟨C i x,(ha i).2.2 x⟩
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨i,hi⟩ := hc x y.val y.property
    exact ⟨i,Subtype.ext hi⟩
  have card : Fintype.card O = (Fintype.card V-1)/2 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact row_card h x
  refine ⟨by simpa only [card,Fintype.card_fin] using Fintype.card_le_of_surjective f sur,?_⟩
  intro eq y hy
  have inj := ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨sur,by rw [Fintype.card_fin,card,eq]⟩).1
  obtain ⟨i,hi⟩ := hc x y hy
  exact ⟨i,hi,fun j hj => inj (Subtype.ext (hj.trans hi.symm))⟩

theorem extract (h1 : H1) {V : Type} [Fintype V] {T : Digraph V} (h : IsRegularTournament T)
    (hn : 2 ≤ Fintype.card V) (k : ℕ) :
    let n := Fintype.card V
    let E := (univ : Finset (V × V)).filter fun b => T.Adj b.1 b.2
    let W := {w : Fin n → V // ∀ i, T.Adj (w i) (w (finRotate n i))}
    let R := fun (w : W) (b : V × V) => ∃ i, (w.val i, w.val (finRotate n i)) = b
    let S := fun (w : W) (x : V) => ∃ i, w.val i = x
    (∑ t ∈ E.powerset, (-1 : ℤ)^t.card *
      (∑ u ∈ (univ : Finset V).powerset, (-1 : ℤ)^u.card *
        Nat.card {w : W // (∀ b ∈ t, ¬ R w b) ∧ (∀ x ∈ u, ¬ S w x)})^k) ≠ 0 →
    ∃ C : Fin k → Perm V, (∀ i, IsHamiltonCycle T (C i)) ∧
      ∀ x y, T.Adj x y → ∃ i, C i x = y := by
  intro n E W R S nz
  rw [← double_count h1 E univ R S k] at nz
  obtain ⟨⟨g,hg⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero (fun eq => nz (by rw [eq]; simp)))).1
  have bij (i : Fin k) : Function.Bijective (g i).val.val := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,Fintype.card_fin _⟩
    exact fun x => (g i).property x (mem_univ x)
  let e (i) : Fin n ≃ V := Equiv.ofBijective _ (bij i)
  refine ⟨fun i => (e i).permCongr (finRotate n),
    fun i => rotate_hamilton h.1 hn (e i) (g i).val.property,?_⟩
  intro x y ha
  obtain ⟨i,j,eq⟩ := hg (x,y) (mem_filter.mpr ⟨mem_univ _,ha⟩)
  change (e i j,e i (finRotate n j)) = (x,y) at eq
  obtain ⟨ex,ey⟩ := Prod.mk.inj eq
  exact ⟨i,by rw [← ex,permCongr_apply,Equiv.symm_apply_apply,ey]⟩


/-- The alternating moments of all lower orders cancel exactly. -/
theorem vanishing {V : Type} [Fintype V] {T : Digraph V} (h : IsRegularTournament T)
    (hn : 2 ≤ Fintype.card V) (k : ℕ) (lo : k < (Fintype.card V - 1)/2) :
    let n := Fintype.card V
    let E := (univ : Finset (V × V)).filter fun b => T.Adj b.1 b.2
    let W := {w : Fin n → V // ∀ i, T.Adj (w i) (w (finRotate n i))}
    let R := fun (w : W) (b : V × V) => ∃ i, (w.val i, w.val (finRotate n i)) = b
    let S := fun (w : W) (x : V) => ∃ i, w.val i = x
    ∑ t ∈ E.powerset, (-1 : ℤ)^t.card *
      (∑ u ∈ (univ : Finset V).powerset, (-1 : ℤ)^u.card *
        Nat.card {w : W // (∀ b ∈ t, ¬ R w b) ∧ (∀ x ∈ u, ¬ S w x)})^k = 0 := by
  intro n E W R S
  by_contra nz
  obtain ⟨C,ha,hc⟩ := extract moment h hn k nz
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  exact (not_le.mpr lo) (cover_rows h C ha hc x).1

lemma cyclic_word {V : Type} [Fintype V] {T : Digraph V}
    (hn : 2 ≤ Fintype.card V) (σ : Perm V) (h : IsHamiltonCycle T σ) :
    ∃ w : Fin (Fintype.card V) → V, Function.Surjective w ∧ ∀ i,
      w (finRotate _ i) = σ (w i) := by
  have ord : orderOf σ = Fintype.card V := by
    have e : σ.support = univ := by ext x; simp [Perm.mem_support, h.2.1 x]
    rw [h.1.orderOf,e,card_univ]
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let : NeZero (Fintype.card V) := ⟨by omega⟩
  have modp (m : ℕ) : σ ^ (m % Fintype.card V) = σ ^ m := by
    simpa [ord] using pow_mod_orderOf σ m
  refine ⟨fun i => (σ ^ i.val) x,?_,?_⟩
  · intro y
    obtain ⟨m,hm⟩ := h.1.exists_pow_eq (h.2.1 x) (h.2.1 y)
    exact ⟨⟨m % Fintype.card V, Nat.mod_lt _ (by omega)⟩,by simpa [modp] using hm⟩
  intro i
  have one : (1 : Fin (Fintype.card V)).val = 1 := by
    simpa using (Fin.val_natCast 1 (Fintype.card V)).trans (Nat.mod_eq_of_lt hn)
  simp only [finRotate_apply,Fin.val_add,one,modp,pow_succ',Perm.mul_apply]

/-- The moment is positive for *any* covering family, including ones
with repeated arcs or repeated cycles. -/
theorem positivity_of_cover {V : Type} [Fintype V] {T : Digraph V}
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (C : Fin k → Perm V)
    (ha : ∀ i, IsHamiltonCycle T (C i)) (hc : ∀ x y, T.Adj x y → ∃ i, C i x = y) :
    let n := Fintype.card V
    let E := (univ : Finset (V × V)).filter fun b => T.Adj b.1 b.2
    let W := {w : Fin n → V // ∀ i, T.Adj (w i) (w (finRotate n i))}
    let R := fun (w : W) (b : V × V) => ∃ i, (w.val i, w.val (finRotate n i)) = b
    let S := fun (w : W) (x : V) => ∃ i, w.val i = x
    0 < ∑ t ∈ E.powerset, (-1 : ℤ)^t.card *
      (∑ u ∈ (univ : Finset V).powerset, (-1 : ℤ)^u.card *
        Nat.card {w : W // (∀ b ∈ t, ¬ R w b) ∧ (∀ x ∈ u, ¬ S w x)})^k := by
  intro n E W R S
  rw [← double_count moment E univ R S k]
  choose w sur step using fun i => cyclic_word hn (C i) (ha i)
  have arc (i j) : T.Adj (w i j) (w i (finRotate n j)) := by
    rw [step i]
    exact (ha i).2.2 _
  let g : Fin k → {w : W // ∀ c ∈ (univ : Finset V), S w c} :=
    fun i => ⟨⟨w i,arc i⟩,fun x _ => sur i x⟩
  rw [Int.natCast_pos]
  refine Nat.card_pos_iff.mpr ⟨⟨⟨g,?_⟩⟩,inferInstance⟩
  rintro ⟨x,y⟩ hb
  obtain ⟨i,hi⟩ := hc x y (mem_filter.mp hb).2
  obtain ⟨j,hj⟩ := sur i x
  refine ⟨i,j,?_⟩
  change (w i j,w i (finRotate n j)) = (x,y)
  rw [step i,hj,hi]

theorem main : H1 → H2 → type_of% @OMA.S_kelly_regular_tournament_hamilton_decomposition.main := by
  intro h1 h2 V inst T h
  by_cases hn : 2 ≤ Fintype.card V
  · obtain ⟨C,ha,hc⟩ := extract h1 h hn _ (h2 V T h hn)
    exact ⟨C,ha,fun x => (cover_rows h C ha hc x).2 rfl⟩
  have zero : (Fintype.card V-1)/2 = 0 := by omega
  rw [zero]
  refine ⟨Fin.elim0,fun i => i.elim0,?_⟩
  intro x y a
  have ne : x ≠ y := by rintro rfl; exact h.1.1 _ _ a a
  exact (hn (Fintype.one_lt_card_iff.mpr ⟨x,y,ne⟩)).elim

theorem exact_criterion :
    (type_of% @OMA.S_kelly_regular_tournament_hamilton_decomposition.main) ↔ H2 := by
  refine ⟨?_,main moment⟩
  intro kelly V inst T h hn
  obtain ⟨C,ha,hc⟩ := kelly V T h
  exact (positivity_of_cover hn C ha (fun x y a => (hc x y a).exists)).ne'


/-- Any lower degree correction may be chosen after inspecting T.
For example it can be used to annihilate frequently occurring values
of the inner walk count, without changing the critical moment. -/
theorem lower_correction {V : Type} [Fintype V] {T : Digraph V} (h : IsRegularTournament T)
    (hn : 2 ≤ Fintype.card V) (c : ℕ → ℤ) :
    let n := Fintype.card V
    let E := (univ : Finset (V × V)).filter fun b => T.Adj b.1 b.2
    let W := {w : Fin n → V // ∀ i, T.Adj (w i) (w (finRotate n i))}
    let R := fun (w : W) (b : V × V) => ∃ i, (w.val i, w.val (finRotate n i)) = b
    let S := fun (w : W) (x : V) => ∃ i, w.val i = x
    let k := (n-1)/2
    let a := fun t : Finset (V × V) =>
      ∑ u ∈ (univ : Finset V).powerset, (-1 : ℤ)^u.card *
        Nat.card {w : W // (∀ b ∈ t, ¬ R w b) ∧ (∀ x ∈ u, ¬ S w x)}
    (∑ t ∈ E.powerset, (-1 : ℤ)^t.card *
      (a t ^ k + ∑ j ∈ range k, c j * a t ^ j)) =
      ∑ t ∈ E.powerset, (-1 : ℤ)^t.card * a t ^ k := by
  intro n E W R S k a
  simp only [mul_add, sum_add_distrib, mul_sum]
  apply add_eq_left.mpr
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  have z : (∑ t ∈ E.powerset, (-1 : ℤ)^t.card * a t ^ j) = 0 :=
    vanishing h hn j (mem_range.mp hj)
  calc
    _ = c j * ∑ t ∈ E.powerset, (-1 : ℤ)^t.card * a t ^ j := by
      rw [mul_sum]
      exact sum_congr rfl fun t _ => mul_left_comm _ _ _
    _ = 0 := by rw [z,mul_zero]

end OMA.R_kelly_regular_tournament_hamilton_decomposition_R2


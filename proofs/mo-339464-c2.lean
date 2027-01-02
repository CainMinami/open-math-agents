import OMAStatements.S_mo_339464_c2

namespace OMA.P_mo_339464_c2

open Finset Polynomial OMA.S_mo_339464_c2

/- 容斥与同构不变性部分取自 @romechenko 的 mo-339464 证明。 -/
/-! ### Part 1: Inclusion-exclusion formula for chromaticPolynomial -/

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ F ∈ s.powerset, (-1 : ℤ) ^ F.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hmap :
          ∑ F ∈ t.powerset.image (insert a), (-1 : ℤ) ^ F.card =
            - ∑ F ∈ t.powerset, (-1 : ℤ) ^ F.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun F hF => ?_
          have haF : a ∉ F := fun h => ha (Finset.mem_powerset.mp hF h)
          rw [Finset.card_insert_of_notMem haF, pow_succ]
          ring
        · intro F1 hF1 F2 hF2 heq
          have ha1 : a ∉ F1 := fun h => ha (Finset.mem_powerset.mp hF1 h)
          have ha2 : a ∉ F2 := fun h => ha (Finset.mem_powerset.mp hF2 h)
          have h1 := congrArg (fun u => u.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h1
      rw [hmap, add_neg_cancel]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro F hF1 hF2
      rcases Finset.mem_image.mp hF2 with ⟨G, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hF1 (Finset.mem_insert_self a G))

lemma graph_adj_iff_of_sub {n : ℕ} {E : Finset (Fin n × Fin n)} (hE : E ⊆ possibleEdges n)
    {i j : Fin n} :
    (graph E).Adj i j ↔ (i, j) ∈ E ∨ (j, i) ∈ E := by
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with h1 | h2
    · have := (Finset.mem_filter.mp (hE h1)).2
      exact ne_of_lt this
    · have := (Finset.mem_filter.mp (hE h2)).2
      exact ne_of_gt this

def coloringEquiv {n k : ℕ} (E : Finset (Fin n × Fin n)) :
    (graph E).Coloring (Fin k) ≃
      {c : Fin n → Fin k // ∀ i j, (graph E).Adj i j → c i ≠ c j} where
  toFun c := ⟨c, fun _ _ h => c.map_rel h⟩
  invFun c := SimpleGraph.Coloring.mk c.1 (fun h => c.2 _ _ h)
  left_inv c := by ext x; rfl
  right_inv c := by ext x; rfl

def constantOnEdgesEquiv {n k : ℕ} (F : Finset (Fin n × Fin n)) :
    {c : Fin n → Fin k // ∀ e ∈ F, c e.1 = c e.2} ≃
      ((graph F).ConnectedComponent → Fin k) where
  toFun c := fun q =>
    Quot.lift c.1 (fun u v hreach => by
      obtain ⟨w⟩ := hreach
      induction w with
      | nil => rfl
      | @cons a b d had _ ih =>
        have hab : c.1 a = c.1 b := by
          rcases had.2 with h1 | h2
          · exact c.2 (a, b) h1
          · exact (c.2 (b, a) h2).symm
        exact hab.trans ih) q
  invFun g := ⟨fun i => g ((graph F).connectedComponentMk i), fun e he => by
    by_cases h : e.1 = e.2
    · rw [h]
    · have hadj : (graph F).Adj e.1 e.2 := ⟨h, Or.inl he⟩
      exact congrArg g (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)⟩
  left_inv c := by
    ext i
    rfl
  right_inv g := by
    funext q
    induction q using Quot.ind with
    | _ i => rfl

lemma card_constantOnEdges {n k : ℕ} (F : Finset (Fin n × Fin n)) :
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ e ∈ F, c e.1 = c e.2).card =
      k ^ Nat.card (graph F).ConnectedComponent := by
  classical
  have h1 :
      (Finset.univ.filter fun c : Fin n → Fin k => ∀ e ∈ F, c e.1 = c e.2).card =
        Nat.card {c : Fin n → Fin k // ∀ e ∈ F, c e.1 = c e.2} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h1, Nat.card_congr (constantOnEdgesEquiv F), Nat.card_fun, Nat.card_fin]

theorem part1 (n : ℕ) (E : Finset (Fin n × Fin n)) (hE : E ⊆ possibleEdges n) (k : ℕ) :
    (chromaticPolynomial E).eval (k : ℤ) = (Nat.card ((graph E).Coloring (Fin k)) : ℤ) := by
  classical
  have heval :
      (chromaticPolynomial E).eval (k : ℤ) =
        ∑ F ∈ E.powerset, (-1 : ℤ) ^ F.card * (k : ℤ) ^ Nat.card (graph F).ConnectedComponent := by
    unfold chromaticPolynomial
    simp [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [heval]
  have hcard :
      Nat.card ((graph E).Coloring (Fin k)) =
        (Finset.univ.filter fun c : Fin n → Fin k => E.filter (fun e => c e.1 = c e.2) = ∅).card := by
    rw [Nat.card_congr (coloringEquiv E), Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.filter_eq_empty_iff]
    constructor
    · intro hc e he
      exact hc e.1 e.2 ((graph_adj_iff_of_sub hE).mpr (Or.inl he))
    · intro hc i j hij
      rcases (graph_adj_iff_of_sub hE).mp hij with h1 | h2
      · exact hc h1
      · exact Ne.symm (hc h2)
  rw [hcard]
  have hlhs :
      ((Finset.univ.filter fun c : Fin n → Fin k => E.filter (fun e => c e.1 = c e.2) = ∅).card : ℤ) =
        ∑ c : Fin n → Fin k,
          ∑ F ∈ (E.filter fun e => c e.1 = c e.2).powerset, (-1 : ℤ) ^ F.card := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_powerset_neg_one_pow]
    split_ifs <;> simp
  rw [hlhs]
  have hswap :
      (∑ c : Fin n → Fin k, ∑ F ∈ (E.filter fun e => c e.1 = c e.2).powerset, (-1 : ℤ) ^ F.card) =
        ∑ F ∈ E.powerset,
          (-1 : ℤ) ^ F.card *
            ((Finset.univ.filter fun c : Fin n → Fin k => ∀ e ∈ F, c e.1 = c e.2).card : ℤ) := by
    have hinner :
        ∀ c : Fin n → Fin k,
          (∑ F ∈ (E.filter fun e => c e.1 = c e.2).powerset, (-1 : ℤ) ^ F.card) =
            ∑ F ∈ E.powerset, if ∀ e ∈ F, c e.1 = c e.2 then (-1 : ℤ) ^ F.card else 0 := by
      intro c
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext F
      constructor
      · intro hF
        have hsub := Finset.mem_powerset.mp hF
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he =>
          (Finset.mem_filter.mp (hsub he)).1, fun e he => (Finset.mem_filter.mp (hsub he)).2⟩
      · intro hF
        rcases Finset.mem_filter.mp hF with ⟨h1, h2⟩
        exact Finset.mem_powerset.mpr fun e he =>
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp h1 he, h2 e he⟩
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [card_constantOnEdges F, Nat.cast_pow]

/-! ### Graph-theoretic lemmas for the linear chromatic coefficient -/

noncomputable def linCoeff {n : ℕ} (E : Finset (Fin n × Fin n)) : ℤ :=
  (chromaticPolynomial E).coeff 1

lemma poly_eq_of_nat_eval {P Q : ℤ[X]} (h : ∀ k : ℕ, P.eval (k : ℤ) = Q.eval (k : ℤ)) :
    P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let r := (P - Q).roots
  have hinf : Set.Infinite (Set.range (Nat.cast : ℕ → ℤ)) :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨z, ⟨k, rfl⟩, hnotmem⟩ := hinf.exists_notMem_finset r.toFinset
  apply hnotmem
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
    Polynomial.eval_sub, h k, sub_self]

lemma linCoeff_iso {n : ℕ} {E1 E2 : Finset (Fin n × Fin n)}
    (h1 : E1 ⊆ possibleEdges n) (h2 : E2 ⊆ possibleEdges n)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i j, (graph E1).Adj i j ↔ (graph E2).Adj (σ i) (σ j)) :
    linCoeff E1 = linCoeff E2 := by
  unfold linCoeff
  congr 1
  apply poly_eq_of_nat_eval
  intro k
  rw [part1 n E1 h1 k, part1 n E2 h2 k]
  congr 1
  refine Nat.card_congr ((coloringEquiv E1).trans ?_)
  refine Equiv.trans ?_ (coloringEquiv E2).symm
  exact
    { toFun := fun c => ⟨fun j => c.1 (σ.symm j), fun i j hij => by
        apply c.2
        rw [hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hij⟩
      invFun := fun c => ⟨fun i => c.1 (σ i), fun i j hij => c.2 (σ i) (σ j) ((hσ i j).mp hij)⟩
      left_inv := fun c => by ext i; simp
      right_inv := fun c => by ext j; simp }

lemma covers (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ E ⊆ possibleEdges n, graph E = G := by
  classical
  let E := (possibleEdges n).filter fun e => G.Adj e.1 e.2
  have sub : E ⊆ possibleEdges n := filter_subset _ _
  refine ⟨E, sub, ?_⟩
  ext i j
  rw [graph_adj_iff_of_sub sub]
  simp only [E, possibleEdges, mem_filter, mem_univ, true_and]
  constructor
  · rintro (h | h)
    · exact h.2
    · exact h.2.symm
  · intro h
    rcases lt_or_gt_of_ne h.ne with hij | hji
    · exact Or.inl ⟨hij, h⟩
    · exact Or.inr ⟨hji, h.symm⟩

/- F 记录已强制同色的边。transform F E 对 E 的子集作带符号求和。 -/
variable {n : ℕ}
abbrev Edge (n : ℕ) := Fin n × Fin n

def states (F : Finset (Edge n)) : Finset (Fin n → Fin 2) :=
  univ.filter fun c => ∀ e ∈ F, c e.1 = c e.2

def weight (F : Finset (Edge n)) : ℤ := if (states F).card = 2 then 1 else 0

def transform (F E : Finset (Edge n)) : ℤ :=
  ∑ G ∈ E.powerset, (-1 : ℤ) ^ G.card * weight (F ∪ G)

def rows : List (Edge n) → List (Finset (Edge n))
  | [] => [∅]
  | e :: es => let r := rows es; r ++ r.map (insert e)

lemma map_set {α β : Type} [DecidableEq α] [DecidableEq β] (l : List α) (f : α → β) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext b
  simp

lemma rows_set (es : List (Edge n)) : (rows es).toFinset = es.toFinset.powerset := by
  induction es with
  | nil => simp [rows]
  | cons e es ih => simp [rows, map_set, ih, Finset.powerset_insert]

lemma zip_sub {α : Type} (l : List α) (f g : α → ℤ) :
    List.zipWith (· - ·) (l.map f) (l.map g) = l.map fun a => f a - g a := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma transform_insert (F E : Finset (Edge n)) (e : Edge n) (he : e ∉ E) :
    transform F (insert e E) = transform F E - transform (insert e F) E := by
  unfold transform
  rw [Finset.sum_powerset_insert he, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun G hG => ?_
  have h : e ∉ G := fun hm => he (mem_powerset.mp hG hm)
  have hu : F ∪ insert e G = insert e F ∪ G := by ext; simp
  rw [card_insert_of_notMem h, pow_succ, hu]
  ring

lemma table_eq (es : List (Edge n)) (hd : es.Nodup) (F : Finset (Edge n)) :
    table es (states F) = (rows es).map (transform F) := by
  induction es generalizing F with
  | nil => simp [table, rows, transform, weight]
  | cons e es ih =>
    obtain ⟨he, hd⟩ := List.nodup_cons.mp hd
    have hs : ((states F).filter fun c => c e.1 = c e.2) = states (insert e F) := by
      ext c
      simp [states, and_comm]
    simp only [table, hs, ih hd, zip_sub, rows, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro E hE
    have hm : E ∈ (rows es).toFinset := List.mem_toFinset.mpr hE
    rw [rows_set, mem_powerset] at hm
    exact (transform_insert F E e (fun h => he (List.mem_toFinset.mp (hm h)))).symm

lemma transform_eq (E : Finset (Edge n)) :
    transform ∅ E = (chromaticPolynomial E).coeff 1 := by
  unfold transform chromaticPolynomial
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [empty_union, Polynomial.coeff_C_mul_X_pow]
  unfold weight states
  rw [card_constantOnEdges]
  have h (m : ℕ) : 2 ^ m = (2 : ℕ) ↔ m = 1 := by
    constructor
    · intro hm
      apply Nat.pow_right_injective (by decide : 2 ≤ 2)
      simpa using hm
    · rintro rfl
      simp
  simp only [h, show (1 = Nat.card (graph G).ConnectedComponent) ↔ (Nat.card (graph G).ConnectedComponent = 1) from eq_comm]
  split <;> simp

lemma ordered_spec {α : Type} [LinearOrder α] [DecidableEq α] (s : Finset α) :
    (ordered s).Nodup ∧ (ordered s).toFinset = s := by
  simp [ordered]

lemma count_eq (n : ℕ) : classCount n = answer n := by
  let _ : LinearOrder (Fin n × Fin n) := LinearOrder.lift' toLex toLex.injective
  obtain ⟨hd, hs⟩ := @ordered_spec _ _ (inferInstanceAs (DecidableEq (Edge n))) (possibleEdges n)
  have h := table_eq _ hd ∅
  rw [show states (∅ : Finset (Edge n)) = univ by simp [states]] at h
  unfold answer classCount
  rw [h, map_set, rows_set, hs, show transform (∅ : Finset (Edge n)) =
    (fun E => (chromaticPolynomial E).coeff 1) from funext transform_eq]

end OMA.P_mo_339464_c2

open OMA.P_mo_339464_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_339464_c2.main := by
  exact ⟨covers, part1, fun _ _ _ => linCoeff_iso, count_eq⟩

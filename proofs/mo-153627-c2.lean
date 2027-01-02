import OMAStatements.S_mo_153627_c2

namespace OMA.S_mo_153627_c2
open Set Pointwise Matrix
open Computability
variable {ι : Type} [DecidableEq ι]

private theorem counts_zero : counts (0 : RegularExpression ι) = ∅ :=
  image_empty _

private theorem counts_one : counts (1 : RegularExpression ι) = {0} :=
  image_singleton

private theorem counts_char (a : ι) : counts (.char a) = {Pi.single a 1} :=
  image_singleton.trans <| congrArg _ <| funext fun i => by
    simp [List.count_singleton, Pi.single_apply, @eq_comm _ a]

private theorem counts_plus (p q : RegularExpression ι) :
    counts (.plus p q) = counts p ∪ counts q :=
  image_union ..

private theorem counts_comp (p q : RegularExpression ι) :
    counts (.comp p q) = counts p + counts q :=
  image_image2_distrib fun _ _ => funext fun _ => List.count_append

private theorem counts_star (p : RegularExpression ι) :
    counts (.star p) = (AddSubmonoid.closure (counts p) : Set (ι → ℕ)) := by
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨ws, rfl, hws⟩ := Language.mem_kstar.1 hw
    rw [show (fun i => ws.flatten.count i) = (ws.map fun u i => u.count i).sum by
      funext i; simp [Pi.list_sum_apply, List.count_flatten, Function.comp_def]]
    exact list_sum_mem (List.forall_mem_map.2 fun u hu =>
      AddSubmonoid.subset_closure ⟨u, hws u hu, rfl⟩)
  · induction hv using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact ⟨w, le_kstar (a := p.matches') hw, rfl⟩
    | zero => exact ⟨[], Language.nil_mem_kstar _, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨u, hu, rfl⟩ := hy
      exact ⟨w ++ u, (kstar_mul_kstar p.matches').le (Language.append_mem_mul hw hu),
        funext fun _ => List.count_append⟩

private theorem counts_semi (r : RegularExpression ι) : IsSemilinearSet (counts r) := by
  induction r with
  | zero => exact .of_finite (finite_empty.image _)
  | epsilon => exact .of_finite ((finite_singleton _).image _)
  | char => exact .of_finite ((finite_singleton _).image _)
  | plus p q hp hq => exact counts_plus p q ▸ hp.union hq
  | comp p q hp hq => exact counts_comp p q ▸ hp.add hq
  | star p hp => exact counts_star p ▸ hp.closure

variable [Fintype ι]

private theorem singleton_counts (v : ι → ℕ) :
    ∃ r : RegularExpression ι, counts r = {v} := by
  let M : AddSubmonoid (ι → ℕ) := ⟨⟨{v | ∃ r : RegularExpression ι, counts r = {v}},
    fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨.comp p q, by rw [counts_comp, hp, hq, singleton_add_singleton]⟩⟩,
    _, counts_one⟩
  show v ∈ M
  rw [← Finset.univ_sum_single v]
  refine sum_mem fun a _ => ?_
  rw [← mul_one (v a), ← smul_eq_mul, Pi.single_smul']
  exact nsmul_mem (show _ ∈ M from ⟨_, counts_char a⟩) _

private theorem sUnion_counts {S : Set (Set (ι → ℕ))} (hS : S.Finite) (h : S ⊆ range counts) :
    ⋃₀ S ∈ range counts :=
  SupClosed.sSup_mem (fun _ ⟨p, hp⟩ _ ⟨q, hq⟩ => ⟨.plus p q, hp ▸ hq ▸ counts_plus p q⟩) hS
    ⟨_, counts_zero⟩ h

private theorem semi_counts {s : Set (ι → ℕ)} (hs : IsSemilinearSet s) :
    ∃ r : RegularExpression ι, counts r = s := by
  obtain ⟨S, hS, ht, rfl⟩ := hs
  refine sUnion_counts hS fun t h => ?_
  obtain ⟨a, b, hb, rfl⟩ := ht t h
  obtain ⟨p, hp⟩ := singleton_counts a
  obtain ⟨q, hq⟩ : b ∈ range counts := by
    simpa using sUnion_counts (hb.image singleton)
      (image_subset_iff.2 fun v _ => singleton_counts v)
  exact ⟨.comp p (.star q), by rw [counts_comp, counts_star, hp, hq, singleton_add]; rfl⟩

private theorem linear_iff {s : Set (ι → ℕ)} : LinearDioph s ↔ IsSemilinearSet s := by
  constructor
  · rintro ⟨S, hS, rfl, ht⟩
    refine .sUnion hS fun t h => ?_
    obtain ⟨n, ρ, hρ, a, b, A, B, rfl⟩ := ht t h
    exact (Nat.isSemilinearSet_setOfPred_mulVec_eq a b A B).proj
  · rintro ⟨S, hS, ht, rfl⟩
    refine ⟨S, hS, rfl, fun t h => ?_⟩
    obtain ⟨a, n, A, rfl⟩ := Nat.isLinearSet_iff_exists_matrix.1 (ht t h)
    refine ⟨n, ι, inferInstance, a, 0, fromCols 0 A, fromCols 1 0, ?_⟩
    simp

private theorem semi_dioph {s : Set (ι → ℕ)} (hs : IsSemilinearSet s) : Dioph s := by
  obtain ⟨S, hS, ht, rfl⟩ := hs
  refine SupClosed.sSup_mem (s := {t | Dioph t}) (fun _ h _ h' => h.union h') hS
    (Dioph.of_no_dummies _ 1 (by simp)) fun t h => ?_
  obtain ⟨a, n, A, rfl⟩ := Nat.isLinearSet_iff_exists_matrix.1 (ht t h)
  refine ⟨Fin n, ∑ i, (Poly.const (a i) + ∑ j, Poly.const (A i j) * Poly.proj (.inr j)
    - Poly.proj (.inl i)) ^ 2, fun v => exists_congr fun z => ?_⟩
  let e : Poly (ι ⊕ Fin n) →+* ℤ :=
    ⟨⟨⟨fun p => p (Sum.elim v z), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  change _ ↔ e _ = 0
  simp only [map_sum, map_pow, map_sub, map_add, map_mul]
  simp [show ∀ p, e p = p (Sum.elim v z) from fun _ => rfl, Finset.sum_eq_zero_iff_of_nonneg, sq_nonneg, sub_eq_zero, funext_iff, mulVec,
    dotProduct]
  norm_cast

private theorem primSum {α δ : Type} [Primcodable α] (I : Finset δ) (g : δ → α → ℕ)
    (h : ∀ i, Primrec (g i)) : Primrec fun x => ∑ i ∈ I, g i x := by
  classical
  induction I using Finset.induction with
  | empty => exact .const 0
  | insert i I hi ih => simpa [hi] using Primrec.nat_add.comp (h i) ih

private theorem primClosure (t : Finset (ι → ℕ)) {α : Type} [Primcodable α] (u : α → ι → ℕ)
    (hu : ∀ i, Primrec fun x => u x i) :
    PrimrecPred fun x => u x ∈ AddSubmonoid.closure (t : Set (ι → ℕ)) := by
  induction t using Finset.induction generalizing α with
  | empty =>
    exact (Primrec.eq.comp (primSum Finset.univ _ hu) (.const 0)).of_eq (by simp [funext_iff])
  | insert g t _ ih =>
    have h : PrimrecRel fun (n : ℕ) x =>
        ∑ i, (n * g i - u x i) = 0 ∧ u x - n • g ∈ AddSubmonoid.closure (t : Set (ι → ℕ)) :=
      (Primrec.eq.comp (primSum Finset.univ _ fun i => Primrec.nat_sub.comp
          (Primrec.nat_mul.comp .fst (.const _)) ((hu i).comp .snd)) (.const 0)).and
        (ih (fun p : ℕ × α => u p.2 - p.1 • g) fun i => Primrec.nat_sub.comp ((hu i).comp .snd)
          (Primrec.nat_mul.comp .fst (.const _)))
    refine (h.exists_mem_list.comp (Primrec.list_range.comp
      (Primrec.succ.comp (primSum Finset.univ _ hu))) .id).of_eq fun x => ?_
    simp only [List.mem_range, Nat.lt_succ_iff, id_eq, Finset.sum_eq_zero_iff, Finset.mem_univ,
      true_implies, Nat.sub_eq_zero_iff_le]
    generalize u x = v
    rw [Finset.coe_insert, insert_eq, AddSubmonoid.closure_union, AddSubmonoid.mem_sup]
    simp only [AddSubmonoid.mem_closure_singleton, exists_exists_eq_and]
    constructor
    · rintro ⟨n, _, h1, h2⟩
      exact ⟨n, _, h2, add_tsub_cancel_of_le h1⟩
    · rintro ⟨n, z, hz, rfl⟩
      rcases eq_or_ne g 0 with rfl | hg
      · exact ⟨0, zero_le, by simp, by simpa⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
      refine ⟨n, (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hi)).trans
        ((Nat.le_add_right _ _).trans (Finset.single_le_sum (f := n • g + z)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))), fun _ => Nat.le_add_right _ _, ?_⟩
      rwa [add_tsub_cancel_left]

private theorem primSemi {s : Set (ι → ℕ)} (hs : IsSemilinearSet s) {α : Type} [Primcodable α]
    (u : α → ι → ℕ) (hu : ∀ i, Primrec fun x => u x i) : PrimrecPred fun x => u x ∈ s := by
  obtain ⟨S, hS, ht, rfl⟩ := hs
  refine SupClosed.sSup_mem (s := {t | PrimrecPred fun x => u x ∈ t}) (fun _ h _ h' => h.or h') hS
    ((Primrec.eq.comp (.const (0 : ℕ)) (.const 1)).of_eq (by simp)) fun t h => ?_
  obtain ⟨a, b, hb, rfl⟩ := ht t h
  lift b to Finset (ι → ℕ) using hb
  refine ((Primrec.eq.comp (primSum Finset.univ _ fun i =>
    Primrec.nat_sub.comp (.const (a i)) (hu i)) (.const 0)).and
    (primClosure b (fun x => u x - a) fun i =>
      Primrec.nat_sub.comp (hu i) (.const _))).of_eq fun x => ?_
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, Nat.sub_eq_zero_iff_le,
    mem_vadd_set, vadd_eq_add]
  generalize u x = v
  exact ⟨fun ⟨h1, h2⟩ => ⟨_, h2, add_tsub_cancel_of_le h1⟩,
    fun ⟨y, hy, e⟩ => e ▸ ⟨fun _ => Nat.le_add_right _ _, by rwa [add_tsub_cancel_left]⟩⟩

private theorem semi_function {k m : ℕ} {f : (Fin k → ℕ) → Fin m → ℕ}
    (hs : IsSemilinearSet (graph f)) :
    Primrec f ∧ ∃ C : ℕ, ∀ x j, f x j ≤ C * (1 + ∑ i, x i) := by
  have ⟨D, hD⟩ : ∃ D : ℕ, ∀ v ∈ graph f, ∑ j, v (.inr j) ≤ D * (1 + ∑ i, v (.inl i)) := by
    obtain ⟨S, hS, ht, e⟩ := hs
    have lin : ∀ t ∈ S, ∃ C : ℕ, ∀ v ∈ t, ∑ j, v (.inr j) ≤ C * (1 + ∑ i, v (.inl i)) := by
      intro t h
      have hsub : t ⊆ graph f := e ▸ subset_sUnion_of_mem h
      obtain ⟨a, b, hb, rfl⟩ := ht t h
      have mem : ∀ w ∈ AddSubmonoid.closure b, f ((a + w) ∘ Sum.inl) = (a + w) ∘ Sum.inr :=
        fun w hw => hsub (vadd_mem_vadd_set hw)
      lift b to Finset (Fin k ⊕ Fin m → ℕ) using hb
      have key : ∀ w ∈ AddSubmonoid.closure (b : Set (Fin k ⊕ Fin m → ℕ)),
          ∑ j, w (.inr j) ≤ (∑ g ∈ b, ∑ j, g (.inr j)) * ∑ i, w (.inl i) := by
        intro w hw
        induction hw using AddSubmonoid.closure_induction with
        | mem g hg =>
          rcases Nat.eq_zero_or_pos (∑ i, g (.inl i)) with h0 | h0
          · have h1 := mem g (AddSubmonoid.subset_closure hg)
            rw [show (a + g) ∘ Sum.inl = a ∘ Sum.inl from funext fun i => by
                simp [Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ i)],
              show f (a ∘ Sum.inl) = a ∘ Sum.inr from add_zero a ▸ mem 0 (zero_mem _)] at h1
            simp [show ∀ j, g (.inr j) = 0 from fun j => by simpa using congrFun h1 j]
          · exact (Finset.single_le_sum (f := fun g => ∑ j, g (.inr j)) (fun _ _ => Nat.zero_le _)
              hg).trans (Nat.le_mul_of_pos_right _ h0)
        | zero => simp
        | add x y _ _ hx hy =>
          simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
          exact add_le_add hx hy
      refine ⟨∑ j, a (.inr j) + ∑ g ∈ b, ∑ j, g (.inr j), ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      simp only [vadd_eq_add, Pi.add_apply, Finset.sum_add_distrib]
      rw [add_mul]
      exact add_le_add (Nat.le_mul_of_pos_right _ (by omega))
        ((key w hw).trans (Nat.mul_le_mul_left _ (by omega)))
    have := hS.to_subtype
    choose C hC using fun t : S => lin t t.2
    obtain ⟨D, hD⟩ := (finite_range C).bddAbove
    rw [e]
    exact ⟨D, fun v ⟨t, h, hv⟩ => (hC ⟨t, h⟩ v hv).trans (Nat.mul_le_mul_right _ (hD ⟨_, rfl⟩))⟩
  have le : ∀ x j, f x j ≤ D * (1 + ∑ i, x i) := fun x j =>
    (Finset.single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (hD (Sum.elim x (f x)) rfl)
  refine ⟨Primrec.fin_curry.2
    ((Primrec.fin_curry₁ (f := fun j x => f x j)).2 fun j => ?_).swap, D, le⟩
  refine Primrec.of_graph ⟨fun x => D * (1 + ∑ i, x i), Primrec.nat_mul.comp (.const D)
    (Primrec.nat_add.comp (.const 1) (primSum Finset.univ _ fun i =>
      Primrec.fin_app.comp .id (.const i))), fun x => le x j⟩ ?_
  refine (primSemi (hs.image (LinearMap.funLeft ℕ ℕ (Sum.map id fun _ : Unit => j)))
    (fun p : (Fin k → ℕ) × ℕ => Sum.elim p.1 fun _ => p.2) fun i => ?_).of_eq fun p => ?_
  · rcases i with i | _
    exacts [Primrec.fin_app.comp .fst (.const i), .snd]
  constructor
  · rintro ⟨v, hv, e⟩
    rw [show p.1 = v ∘ Sum.inl from funext fun i => (congrFun e (.inl i)).symm,
      show p.2 = v (.inr j) from (congrFun e (.inr ())).symm]
    exact congrFun hv j
  · exact fun h => ⟨Sum.elim p.1 (f p.1), rfl, by ext (_ | _); exacts [rfl, h]⟩

end OMA.S_mo_153627_c2

open OMA.S_mo_153627_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_153627_c2.main := by
  intro k m f
  have h : UnaryRational f ↔ IsSemilinearSet (graph f) :=
    ⟨fun ⟨r, hr⟩ => hr ▸ counts_semi r, semi_counts⟩
  exact ⟨h.trans linear_iff.symm,
    h.trans FirstOrder.Language.presburger.definable_iff_isSemilinearSet.symm,
    fun hr => ⟨semi_dioph (h.mp hr), semi_function (h.mp hr)⟩⟩

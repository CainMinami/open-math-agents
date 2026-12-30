import OMAReductions.R_oeis_a345453_R1_H1_R1_H1_R1

namespace OptimistSupportBijection

open OMA.S_oeis_a345453 (count step)
open Finset

private def activePositions {n : ℕ} (f : Fin n → Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => f i != i

private lemma idxOf_map_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n)
    (l : List (Fin m)) (i : Fin m) : (l.map e).idxOf (e i) = l.idxOf i := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : a = i
    · subst h
      simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (e.injective.ne h), List.idxOf_cons_ne _ h, ih]

private lemma activePositions_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin n → Fin n} {g : Fin m → Fin m}
    (hin : ∀ i, f (e i) = e (g i)) (hout : ∀ x ∉ Set.range e, f x = x) :
    activePositions f = (activePositions g).map e := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact ((List.pairwise_lt_finRange n).filter _).imp le_of_lt
  · exact (((List.pairwise_lt_finRange m).filter _).map e
      (fun _ _ h => e.strictMono h)).imp le_of_lt
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact (List.nodup_finRange n).filter _
  · exact ((List.nodup_finRange m).filter _).map e.injective
  ext x
  simp only [List.mem_toFinset, List.mem_map, activePositions, List.mem_filter,
    List.mem_finRange, true_and, bne_iff_ne]
  constructor
  · intro hx
    have hmem : x ∈ Set.range e := by
      by_contra h
      exact hx (hout x h)
    obtain ⟨i, rfl⟩ := hmem
    exact ⟨i, by simpa only [hin, e.injective.ne_iff] using hx, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact hin i ▸ e.injective.ne hi

private lemma step_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin n → Fin n} {g : Fin m → Fin m}
    (hin : ∀ i, f (e i) = e (g i)) (hout : ∀ x ∉ Set.range e, f x = x) :
    (∀ i, step f (e i) = e (step g i)) ∧ (∀ x ∉ Set.range e, step f x = x) := by
  let A := activePositions g
  have hpos : ((List.finRange n).filter fun i => f i != i) = A.map e :=
    activePositions_orderEmb e hin hout
  have hsmall : ((List.finRange m).filter fun i => g i != i) = A := rfl
  have hlet : (A.map e).map f = (A.map g).map e := by
    simp only [List.map_map, Function.comp_def, hin]
  constructor
  · intro i
    simp only [step, hpos, hsmall, List.head?_map]
    cases h : A.head? with
    | none => simpa only [Option.map_none] using hin i
    | some first =>
      simp only [Option.map_some, hin, e.injective.eq_iff, List.length_map,
        idxOf_map_orderEmb, hlet, List.getD_map]
      split <;> rfl
  · intro x hx
    simp only [step, hpos]
    cases (A.map e).head? <;> simp only [hout x hx, if_true]

private lemma isLeast_orderEmb {m n k : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin n → Fin n} {g : Fin m → Fin m}
    (hin : ∀ i, f (e i) = e (g i)) (hout : ∀ x ∉ Set.range e, f x = x) :
    IsLeast {t : ℕ | (step^[t]) f = id} k ↔ IsLeast {t : ℕ | (step^[t]) g = id} k := by
  have hiter (t : ℕ) : (∀ i, (step^[t]) f (e i) = e ((step^[t]) g i)) ∧
      (∀ x ∉ Set.range e, (step^[t]) f x = x) := by
    induction t with
    | zero => exact ⟨hin, hout⟩
    | succ t ih =>
      simpa only [Function.iterate_succ_apply'] using step_orderEmb e ih.1 ih.2
  have hset : {t : ℕ | (step^[t]) f = id} = {t : ℕ | (step^[t]) g = id} := by
    ext t
    constructor
    · intro ht
      funext i
      exact e.injective (((hiter t).1 i).symm.trans (congrFun ht (e i)))
    · intro ht
      funext x
      by_cases hx : x ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hx
        exact ((hiter t).1 i).trans (congrArg e (congrFun ht i))
      · exact (hiter t).2 x hx
  rw [hset]

private lemma mem_support_apply_iff {n : ℕ} {p : Equiv.Perm (Fin n)} {s : Finset (Fin n)}
    (hs : p.support = s) (x : Fin n) : p x ∈ s ↔ x ∈ s := by
  rw [← hs, Equiv.Perm.mem_support, Equiv.Perm.mem_support]
  exact p.injective.ne_iff

private noncomputable def supportFiberEquiv (n k : ℕ) (s : Finset (Fin n)) :
    {p : Equiv.Perm (Fin n) //
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ p.support = s} ≃
    {q : Equiv.Perm (Fin s.card) //
      IsLeast {t : ℕ | (step^[t]) (fun i => q i) = id} k ∧ ∀ i, q i ≠ i} := by
  let iso : Fin s.card ≃o ↥s := s.orderIsoOfFin rfl
  let emb : Fin s.card ↪o Fin n :=
    iso.toOrderEmbedding.trans (OrderEmbedding.subtype fun x => x ∈ s)
  have hrange : Set.range emb = (s : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (iso i).2
    · intro hx
      exact ⟨iso.symm ⟨x, hx⟩, by simp [emb]⟩
  refine
    { toFun := fun ⟨p, hp, hs⟩ => ?_
      invFun := fun ⟨q, hq, hder⟩ => ?_
      left_inv := ?_
      right_inv := ?_ }
  · let pSub : Equiv.Perm (↥s) := p.subtypePerm (mem_support_apply_iff hs)
    let q : Equiv.Perm (Fin s.card) := (iso.toEquiv.trans pSub).trans iso.toEquiv.symm
    have hin : ∀ i, p (emb i) = emb (q i) := by
      intro i
      change p (iso i).1 = (iso (iso.symm (pSub (iso i)))).1
      rw [iso.apply_symm_apply]
      rfl
    have hout : ∀ x ∉ Set.range emb, p x = x := by
      intro x hx
      rw [hrange] at hx
      exact Equiv.Perm.notMem_support.mp (hs.symm ▸ hx)
    refine ⟨q, (isLeast_orderEmb emb hin hout).mp hp, fun i hqi => ?_⟩
    have hfix : p (emb i) = emb i := (hin i).trans (congrArg emb hqi)
    exact (Equiv.Perm.mem_support.mp (hs.symm ▸ (iso i).2)) hfix
  · let qSub : Equiv.Perm (↥s) := (iso.toEquiv.symm.trans q).trans iso.toEquiv
    let p : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype qSub
    have hin : ∀ i, p (emb i) = emb (q i) := by
      intro i
      change Equiv.Perm.ofSubtype qSub (iso i).1 = (iso (q i)).1
      rw [Equiv.Perm.ofSubtype_apply_of_mem _ (iso i).2]
      change (iso (q (iso.symm (iso i)))).1 = (iso (q i)).1
      rw [iso.symm_apply_apply]
    have hout : ∀ x ∉ Set.range emb, p x = x := by
      intro x hx
      rw [hrange] at hx
      exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx
    have hsupp : p.support = s := by
      ext x
      rw [Equiv.Perm.mem_support]
      constructor
      · intro hpx
        by_contra hx
        exact hpx (Equiv.Perm.ofSubtype_apply_of_not_mem _ hx)
      · intro hx
        have hx' : emb (iso.symm ⟨x, hx⟩) = x := congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)
        rw [← hx', hin]
        exact emb.injective.ne (hder _)
    exact ⟨p, (isLeast_orderEmb emb hin hout).mpr hq, hsupp⟩
  · rintro ⟨p, hp, hs⟩
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ s
    · change Equiv.Perm.ofSubtype _ x = p x
      rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
      simp [Equiv.Perm.subtypePerm]
    · change Equiv.Perm.ofSubtype _ x = p x
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
      exact (Equiv.Perm.notMem_support.mp (hs.symm ▸ hx)).symm
  · rintro ⟨q, hq, hder⟩
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply iso.toEquiv.injective
    dsimp only [Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    change Equiv.Perm.ofSubtype ((iso.toEquiv.symm.trans q).trans iso.toEquiv) (iso i).1 =
      (iso (q i)).1
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ (iso i).2]
    simp

theorem count_eq_sum_derangements (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), n.choose j *
      (Finset.univ.filter (fun p : Equiv.Perm (Fin j) =>
        IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i)).card)
    = count n k := by
  classical
  let D : ℕ → ℕ := fun j =>
    (Finset.univ.filter (fun p : Equiv.Perm (Fin j) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i)).card
  change (∑ j ∈ Finset.range (n + 1), n.choose j * D j) = count n k
  have hpow := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin n))) D
  simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hpow
  rw [← hpow]
  have hfiber (s : Finset (Fin n)) :
      ((Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
        IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k).filter
          fun p => p.support = s).card = D s.card := by
    rw [Finset.filter_filter, ← Fintype.card_subtype]
    simpa only [D, ← Fintype.card_subtype] using
      Fintype.card_congr (supportFiberEquiv n k s)
  calc
    ∑ s : Finset (Fin n), D s.card
        = ∑ s : Finset (Fin n),
            ((Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
              IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k).filter
                fun p => p.support = s).card := by
          refine Finset.sum_congr rfl fun s _ => (hfiber s).symm
    _ = (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
          IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k).card := by
          rw [Finset.sum_card_fiberwise_eq_card_filter]
          simp
    _ = count n k := rfl

end OptimistSupportBijection

theorem OMA.solution : OMA.R_oeis_a345453_R1_H1_R1_H1_R1.H1 :=
  fun n k _ => OptimistSupportBijection.count_eq_sum_derangements n k

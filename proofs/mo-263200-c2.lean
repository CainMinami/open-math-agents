import OMAStatements.S_mo_263200_c2
namespace Obstruction

open OMA.S_mo_263200_c2 Finset

private def flip (x : V 4) : V 4 :=
  (fun i => if i = 0 then x.2 i else x.1 i,
   fun i => if i = 0 then x.1 i else x.2 i)

private def T : Change 4 := by
  refine .ofInvolutive ⟨⟨flip, fun x y => ?_⟩, fun a x => ?_⟩ fun x => ?_
  all_goals ext i <;> by_cases h : i = 0 <;> simp [flip, h]

private lemma key (c x : V 4) : arf (flip x) = arf x ∧ pairing (flip c) (flip x) = pairing c x ∧
    refinement (flip c) x = refinement c (flip x) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [arf, pairing, refinement, flip, Fin.sum_univ_succ] <;> ring

private lemma count (b : ZMod 2) :
    #{c : Spin 4 b | flip c.val = c.val} = 64 := by
  have sq : ∀ a : ZMod 2, a * a = a := by decide
  rw [show 64 = #(univ : Finset (V 3)) by simp [V, ZMod.card]]
  refine card_bij' (fun c _ => (Fin.tail c.val.1, Fin.tail c.val.2))
    (fun y _ => ⟨(Fin.cons (b - arf y) y.1, Fin.cons (b - arf y) y.2), by
      simp [arf, Fin.sum_univ_succ, sq]⟩)
    (by simp) (fun y _ => ?_) (fun c hc => ?_) (fun y _ => rfl)
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    ext i <;> cases i using Fin.cases <;> simp [flip]
  · have h : c.val.2 0 = c.val.1 0 := by
      simpa [flip] using congrArg (fun w : V 4 => w.1 0) (mem_filter.mp hc).2
    have : b - arf (Fin.tail c.val.1, Fin.tail c.val.2) = c.val.1 0 := by
      rw [sub_eq_iff_eq_add]
      refine c.property.symm.trans ?_
      simp [arf, Fin.sum_univ_succ, Fin.tail, h, sq]
    refine Subtype.ext (Prod.ext ?_ ?_) <;> ext i <;> cases i using Fin.cases <;> simp [this, h, Fin.tail]

private lemma impossible {n : ℕ} (hn : n = 16 ∨ n = 17)
    (p : Equiv.Perm (Fin n)) (hp : ∀ x, p (p x) = x)
    (E : Finset (Finset (Fin n))) (size : E.card = 64)
    (spec : ∀ s, s ∈ E ↔ s.card = 2 ∧ s.map p.toEmbedding = s) : False := by
  let F := univ.filter fun x => p x = x
  have deg (x : Fin n) :
      #{s ∈ E | x ∈ s} = if p x = x then #F - 1 else 1 := by
    let D := if p x = x then F.erase x else {p x}
    have mem y : y ∈ D ↔ x ≠ y ∧ {x,y} ∈ E := by
      rw [spec, card_pair_eq_two_iff, ← coe_inj]
      by_cases h : p x = x <;> simp [D, F, h, Set.pair_eq_pair_iff] <;> grind
    have : {s ∈ E | x ∈ s} = D.image fun y => {x,y} := by
      ext s
      simp only [mem_filter, mem_image, mem]
      constructor
      · rintro ⟨hs, hx⟩
        obtain ⟨y, hy⟩ := card_eq_one.mp (show #(s.erase x) = 1 by simp [hx, ((spec s).mp hs).1])
        have e : {x,y} = s := hy ▸ insert_erase hx
        exact ⟨y, ⟨(ne_of_mem_erase (hy ▸ mem_singleton_self y)).symm, e ▸ hs⟩, e⟩
      · rintro ⟨y, ⟨-, hy⟩, rfl⟩
        exact ⟨hy, mem_insert_self _ _⟩
    rw [this, card_image_of_injOn]
    · simp +contextual [D, F, apply_ite card, card_erase_of_mem]
    · intro y hy z _ h
      have : y ∈ ({x,z} : Finset _) := (Finset.ext_iff.mp h y).mp (by simp)
      simpa [((mem y).mp hy).1.symm] using this
  have total := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := E) (· ∈ ·)
  simp only [bipartiteAbove, bipartiteBelow, deg, filter_univ_mem, sum_ite, sum_const, smul_eq_mul,
    sum_const_nat fun s hs => ((spec s).mp hs).1, size] at total
  have bound : #F + #{x | ¬p x = x} = n := by
    simpa [F] using card_filter_add_card_filter_not (s := univ) fun x => p x = x
  change #F * (#F - 1) + _ = _ at total
  generalize #F = k at total bound
  have : k ≤ 17 := by omega
  interval_cases k <;> omega

private lemma obstruct (b : ZMod 2) (n : ℕ) (hn : n = 16 ∨ n = 17) :
    ¬ Canonical 4 b n := by
  rintro ⟨e, act, hid, hcomp, he⟩
  have symp : Symplectic T := fun x y => (key x y).2.1
  have hp (i) : act T (act T i) = i := by
    rw [← hcomp T T symp symp, show T.trans T = .refl _ _ from LinearEquiv.ext T.left_inv, hid]
  have equiv (c : Spin 4 b) :
      (e c).val.map (act T).toEmbedding = (e c).val ↔ flip c.val = c.val := by
    rw [← he T symp c ⟨flip c.val, (key c.val c.val).1.trans c.property⟩ fun x => (key c.val x).2.2,
      Subtype.coe_inj, e.apply_eq_iff_eq, Subtype.ext_iff]
  apply impossible hn (act T) hp {s | #s = 2 ∧ s.map (act T).toEmbedding = s} ?_ (by simp)
  rw [← count b, eq_comm]
  refine card_bij (fun c _ => (e c).val) (fun c hc => ?_)
    (fun _ _ _ _ h => e.injective (Subtype.ext h)) fun s hs => ?_
  · simp [(e c).property, (equiv c).mpr (mem_filter.mp hc).2]
  · obtain ⟨hs, hm⟩ := (mem_filter.mp hs).2
    obtain ⟨c, hc⟩ := e.surjective ⟨s, hs⟩
    obtain rfl : (e c).val = s := congrArg Subtype.val hc
    exact ⟨c, by simpa using (equiv c).mp hm, rfl⟩

end Obstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263200_c2.main) := by
  rintro (h | h)
  · exact Obstruction.obstruct 0 17 (Or.inr rfl) (h 4)
  · exact Obstruction.obstruct 1 16 (Or.inl rfl) (h 4)

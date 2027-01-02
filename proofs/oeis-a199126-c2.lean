import OMAStatements.S_oeis_a199126_c2

namespace OMA.S_oeis_a199126_c2
open scoped Classical

private theorem balance {n : ℕ} (w : Word (3*n)) :
    (∀ u v, occ w u ≤ occ w v + 1) ↔ ∀ v, occ w v = n := by
  have total : occ w 0 + occ w 1 + occ w 2 = 3*n := by
    have h : ∑ v, occ w v = 3*n := by
      have aux (v : Fin 3) : occ w v = ∑ i, if w i = v then 1 else 0 := by
        rw [← Finset.sum_filter]
        simp [occ]
      simp_rw [aux]
      rw [Finset.sum_comm]
      simp
    simpa [Fin.sum_univ_succ, add_assoc] using h
  constructor
  · intro h v
    have a := h 0 1
    have b := h 0 2
    have c := h 1 0
    have d := h 1 2
    have e := h 2 0
    have f := h 2 1
    fin_cases v <;> simp <;> omega
  · intro h u v
    simp [h]

private theorem ordered_iff {m : ℕ} (w : Word m) (s : separated w)
    (i j : Fin m) (hi : i.val = 0) (hj : j.val = 1) :
    ordered w ↔ w i = 0 ∧ w j = 1 := by
  constructor
  · intro h
    have a : w i = 0 := by
      by_contra hn
      obtain ⟨k,hk,_⟩ := h i 0 (by omega)
      omega
    have b := s i j (by omega)
    refine ⟨a, ?_⟩
    by_contra hn
    obtain ⟨k,hk,hv⟩ := h j 1 (by omega)
    have : k = i := by omega
    subst k
    omega
  · rintro ⟨a,b⟩ k v hv
    have hk : k ≠ i := by rintro rfl; omega
    by_cases h : v = 0
    · exact ⟨i, by omega, a.trans h.symm⟩
    have hl : k ≠ j := by rintro rfl; omega
    exact ⟨j, by omega, by omega⟩

private theorem recolor {n : ℕ} {w : Word (3*n)} (h : exactCounts n w)
    (p : Equiv.Perm (Fin 3)) : exactCounts n (p ∘ w) := by
  constructor
  · intro v
    simpa [occ, Equiv.eq_symm_apply] using h.1 (p.symm v)
  · exact fun i j hij => p.injective.ne (h.2 i j hij)

private theorem uniquePerm (p q : Equiv.Perm (Fin 3))
    (a : p 0 = q 0) (b : p 1 = q 1) : p = q := by
  have c := p.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have d := p.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have e := p.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have f := q.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have g := q.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  apply Equiv.ext
  intro v
  fin_cases v
  · exact a
  · exact b
  · change p 2 = q 2
    omega

private theorem six (n : ℕ) (hn : 1 ≤ n) : A110706 n = 6 * A190917 n := by
  let i : Fin (3*n) := ⟨0, by omega⟩
  let j : Fin (3*n) := ⟨1, by omega⟩
  let C := {w : Word (3*n) // ordered w ∧ exactCounts n w}
  let D := {w : Word (3*n) // exactCounts n w}
  let F : Equiv.Perm (Fin 3) × C → D :=
    fun x => ⟨x.1 ∘ x.2.val, recolor x.2.property.2 x.1⟩
  have first (x : C) := (ordered_iff x.val x.property.2.2 i j rfl rfl).mp x.property.1
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨p,x⟩ ⟨q,y⟩ h
      have he (k) : p (x.val k) = q (y.val k) := congrFun (congrArg Subtype.val h) k
      have hp : p = q := uniquePerm p q
        (by simpa [(first x).1, (first y).1] using he i)
        (by simpa [(first x).2, (first y).2] using he j)
      subst q
      have : x = y := Subtype.ext (funext fun k => p.injective (he k))
      rw [this]
    · intro y
      let t := Equiv.swap 0 (y.val i)
      have ht : t 0 = y.val i := Equiv.swap_apply_left _ _
      have hnz : t.symm (y.val j) ≠ 0 := by
        rw [Ne, Equiv.symm_apply_eq, ht]
        exact (y.property.2 i j rfl).symm
      let p := (Equiv.swap 1 (t.symm (y.val j))).trans t
      have a : p 0 = y.val i := by
        change t (Equiv.swap _ _ 0) = _
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) hnz.symm, ht]
      have b : p 1 = y.val j := by simp [p]
      have h := recolor y.property p.symm
      have ho : ordered (p.symm ∘ y.val) := by
        apply (ordered_iff _ h.2 i j rfl rfl).mpr
        simp [Equiv.symm_apply_eq, a, b]
      refine ⟨⟨p, ⟨_, ho, h⟩⟩, Subtype.ext ?_⟩
      funext k
      exact p.apply_symm_apply _
  have hc := (Fintype.card_congr (Equiv.ofBijective F bij)).symm
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at hc
  exact hc

end OMA.S_oeis_a199126_c2

open OMA.S_oeis_a199126_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a199126_c2.main := by
  classical
  intro n hn
  refine ⟨?_, six n hn⟩
  have sameCard (P Q : Word (3*n) → Prop)
      [fp : Fintype {w // P w}] [fq : Fintype {w // Q w}]
      (h : ∀ w, P w ↔ Q w) :
      Fintype.card {w // P w} = Fintype.card {w // Q w} :=
    Fintype.card_congr (Equiv.subtypeEquivRight h)
  unfold A199126 A190917
  refine @sameCard _ _ _ _ ?_
  intro w
  exact and_congr_right fun _ => and_congr_left fun _ => balance w

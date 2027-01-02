import OMAStatements.S_mo_212623_c2

namespace OMA.S_mo_212623_c2

open Multiset

/- 每只罐的总量不超过容量乘以最大值。取等时罐内各块必相等。 -/
private lemma singleUrn (u : Multiset ℕ) :
    u.sum ≤ u.card * u.sup ∧
    (u.sum = u.card * u.sup → u = replicate u.card u.sup) := by
  constructor
  · simpa only [smul_eq_mul] using
      sum_le_card_nsmul u u.sup (fun _ h => Multiset.le_sup h)
  intro h
  apply eq_replicate_card.mpr
  intro x hx
  by_contra hne
  have lt := Multiset.sum_lt_sum (s := u) (f := id) (g := fun _ => u.sup)
    (fun _ hy => Multiset.le_sup hy) ⟨x, hx, lt_of_le_of_ne (Multiset.le_sup hx) hne⟩
  rw [map_id, map_const', sum_replicate, smul_eq_mul] at lt
  exact (ne_of_lt lt) h

private lemma allUrns (U : Multiset (Multiset ℕ)) (C : ℕ)
    (hc : ∀ u ∈ U, u.card = C) :
    U.join.sum ≤ C * (U.map Multiset.sup).sum ∧
    (U.join.sum = C * (U.map Multiset.sup).sum →
      U.join = C • U.map Multiset.sup) := by
  induction U using Multiset.induction with
  | empty => simp
  | cons u U ih =>
    have hu := hc u (mem_cons_self ..)
    obtain ⟨le, eq⟩ := ih (fun v h => hc v (mem_cons_of_mem h))
    obtain ⟨le', eq'⟩ := singleUrn u
    rw [hu] at le' eq'
    rw [join_cons, sum_add, map_cons, sum_cons, Nat.mul_add]
    refine ⟨Nat.add_le_add le' le, fun h => ?_⟩
    have e : u = replicate C u.sup := eq' (by omega)
    rw [← singleton_add, smul_add, nsmul_singleton, eq (by omega)]
    exact congrArg (· + C • U.map Multiset.sup) e

private lemma lowerBound (b : Multiset ℕ) (n C T p : ℕ)
    (h : UrnYes b n C T p) : b.sum ≤ C * T := by
  obtain ⟨D, U, rfl, _, _, hdu, _, hc, ht⟩ := h
  rw [← sum_join, hdu]
  exact (allUrns U C hc).1.trans (Nat.mul_le_mul_left _ ht)

/- 一块大于 B/4 的数记两分，其余记一分。非空切分不会降低总分。 -/
private def weight (B x : ℕ) := if B < 4 * x then 2 else 1

private lemma cutWeight (B : ℕ) (D : Multiset (Multiset ℕ))
    (hd : ∀ d ∈ D, d ≠ 0) :
    ((D.map Multiset.sum).map (weight B)).sum ≤ (D.join.map (weight B)).sum := by
  induction D using Multiset.induction with
  | empty => simp
  | cons d D ih =>
    rw [map_cons, map_cons, sum_cons, join_cons, Multiset.map_add, sum_add]
    refine Nat.add_le_add ?_ (ih (fun t ht => hd t (mem_cons_of_mem ht)))
    apply Multiset.le_sum_nonempty_of_subadditive
    · intro x y
      unfold weight
      split_ifs <;> omega
    · exact hd d (mem_cons_self ..)

private lemma largePieces (a H : Multiset ℕ) (k B : ℕ)
    (ha : ∀ x ∈ a, B < 4 * x ∧ 2 * x < B) (hh : H.card = a.card)
    (hw : ((instanceData a k B).map (weight B)).sum ≤
      (((2 * a.card + 2) • H).map (weight B)).sum) :
    ∀ x ∈ H, B < 4 * x := by
  have ha' : a.map (weight B) = a.map (fun _ => 2) :=
    Multiset.map_congr rfl fun x hx => if_pos (ha x hx).1
  simp only [instanceData, Multiset.map_add, Multiset.map_nsmul, ha', map_const',
    sum_add, sum_nsmul, sum_replicate, smul_eq_mul] at hw
  intro x hx
  by_contra hn
  have ht : (H.map (weight B)).sum < (H.map (fun _ => 2)).sum := by
    apply Multiset.sum_lt_sum
    · intro y _
      unfold weight
      split <;> omega
    · exact ⟨x, hx, by simp [weight, hn]⟩
  rw [map_const', sum_replicate, smul_eq_mul, hh] at ht
  have hm := Nat.mul_le_mul_left (2 * a.card + 2) (Nat.succ_le_of_lt ht)
  rw [Nat.succ_eq_add_one] at hm
  nlinarith only [hm, hw, Nat.zero_le ((replicate k B).map (weight B)).sum]

/- 逐一去掉短数的副本。两块都大于 B/4 时已超过短数上界。 -/
private lemma strip (s t : Multiset ℕ) (D : Multiset (Multiset ℕ)) (B : ℕ)
    (hd : D.map Multiset.sum = s + t) (hs : ∀ x ∈ s, 0 < x ∧ 2 * x < B)
    (hl : ∀ x ∈ D.join, B < 4 * x) :
    ∃ R : Multiset (Multiset ℕ), R.map Multiset.sum = t ∧ D.join = s + R.join := by
  induction s using Multiset.induction generalizing D with
  | empty => exact ⟨D, by simpa using hd, by simp⟩
  | cons x s ih =>
    rw [cons_add] at hd
    obtain ⟨d, hmem, hsum, hr⟩ := (map_eq_cons _ _ _ _).mpr hd
    have hshort := hs x (mem_cons_self ..)
    have hsingle : d = {x} := by
      have hl' : ∀ y ∈ d, B < 4 * y :=
        fun y hy => hl y (mem_join.mpr ⟨d, hmem, hy⟩)
      clear hmem hr
      induction d using Multiset.induction with
      | empty => simp at hsum; omega
      | cons y r =>
        have hy := hl' y (mem_cons_self ..)
        rw [sum_cons] at hsum
        by_cases he : r = 0
        · subst r
          simp at hsum
          simp [hsum]
        obtain ⟨z, hz⟩ := exists_mem_of_ne_zero he
        have hz' := hl' z (mem_cons_of_mem hz)
        have hzle := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) z hz
        omega
    obtain ⟨R, hm, hj⟩ := ih (D.erase d) hr
      (fun y hy => hs y (mem_cons_of_mem hy))
      (fun y hy => by
        obtain ⟨e, he, hye⟩ := mem_join.mp hy
        exact hl y (mem_join.mpr ⟨e, mem_of_le (erase_le _ _) he, hye⟩))
    refine ⟨R, hm, ?_⟩
    calc
      D.join = d + (D.erase d).join := by rw [← join_cons, cons_erase hmem]
      _ = _ := by rw [hj, hsingle, singleton_add, cons_add]


/- 对每种长度，少一只罐就无法容纳所有副本。因此即使有相等
   的输入，罐高的多重集仍恰好是原序列。 -/
private lemma remaining (a H r : Multiset ℕ) (hc : H.card = a.card)
    (he : (2 * a.card + 1) • a + r = (2 * a.card + 2) • H) : r = a := by
  have hle : a ≤ H := by
    apply le_iff_count.mpr
    intro x
    have h := congrArg (Multiset.count x) he
    rw [count_add, count_nsmul, count_nsmul] at h
    by_contra! hn
    have h1 := Nat.mul_le_mul_left (2 * a.card + 2) (Nat.succ_le_of_lt hn)
    have h2 := count_le_card x a
    rw [Nat.succ_eq_add_one] at h1
    nlinarith only [h, h1, h2, Nat.zero_le (r.count x), Nat.zero_le a.card]
  have ha := eq_of_le_of_card_le hle hc.le
  subst H
  rw [show 2 * a.card + 2 = (2 * a.card + 1) + 1 by omega, succ_nsmul] at he
  exact add_left_cancel he

private lemma triple (g : Multiset ℕ) (B : ℕ) (hb : 0 < B) (he : g.sum = B)
    (hg : ∀ x ∈ g, B < 4 * x ∧ 2 * x < B) : g.card = 3 := by
  have hne : g ≠ ∅ := by
    intro h
    subst g
    simp at he
    omega
  have hmul (m : ℕ) : (g.map (fun x => m * x)).sum = m * g.sum := by
    clear he hg hne
    induction g using Multiset.induction with
    | empty => simp
    | cons x s ih => rw [map_cons, sum_cons, ih, sum_cons, Nat.mul_add]
  have l := Multiset.sum_lt_sum_of_nonempty (s := g) (f := fun x => 2 * x)
    (g := fun _ => B) hne (fun x hx => (hg x hx).2)
  have u := Multiset.sum_lt_sum_of_nonempty (s := g) (f := fun _ => B)
    (g := fun x => 4 * x) hne (fun x hx => (hg x hx).1)
  rw [hmul, he, map_const', sum_replicate, smul_eq_mul] at l u
  have h2 := Nat.lt_of_mul_lt_mul_right l
  have h4 := Nat.lt_of_mul_lt_mul_right u
  omega


private lemma total (a : Multiset ℕ) (k B : ℕ) (hs : a.sum = k * B) :
    (instanceData a k B).sum = (2 * a.card + 2) * (k * B) := by
  rw [instanceData, sum_add, sum_nsmul, sum_replicate, hs, smul_eq_mul, smul_eq_mul]
  ring

private lemma recover (a : Multiset ℕ) (k B p : ℕ) (hb : 0 < B)
    (hs : a.sum = k * B) (ha : ∀ x ∈ a, B < 4 * x ∧ 2 * x < B)
    (h : UrnYes (instanceData a k B) a.card (2 * a.card + 2) (k * B) p) :
    ThreePartition a k B := by
  obtain ⟨D, U, hd, hn, _, hj, hu, hc, ht⟩ := h
  obtain ⟨le, eq⟩ := allUrns U _ hc
  have ht' := Nat.mul_le_mul_left (2 * a.card + 2) ht
  rw [← total a k B hs, ← hd, ← sum_join, hj] at ht'
  have hfull := eq (le_antisymm le ht')
  have hw := cutWeight B D hn
  rw [hd, hj, hfull] at hw
  have hcard : (U.map Multiset.sup).card = a.card := (card_map ..).trans hu
  have hl := largePieces a _ k B ha hcard hw
  have hd' : ∀ x ∈ D.join, B < 4 * x := by
    rw [hj, hfull]
    exact fun x hx => hl x (mem_of_mem_nsmul hx)
  unfold instanceData at hd
  obtain ⟨R, hm, hr⟩ := strip _ _ D B hd (by
    intro x hx
    obtain ⟨h1, h2⟩ := ha x (mem_of_mem_nsmul hx)
    omega) hd'
  rw [hj, hfull] at hr
  have hR := remaining a _ R.join hcard hr.symm
  refine ⟨R, hR, hm, ?_⟩
  intro g hg
  apply triple g B hb
  · apply eq_of_mem_replicate (n := k)
    rw [← hm]
    exact mem_map.mpr ⟨g, hg, rfl⟩
  · intro x hx
    apply ha
    rw [← hR]
    exact mem_join.mpr ⟨g, hg, hx⟩

private lemma jars (s : Multiset ℕ) (C : ℕ) (hc : 0 < C) :
    (s.map (replicate C)).join = C • s ∧
    (s.map (replicate C)).map Multiset.sup = s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    have hx : (replicate C x).sup = x := by
      apply le_antisymm
      · exact Multiset.sup_le.mpr fun y hy => (eq_of_mem_replicate hy).le
      · exact Multiset.le_sup (mem_replicate.mpr ⟨hc.ne', rfl⟩)
    rw [map_cons, join_cons, map_cons, ih.1, ih.2, hx, ← singleton_add,
      smul_add, nsmul_singleton]
    simp

private lemma uncut (s : Multiset ℕ) :
    (s.map (fun x => ({x} : Multiset ℕ))).join = s ∧
    (s.map (fun x => ({x} : Multiset ℕ))).map Multiset.sum = s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    rw [map_cons, join_cons, map_cons, ih.1, ih.2, sum_singleton, singleton_add]
    exact ⟨rfl, rfl⟩

private lemma realize (a : Multiset ℕ) (k B p : ℕ) (hb : 0 < B)
    (hs : a.sum = k * B) (ha : ∀ x ∈ a, B < 4 * x ∧ 2 * x < B)
    (hp : p ≤ 1) (h : ThreePartition a k B) :
    UrnYes (instanceData a k B) a.card (2 * a.card + 2) (k * B) p := by
  obtain ⟨G, hg, hm, _⟩ := h
  let s := (2 * a.card + 1) • a
  let D := s.map (fun x => ({x} : Multiset ℕ))
  let C := 2 * a.card + 2
  obtain ⟨hj, ht⟩ := jars a C (by unfold C; omega)
  have he : (D + G).join = C • a := by
    rw [join_add, hg, show D.join = s from (uncut s).1]
    exact (succ_nsmul a (2 * a.card + 1)).symm
  refine ⟨D + G, a.map (replicate C), ?_, ?_, ?_, he.trans hj.symm, card_map .., ?_, ?_⟩
  · rw [Multiset.map_add, hm, show D.map Multiset.sum = s from (uncut s).2]
    rfl
  · intro d hd
    rcases mem_add.mp hd with hd | hd
    · obtain ⟨x, _, rfl⟩ := mem_map.mp hd
      simp
    · have hd' : d.sum ∈ G.map Multiset.sum := mem_map.mpr ⟨d, hd, rfl⟩
      rw [hm] at hd'
      have hsum := eq_of_mem_replicate hd'
      intro hzero
      rw [hzero, sum_zero] at hsum
      omega
  · rw [he]
    intro x hx
    have := (ha x (mem_of_mem_nsmul hx)).1
    omega
  · intro u hu
    obtain ⟨x, _, rfl⟩ := mem_map.mp hu
    exact card_replicate _ _
  · rw [ht, hs]


/- 固定复制程序的输出与计费。 -/
private lemma copiesSucc {α : Type} (n : ℕ) (s : List α) :
    copies (n + 1) s = s ++ copies n s := by
  simp only [copies, List.replicate_succ, List.flatten_cons]

private lemma copiesAdd {α : Type} (m n : ℕ) (s : List α) :
    copies (m + n) s = copies m s ++ copies n s := by
  simp only [copies, List.replicate_add, List.flatten_append]

private lemma copiesOne {α : Type} (s : List α) : copies 1 s = s := by
  simp [copies]

private lemma copiesTwo (m : ℕ) (s : List Bool) :
    copies (2 * m) s = copies m (s ++ s) := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (2 * m), copiesAdd, ih, copiesSucc m]
    simp [copies, List.replicate_succ]

private lemma copyTicks (m n : ℕ) : copies m (ticks n) = ticks (m * n) := by
  induction m with
  | zero => simp [copies, ticks]
  | succ m ih =>
    rw [copiesSucc, ih, Nat.succ_mul, Nat.add_comm]
    exact (List.replicate_add ..).symm

private lemma castCopies (m : ℕ) (a : List ℕ) :
    (copies m a : Multiset ℕ) = m • (a : Multiset ℕ) := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    rw [copiesSucc, ← coe_add, ih, succ_nsmul, add_comm]

private lemma fieldsCons (x : ℕ) (a : List ℕ) :
    fields (x :: a) = ticks x ++ [false] ++ fields a := by
  simp only [fields, List.flatMap_cons]

private lemma fieldsCopies (m : ℕ) (a : List ℕ) :
    fields (copies m a) = copies m (fields a) := by
  induction m with
  | zero => simp [copies, fields]
  | succ m ih =>
    rw [copiesSucc, copiesSucc]
    unfold fields at *
    rw [List.flatMap_append, ih]

private lemma fieldsRep (m B : ℕ) :
    fields (List.replicate m B) = copies m (ticks B ++ [false]) := by
  induction m with
  | zero => simp [copies, fields]
  | succ m ih => rw [List.replicate_succ, fieldsCons, ih, copiesSucc]

private lemma stream (a : List ℕ) (k B : ℕ) :
    ∃ out : List ℕ, (out : Multiset ℕ) = instanceData a k B ∧
      run reduction a k B = fields (a.length :: (2 * a.length + 2) :: k * B :: out) := by
  refine ⟨copies (2 * a.length + 1) a ++ List.replicate k B, ?_, ?_⟩
  · rw [← coe_add, castCopies, coe_replicate, instanceData, coe_card]
  have h1 : copies a.length [true] = ticks a.length := by
    simpa only [Nat.mul_one, show ticks 1 = [true] from rfl] using copyTicks a.length 1
  have h2 : copies a.length [true, true] = ticks (2 * a.length) := by
    rw [Nat.mul_comm]
    exact copyTicks a.length 2
  have hf (s t : List ℕ) : fields (s ++ t) = fields s ++ fields t :=
    List.flatMap_append
  have ht : ticks (2 * a.length + 2) = ticks (2 * a.length) ++ [true, true] :=
    List.replicate_add _ 2 true
  simp only [fieldsCons, hf, fieldsCopies, fieldsRep, copiesAdd (2 * a.length) 1,
    copiesTwo, ht, run, reduction, List.flatMap_cons, List.flatMap_nil,
    iterations, emit, List.append_nil, copiesOne, h1, h2, copyTicks, List.append_assoc,
    List.cons_append, List.nil_append]

private lemma fieldsLen (a : List ℕ) : (fields a).length = a.sum + a.length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [fieldsCons, List.length_append, List.length_append, ih]
    simp only [ticks, List.length_replicate, List.length_cons, List.length_nil,
      List.sum_cons]
    omega

private lemma quadratic (a : List ℕ) (k B : ℕ) :
    work reduction a k B ≤ 40 * (fields (k :: B :: a)).length ^ 2 := by
  simp only [work, reduction, iterations, emit, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_cons, List.length_nil, fieldsLen,
    ticks, List.length_replicate]
  nlinarith [Nat.zero_le a.length, Nat.zero_le a.sum, Nat.zero_le B, Nat.zero_le k]

end OMA.S_mo_212623_c2

open OMA.S_mo_212623_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_212623_c2.main := by
  refine ⟨lowerBound, ?_⟩
  intro a k B _ hk hlen hsum ha
  have hs : (a : Multiset ℕ).sum = k * B := by rwa [Multiset.sum_coe]
  have hbounds : ∀ x ∈ (a : Multiset ℕ), B < 4 * x ∧ 2 * x < B := by
    simpa only [Multiset.mem_coe] using ha
  refine ⟨?_, ?_, quadratic a k B, stream a k B, ?_⟩
  · rw [instanceData, Multiset.card_add, Multiset.card_nsmul,
      Multiset.card_replicate, Multiset.coe_card]
    nlinarith
  · exact total a k B hs
  · intro p hp
    exact ⟨realize a k B p hk hs hbounds hp, recover a k B p hk hs hbounds⟩


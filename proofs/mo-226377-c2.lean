import OMAStatements.S_mo_226377_c2

namespace OMA.S_mo_226377_c2
open Finset
noncomputable section
variable {n : ℕ}

private theorem mem {r : Items n} {s : Finset (Fin n)} :
    r ∈ orders s ↔ r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ s := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr s.nodup_toList, fun x => h.mem_iff.trans mem_toList⟩
  · rintro ⟨hd, h⟩
    exact (List.perm_ext_iff_of_nodup hd s.nodup_toList).mpr
      (fun x => (h x).trans mem_toList.symm)

private theorem consMem {r : Items n} {s : Finset (Fin n)} {x : Fin n} :
    x :: r ∈ orders s ↔ x ∈ s ∧ r ∈ orders (s.erase x) := by
  simp only [mem, List.nodup_cons, List.mem_cons, mem_erase]
  grind

private theorem splitSum (s : Finset (Fin n)) (hs : s.Nonempty) (f : Items n → ℝ) :
    ∑ r ∈ orders s, f r = ∑ x ∈ s, ∑ r ∈ orders (s.erase x), f (x :: r) := by
  let b := fun x => (orders (s.erase x)).image (List.cons x)
  have he : orders s = s.biUnion b := by
    ext r
    cases r with
    | nil =>
      obtain ⟨x,hx⟩ := hs
      simp [mem, b]
      grind
    | cons x r => simp [b, consMem]
  have hd : (↑s : Set (Fin n)).PairwiseDisjoint b := by
    intro x _ y _ h
    apply Finset.disjoint_left.mpr
    simp only [b, mem_image]
    grind
  rw [he, sum_biUnion hd]
  exact sum_congr rfl fun x _ => sum_image (by intro a _ c _ h; exact (List.cons.inj h).2)

private def prob (r : Items n) (e : Edge n) : ℝ :=
  if e.i ∈ r ∧ e.j ∈ r then if r.idxOf e.i ≤ r.idxOf e.j then e.u else e.v else 1

private def likelihood (d : List (Edge n)) (r : Items n) : ℝ :=
  (d.map (prob r)).prod

private theorem peel (d : List (Edge n)) (x : Fin n) (s : Finset (Fin n))
    (r : Items n) (hr : r ∈ orders (s.erase x)) :
    likelihood d (x :: r) = step d x (s.erase x) * likelihood d r := by
  have hm := (mem.mp hr).2
  have hx : x ∉ r := by simp [hm]
  induction d with
  | nil => simp [likelihood, step]
  | cons e d ih =>
    have h : prob (x :: r) e =
        (if e.i = x ∧ (e.j = x ∨ e.j ∈ s.erase x) then e.u
        else if e.j = x ∧ e.i ∈ s.erase x then e.v else 1) * prob r e := by
      by_cases hi : e.i = x
      · by_cases hj : e.j = x
        · simp [prob, hi, hj, hx]
        · simp [prob, hi, hj, hx, hm]
      · by_cases hj : e.j = x
        · simp [prob, hi, hj, hx, List.idxOf_cons_ne r (Ne.symm hi), hm]
        · simp [prob, hi, hj, List.idxOf_cons_ne r (Ne.symm hi),
            List.idxOf_cons_ne r (Ne.symm hj), hm]
    unfold likelihood step at *
    simp only [List.map_cons, List.prod_cons, h, ih]
    ring

private theorem emptyOrders : orders (∅ : Finset (Fin n)) = {[]} := by
  ext r
  cases r with
  | nil => simp [mem]
  | cons x r => simp [consMem]

private theorem weightSum (d : List (Edge n)) (k : ℕ) (s : Finset (Fin n))
    (hs : s.card = k) :
    ∑ r ∈ orders s, likelihood d r = weight d k s := by
  induction k generalizing s with
  | zero =>
    obtain rfl := card_eq_zero.mp hs
    simp only [emptyOrders, sum_singleton, weight]
    induction d with
    | nil => rfl
    | cons e d ih => simpa [likelihood, prob] using ih
  | succ k ih =>
    rw [splitSum s (card_pos.mp (by omega)), weight]
    apply sum_congr rfl
    intro x hx
    rw [← ih _ (by rw [card_erase_of_mem hx, hs]; omega), mul_sum]
    exact sum_congr rfl fun r hr => peel d x s r hr

private def hits (t : Items n) (m : ℕ) (r : Items n) : ℝ :=
  ((r.take m).filter (fun x => x ∈ t)).length

private theorem hitsCons (t : Items n) (m : ℕ) (x : Fin n) (r : Items n) :
    hits t m (x :: r) = hits t (m-1) r + if 0 < m ∧ x ∈ t then 1 else 0 := by
  cases m <;> by_cases h : x ∈ t <;> simp [hits, h]

private theorem scoreSum (d : List (Edge n)) (t : Items n) (k m : ℕ) (s : Finset (Fin n))
    (hs : s.card = k) :
    ∑ r ∈ orders s, likelihood d r * hits t m r = score d t k m s := by
  induction k generalizing s m with
  | zero =>
    obtain rfl := card_eq_zero.mp hs
    simp [emptyOrders, hits, score]
  | succ k ih =>
    rw [splitSum s (card_pos.mp (by omega)), score]
    apply sum_congr rfl
    intro x hx
    have hc : (s.erase x).card = k := by rw [card_erase_of_mem hx, hs]; omega
    rw [← ih _ _ hc, ← weightSum d k _ hc]
    split_ifs with h
    · rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [peel d x s r hr, hitsCons, if_pos h]
      ring
    · rw [add_zero, mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [peel d x s r hr, hitsCons, if_neg h]
      ring

private theorem evaluateSum (p : ℝ) (m : ℕ) (a : Tree n) (d : List (Edge n)) :
    ∑ r ∈ orders univ, likelihood d r * mean p m r a = evaluate p m a d := by
  induction a generalizing d with
  | leaf out =>
    exact scoreSum d (out.take m) n m univ (by simp)
  | ask i j y z iy iz =>
    rw [evaluate, ← iy, ← iz, ← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    have hall (x : Fin n) : x ∈ r := (mem.mp hr).2 x |>.mpr (mem_univ x)
    simp only [mean, likelihood, List.map_cons, List.prod_cons, prob, hall, and_self,
      if_true]
    split <;> ring

private theorem formula (p : ℝ) (m : ℕ) (a : Tree n) :
    expected p m a = evaluate p m a [] / (n.factorial : ℝ) := by
  rw [expected, ← evaluateSum]
  simp [likelihood]

private theorem validInsert (x : Fin n) (l : Items n) (f : Items n → Tree n)
    (hd : (x :: l).Nodup) (hf : ∀ a, a.Perm (x :: l) → Valid (f a)) :
    Valid (insertTree x l f) := by
  induction l generalizing f with
  | nil => exact hf _ (List.Perm.refl _)
  | cons y ys ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    rw [insertTree, Valid]
    refine ⟨hd.1.1, hf _ (List.Perm.refl _), ih _ (List.nodup_cons.mpr ⟨hd.1.2, hd.2.2⟩) ?_⟩
    intro a ha
    exact hf _ ((ha.cons y).trans (List.Perm.swap x y ys))

private theorem validBuild (l : Items n) (f : Items n → Tree n)
    (hd : l.Nodup) (hf : ∀ a, a.Perm l → Valid (f a)) : Valid (build l f) := by
  induction l generalizing f with
  | nil => exact hf _ (List.Perm.refl _)
  | cons x xs ih =>
    rw [build]
    apply ih _ (List.nodup_cons.mp hd).2
    intro a ha
    exact validInsert x a f ((ha.cons x).nodup_iff.mpr hd)
      (fun b hb => hf b (hb.trans (ha.cons x)))

private theorem runInsert (r : Items n) (x : Fin n) (l : Items n) (f : Items n → Tree n) :
    run r (insertTree x l f) =
      run r (f (List.orderedInsert (fun a b => r.idxOf a ≤ r.idxOf b) x l)) := by
  induction l generalizing f with
  | nil => rfl
  | cons y ys ih =>
    rw [insertTree, run, List.orderedInsert]
    split <;> simp [*]

private theorem runBuild (r l : Items n) (f : Items n → Tree n) :
    run r (build l f) =
      run r (f (List.insertionSort (fun a b => r.idxOf a ≤ r.idxOf b) l)) := by
  induction l generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [build, ih, runInsert]
    rfl

private theorem ranked (r : Items n) (hd : r.Nodup) :
    r.Pairwise (fun a b => r.idxOf a ≤ r.idxOf b) := by
  induction r with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    refine List.pairwise_cons.mpr ⟨by simp, ?_⟩
    apply (ih ht).imp_of_mem
    intro a b ha hb hab
    have hxa : x ≠ a := by grind
    have hxb : x ≠ b := by grind
    simpa only [List.idxOf_cons_ne xs hxa, List.idxOf_cons_ne xs hxb,
      Nat.succ_le_succ_iff] using hab

private theorem insertionSorting (n : ℕ) : Sorting (insertion n) := by
  constructor
  · apply validBuild _ _ (List.nodup_finRange n)
    intro a ha
    rw [Valid, mem]
    exact ⟨ha.nodup_iff.mpr (List.nodup_finRange n),
      fun x => ha.mem_iff.trans (by simp)⟩
  · intro r hr
    rw [insertion, runBuild, run]
    obtain ⟨hd,hm⟩ := mem.mp hr
    let rel := fun a b : Fin n => r.idxOf a ≤ r.idxOf b
    have : Std.Total rel := ⟨fun a b => le_total _ _⟩
    have : IsTrans (Fin n) rel := ⟨fun _ _ _ => le_trans⟩
    apply List.Perm.eq_of_pairwise (le := rel) _ (List.pairwise_insertionSort rel _)
      (ranked r hd)
    · apply (List.perm_insertionSort rel _).trans
      exact (List.perm_ext_iff_of_nodup (List.nodup_finRange n) hd).mpr
        (fun x => by simp [hm])
    · intro a b _ _ hab hba
      exact (List.idxOf_inj ((hm a).mpr (mem_univ a))).mp (le_antisymm hab hba)


private theorem insertConst (p : ℝ) (r : Items n) (x : Fin n) (l : Items n)
    (f : Items n → Tree n) (c : ℝ)
    (h : ∀ a, a.Perm (x :: l) → mean p 1 r (f a) = c) :
    mean p 1 r (insertTree x l f) = c := by
  induction l generalizing f with
  | nil => exact h _ (List.Perm.refl _)
  | cons y ys ih =>
    rw [insertTree, mean, h _ (List.Perm.refl _),
      ih _ (fun a ha => h _ ((ha.cons y).trans (List.Perm.swap x y ys)))]
    split <;> ring

private theorem buildConst (p : ℝ) (r l : Items n) (f : Items n → Tree n) (c : ℝ)
    (h : ∀ a, a.Perm l → mean p 1 r (f a) = c) :
    mean p 1 r (build l f) = c := by
  induction l generalizing f with
  | nil => exact h _ (List.Perm.refl _)
  | cons x xs ih =>
    rw [build]
    exact ih _ (fun a ha => insertConst p r x a f c
      (fun b hb => h _ (hb.trans (ha.cons x))))

private theorem insertHead (p : ℝ) (z : Fin n) (r : Items n) (x y : Fin n) (ys : Items n)
    (f : Items n → Tree n) (c : ℝ) (hne : x ≠ y)
    (hf : ∀ a, a.Perm (x :: y :: ys) →
      mean p 1 (z :: r) (f a) = if a.head? = some z then c else 0) :
    mean p 1 (z :: r) (insertTree x (y :: ys) f) =
      if x = z ∨ y = z then (1-p)*c else 0 := by
  have h := insertConst p (z :: r) x ys (fun a => f (y :: a))
    (if y = z then c else 0) (by
      intro a ha
      simpa using hf _ ((ha.cons y).trans (List.Perm.swap x y ys)))
  rw [insertTree, mean, hf _ (List.Perm.refl _), h]
  by_cases hx : x = z
  · subst x
    simp [Ne.symm hne]
  · by_cases hy : y = z
    · subst y
      simp [hx, List.idxOf_cons_ne r (Ne.symm hx)]
    · simp [hx, hy]

private theorem firstBuild (p : ℝ) (z : Fin n) (r l : Items n)
    (f : Items n → Tree n) (c : ℝ) (hd : l.Nodup) (hz : z ∈ l)
    (hf : ∀ a, a.Perm l →
      mean p 1 (z :: r) (f a) = if a.head? = some z then c else 0) :
    mean p 1 (z :: r) (build l f) =
      (1-p) ^ min (l.idxOf z + 1) (l.length - 1) * c := by
  induction l generalizing f c with
  | nil => simp at hz
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    rw [build]
    have hh (y : Fin n) (ys : Items n) (ha : (y :: ys).Perm xs) :
        mean p 1 (z :: r) (insertTree x (y :: ys) f) =
          if x = z ∨ y = z then (1-p)*c else 0 := by
      apply insertHead
      · intro h
        exact hx (ha.mem_iff.mp (by simp [h]))
      · exact fun a h => hf a (h.trans (ha.cons x))
    by_cases he : x = z
    · subst x
      apply buildConst
      intro a ha
      cases a with
      | nil =>
        have hl := ha.length_eq
        rw [insertTree, hf _ (ha.cons z)]
        simp [← hl]
      | cons y ys =>
        have hl := ha.length_eq
        rw [hh y ys ha]
        simp [← hl]
    · have hzt : z ∈ xs := by simpa [Ne.symm he] using hz
      have hrec := ih (fun l => insertTree x l f) ((1-p)*c) ht hzt (by
        intro a ha
        cases a with
        | nil => have := ha.mem_iff.mpr hzt; simp at this
        | cons y ys => simp [hh y ys ha, he])
      rw [hrec, List.idxOf_cons_ne xs he, List.length_cons]
      have hpos := List.idxOf_lt_length_of_mem hzt
      rw [show min ((xs.idxOf z).succ + 1) (xs.length + 1 - 1) =
        min (xs.idxOf z + 1) (xs.length - 1) + 1 by omega, pow_succ, mul_assoc]

private theorem firstMean (p : ℝ) (z : Fin n) (r : Items n) :
    mean p 1 (z :: r) (insertion n) = (1-p) ^ min (z.val+1) (n-1) := by
  have h := firstBuild p z r (List.finRange n) Tree.leaf 1
    (List.nodup_finRange n) (List.mem_finRange z) (by
      intro a _
      cases a with
      | nil => simp [mean, overlap]
      | cons y ys => by_cases hy : y = z <;> simp [mean, overlap, hy] <;> grind)
  simpa [insertion] using h

private theorem firstFormula (p : ℝ) (hn : 0 < n) :
    expected p 1 (insertion n) =
      (∑ i : Fin n, (1-p) ^ min (i.val+1) (n-1)) / (n : ℝ) := by
  have hs : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  rw [expected, splitSum _ hs]
  have hc (i : Fin n) : (orders (univ.erase i)).card = (n-1).factorial := by
    rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
      List.length_permutations, length_toList, card_erase_of_mem (mem_univ i)]
    simp
  simp only [firstMean, sum_const, hc, nsmul_eq_mul, ← mul_sum]
  have hfac : (n.factorial : ℝ) = n * ((n-1).factorial : ℝ) := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [hfac]
  have hp : (0 : ℝ) < (n-1).factorial := by positivity
  field_simp

end
end OMA.S_mo_226377_c2

open OMA.S_mo_226377_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_226377_c2.main := by
  intro n m _ p _ _
  exact ⟨fun a _ => formula p m a, insertionSorting n, formula p m _, firstFormula p⟩

import OMAStatements.S_oeis_a212344_c2

open List Finset OMA.S_oeis_a212344_c2
open scoped Classical

namespace A212344

abbrev Word := List ℕ
variable {l r w : Word} {b n i j m : ℕ}

def Above (l r : Word) : Prop := ∀ x ∈ l, ∀ z ∈ r, z < x

lemma parts (h : Avoids132 (l ++ r)) : Avoids132 l ∧ Avoids132 r := by
  constructor
  · intro p y q e x hx z hz
    exact h p y (q ++ r) (by simp [e]) x hx z (mem_append_left _ hz)
  · intro p y q e x hx z hz
    exact h (l ++ p) y q (by simp [e]) x (mem_append_right _ hx) z hz

lemma splitAtEntry {p q : Word} {y : ℕ} (e : l ++ r = p ++ y :: q) :
    (∃ t, l = p ++ y :: t ∧ q = t ++ r) ∨
    (∃ t, p = l ++ t ∧ r = t ++ y :: q) := by
  rcases append_eq_append_iff.mp e with h | ⟨t, hl, ht⟩
  · exact Or.inr h
  rcases cons_eq_append_iff.mp ht with ⟨rfl, rfl⟩ | ⟨s, rfl, hs⟩
  · exact Or.inr ⟨[], by simp [hl], rfl⟩
  · exact Or.inl ⟨s, hl, hs⟩

lemma join (hl : Avoids132 l) (hr : Avoids132 r) (d : Above l r) :
    Avoids132 (l ++ r) := by
  intro p y q e x hx z hz a c
  rcases splitAtEntry e with ⟨t, el, rfl⟩ | ⟨t, rfl, er⟩
  · rcases mem_append.mp hz with h | h
    · exact hl p y t el x hx z h a c
    · exact (d x (by rw [el]; exact mem_append_left _ hx) z h).asymm a
  · rcases mem_append.mp hx with h | h
    · exact (d x h z (by rw [er]; simp [hz])).asymm a
    · exact hr t y q er x h z hz a c

lemma addMax (hl : Avoids132 l) (d : ∀ x ∈ l, x < m) :
    Avoids132 (l ++ [m]) := by
  intro p y q e x hx z hz a c
  rcases splitAtEntry e with ⟨t, el, rfl⟩ | ⟨t, rfl, er⟩
  · rcases mem_append.mp hz with h | h
    · exact hl p y t el x hx z h a c
    · simp only [List.mem_singleton] at h
      subst z
      exact (d y (by simp [el])).asymm c
  · have := congrArg List.length er
    simp at this
    have hq : q = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hq] at hz

noncomputable def av (b n : ℕ) : Finset Word :=
  (range' b n).permutations.toFinset.filter Avoids132

@[simp] lemma mem_av : w ∈ av b n ↔ w.Perm (range' b n) ∧ Avoids132 w := by
  simp [av, mem_permutations]

lemma size (h : w ∈ av b n) : w.length = n := by
  simpa using (mem_av.mp h).1.length_eq

lemma bounds (h : w.Perm (range' b n)) {x : ℕ} (hx : x ∈ w) :
    b ≤ x ∧ x < b + n := by
  simpa using h.mem_iff.mp hx

lemma combine (hl : l.Perm (range' (b+j) i)) (hr : r.Perm (range' b j)) :
    (l ++ r).Perm (range' b (i+j)) := by
  apply perm_append_comm.trans
  have e : range' b j ++ range' (b+j) i = range' b (i+j) := by
    rw [add_comm i j, ← range'_append (s := b) (m := j) (n := i) (step := 1), one_mul]
  rw [← e]
  exact hr.append hl

lemma aboveOf (hl : l.Perm (range' (b+j) i)) (hr : r.Perm (range' b j)) :
    Above l r := fun _ hx _ hz => lt_of_lt_of_le (bounds hr hz).2 (bounds hl hx).1

lemma cancelLeft {t : Word} (h : (l ++ r).Perm (l ++ t)) : r.Perm t := by
  induction l with
  | nil => exact h
  | cons x l ih => exact ih h.cons_inv

lemma separate (h : (l ++ r).Perm (range' b (i+j))) (d : Above l r)
    (hi : l.length = i) (hj : r.length = j) :
    l.Perm (range' (b+j) i) ∧ r.Perm (range' b j) := by
  have nd := nodup_append.mp (h.nodup_iff.mpr (nodup_range' 1))
  have sub : l.toFinset ⊆ (range' (b+j) i).toFinset := by
    intro x hx
    replace hx := List.mem_toFinset.mp hx
    have bx := bounds h (mem_append_left r hx)
    have small : r.toFinset ⊆ Finset.Ico b x := by
      intro z hz
      replace hz := List.mem_toFinset.mp hz
      exact Finset.mem_Ico.mpr ⟨(bounds h (mem_append_right l hz)).1, d x hx z hz⟩
    have le := Finset.card_le_card small
    rw [List.toFinset_card_of_nodup nd.2.1, hj, Nat.card_Ico] at le
    simp only [List.mem_toFinset, List.mem_range'_1]
    omega
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [List.toFinset_card_of_nodup nd.1, List.toFinset_card_of_nodup (nodup_range' 1),
      length_range', hi])
  have pl : l.Perm (range' (b+j) i) := by
    apply (perm_ext_iff_of_nodup nd.1 (nodup_range' 1)).mpr
    intro x
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp eq x
  refine ⟨pl, ?_⟩
  have e := h.trans (combine pl (List.Perm.refl (range' b j))).symm
  exact cancelLeft e

lemma pivotPerm :
    (l ++ (b+n) :: r).Perm (range' b (n+1)) ↔
      (l ++ r).Perm (range' b n) := by
  rw [range'_1_concat]
  constructor
  · intro h
    exact (perm_middle.symm.trans (h.trans perm_append_comm)).cons_inv
  · intro h
    exact perm_middle.trans ((h.cons _).trans (perm_append_comm (l₁ := [b+n])))

lemma pivot (e : i+j = n) (hi : l.length = i) (hj : r.length = j) :
    l ++ (b+n) :: r ∈ av b (n+1) ↔ l ∈ av (b+j) i ∧ r ∈ av b j := by
  rw [mem_av, pivotPerm, mem_av, mem_av]
  subst n
  constructor
  · rintro ⟨p, h⟩
    have d : Above l r := by
      intro x hx z hz
      have ne := (nodup_append.mp (p.nodup_iff.mpr (nodup_range' 1))).2.2 x hx z hz
      have lt := (bounds p (mem_append_right l hz)).2
      exact lt_of_not_ge fun le => h l _ r rfl x hx z hz (lt_of_le_of_ne le ne) lt
    obtain ⟨pl, pr⟩ := separate p d hi hj
    exact ⟨⟨pl, (parts h).1⟩, pr, (parts (l := [_]) (r := r) (parts h).2).2⟩
  · rintro ⟨⟨pl, hl⟩, pr, hr⟩
    have p := combine pl pr
    refine ⟨p, ?_⟩
    have al := addMax hl (m := b+(i+j)) fun _ hx => (bounds p (mem_append_left r hx)).2
    rw [← List.singleton_append, ← List.append_assoc]
    apply join al hr
    intro x hx z hz
    rcases mem_append.mp hx with h | h
    · exact aboveOf pl pr x h z hz
    · rw [List.mem_singleton] at h
      subst x
      exact (bounds p (mem_append_right l hz)).2

lemma uniquePivot {s t : Word} (hl : m ∉ l) (hs : m ∉ s)
    (e : l ++ m :: r = s ++ m :: t) : l = s := by
  rcases append_eq_append_iff.mp e with ⟨u, rfl, h⟩ | ⟨u, rfl, h⟩
  · rcases cons_eq_append_iff.mp h with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
    · simp
    · simp at hs
  · rcases cons_eq_append_iff.mp h with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
    · simp
    · simp at hl

noncomputable def bucket (b n : ℕ) (k : Fin (n+1)) : Finset Word :=
  ((av (b+(n-k.val)) k.val) ×ˢ (av b (n-k.val))).image
    fun u => u.1 ++ (b+n) :: u.2

lemma partition (b n : ℕ) :
    av b (n+1) = Finset.univ.biUnion (bucket b n) := by
  ext w
  rw [Finset.mem_biUnion]
  constructor
  · intro hw
    have hm : b+n ∈ w := (mem_av.mp hw).1.mem_iff.mpr (by simp)
    obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hm
    have len := size hw
    simp only [length_append, length_cons] at len
    have ht : t.length = n - s.length := by omega
    refine ⟨⟨s.length, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨(s,t), Finset.mem_product.mpr
      ((pivot (by omega : s.length + (n-s.length) = n) rfl ht).mp hw), rfl⟩
  · rintro ⟨k, _, hk⟩
    obtain ⟨⟨s,t⟩, h, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp h
    exact (pivot (by omega : k.val + (n-k.val) = n) (size hs) (size ht)).mpr ⟨hs,ht⟩

lemma bucketDisjoint (b n : ℕ) :
    (↑(Finset.univ : Finset (Fin (n+1))) : Set _).PairwiseDisjoint (bucket b n) := by
  intro k _ u _ ne
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨⟨s,t⟩, h, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨l,r⟩, g, eq⟩ := Finset.mem_image.mp hw'
  have hs : s ∈ av (b+(n-k.val)) k.val := (Finset.mem_product.mp h).1
  have hl : l ∈ av (b+(n-u.val)) u.val := (Finset.mem_product.mp g).1
  have e : l = s := uniquePivot (m := b+n) (r := r) (t := t)
    (fun hx => by have := (bounds (mem_av.mp hl).1 hx).2; omega)
    (fun hx => by have := (bounds (mem_av.mp hs).1 hx).2; omega) eq
  exact ne (Fin.ext ((size hs).symm.trans (e ▸ size hl)))

lemma countAv (n b : ℕ) : (av b n).card = catalan n := by
  induction n using Nat.case_strong_induction_on generalizing b with
  | hz =>
    have h : av b 0 = {[]} := by
      ext w
      rw [Finset.mem_singleton]
      constructor
      · exact fun hw => List.length_eq_zero_iff.mp (size hw)
      · rintro rfl
        simp [Avoids132]
    rw [h, Finset.card_singleton, catalan_zero]
  | hi n ih =>
    rw [partition, Finset.card_biUnion (bucketDisjoint b n), catalan_succ]
    apply Finset.sum_congr rfl
    intro k _
    unfold bucket
    rw [Finset.card_image_iff.mpr, Finset.card_product,
      ih k.val (by omega), ih (n-k.val) (by omega)]
    rintro ⟨s,t⟩ hs ⟨l,r⟩ hl eq
    have len : s.length = l.length :=
      (size (Finset.mem_product.mp hs).1).trans (size (Finset.mem_product.mp hl).1).symm
    obtain ⟨e,f⟩ := List.append_inj (t₁ := (b+n) :: t) (t₂ := (b+n) :: r) eq len
    exact Prod.ext e (List.cons.inj f).2

lemma scoreBound (p r : Word) : matchesNW p r ≤ r.length := by
  induction r generalizing p with
  | nil => simp [matchesNW]
  | cons y r ih =>
    rw [matchesNW, length_cons]
    specialize ih (p ++ [y])
    split <;> omega

lemma firstThree (len : l.length = 3) : matchesNW [] (l ++ r) = matchesNW l r := by
  match l with
  | x :: y :: z :: [] =>
    simp only [List.cons_append, List.nil_append, matchesNW]
    have h₁ := List.length_filter_le (fun a => decide (y < a)) [x]
    have h₂ := List.length_filter_le (fun a => decide (z < a)) [x,y]
    simp only [length_cons, length_nil] at h₁ h₂
    rw [if_neg (by simp), if_neg (by omega), if_neg (by omega)]
    simp
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at len

lemma threshold {t : Word} {y : ℕ} (len : l.length = 3) (d : Above l t) :
    3 ≤ ((l ++ t).filter (fun x => y < x)).length ↔ ∀ x ∈ l, y < x := by
  rw [List.filter_append, length_append]
  constructor
  · intro h
    by_contra! bad
    obtain ⟨x, hx, hxy⟩ := bad
    have ht : t.filter (fun a => y < a) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨hz, hy⟩ := List.mem_filter.mp hz
      exact (not_lt_of_ge ((d x hx z hz).le.trans hxy)) (of_decide_eq_true hy)
    rw [ht, length_nil] at h
    have le := List.length_filter_le (fun a => decide (y < a)) l
    have eq : l.filter (fun a => y < a) = l :=
      List.filter_sublist.eq_of_length (by omega)
    exact (not_lt_of_ge hxy) (of_decide_eq_true (List.filter_eq_self.mp eq x hx))
  · intro h
    rw [List.filter_eq_self.mpr (by simpa using h), len]
    omega

lemma fullScore {t : Word} (len : l.length = 3) (d : Above l t) :
    matchesNW (l ++ t) r = r.length ↔ Above l r := by
  induction r generalizing t with
  | nil => simp [matchesNW, Above]
  | cons y r ih =>
    rw [matchesNW, length_cons, List.append_assoc]
    by_cases hy : ∀ x ∈ l, y < x
    · rw [if_pos ((threshold len d).mpr hy), Nat.add_comm 1, Nat.add_right_cancel_iff, ih (t := t ++ [y]) (by
        intro x hx z hz
        rcases List.mem_append.mp hz with h | h
        · exact d x hx z h
        · rw [List.mem_singleton] at h
          subst z; exact hy x hx)]
      constructor
      · intro h x hx z hz
        rcases List.mem_cons.mp hz with rfl | hm
        · exact hy x hx
        · exact h x hx z hm
      · exact fun h x hx z hz => h x hx z (List.mem_cons_of_mem _ hz)
    · rw [if_neg (mt (threshold len d).mp hy)]
      have bound := scoreBound (l ++ (t ++ [y])) r
      constructor
      · intro h
        omega
      · exact fun h => False.elim (hy fun x hx => h x hx y (by simp))

lemma topThree (len : l.length = 3) :
    matchesNW [] (l ++ r) = r.length ↔ Above l r := by
  rw [firstThree len]
  simpa using (fullScore (r := r) (t := []) len (by simp [Above]))

lemma coefficient (n : ℕ) : a (n+3) = 5 * catalan n := by
  let f : Word × Word → Word := fun u => u.1 ++ u.2
  have eq : ((List.range (n+3)).permutations.toFinset.filter fun w =>
      Avoids132 w ∧ matchesNW [] w = n+3-3) =
      ((av n 3) ×ˢ (av 0 n)).image f := by
    ext w
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_permutations, List.range_eq_range',
      Nat.add_sub_cancel, Finset.mem_image]
    constructor
    · rintro ⟨p,h,score⟩
      have len : w.length = n+3 := by simpa using p.length_eq
      let l := w.take 3
      let r := w.drop 3
      have e : l ++ r = w := List.take_append_drop _ _
      have hi : l.length = 3 := by simp [l, len]
      have hj : r.length = n := by simp [r, len]
      have d := (topThree (r := r) hi).mp (by rw [e, hj, score])
      have hp : (l ++ r).Perm (range' 0 (3+n)) := by rw [e, Nat.add_comm 3]; exact p
      obtain ⟨pl, pr⟩ := separate hp d hi hj
      rw [Nat.zero_add] at pl
      obtain ⟨hl,hr⟩ := parts (l := l) (r := r) (by rw [e]; exact h)
      exact ⟨(l,r), Finset.mem_product.mpr
        ⟨mem_av.mpr ⟨pl,hl⟩,mem_av.mpr ⟨pr,hr⟩⟩, e⟩
    · rintro ⟨⟨l,r⟩,hm,rfl⟩
      obtain ⟨hl,hr⟩ := Finset.mem_product.mp hm
      have hi := size hl
      have hj := size hr
      obtain ⟨pl,al⟩ := mem_av.mp hl
      obtain ⟨pr,ar⟩ := mem_av.mp hr
      have pl' : l.Perm (range' (0+n) 3) := by simpa using pl
      have d := aboveOf pl' pr
      refine ⟨?_, join al ar d, ((topThree hi).mpr d).trans hj⟩
      rw [Nat.add_comm n 3]
      exact combine pl' pr
  have inj : Set.InjOn f ↑((av n 3) ×ˢ (av 0 n)) := by
    rintro ⟨s,t⟩ hs ⟨l,r⟩ hl e
    have len : s.length = l.length :=
      (size (Finset.mem_product.mp hs).1).trans (size (Finset.mem_product.mp hl).1).symm
    obtain ⟨h,g⟩ := List.append_inj (t₁ := t) (t₂ := r) e len
    exact Prod.ext h g
  unfold a
  rw [eq, Finset.card_image_iff.mpr inj, Finset.card_product, countAv, countAv, catalan_three]

lemma step (n : ℕ) : (n+2) * catalan (n+1) = 2 * (2*n+1) * catalan n := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n+1 by omega)
  rw [succ_mul_catalan_eq_centralBinom (n+1), Nat.succ_mul_centralBinom_succ,
    ← succ_mul_catalan_eq_centralBinom n]
  ring

end A212344

theorem OMA.solution : type_of% @OMA.S_oeis_a212344_c2.main := by
  intro n
  refine ⟨A212344.coefficient n, ?_⟩
  rw [show n+4 = n+1+3 by omega, A212344.coefficient, A212344.coefficient]
  calc
    _ = 5 * ((n+2) * catalan (n+1)) := by ring
    _ = _ := by rw [A212344.step]; ring

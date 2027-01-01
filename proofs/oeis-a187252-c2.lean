import OMAStatements.S_oeis_a187252_c2
import Mathlib

/-!
Route.

Part (i), the enumeration, is this edition's. Summing over the cycles c instead of the
permutations, a cycle c lies in the cycle factorisation of exactly (n - |supp c|)! permutations
(those of the form c * tau with tau fixing supp c). Grouping the cycles by their support S, a cycle
with support S is the same thing as its word from min S, a list of the elements of S with min S
first (Mathlib's toList and formPerm are inverse), so there are (k-1)! of them for |S| = k >= 2,
and the ones with fewer than 3 alternating runs are those whose word after min S is unimodal
(increasing, then decreasing); removing the least remaining element, which sits at one end of a
unimodal list, shows there are 2^(k-2) of them. Hence the count is
Sum_k binomial(n,k) (n-k)! ((k-1)! - 2^(k-2)), and the equation defining G says exactly that
[x^k] G - [x^(k-1)] G = ((k-1)! - 2^(k-2))/k!, which gives n! [x^n] G.

Part (ii), the recurrence, is the merged proof of the earlier edition on main
(proofs/oeis-a187252.lean, which proves @ivillar's statement), repeated here word for word up to
the change of namespace; its coefficient step is also reused in coeff_G below.
Credit: @ivillar for the earlier statement, and the authors of that merged proof.
-/

namespace OMA.P_oeis_a187252_c2

open Finset OMA.S_oeis_a187252_c2

section Lists
variable {α : Type*} [LinearOrder α]

def UpDown : List α → Prop
  | a :: b :: t => (a < b ∧ UpDown (b :: t)) ∨ List.IsChain (· > ·) (a :: b :: t)
  | _ => True

theorem turns_down : ∀ (t : List α) (a b : α), b < a → (a :: b :: t).Nodup →
    (turns (a :: b :: t) = 0 ↔ List.IsChain (· > ·) (a :: b :: t))
  | [], a, b, h, _ => by simp [turns, h]
  | c :: t, a, b, h, hn => by
    have hbc : b ≠ c := by
      intro e; subst e; simp at hn
    rcases lt_or_gt_of_ne hbc with hbc | hbc
    · have : ¬ (a < b ↔ b < c) := by
        rw [iff_def]; intro ⟨_, h2⟩; exact absurd (h2 hbc) (not_lt.mpr h.le)
      simp only [turns, this, if_false, List.isChain_cons_cons]
      constructor
      · intro e; omega
      · rintro ⟨-, h', -⟩; exact absurd h' (not_lt.mpr hbc.le)
    · have : (a < b ↔ b < c) := by
        constructor
        · intro h'; exact absurd h' (not_lt.mpr h.le)
        · intro h'; exact absurd h' (not_lt.mpr hbc.le)
      have ih := turns_down t b c hbc (List.Nodup.of_cons hn)
      rw [show turns (a :: b :: c :: t) = turns (b :: c :: t) by simp [turns, this], ih]
      rw [List.isChain_cons_cons (a := a)]
      simp [h]

theorem turns_up : ∀ (t : List α) (a b : α), a < b → (a :: b :: t).Nodup →
    (turns (a :: b :: t) ≤ 1 ↔ UpDown (a :: b :: t))
  | [], a, b, h, _ => by simp [turns, UpDown, h]
  | c :: t, a, b, h, hn => by
    have hbc : b ≠ c := by
      intro e; subst e; simp at hn
    have hnot : ¬ List.IsChain (· > ·) (a :: b :: c :: t) := by
      rw [List.isChain_cons_cons]; rintro ⟨h', -⟩; exact absurd h' (not_lt.mpr h.le)
    rcases lt_or_gt_of_ne hbc with hbc | hbc
    · have : (a < b ↔ b < c) := ⟨fun _ => hbc, fun _ => h⟩
      have ih := turns_up t b c hbc (List.Nodup.of_cons hn)
      rw [show turns (a :: b :: c :: t) = turns (b :: c :: t) by simp [turns, this], ih]
      simp only [UpDown] at *
      constructor
      · intro h'; exact Or.inl ⟨h, h'⟩
      · rintro (⟨-, h'⟩ | h')
        · exact h'
        · exact absurd h' hnot
    · have : ¬ (a < b ↔ b < c) := by
        rw [iff_def]; intro ⟨h1, _⟩; exact absurd (h1 h) (not_lt.mpr hbc.le)
      have ih := turns_down t b c hbc (List.Nodup.of_cons hn)
      rw [show turns (a :: b :: c :: t) = 1 + turns (b :: c :: t) by simp [turns, this]]
      have e2 : UpDown (a :: b :: c :: t) ↔ List.IsChain (· > ·) (b :: c :: t) := by
        simp only [UpDown]
        constructor
        · rintro (⟨-, (⟨h', -⟩ | h')⟩ | h')
          · exact absurd h' (not_lt.mpr hbc.le)
          · exact h'
          · exact absurd h' hnot
        · intro h'; exact Or.inl ⟨h, Or.inr h'⟩
      rw [e2, ← ih]
      omega

theorem upDown_of_chain : ∀ (l : List α), List.IsChain (· > ·) l → UpDown l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => Or.inr h

theorem upDown_cons_iff (m b : α) (t : List α) (hm : m < b) :
    UpDown (m :: b :: t) ↔ UpDown (b :: t) := by
  simp only [UpDown]
  constructor
  · rintro (⟨-, h⟩ | h)
    · exact h
    · rw [List.isChain_cons_cons] at h; exact absurd h.1 (not_lt.mpr hm.le)
  · intro h; exact Or.inl ⟨hm, h⟩

theorem upDown_append_iff (m : α) : ∀ (l : List α), (∀ x ∈ l, m < x) →
    (UpDown (l ++ [m]) ↔ UpDown l)
  | [], _ => by simp [UpDown]
  | [a], h => by
    have : m < a := h a (by simp)
    simp [UpDown, List.isChain_cons_cons, this]
  | a :: b :: t, h => by
    have ih := upDown_append_iff m (b :: t) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hc : List.IsChain (· > ·) ((a :: b :: t) ++ [m]) ↔ List.IsChain (· > ·) (a :: b :: t) := by
      rw [List.isChain_append]
      constructor
      · exact fun h' => h'.1
      · intro h'
        refine ⟨h', by simp, ?_⟩
        intro x hx y hy
        simp at hy; subst hy
        exact h x (List.mem_of_getLast? hx)
    show ((a < b ∧ UpDown ((b :: t) ++ [m])) ∨ List.IsChain (· > ·) ((a :: b :: t) ++ [m])) ↔ _
    rw [ih, hc]; rfl

theorem upDown_min : ∀ (l : List α) (m : α), UpDown l → l.Nodup → m ∈ l → (∀ x ∈ l, m ≤ x) →
    l.head? = some m ∨ l.getLast? = some m
  | [], _, _, _, hm, _ => by simp at hm
  | [a], m, _, _, hm, _ => by simp at hm; simp [hm]
  | a :: b :: t, m, hu, hn, hm, hmin => by
    by_cases hma : m = a
    · left; simp [hma]
    have hm' : m ∈ b :: t := by
      rcases List.mem_cons.mp hm with h | h
      · exact absurd h hma
      · exact h
    have hu' : UpDown (b :: t) := by
      rcases hu with ⟨-, h⟩ | h
      · exact h
      · rw [List.isChain_cons_cons] at h; exact upDown_of_chain _ h.2
    rcases upDown_min (b :: t) m hu' (List.Nodup.of_cons hn) hm'
        (fun x hx => hmin x (List.mem_cons_of_mem _ hx)) with h | h
    · have hb : b = m := by simpa using h
      have hab : m < a := lt_of_le_of_ne (hmin a (by simp)) (Ne.symm (fun e => hma e.symm))
      rcases hu with ⟨h1, -⟩ | h2
      · exact absurd h1 (not_lt.mpr (hb ▸ hab.le))
      · right
        cases t with
        | nil => simpa using hb
        | cons c t =>
          rw [List.isChain_cons_cons, List.isChain_cons_cons] at h2
          exact absurd (hmin c (by simp)) (not_le.mpr (hb ▸ h2.2.1))
    · right
      rw [List.getLast?_cons_cons]; exact h

end Lists

section Arr
variable {α : Type*} [LinearOrder α]

noncomputable def Arr (T : Finset α) : Finset (List α) := T.toList.permutations.toFinset

theorem mem_Arr {T : Finset α} {l : List α} : l ∈ Arr T ↔ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ T := by
  rw [Arr, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr (Finset.nodup_toList T), fun x => ?_⟩
    rw [h.mem_iff, Finset.mem_toList]
  · rintro ⟨hn, hx⟩
    rw [List.perm_ext_iff_of_nodup hn (Finset.nodup_toList T)]
    intro x; rw [hx, Finset.mem_toList]

theorem card_Arr (T : Finset α) : #(Arr T) = (#T).factorial := by
  rw [Arr, List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.nodup_toList T)),
    List.length_permutations, Finset.length_toList]

theorem cons_mem_Arr {a : α} {s : Finset α} {l : List α} (has : a ∉ s) :
    a :: l ∈ Arr (insert a s) ↔ l ∈ Arr s := by
  simp only [mem_Arr, List.nodup_cons, List.mem_cons, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hal, hn⟩, hx⟩
    refine ⟨hn, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have hxa : x ≠ a := fun e => hal (e ▸ h)
      exact ((hx x).mp (Or.inr h)).resolve_left hxa
    · have hxa : x ≠ a := fun e => has (e ▸ h)
      exact ((hx x).mpr (Or.inr h)).resolve_left hxa
  · rintro ⟨hn, hx⟩
    refine ⟨⟨fun h => has ((hx a).mp h), hn⟩, fun x => ?_⟩
    rw [hx]

theorem append_mem_Arr {a : α} {s : Finset α} {l : List α} (has : a ∉ s) :
    l ++ [a] ∈ Arr (insert a s) ↔ l ∈ Arr s := by
  have e : l ++ [a] ∈ Arr (insert a s) ↔ a :: l ∈ Arr (insert a s) := by
    simp only [Arr, List.mem_toFinset, List.mem_permutations]
    exact ⟨fun h => (List.perm_append_singleton a l).symm.trans h,
      fun h => (List.perm_append_singleton a l).trans h⟩
  rw [e, cons_mem_Arr has]

open Classical in
theorem card_UD (T : Finset α) (hT : T.Nonempty) :
    #((Arr T).filter UpDown) = 2 ^ (#T - 1) := by
  induction T using Finset.induction_on_min with
  | empty => simp at hT
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have : (Arr ({a} : Finset α)).filter UpDown = {[a]} := by
        ext l
        simp only [mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hl, -⟩
          have := (cons_mem_Arr (a := a) (s := ∅) (l := []) (by simp)).mpr
            (by rw [mem_Arr]; simp)
          rw [mem_Arr] at hl
          rcases l with _ | ⟨b, t⟩
          · simpa using (hl.2 a).mpr (by simp)
          · have hb : b = a := by simpa using (hl.2 b).mp (by simp)
            subst hb
            cases t with
            | nil => rfl
            | cons c t =>
              have hc : c = b := by simpa using (hl.2 c).mp (by simp)
              subst hc; simp at hl
        · rintro rfl
          refine ⟨?_, trivial⟩
          rw [mem_Arr]; simp
      simp [this]
    · have key : (Arr (insert a s)).filter UpDown =
          ((Arr s).filter UpDown).image (a :: ·) ∪ ((Arr s).filter UpDown).image (· ++ [a]) := by
        ext l
        simp only [mem_filter, mem_union, mem_image]
        constructor
        · rintro ⟨hl, hu⟩
          have hl' := mem_Arr.mp hl
          have hmin : ∀ x ∈ l, a ≤ x := by
            intro x hx
            rcases Finset.mem_insert.mp ((hl'.2 x).mp hx) with h | h
            · exact h.symm.le
            · exact (ha x h).le
          rcases upDown_min l a hu hl'.1 ((hl'.2 a).mpr (Finset.mem_insert_self a s)) hmin with
            h | h
          · obtain ⟨l', rfl⟩ := List.head?_eq_some_iff.mp h
            have hl'' : l' ∈ Arr s := (cons_mem_Arr has).mp hl
            refine Or.inl ⟨l', ⟨hl'', ?_⟩, rfl⟩
            obtain ⟨y, hy⟩ := hs
            rcases l' with _ | ⟨b, t⟩
            · exact absurd ((mem_Arr.mp hl'').2 y |>.mpr hy) (by simp)
            · exact (upDown_cons_iff a b t (ha b ((mem_Arr.mp hl'').2 b |>.mp (by simp)))).mp hu
          · obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.mp h
            have hl'' : l' ∈ Arr s := (append_mem_Arr has).mp hl
            refine Or.inr ⟨l', ⟨hl'', ?_⟩, rfl⟩
            exact (upDown_append_iff a l' (fun x hx => ha x ((mem_Arr.mp hl'').2 x |>.mp hx))).mp hu
        · rintro (⟨l', ⟨hl', hu⟩, rfl⟩ | ⟨l', ⟨hl', hu⟩, rfl⟩)
          · refine ⟨(cons_mem_Arr has).mpr hl', ?_⟩
            obtain ⟨y, hy⟩ := hs
            rcases l' with _ | ⟨b, t⟩
            · exact absurd ((mem_Arr.mp hl').2 y |>.mpr hy) (by simp)
            · exact (upDown_cons_iff a b t (ha b ((mem_Arr.mp hl').2 b |>.mp (by simp)))).mpr hu
          · refine ⟨(append_mem_Arr has).mpr hl', ?_⟩
            exact (upDown_append_iff a l' (fun x hx => ha x ((mem_Arr.mp hl').2 x |>.mp hx))).mpr hu
      have hdisj : Disjoint (((Arr s).filter UpDown).image (a :: ·))
          (((Arr s).filter UpDown).image (· ++ [a])) := by
        rw [Finset.disjoint_left]
        rintro l hl1 hl2
        simp only [mem_image, mem_filter] at hl1 hl2
        obtain ⟨l1, ⟨h1, -⟩, rfl⟩ := hl1
        obtain ⟨l2, ⟨h2, -⟩, e⟩ := hl2
        rcases l2 with _ | ⟨b, t⟩
        · obtain ⟨y, hy⟩ := hs
          exact absurd ((mem_Arr.mp h2).2 y |>.mpr hy) (by simp)
        · simp only [List.cons_append, List.cons.injEq] at e
          exact has (e.1 ▸ (mem_Arr.mp h2).2 b |>.mp (by simp))
      rw [key, card_union_of_disjoint hdisj, card_image_of_injective _ (List.cons_injective),
        card_image_of_injective _ (List.append_left_injective [a]), ih hs,
        card_insert_of_notMem has]
      have : 1 ≤ #s := hs.card_pos
      rw [← two_mul, ← pow_succ']
      congr 1; omega

theorem card_head (S : Finset α) (hS : S.Nonempty) :
    #((Arr S).filter (fun l => l.head? = some (S.min' hS))) = (#S - 1).factorial := by
  set m := S.min' hS
  have hm : m ∈ S := S.min'_mem hS
  have hS' : insert m (S.erase m) = S := Finset.insert_erase hm
  have key : (Arr S).filter (fun l => l.head? = some m) = (Arr (S.erase m)).image (m :: ·) := by
    ext l
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hl, h⟩
      obtain ⟨l', rfl⟩ := List.head?_eq_some_iff.mp h
      refine ⟨l', ?_, rfl⟩
      rw [← cons_mem_Arr (Finset.notMem_erase m S), hS']; exact hl
    · rintro ⟨l', hl', rfl⟩
      refine ⟨?_, rfl⟩
      rw [← hS', cons_mem_Arr (Finset.notMem_erase m S)]; exact hl'
  rw [key, card_image_of_injective _ List.cons_injective, card_Arr, Finset.card_erase_of_mem hm]

open Classical in
theorem card_head_bad (S : Finset α) (hS : S.Nonempty) (h2 : 2 ≤ #S) :
    #((Arr S).filter (fun l => l.head? = some (S.min' hS) ∧ turns l ≤ 1)) = 2 ^ (#S - 2) := by
  set m := S.min' hS
  have hm : m ∈ S := S.min'_mem hS
  have hS' : insert m (S.erase m) = S := Finset.insert_erase hm
  have hne : (S.erase m).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hm]; omega
  have hlt : ∀ x ∈ S.erase m, m < x := fun x hx =>
    lt_of_le_of_ne (S.min'_le x (Finset.mem_of_mem_erase hx)) (Ne.symm (Finset.ne_of_mem_erase hx))
  have key : (Arr S).filter (fun l => l.head? = some m ∧ turns l ≤ 1) =
      ((Arr (S.erase m)).filter UpDown).image (m :: ·) := by
    ext l
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hl, h, ht⟩
      obtain ⟨l', rfl⟩ := List.head?_eq_some_iff.mp h
      have hl' : l' ∈ Arr (S.erase m) := by
        rw [← cons_mem_Arr (Finset.notMem_erase m S), hS']; exact hl
      refine ⟨l', ⟨hl', ?_⟩, rfl⟩
      obtain ⟨y, hy⟩ := hne
      rcases l' with _ | ⟨b, t⟩
      · exact absurd ((mem_Arr.mp hl').2 y |>.mpr hy) (by simp)
      · have hb := hlt b ((mem_Arr.mp hl').2 b |>.mp (by simp))
        exact (upDown_cons_iff m b t hb).mp ((turns_up t m b hb (mem_Arr.mp hl).1).mp ht)
    · rintro ⟨l', ⟨hl', hu⟩, rfl⟩
      have hl : m :: l' ∈ Arr S := by
        rw [← hS', cons_mem_Arr (Finset.notMem_erase m S)]; exact hl'
      refine ⟨hl, rfl, ?_⟩
      obtain ⟨y, hy⟩ := hne
      rcases l' with _ | ⟨b, t⟩
      · exact absurd ((mem_Arr.mp hl').2 y |>.mpr hy) (by simp)
      · have hb := hlt b ((mem_Arr.mp hl').2 b |>.mp (by simp))
        exact (turns_up t m b hb (mem_Arr.mp hl).1).mpr ((upDown_cons_iff m b t hb).mpr hu)
  rw [key, card_image_of_injective _ List.cons_injective, card_UD _ hne,
    Finset.card_erase_of_mem hm]
  rw [Nat.sub_sub]

end Arr

section Cycles
open Equiv
variable {n : ℕ}

theorem cycleWord_of_cycle (c : Perm (Fin n)) (hc : c.IsCycle) :
    cycleWord c ∈ Arr c.support ∧
      (cycleWord c).head? = some (c.support.min' hc.nonempty_support) := by
  have hne := hc.nonempty_support
  set m := c.support.min' hne
  have hm : m ∈ c.support := c.support.min'_mem hne
  have hw : cycleWord c = c.toList m := by simp [cycleWord, hne, m]
  rw [hw]
  refine ⟨mem_Arr.mpr ⟨Perm.nodup_toList c m, fun x => ?_⟩, ?_⟩
  · rw [Perm.mem_toList_iff]
    constructor
    · rintro ⟨h, -⟩; exact (Perm.SameCycle.mem_support_iff h).mp hm
    · intro hx
      exact ⟨hc.sameCycle (Perm.mem_support.mp hm) (Perm.mem_support.mp hx), hm⟩
  · have hlen : 2 ≤ (c.toList m).length := by
      rw [Perm.length_toList, hc.cycleOf_eq (Perm.mem_support.mp hm)]
      exact hc.two_le_card_support
    have h0 := Perm.toList_getElem_zero c m hm
    rcases hl : c.toList m with _ | ⟨a, t⟩
    · rw [hl] at hlen; simp at hlen
    · simp only [hl, List.getElem_cons_zero] at h0
      simp [h0]

theorem formPerm_toList_cycle (c : Perm (Fin n)) (hc : c.IsCycle) : (cycleWord c).formPerm = c := by
  have hne := hc.nonempty_support
  have hm : c.support.min' hne ∈ c.support := c.support.min'_mem hne
  simp only [cycleWord, hne, dif_pos]
  rw [Perm.formPerm_toList, hc.cycleOf_eq (Perm.mem_support.mp hm)]

theorem formPerm_props (S : Finset (Fin n)) (hS : S.Nonempty) (h2 : 2 ≤ #S) (l : List (Fin n))
    (hl : l ∈ Arr S) (hh : l.head? = some (S.min' hS)) :
    l.formPerm.IsCycle ∧ l.formPerm.support = S ∧ cycleWord l.formPerm = l := by
  obtain ⟨hn, hx⟩ := mem_Arr.mp hl
  have htf : l.toFinset = S := by ext x; simp [hx]
  have hlen : 2 ≤ l.length := by
    rw [← List.toFinset_card_of_nodup hn, htf]; exact h2
  have hns : ∀ x, l ≠ [x] := by
    intro x e; rw [e] at hlen; simp at hlen
  have hsupp : l.formPerm.support = S := by
    rw [List.support_formPerm_of_nodup l hn hns, htf]
  refine ⟨List.isCycle_formPerm hn hlen, hsupp, ?_⟩
  have hne : l.formPerm.support.Nonempty := by rw [hsupp]; exact hS
  have hmin : l.formPerm.support.min' hne = l.get ⟨0, by omega⟩ := by
    have : l.formPerm.support.min' hne = S.min' hS := by simp only [hsupp]
    rw [this]
    rcases l with _ | ⟨a, t⟩
    · simp at hlen
    · simp at hh; simp [hh]
  simp only [cycleWord, hne, dif_pos, hmin]
  exact Perm.toList_formPerm_nontrivial l hlen hn

open Classical in
theorem card_cycles_word (S : Finset (Fin n)) (hS : S.Nonempty) (h2 : 2 ≤ #S)
    (P : List (Fin n) → Prop) :
    #{c : Perm (Fin n) | c.IsCycle ∧ c.support = S ∧ P (cycleWord c)} =
      #((Arr S).filter (fun l => l.head? = some (S.min' hS) ∧ P l)) := by
  refine Finset.card_bij' (fun c _ => cycleWord c) (fun l _ => l.formPerm) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    obtain ⟨hcy, hsupp, hP⟩ := hc
    obtain ⟨h1, h2'⟩ := cycleWord_of_cycle c hcy
    subst hsupp
    exact ⟨h1, h2', hP⟩
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    obtain ⟨hcy, hsupp, hw⟩ := formPerm_props S hS h2 l hl.1 hl.2.1
    exact ⟨hcy, hsupp, by rw [hw]; exact hl.2.2⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact formPerm_toList_cycle c hc.1
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact (formPerm_props S hS h2 l hl.1 hl.2.1).2.2

end Cycles

section Fiber
open Equiv
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem card_fix (S : Finset α) :
    #{τ : Perm α | ∀ a ∈ S, τ a = a} = (Fintype.card α - #S).factorial := by
  have h1 : #{τ : Perm α | ∀ a ∈ S, τ a = a} =
      Fintype.card {f : Perm α // ∀ a, ¬ (a ∉ S) → f a = a} := by
    rw [Fintype.card_subtype]
    congr 1; ext τ; simp
  rw [h1, ← Fintype.card_congr (Perm.subtypeEquivSubtypePerm (fun a => a ∉ S)), Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype, Finset.filter_not, Finset.card_sdiff_of_subset (by simp)]
  simp

theorem card_fiber_cycle (c : Perm α) (hc : c.IsCycle) :
    #{σ : Perm α | c ∈ σ.cycleFactorsFinset} = (Fintype.card α - #c.support).factorial := by
  rw [← card_fix c.support]
  refine Finset.card_bij' (fun σ _ => c⁻¹ * σ) (fun τ _ => c * τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.mem_cycleFactorsFinset_iff] at hσ ⊢
    intro a ha
    rw [Perm.mul_apply, ← hσ.2 a ha]; simp
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.mem_cycleFactorsFinset_iff] at hτ ⊢
    refine ⟨hc, fun a ha => ?_⟩
    rw [Perm.mul_apply, hτ a ha]
  · intro σ _; simp
  · intro τ _; simp

end Fiber

section Assembly
open Equiv

/-- The number of cycles on k given points with at least 3 alternating runs. -/
def g (k : ℕ) : ℕ := if 2 ≤ k then (k - 1).factorial - 2 ^ (k - 2) else 0

open Classical in
theorem card_good {n : ℕ} (S : Finset (Fin n)) :
    #{c : Perm (Fin n) | c.IsCycle ∧ c.support = S ∧ 3 ≤ altRuns (cycleWord c)} = g #S := by
  by_cases h2 : 2 ≤ #S
  · have hS : S.Nonempty := by rw [← Finset.card_pos]; omega
    rw [show #{c : Perm (Fin n) | c.IsCycle ∧ c.support = S ∧ 3 ≤ altRuns (cycleWord c)} =
        #((Arr S).filter (fun l => l.head? = some (S.min' hS) ∧ 3 ≤ altRuns l)) from by
      convert card_cycles_word S hS h2 (fun l => 3 ≤ altRuns l)]
    set H := (Arr S).filter (fun l => l.head? = some (S.min' hS)) with hHdef
    have hH : #H = (#S - 1).factorial := by rw [hHdef]; convert card_head S hS
    have hB : #(H.filter (fun l => turns l ≤ 1)) = 2 ^ (#S - 2) := by
      rw [hHdef, Finset.filter_filter]; convert card_head_bad S hS h2
    have hE : (Arr S).filter (fun l => l.head? = some (S.min' hS) ∧ 3 ≤ altRuns l) =
        H.filter (fun l => ¬ turns l ≤ 1) := by
      rw [hHdef, Finset.filter_filter]
      apply Finset.filter_congr
      intro l hl
      have hlen : l.length = #S := by
        obtain ⟨hn, hx⟩ := mem_Arr.mp hl
        rw [← List.toFinset_card_of_nodup hn]; congr 1; ext x; simp [hx]
      simp only [altRuns, show ¬ l.length ≤ 1 by omega, if_false]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hE]
    have := Finset.card_filter_add_card_filter_not (s := H) (fun l => turns l ≤ 1)
    rw [g, if_pos h2]; omega
  · rw [g, if_neg h2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro c - ⟨hc, hs, -⟩
    exact h2 (hs ▸ hc.two_le_card_support)

open Classical in
theorem N_eq_sum_cycles (n : ℕ) : N n = ∑ c : Perm (Fin n),
    if c.IsCycle ∧ 3 ≤ altRuns (cycleWord c) then (n - #c.support).factorial else 0 := by
  have h1 : ∀ σ : Perm (Fin n),
      (σ.cycleFactorsFinset.filter fun c => 3 ≤ altRuns (cycleWord c)).card =
        ∑ c : Perm (Fin n), if c ∈ σ.cycleFactorsFinset ∧ 3 ≤ altRuns (cycleWord c) then 1 else 0 := by
    intro σ
    rw [← Finset.card_filter]
    congr 1; ext c; simp
  simp only [N, h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.card_filter]
  split_ifs with hc
  · have hf := card_fiber_cycle c hc.1
    rw [Fintype.card_fin] at hf
    rw [← hf]
    congr 1; ext σ; simp [hc.2]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro σ - ⟨hσ, hg⟩
    exact hc ⟨(Perm.mem_cycleFactorsFinset_iff.mp hσ).1, hg⟩

open Classical in
theorem N_eq_sum (n : ℕ) : N n = ∑ k ∈ Finset.range (n + 1), n.choose k * ((n - k).factorial * g k) := by
  rw [N_eq_sum_cycles, ← Finset.sum_fiberwise Finset.univ (fun c : Perm (Fin n) => c.support)]
  have h2 : ∀ S : Finset (Fin n), (∑ c ∈ Finset.univ with c.support = S,
      if c.IsCycle ∧ 3 ≤ altRuns (cycleWord c) then (n - #c.support).factorial else 0) =
        (n - #S).factorial * g #S := by
    intro S
    rw [← card_good S, Finset.sum_congr rfl (g := fun c =>
      if c.IsCycle ∧ 3 ≤ altRuns (cycleWord c) then (n - #S).factorial else 0)]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        Finset.filter_filter, mul_comm]
      congr 2; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [hc]
  rw [Finset.sum_congr rfl fun S _ => h2 S, ← Finset.powerset_univ,
    Finset.sum_powerset_apply_card (f := fun k => (n - k).factorial * g k), Finset.card_univ,
    Fintype.card_fin]
  rfl

theorem pow_le_fact (j : ℕ) : 2 ^ j ≤ (j + 1).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith

theorem g_cast (j : ℕ) :
    ((g (j + 2) : ℕ) : ℚ) / ((j + 2).factorial : ℚ) = 1 / ((j : ℚ) + 2) - 2 ^ j / ((j + 2).factorial : ℚ) := by
  rw [g, if_pos (by omega), show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega,
    Nat.cast_sub (pow_le_fact j)]
  rw [Nat.factorial_succ (j + 1)]
  push_cast
  have : ((j + 1).factorial : ℚ) ≠ 0 := by positivity
  field_simp
  ring

open PowerSeries in
theorem coeff_G (G : ℚ⟦X⟧)
    (hG : (4 : ℚ) • (G * (1 - X)) = -((2 : ℚ) • X - 1 + rescale (2 : ℚ) (exp ℚ) + (4 : ℚ) • logOneSub)) :
    ∀ m : ℕ, coeff m G = ∑ k ∈ Finset.range (m + 1), ((g k : ℕ) : ℚ) / (k.factorial : ℚ) := by
  have E (k : ℕ) : coeff (k + 2) G = coeff (k + 1) G + 1 / (k + 2) - 2 ^ k / (k + 2).factorial := by
    have h := congrArg (coeff (k + 2)) hG
    simp [mul_sub, coeff_X, logOneSub] at h
    linear_combination h / 4
  have c1 : constantCoeff (rescale (2 : ℚ) (exp ℚ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]; simp
  have E0 : coeff 0 G = 0 := by
    have h := congrArg (coeff 0) hG
    simp [mul_sub, coeff_X, logOneSub] at h
    rw [coeff_zero_eq_constantCoeff_apply]
    linear_combination h / 4 - c1 / 4
  have E1 : coeff 1 G = 0 := by
    have h := congrArg (coeff 1) hG
    simp [mul_sub, coeff_X, logOneSub, E0] at h
    linear_combination h / 4
  intro m
  induction m with
  | zero => simp [E0, g]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    rcases m with _ | j
    · simp [E0, E1, g]
    · rw [E j, g_cast j]; push_cast; ring

end Assembly

theorem count_eq (G : PowerSeries ℚ)
    (hG : (4 : ℚ) • (G * (1 - PowerSeries.X)) = -((2 : ℚ) • PowerSeries.X - 1 +
      PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) + (4 : ℚ) • logOneSub)) (n : ℕ) :
    (N n : ℚ) = a G n := by
  rw [N_eq_sum, a, coeff_G G hG n, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h := Nat.choose_mul_factorial_mul_factorial hk'
  have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
  rw [← h]
  push_cast
  field_simp

end OMA.P_oeis_a187252_c2

open OMA.P_oeis_a187252_c2 OMA.S_oeis_a187252_c2 PowerSeries Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a187252_c2.main := by
  refine ⟨count_eq, ?_⟩
  intro G hG n hn
  have E k : coeff (k + 2) G = coeff (k + 1) G + 1 / (k + 2) - 2 ^ k / (k + 2)! := by
    have h := congrArg (coeff (k + 2)) hG
    simp [mul_sub, coeff_X, logOneSub] at h
    linear_combination h / 4
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [a, E, factorial]
  field

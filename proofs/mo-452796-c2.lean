import OMAStatements.S_mo_452796_c2
open OMA.S_mo_452796_c2

namespace CycleProof

theorem splitEdges (a : ℤ) (l r : List ℤ) :
    edges a (l ++ r) = edges a l ∪ edges (l.getLastD a) r := by
  induction l generalizing a with
  | nil => simp [edges, List.getLastD]
  | cons b l ih => rw [List.getLastD_cons]; simp [edges, ih]

def Possible (v : List ℤ) (g : ℕ) := ∃ x ∈ v, ∃ y ∈ v, Int.gcd x y = g

theorem possible {v : List ℤ} {a : ℤ} {l : List ℤ} {g : ℕ}
    (ha : a ∈ v) (hl : ∀ x ∈ l, x ∈ v) (hg : g ∈ edges a l) : Possible v g := by
  induction l generalizing a with
  | nil => simp [edges] at hg
  | cons b l ih =>
    have hb := hl b (by simp)
    simp only [edges, Finset.mem_insert] at hg
    rcases hg with rfl | h
    · exact ⟨a, ha, b, hb, rfl⟩
    · exact ih hb (fun x hx => hl x (by simp [hx])) h

def Reach (k : ℕ) (s : Row) :=
  ∃ r : List ℤ, r.Perm s.rest ∧ k ≤ score (s.start :: (s.path ++ r))

theorem formula (s : Row) (r : List ℤ) :
    score (s.start :: (s.path ++ r)) =
    (s.used ∪ edges s.tip (r ++ [s.start])).card := by
  rw [score, List.append_assoc, splitEdges]
  rfl

theorem transfer {s t : Row} {k : ℕ} (he : s.key = t.key)
    (hc : s.used.card ≤ t.used.card) (h : Reach k s) : Reach k t := by
  obtain ⟨r, hr, hk⟩ := h
  simp only [Row.key, Prod.mk.injEq] at he
  obtain ⟨ha, hb, hd, hf⟩ := he
  refine ⟨r, hd ▸ hr, ?_⟩
  rw [formula, ha, hb] at hk
  rw [formula]
  rw [ha, hb, hd] at hf
  let f := edges t.tip (r ++ [t.start])
  have eq : s.used ∩ f = t.used ∩ f := by
    ext g
    by_cases hg : g ∈ f
    · have hp : Possible (t.tip :: t.start :: t.rest) g := by
        apply possible (a := t.tip) (l := r ++ [t.start]) (by simp) _ hg
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have hx' := hr.mem_iff.mp hx
          rw [hd] at hx'
          simp [hx']
        · simp
      unfold Possible at hp
      have hh := Finset.ext_iff.mp hf g
      simp only [Finset.mem_filter, hp, and_true] at hh
      simp [hg, hh]
    · simp [hg]
  have hs := Finset.card_union_add_card_inter s.used f
  have ht := Finset.card_union_add_card_inter t.used f
  rw [eq] at hs
  change k ≤ (s.used ∪ f).card at hk
  change k ≤ (t.used ∪ f).card
  omega

theorem putMem {s t : Row} {xs : List Row} (h : t ∈ put s xs) :
    t ∈ s :: xs := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    rw [put] at h
    split at h
    · split at h <;> simp only [List.mem_cons] at * <;> tauto
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · have := ih h
        simp only [List.mem_cons] at *
        tauto

theorem compactMem {s : Row} {xs : List Row} (h : s ∈ compact xs) : s ∈ xs := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    change s ∈ put a (compact xs) at h
    exact List.mem_cons.mpr ((List.mem_cons.mp (putMem h)).imp_right ih)

def Can (k : ℕ) (xs : List Row) := ∃ s ∈ xs, Reach k s

theorem consCan (k : ℕ) (s : Row) (xs : List Row) :
    Can k (s :: xs) ↔ Reach k s ∨ Can k xs := by simp [Can]

theorem putCan {k : ℕ} {s : Row} {xs : List Row} (h : Can k (s :: xs)) :
    Can k (put s xs) := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    rw [put]
    rw [consCan, consCan] at h
    split
    next he =>
      split
      next hc =>
        rw [consCan]
        exact h.elim Or.inl (Or.imp_left (transfer he.symm hc))
      next hc =>
        rw [consCan]
        exact h.elim (fun hs => Or.inl (transfer he (le_of_not_ge hc) hs)) id
    next =>
      rw [consCan]
      rcases h with h | h | h
      · exact Or.inr (ih ((consCan ..).mpr (.inl h)))
      · exact Or.inl h
      · exact Or.inr (ih ((consCan ..).mpr (.inr h)))

theorem compactCan {k : ℕ} {xs : List Row} (h : Can k xs) : Can k (compact xs) := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    apply putCan (xs := compact xs) (s := a)
    rw [consCan] at h ⊢
    exact h.imp_right ih

theorem valid {p : List ℤ} {n : ℕ} {s : Row} (h : s ∈ layers p n) :
    (s.start :: (s.path ++ s.rest)).Perm p ∧ s.path.length = n := by
  induction n generalizing s with
  | zero =>
    rw [layers, initial] at h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (compactMem h)
    exact ⟨(List.perm_cons_erase (List.mem_dedup.mp ha)).symm, rfl⟩
  | succ n ih =>
    rw [layers, advance] at h
    obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp (compactMem h)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hw, hn⟩ := ih ht
    have hp := (List.perm_cons_erase (List.mem_dedup.mp ha)).symm
    simp only [Row.extend, List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton, hn]
    exact ⟨((hp.append_left t.path).cons t.start).trans hw, trivial⟩

theorem nextCan {p : List ℤ} {n k : ℕ} (h : Can k (layers p n))
    (hn : n + 1 < p.length) : Can k (layers p (n+1)) := by
  obtain ⟨s, hs, r, hr, hk⟩ := h
  obtain ⟨hw, hl⟩ := valid hs
  have he := hw.length_eq
  simp only [List.length_cons, List.length_append, hl] at he
  cases r with
  | nil =>
    have := hr.length_eq
    simp at this
    omega
  | cons a r =>
    have ha : a ∈ s.rest := hr.mem_iff.mp (by simp)
    rw [layers, advance]
    apply compactCan
    refine ⟨s.extend a, List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr
      ⟨a, List.mem_dedup.mpr ha, rfl⟩⟩, r, ?_, ?_⟩
    · exact (hr.trans (List.perm_cons_erase ha)).cons_inv
    · simpa [Row.extend] using hk

theorem allCan {p : List ℤ} {a : ℤ} {r : List ℤ} (h : (a :: r).Perm p)
    (n : ℕ) (hn : n < p.length) : Can (score (a :: r)) (layers p n) := by
  induction n with
  | zero =>
    have ha : a ∈ p := h.mem_iff.mp (by simp)
    rw [layers, initial]
    apply compactCan
    exact ⟨⟨a, [], p.erase a⟩, List.mem_map.mpr ⟨a, List.mem_dedup.mpr ha, rfl⟩,
      r, (h.trans (List.perm_cons_erase ha)).cons_inv, le_rfl⟩
  | succ n ih => exact nextCan (ih (by omega)) hn

theorem best (p : List ℤ) (xs : List Row)
    (h : ∀ s ∈ xs, (s.start :: s.path).Perm p) :
    (choose p xs).Perm p ∧ ∀ s ∈ xs, score (s.start :: s.path) ≤ score (choose p xs) := by
  induction xs with
  | nil => simp [choose]
  | cons a xs ih =>
    obtain ⟨hp, hm⟩ := ih (fun s hs => h s (by simp [hs]))
    simp only [choose, List.forall_mem_cons]
    split
    next hc => exact ⟨h a (by simp), le_rfl, fun s hs => (hm s hs).trans hc⟩
    next hc => exact ⟨hp, le_of_not_ge hc, hm⟩

end CycleProof
open CycleProof

theorem OMA.solution : type_of% @OMA.S_mo_452796_c2.main := by
  intro p
  have doneRest : ∀ s ∈ layers p (p.length - 1), s.rest = [] := by
    intro s hs
    obtain ⟨hw, hl⟩ := valid hs
    have he := hw.length_eq
    simp only [List.length_cons, List.length_append, hl] at he
    apply List.length_eq_zero_iff.mp
    omega
  obtain ⟨hp, hm⟩ := best p (layers p (p.length - 1)) (by
    intro s hs
    simpa only [doneRest s hs, List.append_nil] using (valid hs).1)
  refine ⟨hp, ?_⟩
  intro q hq
  cases q with
  | nil => exact Nat.zero_le _
  | cons a r =>
    have he := hq.length_eq
    rw [List.length_cons] at he
    obtain ⟨s, hs, u, hu, hk⟩ := allCan hq (p.length - 1) (by omega)
    rw [doneRest s hs] at hu
    have hz := List.length_eq_zero_iff.mp hu.length_eq
    rw [hz, List.append_nil] at hk
    exact hk.trans (hm s hs)

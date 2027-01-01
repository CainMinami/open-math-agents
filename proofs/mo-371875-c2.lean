import OMAStatements.S_mo_371875_c2

open OMA.S_mo_371875_c2

namespace PruneProof

variable {M : Type} [Monoid M] (f : ℕ → M)

lemma moveSound {w a b v : Word} (h : (a.map f).prod = (b.map f).prod)
    (hv : v ∈ moves w a b) : (w.map f).prod = (v.map f).prod := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hv
  split at hi
  next ha =>
    cases hi
    have hw : w.take i ++ a ++ (w.drop i).drop a.length = w := by
      have hd := List.take_append_drop a.length (w.drop i)
      rw [ha] at hd
      rw [List.append_assoc, hd, List.take_append_drop]
    exact (congrArg (fun x : Word => (x.map f).prod) hw).symm.trans (by
      simp only [List.map_append, List.prod_append, h])
  next => contradiction

lemma sound {rs : List Eqn} (hr : ∀ r ∈ rs, holds f r) (goal : Word)
    (n : ℕ) (w : Word) (h : reaches rs goal n w = true) :
    (w.map f).prod = (goal.map f).prod := by
  induction n generalizing w with
  | zero =>
    simp [reaches] at h
    rw [h]
  | succ n ih =>
    simp only [reaches, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with h | ⟨v, hv, hv'⟩
    · rw [h]
    refine Eq.trans ?_ (ih v hv')
    obtain ⟨r, hr', hm⟩ := List.mem_flatMap.mp hv
    have he := hr r hr'
    unfold holds at he
    rcases List.mem_append.mp hm with hl | hl
    · exact moveSound f he hl
    · exact moveSound f he.symm hl

def step (rank : Eqn → ℕ) (n : ℕ) (rs : List Eqn) (e : Eqn) :=
  if reaches (smaller rank e rs) e.2 n e.1 then rs else rs ++ [e]

lemma invariant (rank : Eqn → ℕ) (n : ℕ) (xs acc : List Eqn) :
    let out := xs.foldl (step rank n) acc
    acc.Sublist out ∧ out.Sublist (acc ++ xs) ∧
    ∀ e ∈ xs, e ∉ out → ∀ (N : Type) [Monoid N] (g : ℕ → N),
      (∀ r ∈ smaller rank e out, holds g r) → holds g e := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    let nextAcc := step rank n acc x
    obtain ⟨h₁, h₂, h₃⟩ := ih nextAcc
    have bounds : acc.Sublist nextAcc ∧ nextAcc.Sublist (acc ++ [x]) := by
      unfold nextAcc step
      split <;> simp
    refine ⟨bounds.1.trans h₁, h₂.trans ?_, ?_⟩
    · simpa using bounds.2.append_right xs
    intro e he ho N inst g hg
    rcases List.mem_cons.mp he with rfl | ht
    · by_cases h : reaches (smaller rank e acc) e.2 n e.1 = true
      · apply sound g _ _ _ _ h
        intro r hr
        obtain ⟨ha, hb⟩ := List.mem_filter.mp hr
        exact hg r (List.mem_filter.mpr ⟨(bounds.1.trans h₁).subset ha, hb⟩)
      · exact False.elim (ho (h₁.subset (by simp [nextAcc, step, h])))
    · exact h₃ e ht ho N g hg

end PruneProof

theorem OMA.solution : type_of% @OMA.S_mo_371875_c2.main := by
  constructor
  · intro rank n xs
    have h := (PruneProof.invariant rank n xs []).2
    rw [List.nil_append] at h
    exact h
  · decide

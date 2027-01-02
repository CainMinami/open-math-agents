import OMAStatements.S_oeis_a067955

/-!
Proof. Code a forest by its postorder list of steps: a node with k children gives 1 - k, so a leaf
gives 1, and for the trees of the statement the other steps are -z with z even and positive. The
total function `step` reads one step: 1 - k pops k trees and pushes their node. Reading the code of
a forest onto a stack pushes the forest. The code of a good forest has one step per node, sum equal
to the number of trees, allowed steps and positive nonempty prefixes. Conversely, on a word whose
prefixes stay nonnegative, no pop is too large, the codes of the stack (bottom first) concatenate to
the input read so far, and the nodes built keep the branching condition. Hence dropping the first
step of the code (a leaf) is a bijection from the trees with n - 1 edges onto the paths with n - 1
steps.
-/
namespace A067955Aux
open OMA.S_oeis_a067955

def post : List OTree → List ℤ
  | [] => []
  | .node cs :: ts => post cs ++ (1 - cs.length : ℤ) :: post ts

def step (s : List OTree) (x : ℤ) : List OTree :=
  .node (s.take (1 - x).toNat).reverse :: s.drop (1 - x).toNat

def Allowed (s : ℤ) : Prop := s = 1 ∨ ∃ z : ℕ, 0 < z ∧ Even z ∧ s = -(z : ℤ)

theorem post_append (a b : List OTree) : post (a ++ b) = post a ++ post b := by
  induction a using post.induct <;> simp [post, *]

theorem run_post : ∀ cs st, (post cs).foldl step st = cs.reverse ++ st
  | [], _ => by simp [post]
  | .node ds :: ts, st => by
    simp [post, run_post ds, step, run_post ts]

theorem forestOB_iff (cs : List OTree) : forestOddBranching cs ↔ ∀ t ∈ cs, t.OddBranching := by
  induction cs <;> simp [forestOddBranching, *]

theorem spec : ∀ cs, forestOddBranching cs →
    (post cs).length = forestEdges cs ∧ (post cs).sum = cs.length ∧
    (∀ s ∈ post cs, Allowed s) ∧ ∀ q, q <+: post cs → q = [] ∨ 0 < q.sum
  | [], _ => by simp [post, forestEdges]
  | .node ds :: ts, h => by
    simp only [forestOddBranching, OTree.OddBranching] at h
    obtain ⟨a, b, c, d⟩ := spec ds h.1.2
    obtain ⟨a', b', c', d'⟩ := spec ts h.2
    simp only [post, forestEdges, OTree.edges]
    refine ⟨by simp [a, a']; omega, by simp [b, b']; omega,
      List.forall_mem_append.2 ⟨c, List.forall_mem_cons.2 ⟨?_, c'⟩⟩, fun q hq => ?_⟩
    · rcases h.1.1 with rfl | ⟨⟨r, hr⟩, _⟩
      exacts [.inl rfl, .inr ⟨ds.length - 1, by omega, ⟨r, by omega⟩, by omega⟩]
    rcases List.prefix_or_prefix_of_prefix hq (List.prefix_append _ _) with h' | ⟨r, rfl⟩
    · exact d q h'
    rcases List.prefix_cons_iff.1 ((List.prefix_append_right_inj _).1 hq) with rfl | ⟨r, rfl, hr⟩
    · simpa using d _ List.prefix_rfl
    have : 0 ≤ r.sum := by rcases d' r hr with rfl | h; exacts [le_rfl, h.le]
    simp [b]; omega

theorem run_inv (w : List ℤ) : ∀ st : List OTree, (∀ s ∈ w, Allowed s) → (∀ t ∈ st, t.OddBranching) →
    (∀ q, q <+: w → 0 ≤ (st.length : ℤ) - 1 + q.sum) →
    post (w.foldl step st).reverse = post st.reverse ++ w ∧ ∀ t ∈ w.foldl step st, t.OddBranching := by
  induction w with
  | nil => simp_all
  | cons x w ih =>
    intro st hw hst hp
    obtain ⟨k, rfl, hk⟩ : ∃ k : ℕ, x = 1 - k ∧ (k = 0 ∨ Odd k ∧ 2 < k) := by
      rcases hw x (by simp) with rfl | ⟨z, hz, ⟨r, hr⟩, rfl⟩
      exacts [⟨0, by simp⟩, ⟨z + 1, by omega, .inr ⟨⟨r, by omega⟩, by omega⟩⟩]
    have h0 := hp [1 - (k : ℤ)] (by simp)
    simp at h0
    have hle : k ≤ st.length := by omega
    have hl : (st.take k).reverse.length = k := by simpa
    have hs : step st (1 - k) = .node (st.take k).reverse :: st.drop k := by simp [step]
    obtain ⟨e, o⟩ := ih (step st (1 - k)) (fun s h => hw s (by simp [h]))
      (hs ▸ List.forall_mem_cons.2 ⟨by
        unfold OTree.OddBranching
        refine ⟨?_, (forestOB_iff _).2 fun t h => hst t (List.mem_of_mem_take (List.mem_reverse.1 h))⟩
        rwa [← List.length_eq_zero_iff, hl], fun t h => hst t (List.mem_of_mem_drop h)⟩)
      (fun q hq => by
        have := hp ((1 - (k : ℤ)) :: q) (by simpa)
        simp [hs, hle] at this ⊢; omega)
    refine ⟨?_, o⟩
    rw [List.foldl_cons, e, hs, List.reverse_cons, post_append]
    conv_rhs => rw [← List.take_append_drop k st, List.reverse_append, post_append]
    simp [post, hl]

end A067955Aux

open A067955Aux OMA.S_oeis_a067955 in
theorem OMA.solution : type_of% @OMA.S_oeis_a067955.main := by
  intro n _
  have h : ∀ t : OTree, t.OddBranching → ∃ p, post [t] = 1 :: p ∧ p.length = t.edges ∧ IsPath p := by
    intro t ht
    obtain ⟨a, b, c, d⟩ := spec [t] ⟨ht, trivial⟩
    rcases hp : post [t] with _ | ⟨x, p⟩
    · simp [hp, forestEdges] at a; omega
    rw [hp] at a b c d
    have h1 := d [x] (by simp)
    obtain rfl : x = 1 := by
      rcases c x (by simp) with h | ⟨z, hz, _, rfl⟩
      · exact h
      · simp at h1; omega
    refine ⟨p, rfl, by simp [forestEdges] at a; omega, fun s hs => c s (by simp [hs]),
      fun q hq => ?_, by simpa using b⟩
    have := d (1 :: q) (by simpa)
    simp at this; omega
  refine Nat.card_congr (Equiv.ofBijective (fun t => ⟨(post [t.1]).tail, ?_⟩) ⟨fun a b e => ?_, fun p => ?_⟩)
  · obtain ⟨p, hp, hl, hP⟩ := h t.1 t.2.2
    rw [hp]; exact ⟨hl.trans t.2.1, hP⟩
  · obtain ⟨p, hp, -⟩ := h a.1 a.2.2
    obtain ⟨q, hq, -⟩ := h b.1 b.2.2
    simp [hp, hq] at e
    have := run_post [a.1] []
    rw [hp, e, ← hq, run_post] at this
    exact Subtype.ext (by simpa using this.symm)
  · obtain ⟨p, hl, hA, hpre, hs⟩ := p
    obtain ⟨e, o⟩ := run_inv p [.node []] hA (by simp [OTree.OddBranching, forestOddBranching])
      (fun q hq => by simpa using hpre q hq)
    have hs' := congrArg List.sum e
    rw [(spec _ ((forestOB_iff _).2 (by simpa using o))).2.1] at hs'
    simp [post, hs] at hs'
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.1 hs'
    rw [ht] at e o
    have et : post [t] = 1 :: p := by simpa [post] using e
    have ot := o t (by simp)
    obtain ⟨q, hq, hl', -⟩ := h t ot
    obtain rfl : p = q := by simpa [et] using hq
    exact ⟨⟨t, hl'.symm.trans hl, ot⟩, Subtype.ext (by simp [et])⟩

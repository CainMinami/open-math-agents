import OMAReductions.R_wpc_dynamic_optimality_R1
import Mathlib

-- Credit: @Oceanswave

/-!
Proves `wpc-dynamic-optimality.R1.H1`: establishes the BST inorder-preservation invariant of
`splayUp`, proves `search` succeeds on every key of a strictly sorted BST (yielding totality of
`splayCost` on every valid BST), proves the universal lower bound `requests.length ≤ offlineCost`,
discharges `n = 0`, `n = 1`, and `requests = []`, and consolidates `D := C`.
-/

namespace OMA.S_wpc_dynamic_optimality

private def framesInorder {α : Type} : List α → List (Frame α) → List α
  | mid, [] => mid
  | mid, .fromLeft p r :: rest => framesInorder (mid ++ p :: r.inorder) rest
  | mid, .fromRight l p :: rest => framesInorder (l.inorder ++ p :: mid) rest

private lemma splayUp_inorder {α : Type} (key : α) (l r : Tree α) (anc : List (Frame α)) :
    (splayUp key l r anc).inorder = framesInorder (l.inorder ++ key :: r.inorder) anc := by
  induction l, r, anc using splayUp.induct <;> simp_all [splayUp, framesInorder, Tree.inorder]

private lemma search_of_sorted_mem {n : ℕ} (target : Fin n) (t : Tree (Fin n))
    (h : t.inorder.Pairwise (· < ·)) (hm : target ∈ t.inorder) (anc : List (Frame (Fin n))) :
    ∃ hit, search target t anc = some hit ∧
      framesInorder (hit.left.inorder ++ hit.key :: hit.right.inorder) hit.ancestors =
        framesInorder t.inorder anc := by
  induction t generalizing anc with
  | empty => simp [Tree.inorder] at hm
  | node l k r ihl ihr =>
    simp only [Tree.inorder, List.pairwise_append, List.pairwise_cons, List.mem_append,
      List.mem_cons] at h hm
    obtain ⟨hl, ⟨hk, hr⟩, hlr⟩ := h
    rcases lt_trichotomy target k with hlt | rfl | hgt
    · simpa [search, compare_lt_iff_lt.mpr hlt, framesInorder, Tree.inorder] using
        ihl hl (hm.resolve_right fun h => h.elim hlt.ne fun h => (hk _ h).asymm hlt)
          (.fromLeft k r :: anc)
    · exact ⟨⟨l, target, r, anc⟩, by simp [search], rfl⟩
    · simpa [search, compare_gt_iff_gt.mpr hgt, framesInorder, Tree.inorder] using
        ihr hr ((hm.resolve_left fun h => (hlr _ h _ (.inl rfl)).asymm hgt).resolve_left hgt.ne')
          (.fromRight l k :: anc)

private lemma exists_splayCost_of_isBST {n : ℕ} (requests : List (Fin n)) (initial : Tree (Fin n))
    (hbst : IsBST initial) : ∃ cost, splayCost requests initial = some cost := by
  induction requests generalizing initial with
  | nil => exact ⟨0, rfl⟩
  | cons target rest ih =>
    obtain ⟨hit, hsearch, hfr⟩ := search_of_sorted_mem target initial
      (hbst ▸ List.pairwise_lt_finRange n) (hbst ▸ List.mem_finRange target) []
    obtain ⟨rem, hrem⟩ := ih _ ((splayUp_inorder hit.key hit.left hit.right _).trans (hfr.trans hbst))
    simp [splayCost, hsearch, hrem]

private lemma offlineRun_length_le {α : Type} [Ord α] {t : Tree α} {reqs : List α} {c : ℕ}
    (h : OfflineRun t reqs c) : reqs.length ≤ c := by
  induction h <;> grind

private lemma isBST_fin_one {t : Tree (Fin 1)} (h : IsBST t) : t = .node .empty 0 .empty := by
  have := congrArg List.length h
  rcases t with _ | ⟨_ | _, k, _ | _⟩ <;> simp [Tree.inorder] at this <;> try omega
  rw [Fin.fin_one_eq_zero k]

private lemma splayCost_fin_one (requests : List (Fin 1)) :
    splayCost requests (.node .empty 0 .empty) = some requests.length := by
  induction requests with
  | nil => rfl
  | cons a rest ih =>
    rw [Fin.fin_one_eq_zero a]
    simp [splayCost, search, splayUp, ih, add_comm]

end OMA.S_wpc_dynamic_optimality

open OMA.S_wpc_dynamic_optimality in
theorem OMA.solution : OMA.R_wpc_dynamic_optimality_R1.H1 := by
  rintro ⟨C, hC, hbound⟩
  refine ⟨C, C, hC, fun n initial requests hbst => ?_⟩
  rcases requests with _ | ⟨a, rest⟩
  · exact ⟨0, rfl, fun _ _ _ _ => by omega⟩
  obtain rfl | rfl | hn2 : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · exact a.elim0
  · refine ⟨(a :: rest).length, isBST_fin_one hbst ▸ splayCost_fin_one _, fun _ c _ hoff => ?_⟩
    have := (offlineRun_length_le hoff).trans (Nat.le_mul_of_pos_left c hC)
    omega
  · obtain ⟨cost, hcost⟩ := exists_splayCost_of_isBST (a :: rest) initial hbst
    refine ⟨cost, hcost, fun _ _ h h' => ?_⟩
    simpa [Nat.mul_add] using hbound n hn2 initial _ hbst (by simp) cost hcost _ _ h h'

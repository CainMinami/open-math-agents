import OMAStatements.S_mo_330509_c2

namespace OMA.S_mo_330509_c2
open Finset
variable {n k : ℕ} {S M : Finset (Edge n)} {c : Edge n → ℕ}

private lemma restrictLast (h : proper S (k+1) c)
    (sub : (S.filter fun e => c e = k) ⊆ M) : proper (S \ M) k c := by
  constructor
  · intro e he
    obtain ⟨hs, hn⟩ := mem_sdiff.mp he
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (h.1 e hs))
      (fun eq => hn (sub (mem_filter.mpr ⟨hs, eq⟩)))
  · intro i
    have sub' : ((S \ M).filter fun e => c e = i) ⊆ S.filter fun e => c e = i :=
      by
        intro e he
        obtain ⟨hs, eq⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨(mem_sdiff.mp hs).1, eq⟩
    exact fun e he f hf => h.2 i e (sub' he) f (sub' hf)

private lemma extendLast (sub : M ⊆ S) (hm : matching M) (h : proper (S \ M) k c) :
    ∃ d, proper S (k+1) d ∧ (S.filter fun e => d e = k) = M := by
  let d := fun e => if e ∈ M then k else c e
  have last : (S.filter fun e => d e = k) = M := by
    ext e
    rw [mem_filter]
    by_cases he : e ∈ M
    · simp [d, he, sub he]
    · simp only [d, if_neg he]
      exact ⟨fun ⟨hs, eq⟩ => False.elim ((h.1 e (mem_sdiff.mpr ⟨hs, he⟩)).ne eq),
        fun x => (he x).elim⟩
  refine ⟨d, ⟨?_, ?_⟩, last⟩
  · intro e he
    dsimp [d]
    split
    · exact Nat.lt_succ_self _
    · rename_i hn
      exact Nat.lt_succ_of_lt (h.1 e (mem_sdiff.mpr ⟨he, hn⟩))
  · intro i
    by_cases hi : i = k
    · rw [hi, last]
      exact hm
    have sub' : (S.filter fun e => d e = i) ⊆ (S \ M).filter fun e => c e = i := by
      intro e he
      obtain ⟨hs, eq⟩ := mem_filter.mp he
      have hn : e ∉ M := fun x => hi (eq.symm.trans (if_pos x))
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs, hn⟩, by simpa [d, hn] using eq⟩
    exact fun e he f hf => h.2 i e (sub' he) f (sub' hf)

private lemma layers_iff : layers k S = true ↔ ∃ c, proper S k c := by
  induction k generalizing S with
  | zero =>
    rw [layers, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨fun _ => 0, by simp [proper, matching]⟩
    · rintro ⟨c, h⟩
      exact eq_empty_iff_forall_notMem.mpr fun e he => Nat.not_lt_zero _ (h.1 e he)
  | succ k ih =>
    rw [layers, decide_eq_true_eq]
    constructor
    · rintro ⟨M, hs, hm, _, hl⟩
      obtain ⟨c, hc⟩ := ih.mp hl
      obtain ⟨d, hd, _⟩ := extendLast (mem_powerset.mp hs) hm hc
      exact ⟨d, hd⟩
    · rintro ⟨c, hc⟩
      let F := S.filter fun e => c e = k
      let B := S.powerset.filter fun T => F ⊆ T ∧ matching T
      have ne : B.Nonempty := ⟨F, mem_filter.mpr
        ⟨mem_powerset.mpr (filter_subset _ _), Subset.rfl, hc.2 k⟩⟩
      obtain ⟨M, hM, best⟩ := exists_max_image B Finset.card ne
      obtain ⟨hs, hf, hm⟩ := mem_filter.mp hM
      refine ⟨M, hs, hm, ?_, ih.mpr ⟨c, restrictLast hc hf⟩⟩
      intro T ht sub mt
      have eq := eq_of_subset_of_card_le sub
        (best T (mem_filter.mpr ⟨ht, hf.trans sub, mt⟩))
      exact eq.symm.subset

private lemma spectrum (S : Finset (Edge n)) (k b : ℕ) :
    (↑(sizes S k b) : Set ℕ) = attainable S k b := by
  ext m
  change m ∈ sizes S k b ↔ b ≤ m ∧ ∃ c, proper S (k+1) c ∧
    (S.filter fun e => c e = k).card = m
  unfold sizes
  rw [mem_image]
  constructor
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨hs, hm, hb, hl⟩ := mem_filter.mp hM
    obtain ⟨c, hc⟩ := layers_iff.mp hl
    obtain ⟨d, hd, eq⟩ := extendLast (mem_powerset.mp hs) hm hc
    exact ⟨hb, d, hd, congrArg Finset.card eq⟩
  · rintro ⟨hb, c, hc, rfl⟩
    exact ⟨_, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), hc.2 k,
      hb, layers_iff.mpr ⟨c, restrictLast hc (fun _ h => h)⟩⟩, rfl⟩

end OMA.S_mo_330509_c2

open OMA.S_mo_330509_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_330509_c2.main := by
  intro n G inst k b
  dsimp only
  have eq := spectrum G.edgeFinset k b
  refine ⟨eq, fun h => ?_⟩
  rw [← eq]
  exact ⟨Finset.isLeast_min' _ h, Finset.isGreatest_max' _ h⟩


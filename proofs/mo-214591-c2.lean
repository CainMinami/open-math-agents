import OMAStatements.S_mo_214591_c2

namespace OMA.S_mo_214591_c2

open Finset
open scoped Classical

variable {X : Type} [DecidableEq X]

private lemma smaller {A B : Finset (Finset X)} (h : Link A B) : B ⊂ A := by
  obtain ⟨U, hU, rfl⟩ := h
  exact filter_ssubset.mpr ⟨U, hU, by simp⟩

private lemma win_iff (A : Finset (Finset X)) :
    MoverWins A ↔ ∃ B, Link A B ∧ ¬ MoverWins B := by
  rw [MoverWins]
  constructor
  · rintro ⟨U, hU, h⟩
    exact ⟨after A U, ⟨U, hU, rfl⟩, h⟩
  · rintro ⟨B, ⟨U, hU, rfl⟩, h⟩
    exact ⟨U, hU, h⟩

private noncomputable def wins (F : Finset (Finset (Finset X))) := F.filter MoverWins

private lemma mw {F : Finset (Finset (Finset X))} {A : Finset (Finset X)} :
    A ∈ wins F ↔ A ∈ F ∧ MoverWins A := mem_filter

private lemma rooted_iff [Fintype X] {F : Finset (Finset (Finset X))} {R : Finset (Finset X)} :
    F ∈ rooted R ↔ F ⊆ R.powerset ∧ R ∈ F ∧
      ∀ B ∈ F, B ≠ R → ∃ A ∈ F, Link A B := by
  simp only [rooted, mem_filter, mem_powerset]

/- Choose using only the winning subfamily, so the choice survives the toggle. -/
private noncomputable def leastWin (W : Finset (Finset (Finset X))) (h : W.Nonempty) : Finset (Finset X) :=
  (W.exists_min_image card h).choose

private noncomputable def child (A : Finset (Finset X)) (h : MoverWins A) : Finset (Finset X) :=
  ((win_iff A).mp h).choose

private lemma least_mem (F : Finset (Finset (Finset X))) (h : (wins F).Nonempty) :
    leastWin (wins F) h ∈ wins F :=
  ((wins F).exists_min_image card h).choose_spec.1

private noncomputable def target (F : Finset (Finset (Finset X))) (h : (wins F).Nonempty) : Finset (Finset X) :=
  child (leastWin (wins F) h) (mw.mp (least_mem F h)).2

private lemma spec (F : Finset (Finset (Finset X))) (h : (wins F).Nonempty) :
    Link (leastWin (wins F) h) (target F h) ∧ ¬ MoverWins (target F h) :=
  ((win_iff _).mp (mw.mp (least_mem F h)).2).choose_spec

private noncomputable def flipF (F : Finset (Finset (Finset X))) (h : (wins F).Nonempty) : Finset (Finset (Finset X)) :=
  symmDiff F {target F h}

private lemma unchanged (F : Finset (Finset (Finset X))) (h : (wins F).Nonempty) {B : Finset (Finset X)}
    (hb : B ≠ target F h) : B ∈ flipF F h ↔ B ∈ F := by
  simp [flipF, mem_symmDiff, hb]

private lemma stable (F : Finset (Finset (Finset X))) (h : (wins F).Nonempty) :
    wins (flipF F h) = wins F := by
  ext B
  by_cases hb : B = target F h
  · subst B
    simp only [mw, (spec F h).2, and_false]
  · rw [mw, mw, unchanged F h hb]

omit [DecidableEq X] in
private lemma strict_ne {A B : Finset (Finset X)} (h : A ⊂ B) : A ≠ B :=
  fun e => (card_lt_card h).ne (congrArg card e)

private lemma preserved [Fintype X] {R : Finset (Finset X)} {F : Finset (Finset (Finset X))} (hf : F ∈ rooted R)
    (h : (wins F).Nonempty) : flipF F h ∈ rooted R := by
  obtain ⟨sub, hr, parents⟩ := rooted_iff.mp hf
  let A := leastWin (wins F) h
  let D := target F h
  have ha : A ∈ F := (mw.mp (least_mem F h)).1
  have har : A ⊆ R := mem_powerset.mp (sub ha)
  have hd : D ⊂ A := smaller (spec F h).1
  have hdr : D ⊂ R := Finset.ssubset_of_ssubset_of_subset hd har
  refine rooted_iff.mpr ⟨?_, (unchanged F h (Ne.symm (strict_ne hdr))).mpr hr, ?_⟩
  · intro B hb
    by_cases e : B = D
    · exact mem_powerset.mpr (e ▸ hdr.1)
    exact sub ((unchanged F h e).mp hb)
  · intro B hb br
    by_cases e : B = D
    · subst B
      exact ⟨A, (unchanged F h (Ne.symm (strict_ne hd))).mpr ha, (spec F h).1⟩
    have bf := (unchanged F h e).mp hb
    obtain ⟨C, hc, link⟩ := parents B bf br
    refine ⟨C, (unchanged F h ?_).mpr hc, link⟩
    intro eq
    subst C
    have bw : MoverWins B := by
      by_contra loss
      exact (spec F h).2 ((win_iff D).mpr ⟨B, link, loss⟩)
    have le : A.card ≤ B.card :=
      ((wins F).exists_min_image card h).choose_spec.2 B (mw.mpr ⟨bf, bw⟩)
    exact (not_lt_of_ge le) ((card_lt_card (smaller link)).trans (card_lt_card hd))

private lemma twice (F : Finset (Finset (Finset X))) (h : (wins F).Nonempty)
    (h' : (wins (flipF F h)).Nonempty) : flipF (flipF F h) h' = F := by
  have eq : leastWin (wins (flipF F h)) h' = leastWin (wins F) h := by
    congr 1
    exact stable F h
  have et : target (flipF F h) h' = target F h := by
    unfold target
    congr 1
  unfold flipF at et ⊢
  rw [et, symmDiff_symmDiff_cancel_right]

variable [Fintype X]

private lemma paired (R : Finset (Finset X)) :
    ((rooted R).filter fun F => (wins F).Nonempty).card % 2 = 0 := by
  let S := (rooted R).filter fun F => (wins F).Nonempty
  have zero : ∑ _F ∈ S, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun F hf => flipF F (mem_filter.mp hf).2)
      (fun _ _ => by decide) ?_ ?_ ?_
    · intro F hf _ eq
      have h : (wins F).Nonempty := (mem_filter.mp hf).2
      have self : target F h ∈ flipF F h ↔ target F h ∈ F := by rw [eq]
      simp [flipF, mem_symmDiff] at self
    · intro F hf
      obtain ⟨hr, h⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨preserved hr h, by rw [stable]; exact h⟩
    · intro F hf
      exact twice F _ _
  have z : (S.card : ZMod 2) = 0 := by simpa using zero
  change S.card % 2 = 0
  rw [← ZMod.val_natCast, z]
  rfl

private lemma residual (R : Finset (Finset X)) :
    ((rooted R).filter fun F => ¬ (wins F).Nonempty) =
      if MoverWins R then ∅ else {{R}} := by
  ext F
  rw [mem_filter, rooted_iff]
  constructor
  · rintro ⟨⟨_, hr, parents⟩, none⟩
    have loss : ∀ A ∈ F, ¬ MoverWins A :=
      fun A ha w => none ⟨A, mw.mpr ⟨ha, w⟩⟩
    rw [if_neg (loss R hr), mem_singleton]
    ext B
    rw [mem_singleton]
    refine ⟨fun hb => ?_, fun e => e.symm ▸ hr⟩
    by_contra br
    obtain ⟨A, ha, ab⟩ := parents B hb br
    exact loss A ha ((win_iff A).mpr ⟨B, ab, loss B hb⟩)
  · split
    · simp
    · rename_i loss
      intro h
      obtain rfl := mem_singleton.mp h
      simp [wins, loss]

theorem parity (R : Finset (Finset X)) : ¬ MoverWins R ↔ Odd (rooted R).card := by
  have h := card_filter_add_card_filter_not (s := rooted R)
    (fun F => (wins F).Nonempty)
  rw [residual] at h
  have evenPart := paired R
  rw [Nat.odd_iff, ← h]
  by_cases w : MoverWins R
  · simp [w, evenPart]
  · rw [if_neg w, card_singleton]
    exact iff_of_true w (by omega)

end OMA.S_mo_214591_c2

theorem OMA.solution : type_of% @OMA.S_mo_214591_c2.main := by
  intro X _ _ t _
  exact OMA.S_mo_214591_c2.parity _

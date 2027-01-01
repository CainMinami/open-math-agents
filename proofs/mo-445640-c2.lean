import OMAStatements.S_mo_445640_c2
import Mathlib

open CategoryTheory TopologicalSpace Opposite OMA.S_mo_445640_c2

namespace W2C445640

variable {X : Type} [TopologicalSpace X] (F : (Opens X)ᵒᵖ ⥤ Type)

/-- restriction -/
def R {A B : Opens X} (h : A ≤ B) : F.obj (op B) → F.obj (op A) :=
  F.map (homOfLE h).op

theorem RR {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    R F h1 (R F h2 x) = R F (h1.trans h2) x := by
  unfold R
  rw [← Functor.map_comp_apply]
  rfl

theorem Rid {A : Opens X} (h : A ≤ A) (x : F.obj (op A)) : R F h x = x := by
  unfold R
  rw [show (homOfLE h).op = 𝟙 (op A) from rfl, Functor.map_id_apply]

theorem compat_sub {n : ℕ} {U : Fin n → Opens X} {s : ∀ i, F.obj (op (U i))}
    (hs : ∀ i j, R F (inf_le_left : U i ⊓ U j ≤ U i) (s i) = R F (inf_le_right : U i ⊓ U j ≤ U j) (s j))
    (i j : Fin n) {A : Opens X} (hi : A ≤ U i) (hj : A ≤ U j) :
    R F hi (s i) = R F hj (s j) := by
  have hA : A ≤ U i ⊓ U j := le_inf hi hj
  have e1 := RR F hA (inf_le_left : U i ⊓ U j ≤ U i) (s i)
  have e2 := RR F hA (inf_le_right : U i ⊓ U j ≤ U j) (s j)
  rw [← e1, ← e2, hs i j]

theorem forward (hbot : ∃ x : F.obj (op ⊥), ∀ y, y = x) (hbin : BinaryGluing F) :
    FiniteSheaf F := by
  intro W n
  induction n generalizing W with
  | zero =>
    intro U hU hW s _
    have hW0 : W = ⊥ := le_bot_iff.mp (hW.trans (by simp))
    subst hW0
    obtain ⟨x, hx⟩ := hbot
    exact ⟨x, fun i => i.elim0, fun y _ => hx y⟩
  | succ n ih =>
    intro U hU hW s hs
    set U' : Opens X := ⨆ i : Fin n, U i.castSucc with hU'
    set V : Opens X := U (Fin.last n) with hV
    have hU'le : ∀ i : Fin n, U i.castSucc ≤ U' := fun i => le_iSup (fun i => U i.castSucc) i
    have hsplit : (⨆ i, U i) = U' ⊔ V := by
      apply le_antisymm
      · exact iSup_le fun i => Fin.lastCases le_sup_right (fun j => le_sup_of_le_left (hU'le j)) i
      · exact sup_le (iSup_le fun j => le_iSup U _) (le_iSup U _)
    have hWeq : W = U' ⊔ V := le_antisymm (hW.trans hsplit.le)
      (sup_le (iSup_le fun i => hU _) (hU _))
    subst hWeq
    -- glue the first `n` sections on `U'`
    obtain ⟨u', hu', hu'u⟩ := ih U' (fun i => U i.castSucc) hU'le le_rfl
      (fun i => s i.castSucc) (fun i j => hs _ _)
    replace hu' : ∀ i : Fin n, R F (hU'le i) u' = s i.castSucc := hu'
    -- the two sections on `U' ⊓ V` agree
    have key : R F (inf_le_left : U' ⊓ V ≤ U') u' = R F (inf_le_right : U' ⊓ V ≤ V) (s (Fin.last n)) := by
      have hc : ∀ i : Fin n, U i.castSucc ⊓ V ≤ U' ⊓ V := fun i => inf_le_inf_right _ (hU'le i)
      have hcov : U' ⊓ V ≤ ⨆ i : Fin n, U i.castSucc ⊓ V := by
        rw [hU', iSup_inf_eq]
      obtain ⟨w, _, hw⟩ := ih (U' ⊓ V) (fun i => U i.castSucc ⊓ V) hc hcov
        (fun i => R F (inf_le_left : U i.castSucc ⊓ V ≤ U i.castSucc) (s i.castSucc))
        (fun i j => by
          show R F _ (R F _ _) = R F _ (R F _ _)
          rw [RR, RR]
          exact compat_sub F hs _ _ _ _)
      have ha : ∀ i, R F (hc i) (R F (inf_le_left : U' ⊓ V ≤ U') u') =
          R F (inf_le_left : U i.castSucc ⊓ V ≤ U i.castSucc) (s i.castSucc) := by
        intro i
        rw [RR, ← hu' i, RR]
      have hb : ∀ i, R F (hc i) (R F (inf_le_right : U' ⊓ V ≤ V) (s (Fin.last n))) =
          R F (inf_le_left : U i.castSucc ⊓ V ≤ U i.castSucc) (s i.castSucc) := by
        intro i
        rw [RR]
        exact compat_sub F hs _ _ _ _
      rw [hw _ ha, hw _ hb]
    obtain ⟨u, ⟨hu1, hu2⟩, huu⟩ := hbin U' V u' (s (Fin.last n)) key
    refine ⟨u, fun i => ?_, fun y hy => ?_⟩
    · induction i using Fin.lastCases with
      | last => exact hu2
      | cast j =>
        have hu1' : R F (le_sup_left : U' ≤ U' ⊔ V) u = u' := hu1
        show R F _ u = _
        rw [← hu' j, ← hu1', RR]
    · apply huu
      constructor
      · apply hu'u
        intro i
        show R F _ (R F _ y) = _
        rw [RR]
        exact hy _
      · exact hy _

end W2C445640

open W2C445640 in
theorem OMA.solution : type_of% @OMA.S_mo_445640_c2.main := by
  intro X _ F
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => forward F h1 h2⟩
  · obtain ⟨x, hx, hxu⟩ := h ⊥ 0 Fin.elim0 (fun i => i.elim0) bot_le (fun i => i.elim0)
      (fun i => i.elim0)
    exact ⟨x, fun y => hxu y (fun i => i.elim0)⟩
  · intro U V s t hst
    replace hst : R F (inf_le_left : U ⊓ V ≤ U) s = R F (inf_le_right : U ⊓ V ≤ V) t := hst
    let U2 : Fin 2 → Opens X := ![U, V]
    let s2 : ∀ i, F.obj (op (U2 i)) := Fin.cases s (Fin.cases t (fun i => i.elim0))
    have hU2 : ∀ i, U2 i ≤ U ⊔ V := by
      intro i; fin_cases i
      · exact le_sup_left
      · exact le_sup_right
    have hcov : U ⊔ V ≤ ⨆ i, U2 i := sup_le (le_iSup U2 0) (le_iSup U2 1)
    have hcompat : ∀ i j, R F (inf_le_left : U2 i ⊓ U2 j ≤ U2 i) (s2 i) =
        R F (inf_le_right : U2 i ⊓ U2 j ≤ U2 j) (s2 j) := by
      intro i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact hst
      · have e := RR F (inf_comm V U).le (inf_le_left : U ⊓ V ≤ U) s
        have e' := RR F (inf_comm V U).le (inf_le_right : U ⊓ V ≤ V) t
        rw [hst] at e
        exact (e.symm.trans e').symm
      · rfl
    obtain ⟨u, hu, huu⟩ := h (U ⊔ V) 2 U2 hU2 hcov s2 hcompat
    refine ⟨u, ⟨hu 0, hu 1⟩, fun y ⟨hy1, hy2⟩ => huu y ?_⟩
    intro i; fin_cases i
    · exact hy1
    · exact hy2

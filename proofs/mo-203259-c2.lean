import OMAStatements.S_mo_203259_c2

open OMA.S_mo_203259_c2
namespace NetworkProof
open Classical
noncomputable section
variable {X E Y : Type} [Fintype E] [Fintype Y]

def push (f : X → E → Y) (w : X → E → ℝ) (s : X) (t : Y) : ℝ :=
  ∑ e, if f s e = t then w s e else 0

theorem normalized (f : X → E → Y) {w : X → E → ℝ} (hw : Rows w) :
    Rows (push f w) := by
  intro s
  constructor
  · intro t
    exact Finset.sum_nonneg fun e _ => by
      split
      · exact (hw s).1 e
      · exact le_rfl
  · unfold push
    rw [Finset.sum_comm]
    simpa using (hw s).2

theorem laws (f : X → E → X) (w : X → E → ℝ) :
    history f w = path (push f w) := by
  funext s ts
  induction ts generalizing s with
  | nil => simp [history, path]
  | cons t ts ih =>
    rw [history, path, push, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : f s e = t <;> simp [h, ih]

theorem representation [Fintype X] [Nonempty E] (f : X → E → X) (R : X → X → Prop)
    (hr : ∀ s t, R s t ↔ ∃ e, f s e = t) : Represents f R := by
  constructor
  · intro w hw
    refine ⟨push f w, ⟨⟨normalized f hw, ?_⟩, laws f w⟩, ?_⟩
    · intro s t h
      apply (hr s t).mpr
      by_contra hn
      apply h
      exact Finset.sum_eq_zero fun e _ => if_neg (fun he => hn ⟨e, he⟩)
    · rintro K ⟨_, h⟩
      funext s t
      have eq := congrFun (congrFun (h.symm.trans (laws f w)) s) [t]
      simpa [path] using eq
  · rintro K ⟨hk, hs⟩
    have select : ∀ s t, ∃ e, K s t ≠ 0 → f s e = t := by
      intro s t
      by_cases h : K s t ≠ 0
      · obtain ⟨e, he⟩ := (hr s t).mp (hs s t h)
        exact ⟨e, fun _ => he⟩
      · exact ⟨Classical.arbitrary E, fun hn => (h hn).elim⟩
    choose g hg using select
    refine ⟨push g K, normalized g hk, ?_⟩
    have inv : push f (push g K) = K := by
      funext s t
      unfold push
      have expand (e : E) :
          (if f s e = t then ∑ u, if g s u = e then K s u else 0 else 0) =
          ∑ u, if g s u = e then (if f s e = t then K s u else 0) else 0 := by
        by_cases h : f s e = t <;> simp [h]
      simp only [expand]
      rw [Finset.sum_comm]
      calc
        _ = ∑ u, if u = t then K s u else 0 := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases hu : K s u = 0
          · simp [hu]
          · simp [hg s u hu]
        _ = K s t := by simp
    rw [laws, inv]

theorem enabled {V A : Type} (s t : Net V A) :
    Legal s t ↔ ∃ e, voter s e = t := by
  constructor
  · rintro (rfl | ⟨i,j,d,h⟩)
    · exact ⟨none, rfl⟩
    rcases h with rfl | ⟨k,hk,rfl⟩
    · exact ⟨some (i,j,none), by simp [voter, d]⟩
    · exact ⟨some (i,j,some k), by simp [voter, d, hk]⟩
  · rintro ⟨_ | ⟨i,j,_ | k⟩, rfl⟩
    · exact Or.inl rfl
    · rw [voter]
      split
      · exact Or.inr ⟨i,j,by assumption,Or.inl rfl⟩
      · exact Or.inl rfl
    · rw [voter]
      split
      · rename_i h
        exact Or.inr ⟨i,j,h.1,Or.inr ⟨k,h.2,rfl⟩⟩
      · exact Or.inl rfl

end
end NetworkProof

theorem OMA.solution : type_of% @OMA.S_mo_203259_c2.main := by
  classical
  intro V A _ _
  exact ⟨NetworkProof.representation voter Legal NetworkProof.enabled,
    fun E _ _ f => NetworkProof.representation f _ (fun _ _ => Iff.rfl)⟩

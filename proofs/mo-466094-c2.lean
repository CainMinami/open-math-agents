import OMAStatements.S_mo_466094_c2
open OMA.S_mo_466094_c2 Polynomial
namespace GrowthProof
variable {n d k : ℕ} {g : H n d}

private lemma lastVisit (w : List (Axis d)) (i : Fin d) :
    endpoint n w i ∈ visits n w i := by
  cases w <;> simp [visits]

private lemma forward (h : Ball n d k g) : g ∈ region n d k := by
  induction h with
  | origin k => exact ⟨[], [], Nat.zero_le _, by simp, by simp [endpoint]; rfl⟩
  | move a b h ih =>
    obtain ⟨w,l,hl,ha,rfl⟩ := ih
    cases b
    · refine ⟨a::w,l,by simp; omega,?_,?_⟩
      · intro p hp
        obtain ⟨c,t,ht,e⟩ := ha p hp
        exact ⟨c,t,by simp [visits] at ht ⊢; exact Or.inr ht,e⟩
      · simp [step, endpoint, add_comm]
    · refine ⟨w,(unitV n a, endpoint n w a.1 * signZ n a.2)::l,by simp; omega,?_,?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨a,_,lastVisit w _,rfl⟩
        · exact ha p hp
      · ext <;> simp [step, add_comm]

private lemma reverseBall (h : g ∈ region n d k) : Ball n d k g := by
  induction k generalizing g with
  | zero =>
    obtain ⟨w,l,hl,_,rfl⟩ := h
    simp at hl
    obtain ⟨rfl,rfl⟩ := hl
    simp [endpoint]; exact Ball.origin _
  | succ k ih =>
    obtain ⟨w,l,hl,ha,rfl⟩ := h
    by_cases hv : ∃ a : Axis d, (unitV n a, endpoint n w a.1 * signZ n a.2) ∈ l
    · obtain ⟨a,hp⟩ := hv
      obtain ⟨u,v,rfl⟩ := List.append_of_mem hp
      have hb := ih (g := (endpoint n w, (u ++ v).sum))
        ⟨w,u ++ v,by simp at hl ⊢; omega,by
          intro p h
          apply ha
          simp at h ⊢
          tauto,rfl⟩
      have he := Ball.move a true hb
      simp only [step, if_true, List.sum_append, List.sum_cons] at he ⊢
      rw [show u.sum + ((unitV n a, endpoint n w a.1 * signZ n a.2) + v.sum) =
          u.sum + v.sum + (unitV n a, endpoint n w a.1 * signZ n a.2) by ac_rfl]
      exact he
    · cases w with
      | nil =>
        cases l with
        | nil => simp [endpoint]; exact Ball.origin _
        | cons p l =>
          obtain ⟨a,t,ht,rfl⟩ := ha p (by simp)
          simp [visits] at ht
          subst t
          exact (hv ⟨a,by simp⟩).elim
      | cons b w =>
        have hb := ih (g := (endpoint n w,l.sum)) ⟨w,l,by simp at hl; omega,by
          intro p hp
          obtain ⟨a,t,ht,rfl⟩ := ha p hp
          refine ⟨a,t,?_,rfl⟩
          simp [visits] at ht ⊢
          rcases ht with rfl | ht
          · exact (hv ⟨a,hp⟩).elim
          · exact ht,rfl⟩
        simpa [step,endpoint,add_comm] using Ball.move b false hb

private lemma monoBall {j : ℕ} (hj : j ≤ k) (h : Ball n d j g) : Ball n d k g := by
  obtain ⟨w,l,hb,ha,e⟩ := forward h
  exact reverseBall ⟨w,l,hb.trans hj,ha,e⟩

private lemma regEq (n d k : ℕ) : region n d k = {x | Ball n d k x} :=
  Set.ext fun _ => ⟨reverseBall, forward⟩

private lemma lower [NeZero n] (h : g ∈ sphere n d k) : k < volume n d k := by
  induction k generalizing g with
  | zero =>
    exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨g,forward h.1⟩
  | succ k ih =>
    obtain ⟨hg,hn⟩ := h
    have hs : region n d k ⊂ region n d (k+1) :=
      ⟨fun _ hx => forward (monoBall (by omega) (reverseBall hx)),
        fun hh => hn ⟨k,by omega,reverseBall (hh (forward hg))⟩⟩
    have lt : volume n d k < volume n d (k+1) := Set.ncard_lt_ncard hs
    cases hg with
    | origin => exact (hn ⟨0,by omega,Ball.origin _⟩).elim
    | move a b hx =>
      have prev := ih ⟨hx,by
        rintro ⟨j,hj,hy⟩
        exact hn ⟨j+1,by omega,Ball.move a b hy⟩⟩
      omega

private lemma countSphere [NeZero n] :
    (sphere n d k).ncard = volume n d k - (if k = 0 then 0 else volume n d (k-1)) := by
  cases k with
  | zero => simp [sphere,volume,regEq]
  | succ k =>
    have e : sphere n d (k+1) = region n d (k+1) \ region n d k := by
      rw [regEq,regEq]
      ext x
      change (_ ∧ ¬ ∃ j < k+1, Ball n d j x) ↔ (_ ∧ ¬ Ball n d k x)
      exact and_congr_right fun _ => ⟨fun h hx => h ⟨k,by omega,hx⟩,by
        rintro h ⟨j,hj,hx⟩
        exact h (monoBall (by omega) hx)⟩
    rw [e, Set.ncard_sdiff (show region n d k ⊆ region n d (k+1) from
      fun _ hx => forward (monoBall (by omega) (reverseBall hx)))]
    simp [volume]
end GrowthProof
open GrowthProof

theorem OMA.solution : type_of% @OMA.S_mo_466094_c2.main := by
  intro n d inst _ k
  rw [growth, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split
  · exact countSphere
  · rename_i hk
    have he : sphere n d k = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro g hg
      apply hk
      exact lt_of_lt_of_le (lower hg) (by
        rw [← Nat.card_eq_fintype_card]
        exact Set.ncard_le_card _)
    simp [he]

import OMAStatements.S_mo_457629_c2

namespace OMA.S_mo_457629_c2
open scoped Sym2
open Relation
variable {m : ℕ} {G H : Graph m}

@[simp] private theorem read_cons (T : Table m) (h : Comm T) (i : State m)
    (e : Edge m) (r : Graph m) :
    run T h i (e ::ₘ r) = T e (run T h i r) := by
  unfold run
  let : LeftCommutative T := ⟨h⟩
  exact Multiset.foldr_cons ..

private theorem sound (hc : Certificate G) :
    ∀ H, ReflTransGen Move G H → Simple H := by
  obtain ⟨T,i,z,A,B,⟨hz,hs,hd,hl,hi,hb,ht⟩,ha⟩ := hc
  split at ha
  next h =>
    have away (x : Vertex m) (r : Graph m) (hr : ∀ e ∈ r, x ∉ e) :
        B x (run T h i r) = true := by
      induction r using Multiset.induction_on with
      | empty => exact hi x
      | cons e r ih =>
        simp only [Multiset.forall_mem_cons] at hr
        rw [read_cons]
        exact hb _ _ _ hr.1 (ih hr.2)
    have eqn {U V : Graph m} (d : DeltaY U V) :
        A (run T h i U) = A (run T h i V) := by
      obtain ⟨x,a,b,c,r,hx,hr,rfl,rfl⟩ := d
      simp only [read_cons]
      exact ht _ _ _ _ _ hx (away x r hr)
    have safe (r : Graph m) (hr : run T h i r ≠ z) : Simple r := by
      induction r using Multiset.induction_on with
      | empty => simp [Simple]
      | cons e r ih =>
        rw [read_cons] at hr
        have sr := ih (fun he => hr (by rw [he, hs]))
        have hn : e ∉ r := by
          intro he
          obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem he
          exact hr (by rw [read_cons, hd])
        exact ⟨Multiset.nodup_cons.mpr ⟨hn,sr.1⟩,
          Multiset.forall_mem_cons.mpr ⟨fun he => hr (hl e he _),sr.2⟩⟩
    intro V hv
    have hv' : A (run T h i V) = true := by
      induction hv with
      | refl => exact ha
      | tail _ step ih =>
        rcases step with d | d
        · exact (eqn d).symm.trans ih
        · exact (eqn d).trans ih
    apply safe
    intro he
    rw [he,hz] at hv'
    contradiction
  next => exact ha.elim

private abbrev Memory (m : ℕ) := Option (Finset (Edge m))

private noncomputable def label (m : ℕ) : Memory m ≃ State m :=
  Fintype.equivFinOfCardEq (by simp [Memory])

private def push (e : Edge m) : Memory m → Memory m
  | none => none
  | some s => if e ∈ s ∨ e.IsDiag then none else some (insert e s)

private theorem swap (e f : Edge m) (s : Memory m) :
    push e (push f s) = push f (push e s) := by
  cases s with
  | none => rfl
  | some s =>
    by_cases h : e = f
    · subst f
      rfl
    simp only [push]
    split_ifs <;> simp [h,Ne.symm h,Finset.insert_comm] <;> grind

private noncomputable def trans (m : ℕ) : Table m :=
  fun e q => label m (push e ((label m).symm q))

private theorem comm_trans (m : ℕ) : Comm (trans m) := by
  intro e f q
  simp only [trans, Equiv.symm_apply_apply, swap e f]

private noncomputable def code (r : Graph m) : State m := by
  classical
  exact label m (if h : Simple r then some ⟨r,h.1⟩ else none)

private theorem code_cons (e : Edge m) (r : Graph m) :
    code (e ::ₘ r) = trans m e (code r) := by
  classical
  have he : Simple (e ::ₘ r) ↔ e ∉ r ∧ ¬e.IsDiag ∧ Simple r := by
    simp only [Simple, Multiset.nodup_cons, Multiset.forall_mem_cons]
    tauto
  unfold code trans
  rw [Equiv.symm_apply_apply]
  by_cases hr : Simple r
  · rw [dif_pos hr]
    by_cases hu : Simple (e ::ₘ r)
    · rw [dif_pos hu]
      obtain ⟨hn,hl,_⟩ := he.mp hu
      simp only [push, Finset.mem_mk, hn, hl, or_self, if_false]
      apply congrArg (label m)
      apply congrArg some
      ext f
      simp
    · rw [dif_neg hu]
      have bad : e ∈ r ∨ e.IsDiag := by tauto
      simp [push,bad]
  · rw [dif_neg hr, dif_neg (mt (fun h => (he.mp h).2.2) hr)]
    rfl

private theorem decode (hg : Simple G) (eq : code G = code H) : G = H := by
  unfold code at eq
  rw [dif_pos hg] at eq
  have hh := (label m).injective eq
  split at hh
  · exact congrArg Finset.val (Option.some.inj hh)
  · contradiction

private theorem complete (good : ∀ H, ReflTransGen Move G H → Simple H) :
    Certificate G := by
  classical
  let A : State m → Bool := fun q => decide (∃ r, ReflTransGen Move G r ∧ code r = q)
  let B : Vertex m → State m → Bool := fun x q =>
    decide (∃ r : Graph m, (∀ e ∈ r, x ∉ e) ∧ code r = q)
  have reads (r : Graph m) : A (code r) = true ↔ ReflTransGen Move G r := by
    simp only [A, decide_eq_true_eq]
    constructor
    · rintro ⟨s,hs,he⟩
      rwa [← decode (good s hs) he]
    · exact fun hr => ⟨r,hr,rfl⟩
  refine ⟨trans m,code 0,label m none,A,B,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp only [A, decide_eq_false_iff_not]
    rintro ⟨r,hr,he⟩
    unfold code at he
    rw [dif_pos (good r hr)] at he
    have hn := (label m).injective he
    contradiction
  · intro e
    simp [trans,push]
  · intro e q
    simp only [trans, Equiv.symm_apply_apply]
    cases (label m).symm q with
    | none => rfl
    | some s =>
      by_cases h : e ∈ s ∨ e.IsDiag
      · rw [show push e (some s) = none by simp [push,h]]
        rfl
      · rw [show push e (some s) = some (insert e s) by simp [push,h]]
        simp [push]
  · intro e he q
    unfold trans
    cases (label m).symm q <;> simp [push,he]
  · intro x
    exact decide_eq_true ⟨0,by simp,rfl⟩
  · intro x e q he hq
    obtain ⟨r,hr,rfl⟩ := of_decide_eq_true hq
    exact decide_eq_true ⟨e ::ₘ r,Multiset.forall_mem_cons.mpr ⟨he,hr⟩,code_cons e r⟩
  · intro x a b c q hx hq
    obtain ⟨r,hr,rfl⟩ := of_decide_eq_true hq
    have d : DeltaY (s(a,b) ::ₘ s(b,c) ::ₘ s(c,a) ::ₘ r)
        (s(x,a) ::ₘ s(x,b) ::ₘ s(x,c) ::ₘ r) := ⟨x,a,b,c,r,hx,hr,rfl,rfl⟩
    simp only [← code_cons]
    apply Bool.eq_iff_iff.mpr
    rw [reads,reads]
    exact ⟨fun u => u.tail (Or.inl d), fun v => v.tail (Or.inr d)⟩
  · rw [dif_pos (comm_trans m)]
    have eval (r : Graph m) : run (trans m) (comm_trans m) (code 0) r = code r := by
      induction r using Multiset.induction_on with
      | empty => rfl
      | cons e r ih => rw [read_cons,ih,code_cons]
    rw [eval,reads]

end OMA.S_mo_457629_c2

open OMA.S_mo_457629_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_457629_c2.main := by
  intro m G _ _
  simp only [passes, decide_eq_true_eq]
  exact ⟨sound, complete⟩

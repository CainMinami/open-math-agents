import OMAStatements.S_mo_349659_c2
import Mathlib.Tactic.Abel

open OMA.S_mo_349659_c2
namespace InvolutionRes
variable {M : Type} [AddCommGroup M] {s : M →+ M}

theorem splitPair (p : Projective s) :
    ∃ j : M →+ M × M, (∀ m, (j m).1 + s (j m).2 = m) ∧
      ∀ m, j (s m) = ((j m).2, (j m).1) := by
  let t : M × M →+ M × M := {
    toFun := fun a => (a.2,a.1)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  let f : M × M →+ M := {
    toFun := fun a => a.1 + s a.2
    map_zero' := by simp
    map_add' := by
      intro a b
      simp only [Prod.fst_add,Prod.snd_add,map_add]
      abel }
  apply p.2 (M × M) t (fun _ => rfl) f
  · intro x
    exact ⟨(x,0),by change x + s 0 = x; simp⟩
  · intro a
    change a.2 + s a.1 = s (a.1 + s a.2)
    rw [map_add,p.1,add_comm]

theorem norm (p : Projective s) (m : M) (h : s m = m) : ∃ x, m = x + s x := by
  obtain ⟨j,hj,k⟩ := splitPair p
  have e := congrArg Prod.fst (k m)
  rw [h] at e
  change (j m).1 = (j m).2 at e
  have a := hj m
  rw [e] at a
  exact ⟨(j m).2,a.symm⟩

theorem diff (p : Projective s) (m : M) (h : s m = -m) : ∃ x, m = s x - x := by
  obtain ⟨j,hj,k⟩ := splitPair p
  have e := congrArg Prod.snd (k m)
  rw [h,map_neg] at e
  change -(j m).2 = (j m).1 at e
  have a := hj m
  rw [← e,add_comm,← sub_eq_add_neg] at a
  exact ⟨(j m).2,a.symm⟩
end InvolutionRes

open InvolutionRes
theorem OMA.solution : type_of% @OMA.S_mo_349659_c2.main := by
  rintro P Q R _ _ _ s t u ps pt pu ⟨e,d,c,es,dt,cu,ep,ed,dc,ci⟩
  obtain ⟨x,hx⟩ := ep 1
  obtain ⟨y,hy⟩ := (ed (s x - x)).mp (by rw [map_sub,es,sub_self])
  obtain ⟨z,hz⟩ := (dc (y + t y)).mp (by
    rw [map_add,dt,hy,map_sub,ps.1]
    abel)
  have hu : u z = z := ci (by rw [cu,hz,map_add,pt.1,add_comm])
  obtain ⟨w,hw⟩ := norm pu z hu
  have h1 : t (y - c w) = -(y - c w) := by
    rw [hw,map_add,cu] at hz
    rw [map_sub,← add_sub_cancel_left y (t y),← hz]
    abel
  obtain ⟨v,hv⟩ := diff pt _ h1
  have h2 : s (x - d v) = x - d v := by
    have h0 := (dc (c w)).mpr ⟨w,rfl⟩
    have he := congrArg d hv
    rw [map_sub,h0,sub_zero,hy,map_sub,dt] at he
    rw [map_sub,← sub_add_cancel (s x) x,he]
    abel
  obtain ⟨a,ha⟩ := norm ps _ h2
  have he := congrArg e ha
  rw [map_sub,hx,(ed (d v)).mpr ⟨v,rfl⟩,map_add,es] at he
  omega

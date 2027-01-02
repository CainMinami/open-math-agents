import OMAStatements.S_mse_3145465_c2

open OMA.S_mse_3145465_c2 Finset
namespace Pigeon
abbrev P := Fin 7
abbrev H := Fin 6
abbrev V := P × Finset H

def Fits (S : Finset V) (x : V → Bool) : Prop :=
  ∃ f : P → H, Set.InjOn f (↑(S.image Prod.fst)) ∧
    ∀ v ∈ S, x v = true ↔ f v.1 ∈ v.2

def D (S : Finset V) (x : V → Bool) := S.card = 3 ∧ ¬ Fits S x

lemma restrictFits {S T : Finset V} {x y : V → Bool}
    (h : Fits T y) (sub : S ⊆ T) (eq : ∀ v ∈ S, x v = y v) : Fits S x := by
  obtain ⟨f,hf,hx⟩ := h
  exact ⟨f,hf.mono (show ↑(S.image Prod.fst) ⊆ (↑(T.image Prod.fst) : Set P)
    from fun _ hv => image_mono Prod.fst sub hv), fun v hv => by rw [eq v hv]; exact hx v (sub hv)⟩

lemma extendFits {S : Finset V} {x : V → Bool} (h : Fits S x)
    (hs : S.card < 6) (i : V) :
    ∃ f : P → H, Set.InjOn f (↑((insert i S).image Prod.fst)) ∧
      ∀ v ∈ S, x v = true ↔ f v.1 ∈ v.2 := by
  obtain ⟨f,hf,hx⟩ := h
  rw [image_insert]
  let A := S.image Prod.fst
  by_cases hi : i.1 ∈ A
  · rw [insert_eq_of_mem hi]
    exact ⟨f,hf,hx⟩
  have small : (A.image f).card < Fintype.card H :=
    lt_of_le_of_lt card_image_le (lt_of_le_of_lt card_image_le (by simpa [H] using hs))
  obtain ⟨a,ha⟩ := exists_mem_notMem_of_card_lt_card
    (show (A.image f).card < (univ : Finset H).card by simpa using small)
  have fresh : ∀ p ∈ A, f p ≠ a := fun p hp e => ha.2 (mem_image.mpr ⟨p,hp,e⟩)
  let g := fun p => if p = i.1 then a else f p
  have same : ∀ p ∈ A, g p = f p := fun p hp =>
    if_neg (show p ≠ i.1 from fun e => hi (e ▸ hp))
  refine ⟨g, ?_, fun v hv => ?_⟩
  · intro p hp q hq e
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · rfl
    · rw [same q hq] at e
      exact (fresh q hq (by simpa [g] using e.symm)).elim
    · rw [same p hp] at e
      exact (fresh p hp (by simpa [g] using e)).elim
    · rw [same p hp, same q hq] at e
      exact hf hp hq e
  · rw [same v.1 (mem_image_of_mem _ hv)]
    exact hx v hv

lemma blocked {S x} (h : Marked D S x) : ¬ Fits S x := by
  induction h with
  | input hd => exact hd.2
  | child _ _ _ eq ih => exact fun fit => ih (restrictFits fit (subset_insert _ _) eq)
  | @merge S x i _ hs hi _ ih =>
    intro fit
    obtain ⟨f,hf,hx⟩ := extendFits fit hs i
    apply ih (decide (f i.1 ∈ i.2))
    refine ⟨f,hf,?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · simp
    · rw [Function.update_of_ne (show v ≠ i from fun e => hi (e ▸ hv))]
      exact hx v hv

lemma sizeV : 3 ≤ Fintype.card V := by
  simp [V,P,H,Fintype.card_finset]

lemma taut (x : V → Bool) : ∃ S, D S x := by
  by_contra bad
  have triple (u v w : V) : Fits {u,v,w} x := by
    have small : ({u,v,w} : Finset V).card ≤ 3 := by
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    obtain ⟨T,sub,_,ht⟩ := exists_subsuperset_card_eq
      (subset_univ ({u,v,w} : Finset V)) small (by rw [card_univ]; exact sizeV)
    apply restrictFits (T := T) (y := x) _ sub (fun _ _ => rfl)
    exact Classical.byContradiction fun hn => bad ⟨T,ht,hn⟩
  have pick (p : P) : ∃ a : H, x (p,{a}) = true := by
    have step (s : Finset H) : x (p,s) = true → ∃ a : H, x (p,{a}) = true := by
      induction s using Finset.induction_on with
      | empty =>
        intro he
        obtain ⟨f,_,hx⟩ := triple (p,∅) (p,∅) (p,∅)
        exact (notMem_empty _ ((hx (p,∅) (by simp)).mp he)).elim
      | @insert a s _ ih =>
        intro he
        obtain ⟨f,_,hx⟩ := triple (p,insert a s) (p,{a}) (p,s)
        rcases mem_insert.mp ((hx (p,insert a s) (by simp)).mp he) with e | hs
        · exact ⟨a,(hx (p,{a}) (by simp)).mpr (mem_singleton.mpr e)⟩
        · exact ih ((hx (p,s) (by simp)).mpr hs)
    obtain ⟨f,_,hx⟩ := triple (p,univ) (p,univ) (p,univ)
    exact step univ ((hx (p,univ) (by simp)).mpr (mem_univ _))
  choose g hg using pick
  have inj : Function.Injective g := by
    intro p q e
    obtain ⟨f,hf,hx⟩ := triple (p,{g p}) (q,{g q}) (p,∅)
    have hp : f p = g p := mem_singleton.mp ((hx (p,{g p}) (by simp)).mp (hg p))
    have hq : f q = g q := mem_singleton.mp ((hx (q,{g q}) (by simp)).mp (hg q))
    exact hf (by simp) (by simp) (hp.trans (e.trans hq.symm))
  have := Fintype.card_le_of_injective g inj
  simp [P,H] at this

end Pigeon
open Pigeon

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3145465_c2.main) := by
  intro claim
  have all := (claim V sizeV D (fun _ _ h => h.1)
    (fun _ _ _ h eq => ⟨h.1,fun fit => h.2 (restrictFits fit (Subset.refl _) eq)⟩)).mpr taut
  let S : Finset V := {(0,∅),(0,{0}),(0,{1})}
  apply blocked (all S (by decide) (fun v => decide ((0 : H) ∈ v.2)))
  refine ⟨fun _ => 0,?_,fun v _ => by simp⟩
  intro p hp q hq _
  simp [S] at hp hq
  exact hp.trans hq.symm

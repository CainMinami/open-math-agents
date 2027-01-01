import OMAStatements.S_mo_300704_c2
import Mathlib.Init

open OMA.S_mo_300704_c2

theorem OMA.solution : type_of% @OMA.S_mo_300704_c2.main := by
  intro E n hn
  let T : E × E → E × E := fun p => (p.1, n p.2)
  have hT (p : E × E) : T (T p) = p := by
    simp [T, hn]
  have h₁ (p q : E × E) (h : twisted n p q) :
      Quot.mk swapPair (T p) = Quot.mk swapPair (T q) := by
    apply Quot.sound
    unfold twisted at h
    rw [h]
    simp [swapPair, T, hn]
  have h₂ (p q : E × E) (h : swapPair p q) :
      Quot.mk (twisted n) (T p) = Quot.mk (twisted n) (T q) := by
    apply Quot.sound
    unfold swapPair at h
    rw [h]
    simp [twisted, T, hn]
  let F := Quot.lift (fun p => Quot.mk swapPair (T p)) h₁
  let G := Quot.lift (fun p => Quot.mk (twisted n) (T p)) h₂
  refine ⟨F, G, ?_, ?_, ?_, ?_⟩
  · intro p
    refine Quot.inductionOn p ?_
    intro q
    exact congrArg (Quot.mk (twisted n)) (hT q)
  · intro p
    refine Quot.inductionOn p ?_
    intro q
    exact congrArg (Quot.mk swapPair) (hT q)
  · intro x y
    rfl
  · intro x
    change Quot.mk swapPair (x,n (n x)) = Quot.mk swapPair (x,x)
    rw [hn]

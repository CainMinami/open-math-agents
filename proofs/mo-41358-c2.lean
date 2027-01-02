import OMAStatements.S_mo_41358_c2
import Mathlib.Init

open OMA.S_mo_41358_c2

theorem OMA.solution : type_of% @OMA.S_mo_41358_c2.main := by
  intro I T hadd hinv x
  have parts (v p m : I → Int) (h : Split T v p m) (i : I) :
      v i + T v i = 2 * p i ∧ v i - T v i = 2 * m i := by
    obtain ⟨rfl, hp, hm⟩ := h
    rw [hadd, hp]
    have := hm i
    unfold addV
    omega
  have criterion (v : I → Int) :
      (∃ p m, Split T v p m) ↔ ∀ i, 2 ∣ v i + T v i := by
    constructor
    · rintro ⟨p, m, h⟩ i
      exact ⟨p i, (parts v p m h i).1⟩
    · intro he
      let p : I → Int := fun i => (v i + T v i) / 2
      let m : I → Int := fun i => v i - p i
      have hp : addV p p = addV v (T v) := by
        funext i
        have := he i
        unfold addV p
        omega
      have hs : addV p m = v := by
        funext i
        unfold addV m
        omega
      have hfix : T p = p := by
        have h := congrArg T hp
        rw [hadd, hadd, hinv] at h
        funext i
        have h₁ := congrFun h i
        have h₂ := congrFun hp i
        unfold addV at h₁ h₂
        omega
      refine ⟨p, m, hs, hfix, ?_⟩
      intro i
      have h := congrArg T hs
      rw [hadd, hfix] at h
      have h₁ := congrFun h i
      have h₂ := congrFun hp i
      have h₃ := congrFun hs i
      unfold addV at h₁ h₂ h₃
      omega
  refine ⟨criterion x, (criterion _).mpr ?_, ?_⟩
  · intro i
    rw [hadd]
    unfold addV
    omega
  · intro p m q r h k
    constructor
    · funext i
      have h₁ := (parts x p m h i).1
      have h₂ := (parts x q r k i).1
      omega
    · funext i
      have h₁ := (parts x p m h i).2
      have h₂ := (parts x q r k i).2
      omega

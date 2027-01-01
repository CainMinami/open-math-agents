import OMAReductions.R_oeis_a003075_R2_H1_R2
import Mathlib

open OMA.S_oeis_a003075

theorem OMA.solution : OMA.R_oeis_a003075_R2_H1_R2.H1 := by
  intro n L check v i j hij
  let f (z : ℕ) : ℕ := if z ≤ run L v j then 0 else 1
  have mf : Monotone f := by
    intro a b h
    unfold f
    split_ifs <;> omega
  have commute (K : List (Fin n × Fin n)) (w : Fin n → ℕ) :
      run K (f ∘ w) = f ∘ run K w := by
    induction K generalizing w with
    | nil => rfl
    | cons c K ih =>
      have step : comparator c (f ∘ w) = f ∘ comparator c w := by
        funext k
        simp only [comparator, Function.comp_apply, apply_ite f, mf.map_min, mf.map_max]
      change run K (comparator c (f ∘ w)) = f ∘ run K (comparator c w)
      rw [step, ih]
  let x (k : Fin n) : Fin 2 := ⟨f (v k), by unfold f; split <;> decide⟩
  have h : run L (f ∘ v) i ≤ run L (f ∘ v) j := check x hij
  rw [commute] at h
  simpa [Function.comp_apply, f] using h


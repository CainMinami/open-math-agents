import OMAStatements.S_oeis_a159633_c2
import Mathlib.Init

open OMA.S_oeis_a159633_c2

private theorem countOnes (f : Nat → Nat) (L : List Nat)
    (h : ∀ d ∈ L, f d = 1) : (L.map f).sum = L.length := by
  induction L with
  | nil => rfl
  | cons d ds ih =>
    have hd := h d (by simp)
    have hs := ih (fun e he => h e (by simp [he]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,hd,hs]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a159633_c2.main := by
  refine ⟨?_,by decide +kernel⟩
  intro n _ hs
  have h : chi n = (divisors n).length := by
    unfold chi
    apply countOnes
    intro d hd
    have hdvd : d ∣ n := of_decide_eq_true (List.mem_filter.mp hd).2
    have hsq := Nat.mul_dvd_mul (Nat.gcd_dvd_left d (n/d)) (Nat.gcd_dvd_right d (n/d))
    rw [Nat.mul_div_cancel' hdvd] at hsq
    rw [hs _ hsq]
    decide
  exact ⟨h,congrArg (adjust n) h⟩

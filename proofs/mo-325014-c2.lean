import OMAStatements.S_mo_325014_c2
import Mathlib.Init

open OMA.S_mo_325014_c2

private theorem nextRoot (a b c d t : Int) :
    Q a b c (t - d * Q a b c t) =
    Q a b c t * (-(d * derivQ a b t - 1) + a*d^2*Q a b c t) := by
  unfold Q derivQ
  grind

theorem OMA.solution : type_of% @OMA.S_mo_325014_c2.main := by
  intro p a b c d x _ hx hd u
  have step (n : Nat) : u (n+1) = u n - d * Q a b c (u n) := by rfl
  have good (n : Nat) :
      p^(n+1) ∣ Q a b c (u n) ∧ p ∣ d * derivQ a b (u n) - 1 := by
    induction n with
    | zero =>
      rw [Int.pow_one]
      exact ⟨hx, hd⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih.1
      obtain ⟨r, hr⟩ := ih.2
      have hq : Q a b c (u n) = p * (p^n * k) := by
        rw [hk, Int.pow_succ', Int.mul_assoc]
      constructor
      · have hfactor : -(d * derivQ a b (u n) - 1) + a*d^2*Q a b c (u n) =
            p * (-r + a*d^2*(p^n*k)) := by
          rw [hr, hq]
          grind
        refine ⟨k * (-r + a*d^2*(p^n*k)), ?_⟩
        rw [step, nextRoot, hfactor, hk, Int.pow_succ p (n+1)]
        ac_rfl
      · refine ⟨r - 2*a*d^2*(p^n*k), ?_⟩
        rw [step, hq]
        unfold derivQ at hr ⊢
        grind
  refine ⟨rfl, ?_⟩
  intro n
  refine ⟨(good n).1, ?_, (good n).2⟩
  obtain ⟨k, hk⟩ := (good n).1
  refine ⟨-(d*k), ?_⟩
  rw [step, hk]
  grind

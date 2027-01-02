import OMAStatements.S_oeis_a198016_c2
import Mathlib

open OMA.S_oeis_a198016_c2

private theorem conv_agree (f g : Nat → Int) (cs : List Int) (n : Nat)
    (h : ∀ k ≤ n, f k = g k) : conv f cs n = conv g cs n := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    simp only [conv, h n (Nat.le_refl n)]
    rw [ih (n - 1) (fun k hk => h k (hk.trans (Nat.sub_le _ _)))]

private theorem agree_at (f g : Nat → Int) (n : Nat)
    (h : ∀ k < n, f k = g k)
    (he : conv f denominator n = conv g denominator n) : f n = g n := by
  cases n with
  | zero => simpa [denominator, conv] using he
  | succ n =>
    let cs : List Int := [-3,2,1,-1,2,-4,2,-1,1,2,-3,1]
    have ht := conv_agree f g cs n (fun k hk => h k (Nat.lt_succ_of_le hk))
    change 1 * f (n + 1) + conv f cs n = 1 * g (n + 1) + conv g cs n at he
    rw [ht, one_mul, one_mul] at he
    exact add_right_cancel he

theorem OMA.solution : type_of% @OMA.S_oeis_a198016_c2.main := by
  have hdata : ∀ i : Fin 39, conv (fun n => data.getD n 0) denominator i.val =
      numerator.getD i.val 0 := by decide
  refine ⟨hdata, ?_, ?_⟩
  · intro f g hf hg n
    induction n using Nat.strong_induction_on with
    | h n ih => exact agree_at f g n ih ((hf n).trans (hg n).symm)
  · intro f hf n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      exact agree_at f (fun k => data.getD k 0) n
        (fun k hk => ih k hk (hk.trans hn))
        ((hf n).trans (hdata ⟨n, hn⟩).symm)

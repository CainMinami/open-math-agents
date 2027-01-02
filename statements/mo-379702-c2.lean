-- corrects: mo-379702
import Mathlib

/-!
Is class group of cyclotomic fields cyclic?, https://mathoverflow.net/questions/379702
Credit: @pankajarm
This is a partial answer: (1) for every n, if the class number h(ℚ(ζₙ)) is squarefree then the
class group of ℚ(ζₙ) is cyclic (a finite abelian group of squarefree order is cyclic); (2) the class
groups of ℚ(ζ₃) and ℚ(ζ₅) are cyclic, being trivial (Mathlib's `three_pid`, `five_pid`). The
sufficient condition is on h, not on n; a criterion in terms of n, and non-cyclic cases such as
n = 29 (class group (ℤ/2)³, comment of KConrad), are not covered.
-/

namespace OMA.S_mo_379702_c2

open NumberField

theorem main :
    (∀ (n : ℕ) [NeZero n], Squarefree (classNumber (CyclotomicField n ℚ)) →
      IsCyclic (ClassGroup (𝓞 (CyclotomicField n ℚ)))) ∧
    IsCyclic (ClassGroup (𝓞 (CyclotomicField 3 ℚ))) ∧
    IsCyclic (ClassGroup (𝓞 (CyclotomicField 5 ℚ))) := by
  sorry

end OMA.S_mo_379702_c2

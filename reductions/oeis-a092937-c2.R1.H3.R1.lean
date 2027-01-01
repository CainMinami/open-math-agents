import OMAReductions.R_oeis_a092937_c2_R1
import Mathlib

/-!
# A092937. A lower bound for the largest bin and a sieve for fixed bins

The maximum weighted count grows faster than X / (log X)^2. The first
hypothesis concerns only this maximum and makes no claim about its location.
For a fixed positive shift, even counting nonconsecutive pairs gives an
upper bound of the smaller order in the second hypothesis. Together these
give escape from every bounded set. The remaining comparison concerns
only large even gaps not divisible by three.
-/

namespace OMA.R_oeis_a092937_c2_R1_H3_R1

open Filter Finset

private def starts (n d : ℕ) : Finset ℕ :=
  (Icc 3 (10^n)).filter fun p : ℕ =>
    p.Prime ∧ (p+d).Prime ∧ ∀ q ∈ Ioo p (p+d), ¬ q.Prime

private def W (n d : ℕ) : ℕ :=
  ∑ p ∈ starts n d, min (d / 2) ((10^n + 1 - p) / 2)

private def pairs (n d : ℕ) : Finset ℕ :=
  (Icc 3 (10^n)).filter fun p : ℕ => p.Prime ∧ (p+d).Prime

def H1 : Prop := ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ e : ℕ, C*10^n < n^2*W n e

def H2 : Prop := ∀ d : ℕ, 0 < d → ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
  n^2 * (pairs n d).card ≤ C*10^n

def H3 : Prop := ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, D < d → Even d → ¬ 3 ∣ d →
  ∃ e : ℕ, 6 ∣ e ∧ (W n d < W n e ∨ (W n d = W n e ∧ e < d))

theorem pair_upper (n d : ℕ) : W n d ≤ d * (pairs n d).card := by
  have hs : starts n d ⊆ pairs n d := by
    intro p hp
    obtain ⟨h,a,b,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,a,b⟩
  calc
    W n d ≤ ∑ _p ∈ starts n d, d :=
      sum_le_sum fun _ _ => (min_le_left _ _).trans (Nat.div_le_self _ _)
    _ = d * (starts n d).card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left d (card_le_card hs)

theorem fixed (many : H1) (sieve : H2) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ e, W n d < W n e := by
  by_cases h : d = 0
  · subst d
    filter_upwards [many 0] with n hn
    obtain ⟨e,he⟩ := hn
    exact ⟨e,Nat.lt_of_mul_lt_mul_left (by simpa [show W n 0 = 0 by simp [W]] using he :
      n^2*W n 0 < n^2*W n e)⟩
  obtain ⟨C,hC⟩ := sieve d (Nat.pos_of_ne_zero h)
  filter_upwards [hC,many (d*C)] with n hn hmax
  obtain ⟨e,he⟩ := hmax
  refine ⟨e,Nat.lt_of_mul_lt_mul_left (show n^2*W n d < n^2*W n e from ?_)⟩
  calc
    n^2*W n d ≤ n^2*(d*(pairs n d).card) := Nat.mul_le_mul_left _ (pair_upper n d)
    _ = d*(n^2*(pairs n d).card) := by ring
    _ ≤ d*(C*10^n) := Nat.mul_le_mul_left _ hn
    _ < _ := by rw [← mul_assoc]; exact he

theorem main : H1 → H2 → H3 → OMA.R_oeis_a092937_c2_R1.H3 := by
  rintro many sieve ⟨D,hD⟩ B
  have hb : ∀ᶠ n in atTop, ∀ d ∈ range (max B D + 1), ∃ e, W n d < W n e :=
    (eventually_all_finset _).mpr (fun d _ => fixed many sieve d)
  filter_upwards [hb,hD] with n hn hlarge
  intro d hd
  change ∃ e, W n d < W n e ∨ (W n d = W n e ∧ e < d)
  by_cases h : d ≤ max B D
  · obtain ⟨e,he⟩ := hn d (mem_range.mpr (by omega))
    exact ⟨e,.inl he⟩
  by_cases ev : Even d
  · have h2 := even_iff_two_dvd.mp ev
    obtain ⟨e,_,he⟩ := hlarge d (by omega) ev (by omega)
    exact ⟨e,he⟩
  have empty : starts n d = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hmem,a,b,_⟩ := mem_filter.mp hp
    have := (mem_Icc.mp hmem).1
    obtain ⟨u,hu⟩ := a.odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := b.odd_of_ne_two (by omega)
    exact ev ⟨v-u,by omega⟩
  obtain ⟨e,he⟩ := hn 0 (mem_range.mpr (by omega))
  exact ⟨e,.inl (by simpa [W,empty] using he)⟩

end OMA.R_oeis_a092937_c2_R1_H3_R1


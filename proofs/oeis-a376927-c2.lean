import OMAStatements.S_oeis_a376927_c2
import Mathlib.Init

open OMA.S_oeis_a376927_c2

private theorem gcdDouble (n k : Nat) :
    Nat.gcd k (2*n) = 1 ↔ k%2 = 1 ∧ Nat.gcd k n = 1 := by
  rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_right,
    Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_comm k 2, Nat.gcd_rec 2 k]
  rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with h | h <;> simp [h]

private theorem unitPair (n k : Nat) :
    unitAt (2*n) (k+n) + unitAt (2*n) k =
      (if n%2 = 1 then 1 else 2) * unitAt n k := by
  unfold unitAt
  simp only [gcdDouble, Nat.gcd_add_self_left]
  have h : Nat.gcd k n = 1 → k%2 = 0 → n%2 = 0 → False := by
    intro h h₁ h₂
    have hd := Nat.dvd_gcd (by omega : 2 ∣ k) (by omega : 2 ∣ n)
    omega
  by_cases hg : Nat.gcd k n = 1
  · have hs : k%2 ≠ 0 ∨ n%2 ≠ 0 := by
      by_cases hk : k%2 = 0
      · exact Or.inr (h hg hk)
      · exact Or.inl hk
    simp only [hg, and_true, ↓reduceIte]
    split <;> split <;> split <;> omega
  · simp [hg]

private theorem doubleCount (n k : Nat) :
    count (2*n) (k+n) + count (2*n) k =
      count (2*n) n + (if n%2 = 1 then 1 else 2)*count n k := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    simp only [Nat.succ_add, count, Nat.mul_add]
    have := unitPair n k
    omega

private theorem twice (n : Nat) :
    phi (2*n) = (if n%2 = 1 then 1 else 2)*phi n := by
  have h := doubleCount n n
  rw [show n+n = 2*n by omega] at h
  unfold phi
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a376927_c2.main := by
  intro n hn _
  have odd (A : Nat → Prop) (hA : pairs n A) (x : Nat) (hx : A x) : x%2 = 1 := by
    obtain ⟨h,h₂,_⟩ := hA.1 x hx
    rw [twice, h] at h₂
    split at h₂ <;> omega
  refine ⟨⟨?_, ?_⟩, odd⟩
  · rintro ⟨A,hA⟩ k hk
    rcases hA.2 _ hk with h | ⟨y,hy,he⟩
    · have := odd A hA _ h
      omega
    · have := odd A hA _ hy
      omega
  · intro h
    refine ⟨fun x => phi x = n ∧ x%2 = 1, ?_, ?_⟩
    · rintro x ⟨hx,ho⟩
      refine ⟨hx, ?_, ?_⟩
      · rw [twice, if_pos ho, Nat.one_mul, hx]
      · intro hu
        omega
    · intro x hx
      by_cases ho : x%2 = 1
      · exact Or.inl ⟨hx,ho⟩
      have hn4 := h (x/4)
      have hne : 4*(x/4) ≠ x := fun e => hn4 ((congrArg phi e).trans hx)
      have hu : x/2%2 = 1 := by omega
      have he : 2*(x/2) = x := by omega
      have hh := twice (x/2)
      rw [he, hx, if_pos hu, Nat.one_mul] at hh
      exact Or.inr ⟨x/2, ⟨hh.symm,hu⟩, he⟩

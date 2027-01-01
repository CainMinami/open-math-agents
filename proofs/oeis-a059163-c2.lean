import OMAStatements.S_oeis_a059163_c2

open OMA.S_oeis_a059163_c2

private theorem blockAt (f : ℕ → List ℕ) (m : ℕ) (hf : ∀ x, (f x).length = m)
    (i r x : ℕ) (hr : r < m) (l : List ℕ) (hx : l[i]? = some x) :
    (l.flatMap f)[m*i+r]? = (f x)[r]? := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hx
    | cons a t =>
      simp at hx
      subst a
      simp only [List.flatMap_cons, mul_zero, zero_add]
      exact List.getElem?_append_left (by rw [hf]; exact hr)
  | succ i ih =>
    cases l with
    | nil => simp at hx
    | cons a t =>
      simp at hx
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega),
        hf, Nat.mul_succ, show m*i+m+r-m = m*i+r by omega]
      exact ih t hx

private theorem heightAt (d i : ℕ) (hi : i < 2^d) :
    (prefixW d)[i]? = some (padicValNat 2 (i+1) + 1) := by
  induction d generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    simp [prefixW]
  | succ d ih =>
    rw [pow_succ] at hi
    have h := blockAt (fun h => [1,h+1]) 2 (by intro; rfl) (i/2) (i%2) _
      (by omega) _ (ih (i/2) (by omega))
    rw [show 2*(i/2)+i%2 = i by omega] at h
    rw [prefixW, h]
    by_cases e : i%2 = 0
    · rw [e, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ i+1)]
      rfl
    · have v : padicValNat 2 (i+1) = 1 + padicValNat 2 (i/2+1) := by
        conv => lhs; rw [show i+1 = 2*(i/2+1) by omega]
        rw [padicValNat.mul (by decide) (by omega), padicValNat.self (by decide)]
      rw [show i%2 = 1 by omega, v, Nat.add_comm 1]
      rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a059163_c2.main := by
  intro n
  have hn := Nat.lt_two_pow_self (n := n)
  have h := blockAt (fun h => [h,h+1,h]) 3 (by intro; rfl) (n/3) (n%3) _
    (by omega) _ (heightAt n (n/3) (by omega))
  rw [show 3*(n/3)+n%3 = n by omega] at h
  unfold A059129 A059163 A059151
  rw [h, show 3*n/9 = n/3 by omega, show (3*n+1)/9 = n/3 by omega,
    show (3*n+2)/9 = n/3 by omega, show 3*n/3 = n by omega,
    show (3*n+1)/3 = n by omega, show (3*n+2)/3 = n by omega,
    show 3*n%3 = 0 by omega, show (3*n+1)%3 = 1 by omega,
    show (3*n+2)%3 = 2 by omega]
  have hr : n%3 < 3 := by omega
  interval_cases n%3 <;> norm_num [pow_add] <;> ring

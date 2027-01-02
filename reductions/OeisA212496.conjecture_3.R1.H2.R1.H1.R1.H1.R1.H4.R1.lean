import OMAReductions.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Four consecutive stretches of the second interval

The grid of the parent on the interval from 30000001 to 99999937 is cut
at 47506305, 65003137 and 82510977. The signed prefix there equals
12017, 14073 and 14809. Each stretch starts from the value reached by the
previous one, so the four tasks are independent of each other.

The lemma glue joins two checked grids sharing an endpoint and the value
at that endpoint. Consecutive sums add, and the cell conditions are kept.
-/

namespace OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1_H4_R1

open Finset

/-- Two checked grids with a common endpoint and a common value there join to one. -/
private lemma glue (f : ℕ → ℤ) {L M U N K T t u : ℕ} {c d : ℤ}
    (hN : 0 < N) (hK : 0 < K) (hT : N + K = T) (hd : (t : ℤ) = d)
    (h1 : ∃ X Y : ℕ → ℕ,
      (∀ j : ℕ, j ≤ N → c + ∑ m ∈ Ioc L (X j), f m = (Y j : ℤ)) ∧
      (X N = M ∧ Y N = t) ∧
      (decide (X 0 = L ∧ X N = M) &&
        (List.range N).all (fun i =>
          let l := X i
          let r := X (i+1)
          let u := Y i
          let v := Y (i+1)
          decide (l%64 = 1 ∧ L ≤ l ∧ l ≤ r ∧ r ≤ M ∧
            (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
             (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l))))) = true)
    (h2 : ∃ X Y : ℕ → ℕ,
      (∀ j : ℕ, j ≤ K → d + ∑ m ∈ Ioc M (X j), f m = (Y j : ℤ)) ∧
      (X K = U ∧ Y K = u) ∧
      (decide (X 0 = M ∧ X K = U) &&
        (List.range K).all (fun i =>
          let l := X i
          let r := X (i+1)
          let u := Y i
          let v := Y (i+1)
          decide (l%64 = 1 ∧ M ≤ l ∧ l ≤ r ∧ r ≤ U ∧
            (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
             (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l))))) = true) :
    ∃ X Y : ℕ → ℕ,
      (∀ j : ℕ, j ≤ T → c + ∑ m ∈ Ioc L (X j), f m = (Y j : ℤ)) ∧
      (X T = U ∧ Y T = u) ∧
      (decide (X 0 = L ∧ X T = U) &&
        (List.range T).all (fun i =>
          let l := X i
          let r := X (i+1)
          let u := Y i
          let v := Y (i+1)
          decide (l%64 = 1 ∧ L ≤ l ∧ l ≤ r ∧ r ≤ U ∧
            (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
             (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l))))) = true := by
  obtain ⟨X,Y,s,⟨e,et⟩,k⟩ := h1
  obtain ⟨X',Y',s',⟨e',et'⟩,k'⟩ := h2
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at k k'
  obtain ⟨⟨k0,-⟩,k⟩ := k
  obtain ⟨⟨k0',-⟩,k'⟩ := k'
  have hLM : L ≤ M := by
    obtain ⟨-,a,b,c,-⟩ := k 0 hN
    omega
  have hMU : M ≤ U := by
    obtain ⟨-,a,b,c,-⟩ := k' 0 hK
    omega
  have low : ∀ i, i ≤ K → M ≤ X' i := by
    intro i hi
    rcases Nat.lt_or_ge i K with h|h
    · exact (k' i h).2.1
    · rw [show i = K by omega, e']
      exact hMU
  have y0 : Y' 0 = t := by
    have h := s' 0 (Nat.zero_le _)
    rw [k0', Ioc_self, sum_empty, add_zero, ← hd] at h
    exact_mod_cast h.symm
  subst hT
  have hX : ∀ j, N ≤ j → (if j ≤ N then X j else X' (j-N)) = X' (j-N) := by
    intro j hj
    split
    · rw [show j = N by omega, Nat.sub_self, e, k0']
    · rfl
  have hY : ∀ j, N ≤ j → (if j ≤ N then Y j else Y' (j-N)) = Y' (j-N) := by
    intro j hj
    split
    · rw [show j = N by omega, Nat.sub_self, et, y0]
    · rfl
  refine ⟨fun j => if j ≤ N then X j else X' (j-N),
    fun j => if j ≤ N then Y j else Y' (j-N), ?_, ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    rcases Nat.lt_or_ge N j with h|h
    · simp only [if_neg (show ¬ j ≤ N by omega)]
      have hs := s' (j-N) (by omega)
      have hv := s N le_rfl
      rw [e, et, hd] at hv
      rw [← sum_Ioc_consecutive f hLM (low (j-N) (by omega)), ← add_assoc, hv]
      exact hs
    · simp only [if_pos h]
      exact s j h
  · exact (hX _ (Nat.le_add_right N K)).trans (by rw [Nat.add_sub_cancel_left, e'])
  · exact (hY _ (Nat.le_add_right N K)).trans (by rw [Nat.add_sub_cancel_left, et'])
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [if_pos (Nat.zero_le N), k0]
    · rw [hX _ (Nat.le_add_right N K), Nat.add_sub_cancel_left, e']
    · intro i hi
      rcases Nat.lt_or_ge i N with h|h
      · rw [if_pos h.le, if_pos (show i+1 ≤ N by omega), if_pos h.le,
          if_pos (show i+1 ≤ N by omega)]
        obtain ⟨a1,a2,a3,a4,a5⟩ := k i h
        exact ⟨a1,a2,a3,a4.trans hMU,a5⟩
      · rw [hX i h, hX (i+1) (by omega), hY i h, hY (i+1) (by omega),
          show i+1-N = (i-N)+1 by omega]
        obtain ⟨a1,a2,a3,a4,a5⟩ := k' (i-N) (by omega)
        exact ⟨a1,hLM.trans a2,a3,a4,a5⟩

def H1 : Prop :=
  let wt := fun p : ℕ => if p = 2 then 1 else 2*((p.log2+1)/2)+1
  let W := fun n : ℕ => ∑ p ∈ Nat.primesLE 10000, ∑ j ∈ range 26,
    if p^(j+1) ∣ n then wt p else 0
  let f := fun n : ℕ =>
    if (n + (W n + if 2^(W n) < n then 1 else 0))%2 = 0 then (1 : ℤ) else -1
  ∃ X Y : ℕ → ℕ,
    (∀ j : ℕ, j ≤ 2610 → (9643 : ℤ) + ∑ m ∈ Ioc 30000001 (X j), f m = (Y j : ℤ)) ∧
    (X 2610 = 47506305 ∧ Y 2610 = 12017) ∧
    (decide (X 0 = 30000001 ∧ X 2610 = 47506305) &&
      (List.range 2610).all (fun i =>
        let l := X i
        let r := X (i+1)
        let u := Y i
        let v := Y (i+1)
        decide (l%64 = 1 ∧ 30000001 ≤ l ∧ l ≤ r ∧ r ≤ 47506305 ∧
          (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
           (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l))))) = true

def H2 : Prop :=
  let wt := fun p : ℕ => if p = 2 then 1 else 2*((p.log2+1)/2)+1
  let W := fun n : ℕ => ∑ p ∈ Nat.primesLE 10000, ∑ j ∈ range 26,
    if p^(j+1) ∣ n then wt p else 0
  let f := fun n : ℕ =>
    if (n + (W n + if 2^(W n) < n then 1 else 0))%2 = 0 then (1 : ℤ) else -1
  ∃ X Y : ℕ → ℕ,
    (∀ j : ℕ, j ≤ 1946 → (12017 : ℤ) + ∑ m ∈ Ioc 47506305 (X j), f m = (Y j : ℤ)) ∧
    (X 1946 = 65003137 ∧ Y 1946 = 14073) ∧
    (decide (X 0 = 47506305 ∧ X 1946 = 65003137) &&
      (List.range 1946).all (fun i =>
        let l := X i
        let r := X (i+1)
        let u := Y i
        let v := Y (i+1)
        decide (l%64 = 1 ∧ 47506305 ≤ l ∧ l ≤ r ∧ r ≤ 65003137 ∧
          (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
           (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l))))) = true

def H3 : Prop :=
  let wt := fun p : ℕ => if p = 2 then 1 else 2*((p.log2+1)/2)+1
  let W := fun n : ℕ => ∑ p ∈ Nat.primesLE 10000, ∑ j ∈ range 26,
    if p^(j+1) ∣ n then wt p else 0
  let f := fun n : ℕ =>
    if (n + (W n + if 2^(W n) < n then 1 else 0))%2 = 0 then (1 : ℤ) else -1
  ∃ X Y : ℕ → ℕ,
    (∀ j : ℕ, j ≤ 1707 → (14073 : ℤ) + ∑ m ∈ Ioc 65003137 (X j), f m = (Y j : ℤ)) ∧
    (X 1707 = 82510977 ∧ Y 1707 = 14809) ∧
    (decide (X 0 = 65003137 ∧ X 1707 = 82510977) &&
      (List.range 1707).all (fun i =>
        let l := X i
        let r := X (i+1)
        let u := Y i
        let v := Y (i+1)
        decide (l%64 = 1 ∧ 65003137 ≤ l ∧ l ≤ r ∧ r ≤ 82510977 ∧
          (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
           (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l))))) = true

def H4 : Prop :=
  let wt := fun p : ℕ => if p = 2 then 1 else 2*((p.log2+1)/2)+1
  let W := fun n : ℕ => ∑ p ∈ Nat.primesLE 10000, ∑ j ∈ range 26,
    if p^(j+1) ∣ n then wt p else 0
  let f := fun n : ℕ =>
    if (n + (W n + if 2^(W n) < n then 1 else 0))%2 = 0 then (1 : ℤ) else -1
  ∃ X Y : ℕ → ℕ,
    (∀ j : ℕ, j ≤ 1394 → (14809 : ℤ) + ∑ m ∈ Ioc 82510977 (X j), f m = (Y j : ℤ)) ∧
    (X 1394 = 99999937 ∧ Y 1394 = 19093) ∧
    (decide (X 0 = 82510977 ∧ X 1394 = 99999937) &&
      (List.range 1394).all (fun i =>
        let l := X i
        let r := X (i+1)
        let u := Y i
        let v := Y (i+1)
        decide (l%64 = 1 ∧ 82510977 ≤ l ∧ l ≤ r ∧ r ≤ 99999937 ∧
          (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
           (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l))))) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  let wt := fun p : ℕ => if p = 2 then 1 else 2*((p.log2+1)/2)+1
  let W := fun n : ℕ => ∑ p ∈ Nat.primesLE 10000, ∑ j ∈ range 26,
    if p^(j+1) ∣ n then wt p else 0
  let f := fun n : ℕ =>
    if (n + (W n + if 2^(W n) < n then 1 else 0))%2 = 0 then (1 : ℤ) else -1
  have g1 := glue f (T := 4556) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
  have g2 := glue f (T := 6263) (by norm_num) (by norm_num) (by norm_num) (by norm_num) g1 h3
  exact glue f (T := 7657) (by norm_num) (by norm_num) (by norm_num) (by norm_num) g2 h4

end OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1_H4_R1

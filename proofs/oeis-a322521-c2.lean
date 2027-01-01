import OMAStatements.S_oeis_a322521_c2

open OMA.S_oeis_a322521_c2

namespace Coding

def push (n r : ℕ) :=
  if 4 < collatz n ∧ (collatz n + 2) % 6 = 0 then 2*r + n%2 + 1 else r+1

inductive Run : ℕ → ℕ → ℕ → Prop
  | root (r) : Run 1 r r
  | step {n r k} : 1 < n → Run (collatz n) (push n r) k → Run n r k

lemma unique {n r k j} (h : Run n r k) (g : Run n r j) : k = j := by
  induction h generalizing j with
  | root => cases g with
    | root => rfl
    | step h => omega
  | step h _ ih => cases g with
    | root => omega
    | step _ t => exact ih t

lemma back {n r k} (h : Run n r k) :
    enc 1 k = enc n r ∧ ∃ m : ℕ, collatz^[m] n = 1 := by
  induction h with
  | root => exact ⟨rfl, 0, rfl⟩
  | @step n r k hn _ ih =>
    obtain ⟨e, m, hm⟩ := ih
    refine ⟨e.trans ?_, m+1, by rw [Function.iterate_succ_apply, hm]⟩
    unfold push collatz
    split
    · split
      · rw [enc]
        split
        · split
          · congr 1 <;> omega
          · omega
        · omega
      · rw [enc]
        split
        · omega
        · congr 1; omega
    · split
      · rw [enc]
        split
        · split
          · omega
          · congr 1 <;> omega
        · omega
      · omega


lemma forward {v r k} (hv : 0 < v) (h : Run v r k) :
    0 < enc v r ∧ Run (enc v r) 0 k := by
  induction r using Nat.strong_induction_on generalizing v with
  | h r ih =>
    cases r with
    | zero => rw [enc]; exact ⟨hv,h⟩
    | succ r =>
      rw [enc]
      split
      · split
        · apply ih _ (by omega) (by omega)
          apply Run.step (by omega)
          have e : collatz (2*v) = v := by unfold collatz; split <;> omega
          unfold push
          rw [e, if_pos (by assumption)]
          convert h using 1; omega
        · apply ih _ (by omega) (by omega)
          apply Run.step (by omega)
          have e : collatz ((v-1)/3) = v := by unfold collatz; split <;> omega
          unfold push
          rw [e, if_pos (by assumption)]
          convert h using 1; omega
      · apply ih _ (by omega) (by omega)
        apply Run.step (by omega)
        have e : collatz (2*v) = v := by unfold collatz; split <;> omega
        unfold push
        rw [e, if_neg (by assumption)]
        exact h

lemma total {n m : ℕ} (hn : 1 ≤ n) (hm : collatz^[m] n = 1) (r : ℕ) :
    ∃ k, Run n r k := by
  induction m generalizing n r with
  | zero =>
    change n = 1 at hm
    subst n
    exact ⟨_, .root r⟩
  | succ m ih =>
    by_cases e : n = 1
    · subst n
      exact ⟨_, .root r⟩
    rw [Function.iterate_succ_apply] at hm
    obtain ⟨k,h⟩ := ih (n := collatz n) (by unfold collatz; split <;> omega) hm (push n r)
    exact ⟨k, .step (by omega) h⟩

end Coding

open Coding

theorem OMA.solution : type_of% @OMA.S_oeis_a322521_c2.main := by
  classical
  constructor
  · intro hc
    constructor
    · intro n hn
      obtain ⟨m,hm⟩ := hc n hn
      obtain ⟨k,hk⟩ := total hn hm 0
      have ex : ∃ i, A319303 i = n := ⟨k, (back hk).1.trans (by rw [enc])⟩
      unfold a
      rw [dif_pos ex]
      omega
    · intro k
      obtain ⟨hp,h⟩ := forward (by decide) (.root k)
      refine ⟨A319303 k,hp,?_⟩
      have ex : ∃ i, A319303 i = A319303 k := ⟨k,rfl⟩
      have g : Run (A319303 (Nat.find ex)) 0 (Nat.find ex) :=
        (forward (by decide) (.root _)).2
      rw [Nat.find_spec ex] at g
      unfold a
      rw [dif_pos ex, unique g h]
  · rintro ⟨ha,_⟩ n hn
    specialize ha n hn
    unfold a at ha
    split at ha
    · rename_i ex
      obtain ⟨k,rfl⟩ := ex
      exact (back (forward (by decide) (.root k)).2).2
    · contradiction

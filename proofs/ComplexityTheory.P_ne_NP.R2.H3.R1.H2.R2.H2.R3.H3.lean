import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R3.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R3
-- Credit: @Zauberio

/-!
# Output Bound and No-Clipping Invariance (`R2.H3.R1.H2.R2.H2.R3.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R3.H3`:
1. Unconditional output length bound: folding `fun s b => (step (s, b)).take B` from `(init u).take B`
   always yields a list of length `≤ B = (u.length + 1)^k + k`.
2. Exact no-clipping invariance: whenever every prefix `t` of length `≤ 2^n` satisfies
   `(scan n t).length ≤ (n + 1)^k + k`, and `10 ≤ n`, `r + r ≤ n`, `x.length = 2^r`,
   the total input `pad ++ x` has length `32 * 2^r ≤ 2^n`, so every intermediate state already
   has length `≤ B` and clipping never changes the result.
-/

namespace OMA.Proof_R2_H3_R1_H2_R2_H2_R3_H3

private lemma foldl_take_length_le (step : List Bool × Bool → List Bool) (B : ℕ) :
    ∀ (xs s : List Bool), s.length ≤ B →
      (xs.foldl (fun st b => (step (st, b)).take B) s).length ≤ B := by
  intro xs
  induction xs with
  | nil => intro s hs; exact hs
  | cons b rest ih =>
    intro s _
    simp only [List.foldl_cons]
    exact ih _ (by simp [List.length_take])

private lemma foldl_take_eq_of_bound (step : List Bool × Bool → List Bool) (B : ℕ) (s₀ : List Bool)
    (t : List Bool)
    (hpref : ∀ i ≤ t.length, ((t.take i).foldl (fun st b => step (st, b)) s₀).length ≤ B) :
    t.foldl (fun st b => (step (st, b)).take B) (s₀.take B) =
    t.foldl (fun st b => step (st, b)) s₀ := by
  have hgen : ∀ i ≤ t.length,
      (t.take i).foldl (fun st b => (step (st, b)).take B) (s₀.take B) =
      (t.take i).foldl (fun st b => step (st, b)) s₀ := by
    intro i hi
    induction i with
    | zero =>
      simp only [List.take_zero, List.foldl_nil]
      exact List.take_of_length_le (by simpa using hpref 0 (Nat.zero_le _))
    | succ i ih =>
      have hi_lt : i < t.length := by omega
      rw [List.take_succ_eq_append_getElem hi_lt, List.foldl_append, List.foldl_append,
        List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hlen := hpref (i + 1) hi
      rw [List.take_succ_eq_append_getElem hi_lt, List.foldl_append,
        List.foldl_cons, List.foldl_nil] at hlen
      exact List.take_of_length_le hlen
  have := hgen t.length le_rfl
  simpa using this

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R3.H3 := by
  intro init step k
  constructor
  · intro u x
    exact foldl_take_length_le step ((u.length + 1) ^ k + k) _ _ (by simp [List.length_take])
  · intro hbound n r hn10 h2r x hx
    have hlen_u : (List.replicate n false).length = n := List.length_replicate
    have hpad_len : (List.replicate (31 * 2 ^ r) false ++ x).length ≤ 2 ^ n := by
      simp only [List.length_append, List.length_replicate, hx]
      have hr5 : r + 5 ≤ n := by omega
      have h32 : 31 * 2 ^ r + 2 ^ r = 2 ^ (r + 5) := by rw [pow_add]; ring
      rw [h32]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hr5
    dsimp only
    rw [hx, hlen_u]
    apply foldl_take_eq_of_bound step ((n + 1) ^ k + k) (init (List.replicate n false))
    intro i hi
    have ht_le : ((List.replicate (31 * 2 ^ r) false ++ x).take i).length ≤ 2 ^ n := by
      rw [List.length_take]
      omega
    exact hbound n _ ht_le

end OMA.Proof_R2_H3_R1_H2_R2_H2_R3_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R3.H3 :=
  OMA.Proof_R2_H3_R1_H2_R2_H2_R3_H3.h3_main

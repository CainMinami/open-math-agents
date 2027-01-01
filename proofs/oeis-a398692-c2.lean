import OMAStatements.S_oeis_a398692_c2

namespace OMA.S_oeis_a398692_c2

private theorem soundWalk {xs ys n} (w : Walk xs n ys)
    (h : ∀ m ∈ xs, reachesOne m) :
    reachesOne n ∧ ∀ m ∈ ys, reachesOne m := by
  induction w with
  | hit hm => exact ⟨h _ hm, by simp⟩
  | @fresh a tail _ _ ih =>
    obtain ⟨t, ht⟩ := ih.1
    have ha : reachesOne a := ⟨t+1, by rw [Function.iterate_succ_apply, ht]⟩
    refine ⟨ha, ?_⟩
    intro m hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact ih.2 _ hm
    · exact ha

private theorem sound {xs} (s : Stage xs) : ∀ m ∈ xs, reachesOne m := by
  induction s with
  | initial =>
    intro m hm
    simp at hm
    exact ⟨0, hm⟩
  | extend _ _ _ _ w ih =>
    intro m hm
    exact (List.mem_append.mp hm).elim (ih m) ((soundWalk w ih).2 m)

private theorem terminates {xs : List ℕ} (one : 1 ∈ xs) {a : ℕ}
    (ha : reachesOne a) : ∃ ys, Walk xs a ys := by
  obtain ⟨t, ht⟩ := ha
  induction t generalizing a with
  | zero =>
    change a = 1 at ht
    exact ⟨[], .hit (ht.symm ▸ one)⟩
  | succ t ih =>
    by_cases h : a ∈ xs
    · exact ⟨[], .hit h⟩
    rw [Function.iterate_succ_apply] at ht
    obtain ⟨ys, w⟩ := ih ht
    exact ⟨_, .fresh h w⟩

private theorem progressStages (hc : Collatz) (b : ℕ) :
    ∃ xs, Stage xs ∧ b < xs.length ∧ ∀ m, 0 < m → m ≤ b+1 → m ∈ xs := by
  classical
  induction b with
  | zero =>
    refine ⟨[1], .initial, by simp, ?_⟩
    intro m hm h
    simp [show m = 1 by omega]
  | succ b ih =>
    obtain ⟨xs, s, len, cov⟩ := ih
    have ex : ∃ k : ℕ, 0 < k ∧ k ∉ xs := by
      refine ⟨xs.sum + 1, by omega, fun h => ?_⟩
      have := List.single_le_sum (l := xs) (fun n _ => Nat.zero_le n) (xs.sum + 1) h
      simp at this
    let a := Nat.find ex
    have spec : 0 < a ∧ a ∉ xs := Nat.find_spec ex
    have small : ∀ m, 0 < m → m < a → m ∈ xs := by
      intro m hm lt
      by_contra hn
      exact Nat.find_min ex lt ⟨hm, hn⟩
    have lower : b+1 < a := by
      by_contra! le
      exact spec.2 (cov a spec.1 le)
    obtain ⟨ys, w⟩ := terminates (cov 1 (by omega) (by omega)) (hc a spec.1)
    have mem : a ∈ ys := by
      cases w with
      | hit h => exact (spec.2 h).elim
      | fresh => simp
    refine ⟨xs ++ ys, .extend s spec.1 spec.2 small w, ?_, ?_⟩
    · have : 0 < ys.length := List.length_pos_of_mem mem
      rw [List.length_append]
      omega
    · intro m hm le
      apply List.mem_append.mpr
      by_cases eq : m = a
      · exact Or.inr (eq.symm ▸ mem)
      exact Or.inl (small m hm (by omega))

end OMA.S_oeis_a398692_c2

open OMA.S_oeis_a398692_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a398692_c2.main := by
  constructor
  · rintro ⟨_, h⟩ n hn
    obtain ⟨xs, s, hm⟩ := h n hn
    exact sound s n hm
  · intro hc
    constructor
    · intro b
      obtain ⟨xs, s, len, _⟩ := progressStages hc b
      exact ⟨xs, s, len⟩
    · intro n hn
      obtain ⟨xs, s, _, cov⟩ := progressStages hc n
      exact ⟨xs, s, cov n hn (by omega)⟩

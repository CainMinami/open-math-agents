import OMAStatements.S_mo_467481_c2
import Mathlib

namespace W0_467481

open OMA.S_mo_467481_c2

/-- The three cut edges `(0, n/3)`, `(n/3, 2n/3)`, `(0, 2n/3)`. -/
def S3 (n : ℕ) (hn : 3 ≤ n) : Finset (Fin n × Fin n) :=
  {(⟨0, by omega⟩, ⟨n / 3, by omega⟩), (⟨n / 3, by omega⟩, ⟨2 * n / 3, by omega⟩),
    (⟨0, by omega⟩, ⟨2 * n / 3, by omega⟩)}

/-- Arc of a vertex: `3` for the cut vertices `0, b, c`, otherwise which of the three open arcs. -/
def region (b c : ℕ) (v : ℕ) : ℕ :=
  if v = 0 ∨ v = b ∨ v = c then 3 else if v < b then 0 else if v < c then 1 else 2

lemma adj_region {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) (h : (rest (S3 n hn)).Adj u v) :
    region (n / 3) (2 * n / 3) u.val = region (n / 3) (2 * n / 3) v.val ∧
      region (n / 3) (2 * n / 3) u.val ≠ 3 := by
  change u ≠ v ∧ ∀ f ∈ S3 n hn, ¬ meets (min u v, max u v) f at h
  obtain ⟨hne, hS⟩ := h
  have h1 := hS _ (Finset.mem_insert_self _ _)
  have h2 := hS _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h3 := hS _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
  unfold region
  rcases le_total u v with huv | huv
  · rw [min_eq_left huv, max_eq_right huv] at h1 h2 h3
    have := Fin.le_iff_val_le_val.mp huv
    simp only [meets, Fin.ext_iff, Fin.lt_def, not_or, not_and] at h1 h2 h3
    split_ifs <;> omega
  · rw [min_eq_right huv, max_eq_left huv] at h1 h2 h3
    have := Fin.le_iff_val_le_val.mp huv
    simp only [meets, Fin.ext_iff, Fin.lt_def, not_or, not_and] at h1 h2 h3
    split_ifs <;> omega

lemma card_arc {n : ℕ} (T : Finset (Fin n)) (lo hi : ℕ) (hT : ∀ v ∈ T, lo < v.val ∧ v.val < hi) :
    T.card ≤ hi - lo - 1 := by
  have : T.card ≤ (Finset.Ioo lo hi).card := by
    apply Finset.card_le_card_of_injOn (fun v => v.val)
    · intro v hv
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      exact hT v hv
    · intro a _ b _ h
      exact Fin.ext h
  rw [Nat.card_Ioo] at this
  omega

end W0_467481

open W0_467481 OMA.S_mo_467481_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_467481_c2.main := by
  intro n hn
  refine ⟨S3 n hn, Finset.card_le_three, ?_, ?_⟩
  · intro f hf
    simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> simp only [Fin.mk_lt_mk] <;> omega
  · intro u
    classical
    unfold compSize
    set R := region (n / 3) (2 * n / 3) with hR
    -- every vertex reachable from `u` is `u` or lies in the same open arc
    have hreach : ∀ v, (rest (S3 n hn)).Reachable u v → v = u ∨ (R v.val = R u.val ∧ R u.val ≠ 3) := by
      intro v hv
      rw [SimpleGraph.reachable_iff_reflTransGen] at hv
      induction hv with
      | refl => exact Or.inl rfl
      | tail _ hadj ih =>
        have ha := adj_region hn _ _ hadj
        rcases ih with rfl | ⟨h1, h2⟩
        · exact Or.inr ⟨ha.1.symm, ha.2⟩
        · exact Or.inr ⟨ha.1.symm.trans h1, h2⟩
    by_cases h3 : R u.val = 3
    · have : (Finset.univ.filter (fun v => (rest (S3 n hn)).Reachable u v)) ⊆ {u} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hreach v hv with rfl | ⟨_, h⟩
        · exact Finset.mem_singleton_self _
        · exact absurd h3 h
      have := Finset.card_le_card this
      rw [Finset.card_singleton] at this
      convert (show 3 * 1 ≤ 2 * n by omega) using 2
      exact le_antisymm (by convert this) (Finset.card_pos.mpr ⟨u, by simp⟩)
    · have key : ∀ lo hi : ℕ, (∀ w : Fin n, R w.val = R u.val → lo < w.val ∧ w.val < hi) →
          3 * (hi - lo - 1) ≤ 2 * n →
          3 * (Finset.univ.filter (fun v => (rest (S3 n hn)).Reachable u v)).card ≤ 2 * n := by
        intro lo hi hw hb
        have := card_arc (Finset.univ.filter (fun v => (rest (S3 n hn)).Reachable u v)) lo hi (fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rcases hreach v hv with rfl | ⟨h, _⟩
          · exact hw _ rfl
          · exact hw v h)
        omega
      have hu := u.isLt
      simp only [hR, region] at h3 key
      split_ifs at h3 with ha hb hc
      · exact absurd rfl h3
      · refine key 0 (n / 3) (fun w hw => ?_) (by omega)
        rw [if_neg ha, if_pos hb] at hw
        split_ifs at hw <;> omega
      · refine key (n / 3) (2 * n / 3) (fun w hw => ?_) (by omega)
        rw [if_neg ha, if_neg hb, if_pos hc] at hw
        split_ifs at hw <;> omega
      · refine key (2 * n / 3) n (fun w hw => ?_) (by omega)
        have hwl := w.isLt
        rw [if_neg ha, if_neg hb, if_neg hc] at hw
        split_ifs at hw <;> omega

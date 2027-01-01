import OMAStatements.S_mse_2271294_c2

open OMA.S_mse_2271294_c2

private theorem shift (a b : ℝ) (t : WithTop ℝ) :
    ↑a + t ≤ (↑b : WithTop ℝ) ↔ t ≤ ↑(b - a) := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe r => rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]; constructor <;> intro h <;> linarith

private theorem spec {V : Type} [DecidableEq V] (D : Option V → Option V → ℝ)
    (P : V → V → Prop) [DecidableRel P] (hp : ∀ v, ¬ P v v)
    (k : ℕ) (S : Finset V) (hk : S.card = k) (x : Option V) (B : ℝ) :
    dp D P k x S ≤ ↑B ↔ ∃ xs, feasible P S xs ∧ cost D x xs ≤ B := by
  induction k generalizing S x B with
  | zero =>
    have hs := Finset.card_eq_zero.mp hk
    subst S
    simp [dp, feasible, cost]
  | succ k ih =>
    rw [dp, Finset.inf_le_iff (WithTop.coe_lt_top B)]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hy
      have he : (S.erase y).card = k := by rw [Finset.card_erase_of_mem hm, hk]; omega
      rw [shift, ih _ he] at h
      obtain ⟨ys, ⟨hn, hs, hw⟩, hc⟩ := h
      refine ⟨y :: ys, ⟨List.nodup_cons.mpr ⟨?_, hn⟩, ?_, List.pairwise_cons.mpr ⟨?_, hw⟩⟩, ?_⟩
      · intro hmem
        have hh := List.mem_toFinset.mpr hmem
        rw [hs] at hh
        exact Finset.notMem_erase y S hh
      · rw [List.toFinset_cons, hs, Finset.insert_erase hm]
      · intro z hz
        have hz' := List.mem_toFinset.mpr hz
        rw [hs] at hz'
        exact ha z (Finset.mem_of_mem_erase hz')
      · rw [cost]; linarith
    · rintro ⟨xs, ⟨hn, hs, hw⟩, hc⟩
      cases xs with
      | nil => simp [← hs] at hk
      | cons y ys =>
        obtain ⟨hy, hn'⟩ := List.nodup_cons.mp hn
        obtain ⟨ha, hw'⟩ := List.pairwise_cons.mp hw
        rw [List.toFinset_cons] at hs
        have hm : y ∈ S := by simp [← hs]
        have he : (S.erase y).card = k := by rw [Finset.card_erase_of_mem hm, hk]; omega
        refine ⟨y, Finset.mem_filter.mpr ⟨hm, ?_⟩, ?_⟩
        · intro z hz
          rw [← hs, Finset.mem_insert, List.mem_toFinset] at hz
          rcases hz with rfl | hz
          · exact hp _
          · exact ha z hz
        · rw [shift, ih _ he]
          refine ⟨ys, ⟨hn', ?_, hw'⟩, ?_⟩
          · rw [← hs, Finset.erase_insert (by simpa using hy)]
          · rw [cost] at hc
            linarith

theorem OMA.solution : type_of% @OMA.S_mse_2271294_c2.main := by
  intro V inst D P dec hp S B
  exact spec D P hp S.card S rfl none B

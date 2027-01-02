import OMAStatements.S_mo_153154_c2

namespace OMA.S_mo_153154_c2

open Finset

variable {V : Type} {G : SimpleGraph V} {S T : Finset V} {C : ℝ}

private lemma crossing_add_compl (G : SimpleGraph V) (hd : Disjoint S T) :
    crossing G S T + crossing Gᶜ S T = (S.card : ℝ) * T.card := by
  classical
  have he : crossing Gᶜ S T =
      (((S ×ˢ T).filter fun p => ¬G.Adj p.1 p.2).card : ℝ) := by
    unfold crossing
    apply congrArg (fun U : Finset (V × V) => (U.card : ℝ))
    ext p
    simp only [mem_filter]
    by_cases hp : p ∈ S ×ˢ T
    · rw [and_iff_right hp, and_iff_right hp]
      obtain ⟨hs, ht⟩ := mem_product.mp hp
      have hne : p.1 ≠ p.2 := fun h => disjoint_left.mp hd (h ▸ hs : p.2 ∈ S) ht
      rw [SimpleGraph.compl_adj, and_iff_right hne]
    · simp [hp]
  rw [he, crossing, ← Nat.cast_add, card_filter_add_card_filter_not, card_product, Nat.cast_mul]

private lemma scale (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (C : ℝ) :
    C * Real.sqrt ((a : ℝ) * b * max (a : ℝ) (b : ℝ)) =
      C / Real.sqrt (min a b : ℕ) * ((a : ℝ) * b) := by
  have hm : 0 < (↑(min a b) : ℝ) := by exact_mod_cast lt_min ha hb
  have hr := Real.sqrt_pos.2 hm
  have he : max (a : ℝ) (b : ℝ) * ↑(min a b) = (a : ℝ) * b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right (Nat.cast_le.mpr h), mul_comm]
    · rw [min_eq_right h, max_eq_left (Nat.cast_le.mpr h)]
  apply (mul_right_cancel₀ hr.ne')
  rw [mul_assoc C, ← Real.sqrt_mul (by positivity), mul_assoc _ (max _ _), he,
    Real.sqrt_mul_self (by positivity)]
  field_simp

private lemma density_iff (hd : Disjoint S T) (r : ℝ) :
    |crossing G S T - (S.card : ℝ) * T.card / 2| ≤ r * ((S.card : ℝ) * T.card) ↔
      (1 / 2 - r) * ((S.card : ℝ) * T.card) ≤ crossing G S T ∧
      (1 / 2 - r) * ((S.card : ℝ) * T.card) ≤ crossing Gᶜ S T := by
  rw [abs_le]
  have he := crossing_add_compl G hd
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

private lemma characterization (G : SimpleGraph V) (hc : 0 < C) :
    mixing G C ↔ ∀ k : ℕ, 0 < k →
      biDense G k (1 / 2 - C / Real.sqrt k) ∧
      biDense Gᶜ k (1 / 2 - C / Real.sqrt k) := by
  constructor
  · intro h k hk
    have both (S T : Finset V) (hd : Disjoint S T) (hs : k ≤ S.card) (ht : k ≤ T.card) :
        |crossing G S T - (S.card : ℝ) * T.card / 2| ≤
          C / Real.sqrt k * ((S.card : ℝ) * T.card) := by
      apply (h S T hd).trans
      rw [scale _ _ (hk.trans_le hs) (hk.trans_le ht)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_left hc.le (by positivity)
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr (le_min hs ht)))
    exact ⟨fun S T hd hs ht => ((density_iff hd _).mp (both S T hd hs ht)).1,
      fun S T hd hs ht => ((density_iff hd _).mp (both S T hd hs ht)).2⟩
  · intro h S T hd
    by_cases hs : S = ∅
    · simp [hs, crossing]
    by_cases ht : T = ∅
    · simp [ht, crossing]
    have ha := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
    have hb := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
    rw [scale _ _ ha hb, density_iff hd]
    obtain ⟨hg, hg'⟩ := h _ (lt_min ha hb)
    exact ⟨hg S T hd (min_le_left _ _) (min_le_right _ _),
      hg' S T hd (min_le_left _ _) (min_le_right _ _)⟩

private lemma has_edge {k : ℕ} {ρ : ℝ} (hk : 0 < k) (hr : 0 < ρ)
    (h : biDense G k ρ) (hd : Disjoint S T) (hs : k ≤ S.card) (ht : k ≤ T.card) :
    ∃ x ∈ S, ∃ y ∈ T, G.Adj x y := by
  classical
  have ha := hk.trans_le hs
  have hb := hk.trans_le ht
  have hp : 0 < crossing G S T := lt_of_lt_of_le (by positivity) (h S T hd hs ht)
  unfold crossing at hp
  obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨hmem, hadj⟩ := mem_filter.mp hxy
  exact ⟨x, (mem_product.mp hmem).1, y, (mem_product.mp hmem).2, hadj⟩

/-- 固定 2k 个顶点，按其余顶点在其中的邻居集合分类。 -/
private lemma order_bound [Fintype V] {k : ℕ} {ρ : ℝ} (hk : 0 < k) (hr : 0 < ρ)
    (h : biDense G k ρ) (hc : biDense Gᶜ k ρ) :
    Fintype.card V ≤ 2 * k + 2 ^ (2 * k) * (k - 1) := by
  classical
  by_contra! hn
  obtain ⟨A, _, ha⟩ := exists_subset_card_eq
    (show 2 * k ≤ (univ : Finset V).card by rw [card_univ]; omega)
  let f : V → Finset V := fun x => A.filter (G.Adj x)
  have hf : ∀ x ∈ univ \ A, f x ∈ A.powerset :=
    fun x _ => mem_powerset.mpr (filter_subset _ _)
  have hsize : A.powerset.card * (k - 1) < (univ \ A).card := by
    rw [card_powerset, card_sdiff_of_subset (subset_univ A), card_univ, ha]
    omega
  obtain ⟨B, hB, hlarge⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hsize
  have hba := mem_powerset.mp hB
  let X := (univ \ A).filter fun x => f x = B
  have hx : k ≤ X.card := by change k ≤ ((univ \ A).filter fun x => f x = B).card; omega
  have hd : Disjoint X A :=
    disjoint_left.mpr fun _ hmem => (mem_sdiff.mp (mem_filter.mp hmem).1).2
  have pattern (x : V) (hmem : x ∈ X) : f x = B := (mem_filter.mp hmem).2
  by_cases hb : k ≤ B.card
  · obtain ⟨x, hxx, y, hy, he⟩ := has_edge hk hr hc (hd.mono_right hba) hx hb
    rw [← pattern x hxx] at hy
    exact (G.compl_adj x y |>.mp he).2 (mem_filter.mp hy).2
  · have hab : k ≤ (A \ B).card := by rw [card_sdiff_of_subset hba, ha]; omega
    obtain ⟨x, hxx, y, hy, he⟩ :=
      has_edge hk hr h (hd.mono_right sdiff_subset) hx hab
    obtain ⟨hya, hyb⟩ := mem_sdiff.mp hy
    apply hyb
    rw [← pattern x hxx]
    exact mem_filter.mpr ⟨hya, he⟩

end OMA.S_mo_153154_c2

open OMA.S_mo_153154_c2

theorem OMA.solution : type_of% @OMA.S_mo_153154_c2.main := by
  intro C hC V inst G
  refine ⟨characterization G hC, ?_⟩
  intro hm k hk
  have hk' : 0 < k := by
    exact_mod_cast (show (0 : ℝ) < k from lt_trans (by positivity) hk)
  have hs : 2 * C < Real.sqrt k := (Real.lt_sqrt (by positivity)).mpr (by linarith)
  have hr : 0 < 1 / 2 - C / Real.sqrt k := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ (by positivity : 0 < Real.sqrt k)).mpr (by linarith)
  obtain ⟨h, hc⟩ := (characterization G hC).mp hm k hk'
  exact order_bound hk' hr h hc

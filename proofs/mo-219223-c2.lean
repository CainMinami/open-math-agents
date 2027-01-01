import OMAStatements.S_mo_219223_c2
import Mathlib

namespace ConfScale
open OMA.S_mo_219223_c2

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

def pairs (k : ℕ) : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≠ p.2

noncomputable def m (hk : (pairs k).Nonempty) (x : Fin k → E) : ℝ :=
  (pairs k).inf' hk fun p => dist (x p.1) (x p.2)

lemma lt_m (hk : (pairs k).Nonempty) (x : Fin k → E) (c : ℝ) :
    c < m hk x ↔ ∀ i j, i ≠ j → c < dist (x i) (x j) := by
  simp [m, Finset.lt_inf'_iff, pairs]

lemma m_cont (hk : (pairs k).Nonempty) : Continuous (m (E := E) hk) := by
  unfold m
  exact Continuous.finset_inf'_apply hk fun p _ => by fun_prop

lemma m_smul (hk : (pairs k).Nonempty) (x : Fin k → E) {a : ℝ} (ha : 0 < a) :
    m hk (a • x) = a * m hk x := by
  refine eq_of_forall_lt_iff fun c => ?_
  rw [lt_m, ← div_lt_iff₀' ha, lt_m]
  simp only [Pi.smul_apply, dist_smul₀, Real.norm_of_nonneg ha.le, div_lt_iff₀' ha]

lemma m_perm (hk : (pairs k).Nonempty) (x y : Fin k → E) (σ : Equiv.Perm (Fin k))
    (h : ∀ i, y i = x (σ i)) : m hk y = m hk x := by
  refine eq_of_forall_lt_iff fun c => ?_
  rw [lt_m, lt_m]
  constructor
  · intro H i j hij
    have := H (σ.symm i) (σ.symm j) (by simpa using hij)
    simpa [h] using this
  · intro H i j hij
    rw [h, h]; exact H _ _ (by simpa using hij)

noncomputable def homeo (hk : (pairs k).Nonempty) {ε : ℝ} (hε : 0 ≤ ε) : F E k ε ≃ₜ F E k 0 where
  toFun x := ⟨((m hk x.1 - ε) / m hk x.1) • x.1, by
    have h : ε < m hk x.1 := (lt_m hk _ _).2 x.2
    have h0 : 0 < m hk x.1 := by linarith
    have h1 : 0 < (m hk x.1 - ε) / m hk x.1 := div_pos (by linarith) h0
    exact (lt_m hk _ _).1 (by rw [m_smul hk _ h1]; positivity)⟩
  invFun y := ⟨((m hk y.1 + ε) / m hk y.1) • y.1, by
    have h0 : 0 < m hk y.1 := (lt_m hk _ _).2 y.2
    have h1 : 0 < (m hk y.1 + ε) / m hk y.1 := div_pos (by linarith) h0
    refine (lt_m hk _ _).1 ?_
    rw [m_smul hk _ h1, div_mul_cancel₀ _ h0.ne']; linarith⟩
  left_inv x := by
    have h : ε < m hk x.1 := (lt_m hk _ _).2 x.2
    have h0 : 0 < m hk x.1 := by linarith
    have h1 : 0 < (m hk x.1 - ε) / m hk x.1 := div_pos (by linarith) h0
    have h2 : m hk x.1 - ε ≠ 0 := by linarith
    apply Subtype.ext
    simp only [m_smul hk _ h1, div_mul_cancel₀ _ h0.ne', smul_smul, sub_add_cancel]
    rw [div_mul_div_cancel₀ h2, div_self h0.ne', one_smul]
  right_inv y := by
    have h0 : 0 < m hk y.1 := (lt_m hk _ _).2 y.2
    have h1 : 0 < (m hk y.1 + ε) / m hk y.1 := div_pos (by linarith) h0
    have h2 : m hk y.1 + ε ≠ 0 := by linarith
    apply Subtype.ext
    simp only [m_smul hk _ h1, div_mul_cancel₀ _ h0.ne', smul_smul, add_sub_cancel_right]
    rw [div_mul_div_cancel₀ h2, div_self h0.ne', one_smul]
  continuous_toFun := by
    have hc : Continuous fun x : F E k ε => m hk x.1 := (m_cont hk).comp continuous_subtype_val
    refine Continuous.subtype_mk (((hc.sub continuous_const).div hc fun x => ?_).smul
      continuous_subtype_val) _
    have h : ε < m hk x.1 := (lt_m hk _ _).2 x.2
    linarith
  continuous_invFun := by
    have hc : Continuous fun x : F E k 0 => m hk x.1 := (m_cont hk).comp continuous_subtype_val
    refine Continuous.subtype_mk (((hc.add continuous_const).div hc fun x => ?_).smul
      continuous_subtype_val) _
    exact ((lt_m hk _ _).2 x.2).ne'

lemma ordered {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ h : F E k ε ≃ₜ F E k 0, ∀ (x y : F E k ε) (σ : Equiv.Perm (Fin k)),
        (∀ i, y.1 i = x.1 (σ i)) → ∀ i, (h y).1 i = (h x).1 (σ i) := by
  by_cases hk : (pairs k).Nonempty
  · refine ⟨homeo hk hε, fun x y σ h i => ?_⟩
    show ((m hk y.1 - ε) / m hk y.1) • y.1 i = ((m hk x.1 - ε) / m hk x.1) • x.1 (σ i)
    rw [h i, m_perm hk x.1 y.1 σ h]
  · have hs : ∀ i j : Fin k, i = j := by
      intro i j
      by_contra hij
      exact hk ⟨(i, j), by simp [pairs, hij]⟩
    have he : F E k ε = F E k 0 := by
      ext x; constructor <;> intro _ i j hij <;> exact absurd (hs i j) hij
    exact ⟨Homeomorph.setCongr he, fun x y σ h i => h i⟩

lemma unordered {ε : ℝ} (hε : 0 ≤ ε) : Nonempty (B E k ε ≃ₜ B E k 0) := by
  obtain ⟨h, hh⟩ := ordered (E := E) (k := k) hε
  have key : ∀ x y : F E k ε, (permSetoid E k ε).r x y ↔ (permSetoid E k 0).r (h x) (h y) := by
    intro x y
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, hh x y σ hσ⟩
    · rintro ⟨σ, hσ⟩
      have hz : (fun i => x.1 (σ i)) ∈ F E k ε := fun i j hij => x.2 _ _ (by simpa using hij)
      have h1 := hh x ⟨_, hz⟩ σ fun _ => rfl
      have h2 : h y = h ⟨_, hz⟩ := Subtype.ext (funext fun i => by rw [hσ, h1])
      have h3 := h.injective h2
      exact ⟨σ, fun i => by rw [h3]⟩
  exact ⟨{ toEquiv := Quotient.congr h.toEquiv key
           continuous_toFun := Continuous.quotient_map' h.continuous fun x y hxy => (key x y).1 hxy
           continuous_invFun := Continuous.quotient_map' h.symm.continuous fun x y hxy =>
             (key _ _).2 (by simpa using hxy) }⟩

end

lemma compact_part (M : Type) [MetricSpace M] [CompactSpace M] [Infinite M] (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k, K ≤ k →
      IsEmpty (B M k ε) ∧ Nonempty (B M k 0) ∧ IsEmpty (B M k ε ≃ₜ B M k 0) := by
  obtain ⟨t, -, ht, hcov⟩ := Metric.totallyBounded_iff.1 (isCompact_univ (X := M)).totallyBounded
    |> fun h => (h (ε / 2) (half_pos hε)) |> fun ⟨t, a, b⟩ => (⟨t, trivial, a, b⟩ :
      ∃ t : Set M, True ∧ t.Finite ∧ Set.univ ⊆ ⋃ y ∈ t, Metric.ball y (ε / 2))
  refine ⟨ht.toFinset.card + 1, fun k hk => ?_⟩
  have hE : IsEmpty (B M k ε) := by
    refine ⟨fun q => ?_⟩
    obtain ⟨x, -⟩ := Quotient.exists_rep q
    have hc : ∀ i, ∃ y ∈ t, dist (x.1 i) y < ε / 2 := fun i => by
      simpa using hcov (Set.mem_univ (x.1 i))
    choose c hct hcd using hc
    obtain ⟨i, -, j, -, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset (Fin k))) (t := ht.toFinset) (f := c)
      (by simpa using hk) (by intro i _; simpa using hct i)
    have h1 := x.2 i j hij
    have h2 := dist_triangle_right (x.1 i) (x.1 j) (c i)
    have h3 := hcd i
    have h4 := hcd j
    rw [← he] at h4
    linarith
  have hN : Nonempty (B M k 0) :=
    ⟨Quotient.mk _ ⟨fun i => Infinite.natEmbedding M i, fun i j hij => dist_pos.2 fun h =>
      hij (Fin.ext ((Infinite.natEmbedding M).injective h))⟩⟩
  exact ⟨hE, hN, ⟨fun h => hE.false (h.symm hN.some)⟩⟩

end ConfScale

theorem OMA.solution : type_of% @OMA.S_mo_219223_c2.main :=
  ⟨fun _ _ _ _ _ hε => ⟨ConfScale.ordered hε, ConfScale.unordered hε⟩,
    fun M _ _ _ ε hε => ConfScale.compact_part M ε hε⟩

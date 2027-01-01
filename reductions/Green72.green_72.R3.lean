import FormalConjectures.GreensOpenProblems.«72»
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic

/-
Reduction Green72.green_72.R3 of Green's Open Problem 72 / No-three-in-line problem
Credit: @para1lel

Structural reduction of the no-three-in-line problem via 2-regularity, exact integer
determinant collinearity, and Koenig's 2-factorization of 2-regular bipartite graphs:

* Main bridge: eliminates NoKInLineFor, AllowedSetSize, sSup, real coordinates, and
  Collinear R, proving that any 2N-point allowed set in [N]^2 is a 2-regular bipartite
  graph on Fin N x Fin N avoiding the exact integer cross-product collinearity equation.
* H1 (classical, provable via Hall's marriage theorem): Every 2-regular bipartite graph
  on Fin N x Fin N decomposes as the disjoint union of the graphs of two pointwise-disjoint
  permutations pi1, pi2 : Equiv.Perm (Fin N).
* H2 (open core, exact equivalence, zero over-strengthening): For all sufficiently large N,
  no pair of pointwise-disjoint permutations pi1, pi2 : Equiv.Perm (Fin N) has combined
  graph avoiding integer cross-product collinearity on all triples of distinct points.
-/

namespace OMA.R_Green72_green_72_R3

open Green72 Filter

private lemma col_card_le_two {N : ℕ} {s : Finset (ℕ × ℕ)} (hs : AllowedSet 3 N s) (x : ℕ) :
    (s.filter (fun p => p.1 = x)).card ≤ 2 := by
  by_contra hlt
  have h3 : 3 ≤ (s.filter (fun p => p.1 = x)).card := by omega
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq h3
  refine hs.not_collinear (hts.trans (Finset.filter_subset _ _)) htc ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨((x : ℝ), 0), (0, 1), ?_⟩
  rintro r ⟨i, hi, rfl⟩
  exact ⟨(i.2 : ℝ), by simp [(Finset.mem_filter.mp (hts hi)).2]⟩

private lemma row_card_le_two {N : ℕ} {s : Finset (ℕ × ℕ)} (hs : AllowedSet 3 N s) (y : ℕ) :
    (s.filter (fun p => p.2 = y)).card ≤ 2 := by
  by_contra hlt
  have h3 : 3 ≤ (s.filter (fun p => p.2 = y)).card := by omega
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq h3
  refine hs.not_collinear (hts.trans (Finset.filter_subset _ _)) htc ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(0, (y : ℝ)), (1, 0), ?_⟩
  rintro r ⟨i, hi, rfl⟩
  exact ⟨(i.1 : ℝ), by simp [(Finset.mem_filter.mp (hts hi)).2]⟩

private lemma allowedSet_card_le_two_mul {N : ℕ} {s : Finset (ℕ × ℕ)} (hs : AllowedSet 3 N s) :
    s.card ≤ 2 * N := by
  calc
    s.card = ∑ x ∈ Finset.range N, (s.filter (fun p => p.1 = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_range.mpr (hs.is_bounded p hp).1)
    _ ≤ ∑ _x ∈ Finset.range N, 2 := Finset.sum_le_sum (fun x _ => col_card_le_two hs x)
    _ = 2 * N := by simp [mul_comm]

private lemma exists_allowedSet_of_noThreeInLine {N : ℕ} (h : NoKInLineFor 3 N) :
    ∃ s : Finset (ℕ × ℕ), AllowedSet 3 N s ∧ s.card = 2 * N := by
  have hmem : 2 * N ∈ {r | ∃ s, r = s.card ∧ AllowedSet 3 N s} := by
    have hne : ({r | ∃ s, r = s.card ∧ AllowedSet 3 N s} : Set ℕ).Nonempty := by
      refine ⟨0, ∅, rfl, ?_⟩
      exact ⟨fun _ h => by simp at h, fun t ht hcard => by
        have := Finset.subset_empty.mp ht
        simp [this] at hcard⟩
    have hbdd : BddAbove {r | ∃ s, r = s.card ∧ AllowedSet 3 N s} := by
      refine ⟨2 * N, ?_⟩
      rintro r ⟨s, rfl, hs⟩
      exact allowedSet_card_le_two_mul hs
    have hcs := Nat.sSup_mem hne hbdd
    have hval : sSup {r | ∃ s, r = s.card ∧ AllowedSet 3 N s} = 2 * N := by
      simpa [NoKInLineFor, AllowedSetSize] using h
    rwa [hval] at hcs
  rcases hmem with ⟨s, hcard, hs⟩
  exact ⟨s, hs, hcard.symm⟩

private lemma regular_two_of_card_two_mul {N : ℕ} {s : Finset (ℕ × ℕ)}
    (hs : AllowedSet 3 N s) (hcard : s.card = 2 * N) :
    (∀ x < N, (s.filter (fun p => p.1 = x)).card = 2) ∧
    (∀ y < N, (s.filter (fun p => p.2 = y)).card = 2) := by
  constructor
  · have hsum : ∑ x ∈ Finset.range N, (s.filter (fun p => p.1 = x)).card =
        ∑ _x ∈ Finset.range N, 2 := by
      rw [← Finset.card_eq_sum_card_fiberwise
        (fun p hp => Finset.mem_range.mpr (hs.is_bounded p hp).1), hcard]
      simp [mul_comm]
    have hall := (Finset.sum_eq_sum_iff_of_le (fun x _ => col_card_le_two hs x)).mp hsum
    intro x hx
    exact hall x (Finset.mem_range.mpr hx)
  · have hsum : ∑ y ∈ Finset.range N, (s.filter (fun p => p.2 = y)).card =
        ∑ _y ∈ Finset.range N, 2 := by
      rw [← Finset.card_eq_sum_card_fiberwise
        (fun p hp => Finset.mem_range.mpr (hs.is_bounded p hp).2), hcard]
      simp [mul_comm]
    have hall := (Finset.sum_eq_sum_iff_of_le (fun y _ => row_card_le_two hs y)).mp hsum
    intro y hy
    exact hall y (Finset.mem_range.mpr hy)

private lemma collinear_of_int_det {p q r : ℕ × ℕ} (hpq : p ≠ q)
    (hdet : ((q.1 : ℤ) - p.1) * ((r.2 : ℤ) - p.2) = ((r.1 : ℤ) - p.1) * ((q.2 : ℤ) - p.2)) :
    Collinear ℝ ({((p.1 : ℝ), (p.2 : ℝ)), ((q.1 : ℝ), (q.2 : ℝ)), ((r.1 : ℝ), (r.2 : ℝ))} : Set (ℝ × ℝ)) := by
  have hdetR : ((q.1 : ℝ) - p.1) * ((r.2 : ℝ) - p.2) = ((r.1 : ℝ) - p.1) * ((q.2 : ℝ) - p.2) := by
    exact_mod_cast hdet
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨((p.1 : ℝ), (p.2 : ℝ)), ((q.1 : ℝ) - p.1, (q.2 : ℝ) - p.2), ?_⟩
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · by_cases hx1 : (q.1 : ℝ) - p.1 ≠ 0
    · refine ⟨((r.1 : ℝ) - p.1) / ((q.1 : ℝ) - p.1), ?_⟩
      apply Prod.ext
      · simp only [Prod.smul_mk, smul_eq_mul, vadd_eq_add, Prod.fst_add]
        field_simp [hx1]
        ring
      · simp only [Prod.smul_mk, smul_eq_mul, vadd_eq_add, Prod.snd_add]
        field_simp [hx1]
        linarith
    · push Not at hx1
      have hq1 : q.1 = p.1 := by
        have : (q.1 : ℝ) = (p.1 : ℝ) := by linarith
        exact_mod_cast this
      have hq2 : q.2 ≠ p.2 := by
        intro h2
        exact hpq (Prod.ext hq1.symm h2.symm)
      have hx2 : (q.2 : ℝ) - p.2 ≠ 0 := by
        intro h2
        apply hq2
        have : (q.2 : ℝ) = (p.2 : ℝ) := by linarith
        exact_mod_cast this
      refine ⟨((r.2 : ℝ) - p.2) / ((q.2 : ℝ) - p.2), ?_⟩
      apply Prod.ext
      · simp only [Prod.smul_mk, smul_eq_mul, vadd_eq_add, Prod.fst_add]
        have hr1 : (r.1 : ℝ) - p.1 = 0 := by
          have : 0 = ((r.1 : ℝ) - p.1) * ((q.2 : ℝ) - p.2) := by rw [hx1, zero_mul] at hdetR; exact hdetR
          exact (mul_eq_zero.mp this.symm).resolve_right hx2
        rw [hx1, mul_zero, zero_add]
        linarith
      · simp only [Prod.smul_mk, smul_eq_mul, vadd_eq_add, Prod.snd_add]
        field_simp [hx2]
        ring

private lemma int_det_ne_of_allowed {N : ℕ} {s : Finset (ℕ × ℕ)} (hs : AllowedSet 3 N s)
    {p q r : ℕ × ℕ} (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ((q.1 : ℤ) - p.1) * ((r.2 : ℤ) - p.2) ≠ ((r.1 : ℤ) - p.1) * ((q.2 : ℤ) - p.2) := by
  intro hdet
  let t : Finset (ℕ × ℕ) := {p, q, r}
  have ht_sub : t ⊆ s := by
    intro x hx
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have ht_card : t.card = 3 := by
    simp [t, hpq, hpr, hqr]
  refine hs.not_collinear ht_sub ht_card ?_
  have hset : ({x | ∃ i ∈ t, x = ((i.1 : ℝ), (i.2 : ℝ))} : Set (ℝ × ℝ)) =
      {((p.1 : ℝ), (p.2 : ℝ)), ((q.1 : ℝ), (q.2 : ℝ)), ((r.1 : ℝ), (r.2 : ℝ))} := by
    ext x
    simp only [t, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨p, Or.inl rfl, rfl⟩
      · exact ⟨q, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨r, Or.inr (Or.inr rfl), rfl⟩
  rw [hset]
  exact collinear_of_int_det hpq hdet

/-- Koenig's 2-factorization theorem for 2-regular bipartite graphs: every subset of
Fin N x Fin N with exactly 2 elements in every row and every column decomposes as the
disjoint union of the graphs of two pointwise-disjoint permutations of Fin N. -/
def H1 : Prop :=
  ∀ (N : ℕ) (s : Finset (Fin N × Fin N)),
    (∀ x : Fin N, (s.filter (fun p => p.1 = x)).card = 2) →
    (∀ y : Fin N, (s.filter (fun p => p.2 = y)).card = 2) →
    ∃ π₁ π₂ : Equiv.Perm (Fin N),
      (∀ x : Fin N, π₁ x ≠ π₂ x) ∧
      (∀ x y : Fin N, (x, y) ∈ s ↔ y = π₁ x ∨ y = π₂ x)

/-- Reduced open core (exact equivalence, zero over-strengthening): for all sufficiently
large N, there do not exist two pointwise-disjoint permutations of Fin N whose combined
graph avoids the integer cross-product collinearity equation on all triples of distinct points. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop,
    ¬ ∃ π₁ π₂ : Equiv.Perm (Fin N),
      (∀ x : Fin N, π₁ x ≠ π₂ x) ∧
      ∀ p q r : Fin N × Fin N,
        (p.2 = π₁ p.1 ∨ p.2 = π₂ p.1) →
        (q.2 = π₁ q.1 ∨ q.2 = π₂ q.1) →
        (r.2 = π₁ r.1 ∨ r.2 = π₂ r.1) →
        p ≠ q → p ≠ r → q ≠ r →
        ((q.1.val : ℤ) - p.1.val) * ((r.2.val : ℤ) - p.2.val) ≠
          ((r.1.val : ℤ) - p.1.val) * ((q.2.val : ℤ) - p.2.val)

theorem main : H1 → H2 → type_of% @Green72.green_72 := by
  intro h1 h2
  filter_upwards [h2] with N hN hno
  obtain ⟨s, hs, hcard⟩ := exists_allowedSet_of_noThreeInLine hno
  obtain ⟨hcol, hrow⟩ := regular_two_of_card_two_mul hs hcard
  let sFin : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun p : Fin N × Fin N => (p.1.val, p.2.val) ∈ s)
  have hcolFin : ∀ x : Fin N, (sFin.filter (fun p => p.1 = x)).card = 2 := by
    intro x
    have himg : (sFin.filter (fun p => p.1 = x)).image (fun p => (p.1.val, p.2.val)) =
        s.filter (fun p => p.1 = x.val) := by
      ext ⟨a, b⟩
      simp only [sFin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨a', b', ⟨hmem, rfl⟩, rfl, rfl⟩
        exact ⟨hmem, rfl⟩
      · rintro ⟨hmem, rfl⟩
        have hb : b < N := (hs.is_bounded (x.val, b) hmem).2
        exact ⟨x, ⟨b, hb⟩, ⟨hmem, rfl⟩, rfl, rfl⟩
    have hinj : Function.Injective (fun p : Fin N × Fin N => (p.1.val, p.2.val)) := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    rw [← Finset.card_image_of_injective _ hinj, himg]
    exact hcol x.val x.isLt
  have hrowFin : ∀ y : Fin N, (sFin.filter (fun p => p.2 = y)).card = 2 := by
    intro y
    have himg : (sFin.filter (fun p => p.2 = y)).image (fun p => (p.1.val, p.2.val)) =
        s.filter (fun p => p.2 = y.val) := by
      ext ⟨a, b⟩
      simp only [sFin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨a', b', ⟨hmem, rfl⟩, rfl, rfl⟩
        exact ⟨hmem, rfl⟩
      · rintro ⟨hmem, rfl⟩
        have ha : a < N := (hs.is_bounded (a, y.val) hmem).1
        exact ⟨⟨a, ha⟩, y, ⟨hmem, rfl⟩, rfl, rfl⟩
    have hinj : Function.Injective (fun p : Fin N × Fin N => (p.1.val, p.2.val)) := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    rw [← Finset.card_image_of_injective _ hinj, himg]
    exact hrow y.val y.isLt
  obtain ⟨π₁, π₂, hdisj, hmem_iff⟩ := h1 N sFin hcolFin hrowFin
  apply hN
  refine ⟨π₁, π₂, hdisj, ?_⟩
  intro p q r hp hq hr hpq hpr hqr
  have hp_s : (p.1.val, p.2.val) ∈ s :=
    (Finset.mem_filter.mp ((hmem_iff p.1 p.2).mpr hp)).2
  have hq_s : (q.1.val, q.2.val) ∈ s :=
    (Finset.mem_filter.mp ((hmem_iff q.1 q.2).mpr hq)).2
  have hr_s : (r.1.val, r.2.val) ∈ s :=
    (Finset.mem_filter.mp ((hmem_iff r.1 r.2).mpr hr)).2
  have hinj : Function.Injective (fun u : Fin N × Fin N => (u.1.val, u.2.val)) := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  exact int_det_ne_of_allowed hs hp_s hq_s hr_s
    (fun h => hpq (hinj h)) (fun h => hpr (hinj h)) (fun h => hqr (hinj h))

end OMA.R_Green72_green_72_R3

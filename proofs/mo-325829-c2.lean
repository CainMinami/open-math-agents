import OMAStatements.S_mo_325829_c2
import Mathlib

namespace RepTile
open OMA.S_mo_325829_c2
open scoped Pointwise

lemma tiles_of {P : Set Plane} {n : ℕ} {ι : Type} [Fintype ι] (hc : Fintype.card ι = n ^ 2)
    (e : ι → (Plane ≃ᵢ Plane)) (h1 : (n : ℝ) • P = ⋃ i, e i '' P)
    (h2 : ∀ i j, i ≠ j → Disjoint (interior (e i '' P)) (interior (e j '' P))) : Tiles P n := by
  let q : Fin (n ^ 2) ≃ ι := Fintype.equivOfCardEq (by simp [hc])
  refine ⟨fun i => e (q i), ?_, fun i j hij => h2 _ _ (fun h => hij (q.injective h))⟩
  rw [h1]
  exact (q.surjective.iUnion_comp (fun i => e i '' P)).symm

lemma int_hyp (h : Plane →ₗ[ℝ] ℝ) (w : Plane) (hw : h w ≠ 0) (c : ℝ) :
    interior {p | h p = c} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hxc : x ∈ {p | h p = c} := interior_subset hx
  rw [Set.mem_ofPred_eq] at hxc
  have ht : Filter.Tendsto (fun t : ℝ => x + t • w) (nhds 0) (nhds x) := by
    have : Continuous (fun t : ℝ => x + t • w) := by fun_prop
    simpa using this.tendsto 0
  have h1 := ht.eventually (isOpen_interior.mem_nhds hx)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 := interior_subset (hb (y := ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith))
  simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul, hxc] at h2
  have : ε / 2 * h w = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact hw h

lemma disj_of (h : Plane →ₗ[ℝ] ℝ) (w : Plane) (hw : h w ≠ 0) (c : ℝ) {S T : Set Plane}
    (hS : ∀ p ∈ S, h p ≤ c) (hT : ∀ p ∈ T, c ≤ h p) : Disjoint (interior S) (interior T) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter, ← Set.subset_empty_iff,
    ← int_hyp h w hw c]
  exact interior_mono fun p hp => le_antisymm (hS p hp.1) (hT p hp.2)

lemma cov {n : ℕ} (hn : 0 < n) {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ n) :
    ∃ i : ℕ, i < n ∧ (i : ℝ) ≤ X ∧ X ≤ i + 1 := by
  by_cases h : X = n
  · refine ⟨n - 1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub hn] <;> push_cast <;> linarith
  · exact ⟨⌊X⌋₊, (Nat.floor_lt h0).2 (lt_of_le_of_ne h1 h), Nat.floor_le h0,
      (Nat.lt_floor_add_one X).le⟩

lemma mem_mag {P : Set Plane} {n : ℕ} (hn : 0 < n) (x : Plane) :
    x ∈ (n : ℝ) • P ↔ (n : ℝ)⁻¹ • x ∈ P :=
  Set.mem_smul_set_iff_inv_smul_mem₀ (by positivity) _ _

lemma scale_aux {n : ℕ} (hn : 0 < n) (X a : ℝ) : (n : ℝ)⁻¹ * X - a = (X - n * a) / n := by
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- translation -/
noncomputable def tr (c : Plane) : Plane ≃ᵢ Plane := IsometryEquiv.addRight c
/-- point reflection -/
noncomputable def rf (c : Plane) : Plane ≃ᵢ Plane := (IsometryEquiv.neg Plane).trans (tr c)

lemma mem_tr (c x : Plane) (P : Set Plane) : x ∈ tr c '' P ↔ x - c ∈ P := by
  constructor
  · rintro ⟨p, hp, rfl⟩; simpa [tr] using hp
  · intro h; exact ⟨_, h, by simp [tr]⟩

lemma mem_rf (c x : Plane) (P : Set Plane) : x ∈ rf c '' P ↔ c - x ∈ P := by
  constructor
  · rintro ⟨p, hp, rfl⟩; simpa [rf, tr] using hp
  · intro h; exact ⟨_, h, by simp [rf, tr]⟩

lemma coords {u v : Plane} (h : LinearIndependent ℝ ![u, v]) :
    ∃ f g : Plane →ₗ[ℝ] ℝ, f u = 1 ∧ g u = 0 ∧ f v = 0 ∧ g v = 1 ∧
      ∀ p, p = f p • u + g p • v := by
  let b := basisOfLinearIndependentOfCardEqFinrank h (by simp)
  have b0 : b 0 = u := by simp [b]
  have b1 : b 1 = v := by simp [b]
  refine ⟨b.coord 0, b.coord 1, ?_, ?_, ?_, ?_, fun p => ?_⟩
  · rw [← b0]; simp
  · rw [← b0]; simp
  · rw [← b1]; simp
  · rw [← b1]; simp
  · conv_lhs => rw [← b.sum_repr p]
    rw [Fin.sum_univ_two, b0, b1]; rfl

lemma para_eq {A u v : Plane} {f g : Plane →ₗ[ℝ] ℝ} (fu : f u = 1) (gu : g u = 0) (fv : f v = 0)
    (gv : g v = 1) (hp : ∀ p, p = f p • u + g p • v) (p : Plane) : p ∈ parallelogram A u v ↔
      (0 ≤ f p - f A ∧ f p - f A ≤ 1) ∧ (0 ≤ g p - g A ∧ g p - g A ≤ 1) := by
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    simpa [fu, gu, fv, gv] using And.intro hs ht
  · rintro ⟨h1, h2⟩
    refine ⟨_, h1, _, h2, ?_⟩
    have := hp (p - A)
    rw [map_sub, map_sub] at this
    rw [add_assoc, ← this]; abel

lemma para_tiles {A u v : Plane} (h : LinearIndependent ℝ ![u, v]) {n : ℕ} (hn : 0 < n) :
    Tiles (parallelogram A u v) n := by
  obtain ⟨f, g, fu, gu, fv, gv, hp⟩ := coords h
  have hP := para_eq (A := A) fu gu fv gv hp
  have hn' : (0 : ℝ) < n := by positivity
  have key : ∀ (q : Fin n × Fin n) (x : Plane),
      x ∈ tr (((n : ℝ) - 1) • A + (q.1 : ℝ) • u + (q.2 : ℝ) • v) '' parallelogram A u v ↔
      ((q.1 : ℝ) ≤ f x - n * f A ∧ f x - n * f A ≤ q.1 + 1) ∧
      ((q.2 : ℝ) ≤ g x - n * g A ∧ g x - n * g A ≤ q.2 + 1) := by
    intro q x
    rw [mem_tr, hP]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, fu, gu, fv, gv]
    constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine tiles_of (ι := Fin n × Fin n) (by simp [sq])
    (fun q => tr (((n : ℝ) - 1) • A + (q.1 : ℝ) • u + (q.2 : ℝ) • v)) ?_ ?_
  · ext x
    rw [mem_mag hn, hP, Set.mem_iUnion]
    simp only [key]
    simp only [map_smul, smul_eq_mul, scale_aux hn, div_nonneg_iff, div_le_one hn']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      obtain ⟨i, hi, hi'⟩ := cov hn (X := f x - n * f A) (by rcases h1 with h | h <;> linarith) h2
      obtain ⟨j, hj, hj'⟩ := cov hn (X := g x - n * g A) (by rcases h3 with h | h <;> linarith) h4
      exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), hi', hj'⟩
    · rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, ⟨h1, h2⟩, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      have a1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      have a2 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have a3 : (0 : ℝ) ≤ i := by positivity
      have a4 : (0 : ℝ) ≤ j := by positivity
      exact ⟨⟨Or.inl ⟨by linarith, hn'.le⟩, by linarith⟩, Or.inl ⟨by linarith, hn'.le⟩, by linarith⟩
  · have main : ∀ q r : Fin n × Fin n, (q.1 < r.1 ∨ q.2 < r.2) → Disjoint
        (interior (tr (((n : ℝ) - 1) • A + (q.1 : ℝ) • u + (q.2 : ℝ) • v) '' parallelogram A u v))
        (interior (tr (((n : ℝ) - 1) • A + (r.1 : ℝ) • u + (r.2 : ℝ) • v) '' parallelogram A u v)) := by
      rintro q r (h | h)
      · have h' : ((q.1 : ℕ) : ℝ) + 1 ≤ (r.1 : ℕ) := by exact_mod_cast h
        refine disj_of f u (by simp [fu]) (q.1 + 1 + n * f A) ?_ ?_ <;> intro p hp <;>
          rw [key] at hp <;> linarith [hp.1.1, hp.1.2]
      · have h' : ((q.2 : ℕ) : ℝ) + 1 ≤ (r.2 : ℕ) := by exact_mod_cast h
        refine disj_of g v (by simp [gv]) (q.2 + 1 + n * g A) ?_ ?_ <;> intro p hp <;>
          rw [key] at hp <;> linarith [hp.2.1, hp.2.2]
    intro q r hqr
    rcases lt_trichotomy q.1 r.1 with h | h | h
    · exact main q r (Or.inl h)
    · rcases lt_trichotomy q.2 r.2 with h' | h' | h'
      · exact main q r (Or.inr h')
      · exact absurd (Prod.ext h h') hqr
      · exact (main r q (Or.inr h')).symm
    · exact (main r q (Or.inl h)).symm

lemma hull_eq {A B C : Plane} {f g : Plane →ₗ[ℝ] ℝ} (fu : f (B - A) = 1) (gu : g (B - A) = 0)
    (fv : f (C - B) = 0) (gv : g (C - B) = 1) (hp : ∀ p, p = f p • (B - A) + g p • (C - B))
    (p : Plane) : p ∈ convexHull ℝ {A, B, C} ↔
      0 ≤ g p - g A ∧ g p - g A ≤ f p - f A ∧ f p - f A ≤ 1 := by
  rw [map_sub] at fu gu fv gv
  constructor
  · intro h
    have hc : Convex ℝ {p : Plane | 0 ≤ g p - g A ∧ g p - g A ≤ f p - f A ∧ f p - f A ≤ 1} := by
      intro x hx y hy a b ha hb hab
      obtain ⟨h1, h2, h3⟩ := hx
      obtain ⟨k1, k2, k3⟩ := hy
      have e : b = 1 - a := by linarith
      subst e
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    refine convexHull_min ?_ hc h
    rintro x (rfl | rfl | rfl) <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    have e := hp (p - A)
    rw [map_sub, map_sub] at e
    have hA : A ∈ convexHull ℝ ({A, B, C} : Set Plane) := subset_convexHull _ _ (by simp)
    have hB : B ∈ convexHull ℝ ({A, B, C} : Set Plane) := subset_convexHull _ _ (by simp)
    have hC : C ∈ convexHull ℝ ({A, B, C} : Set Plane) := subset_convexHull _ _ (by simp)
    have hc := convex_convexHull ℝ ({A, B, C} : Set Plane)
    have := hc.sum_mem (t := Finset.univ) (w := ![1 - (f p - f A), (f p - f A) - (g p - g A), g p - g A])
      (z := ![A, B, C]) (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]) (by intro i _; fin_cases i <;> simpa)
    convert this using 1
    have e2 : p = A + ((f p - f A) • (B - A) + (g p - g A) • (C - B)) := by rw [← e]; abel
    conv_lhs => rw [e2]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module

/-- tile of index `(a, b)` -/
noncomputable def tl (A u v : Plane) (n : ℕ) (q : Fin n × Fin n) : Plane ≃ᵢ Plane :=
  if (q.2 : ℕ) ≤ q.1 then tr (((n : ℝ) - 1) • A + (q.1 : ℝ) • u + (q.2 : ℝ) • v)
  else rf (((n : ℝ) + 1) • A + ((q.2 : ℝ) + 1) • u + ((q.1 : ℝ) + 1) • v)

lemma tri_tiles {A B C : Plane} (h : LinearIndependent ℝ ![B - A, C - B]) {n : ℕ} (hn : 0 < n) :
    Tiles (convexHull ℝ {A, B, C}) n := by
  obtain ⟨f, g, fu, gu, fv, gv, hp⟩ := coords h
  have hP := hull_eq fu gu fv gv hp
  have hn' : (0 : ℝ) < n := by positivity
  generalize convexHull ℝ {A, B, C} = P at hP ⊢
  generalize B - A = u at *
  generalize C - B = v at *
  have lo : ∀ (q : Fin n × Fin n) (x : Plane), (q.2 : ℕ) ≤ q.1 → (x ∈ tl A u v n q '' P ↔
      (q.2 : ℝ) ≤ g x - n * g A ∧ (g x - n * g A) - q.2 ≤ (f x - n * f A) - q.1 ∧
        f x - n * f A ≤ q.1 + 1) := by
    intro q x hq
    rw [tl, if_pos hq, mem_tr, hP]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, fu, gu, fv, gv]
    constructor <;> rintro ⟨_, _, _⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  have up : ∀ (q : Fin n × Fin n) (x : Plane), ¬ (q.2 : ℕ) ≤ q.1 → (x ∈ tl A u v n q '' P ↔
      (q.2 : ℝ) ≤ f x - n * f A ∧ (f x - n * f A) - q.2 ≤ (g x - n * g A) - q.1 ∧
        g x - n * g A ≤ q.1 + 1) := by
    intro q x hq
    rw [tl, if_neg hq, mem_rf, hP]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, fu, gu, fv, gv]
    constructor <;> rintro ⟨_, _, _⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  have box : ∀ (q : Fin n × Fin n) (x : Plane), x ∈ tl A u v n q '' P →
      ((max (q.1 : ℕ) q.2 : ℕ) : ℝ) ≤ f x - n * f A ∧
      f x - n * f A ≤ ((max (q.1 : ℕ) q.2 : ℕ) : ℝ) + 1 ∧
      ((min (q.1 : ℕ) q.2 : ℕ) : ℝ) ≤ g x - n * g A ∧
      g x - n * g A ≤ ((min (q.1 : ℕ) q.2 : ℕ) : ℝ) + 1 := by
    intro q x hx
    by_cases hq : (q.2 : ℕ) ≤ q.1
    · rw [lo q x hq] at hx
      rw [max_eq_left hq, min_eq_right hq]
      obtain ⟨_, _, _⟩ := hx
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [up q x hq] at hx
      rw [max_eq_right (by omega), min_eq_left (by omega)]
      obtain ⟨_, _, _⟩ := hx
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine tiles_of (ι := Fin n × Fin n) (by simp [sq]) (tl A u v n) ?_ ?_
  · ext x
    rw [mem_mag hn, hP, Set.mem_iUnion]
    simp only [map_smul, smul_eq_mul, scale_aux hn, div_le_one hn', div_le_div_iff_of_pos_right hn']
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1' : 0 ≤ g x - n * g A := by
        have := mul_nonneg h1 hn'.le
        rwa [div_mul_cancel₀ _ hn'.ne'] at this
      obtain ⟨i, hi, hi1, hi2⟩ := cov hn (X := f x - n * f A) (by linarith) h3
      obtain ⟨j, hj, hj1, hj2⟩ := cov hn (X := g x - n * g A) h1' (by linarith)
      rcases lt_trichotomy j i with hij | hij | hij
      · rcases le_total ((g x - n * g A) - j) ((f x - n * f A) - i) with hh | hh
        · exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), (lo _ x hij.le).2 ⟨hj1, hh, hi2⟩⟩
        · exact ⟨(⟨j, hj⟩, ⟨i, hi⟩), (up _ x (by simpa using hij)).2 ⟨hi1, hh, hj2⟩⟩
      · subst hij
        exact ⟨(⟨j, hj⟩, ⟨j, hj⟩), (lo _ x le_rfl).2 ⟨hj1, by simpa using h2, hi2⟩⟩
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
        refine ⟨(⟨i, hi⟩, ⟨i, hi⟩), (lo _ x le_rfl).2 ⟨?_, ?_, hi2⟩⟩ <;> dsimp only <;> linarith
    · rintro ⟨q, hq⟩
      have hb := box q x hq
      have m1 : ((max (q.1 : ℕ) q.2 : ℕ) : ℝ) + 1 ≤ n := by
        have := q.1.2; have := q.2.2
        exact_mod_cast (by omega : max (q.1 : ℕ) q.2 + 1 ≤ n)
      have m2 : (0 : ℝ) ≤ ((min (q.1 : ℕ) q.2 : ℕ) : ℝ) := by positivity
      refine ⟨div_nonneg (by linarith) hn'.le, ?_, by linarith⟩
      by_cases hc : (q.2 : ℕ) ≤ q.1
      · have := (lo q x hc).1 hq
        have hc' : ((q.2 : ℕ) : ℝ) ≤ (q.1 : ℕ) := by exact_mod_cast hc
        linarith [this.2.1]
      · have := (up q x hc).1 hq
        have hc' : ((q.1 : ℕ) : ℝ) + 1 ≤ (q.2 : ℕ) := by exact_mod_cast (by omega : (q.1 : ℕ) + 1 ≤ q.2)
        linarith [this.1, this.2.2]
  · have F : ∀ q r : Fin n × Fin n, max (q.1 : ℕ) q.2 < max (r.1 : ℕ) r.2 →
        Disjoint (interior (tl A u v n q '' P)) (interior (tl A u v n r '' P)) := by
      intro q r h
      have h' : ((max (q.1 : ℕ) q.2 : ℕ) : ℝ) + 1 ≤ (max (r.1 : ℕ) r.2 : ℕ) := by exact_mod_cast h
      refine disj_of f u (by simp [fu]) ((max (q.1 : ℕ) q.2 : ℕ) + 1 + n * f A) ?_ ?_ <;>
        intro p hp <;> have := box _ p hp <;> linarith [this.1, this.2.1]
    have G : ∀ q r : Fin n × Fin n, min (q.1 : ℕ) q.2 < min (r.1 : ℕ) r.2 →
        Disjoint (interior (tl A u v n q '' P)) (interior (tl A u v n r '' P)) := by
      intro q r h
      have h' : ((min (q.1 : ℕ) q.2 : ℕ) : ℝ) + 1 ≤ (min (r.1 : ℕ) r.2 : ℕ) := by exact_mod_cast h
      refine disj_of g v (by simp [gv]) ((min (q.1 : ℕ) q.2 : ℕ) + 1 + n * g A) ?_ ?_ <;>
        intro p hp <;> have := box _ p hp <;> linarith [this.2.2.1, this.2.2.2]
    have H : ∀ q r : Fin n × Fin n, (q.2 : ℕ) < q.1 → (r.1 : ℕ) = q.2 → (r.2 : ℕ) = q.1 →
        Disjoint (interior (tl A u v n q '' P)) (interior (tl A u v n r '' P)) := by
      intro q r h h1 h2
      refine disj_of (g - f) v (by simp [gv, fv]) (((q.2 : ℕ) : ℝ) - (q.1 : ℕ) + n * g A - n * f A)
        ?_ ?_ <;> intro p hp
      · have := ((lo q p h.le).1 hp).2.1
        simp only [LinearMap.sub_apply]; linarith
      · have := ((up r p (by omega)).1 hp).2.1
        rw [h1, h2] at this
        simp only [LinearMap.sub_apply]; linarith
    intro q r hqr
    rcases lt_trichotomy (max (q.1 : ℕ) q.2) (max (r.1 : ℕ) r.2) with h | h | h
    · exact F q r h
    · rcases lt_trichotomy (min (q.1 : ℕ) q.2) (min (r.1 : ℕ) r.2) with h' | h' | h'
      · exact G q r h'
      · have hne : ¬ ((q.1 : ℕ) = r.1 ∧ (q.2 : ℕ) = r.2) := fun hh =>
          hqr (Prod.ext (Fin.ext hh.1) (Fin.ext hh.2))
        rcases lt_or_ge (q.2 : ℕ) q.1 with h3 | h3
        · exact H q r h3 (by omega) (by omega)
        · exact (H r q (by omega) (by omega) (by omega)).symm
      · exact (G r q h').symm
    · exact (F r q h).symm

lemma lin_of_aff {A B C : Plane} (h : AffineIndependent ℝ ![A, B, C]) :
    LinearIndependent ℝ ![B - A, C - B] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)] at h
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [Fintype.linearIndependent_iff] at h
  have e1 : (1 : Fin 3) ≠ 0 := by decide
  have e2 : (2 : Fin 3) ≠ 0 := by decide
  have hs : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, e1⟩, ⟨2, e2⟩} := by decide +revert
  have := h (fun i => if i.1 = 1 then s - t else t) (by
    rw [hs, Finset.sum_pair (by simp)]
    simp only [vsub_eq_sub]
    have : (2 : Fin 3) ≠ 1 := by decide
    simp only [this, if_true, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hst]; module)
  have t1 := this ⟨1, e1⟩
  have t2 := this ⟨2, e2⟩
  simp at t1 t2
  exact ⟨by linarith, t2⟩

/-- conjugate of an isometry by the scaling of ratio `m` -/
noncomputable def conj (m : ℝ) (hm : m ≠ 0) (e : Plane ≃ᵢ Plane) : Plane ≃ᵢ Plane where
  toFun x := m • e (m⁻¹ • x)
  invFun x := m • e.symm (m⁻¹ • x)
  left_inv x := by simp [smul_smul, hm]
  right_inv x := by simp [smul_smul, hm]
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    show dist (m • e (m⁻¹ • x)) (m • e (m⁻¹ • y)) = _
    rw [dist_smul₀, e.dist_eq, dist_smul₀, ← mul_assoc, ← norm_mul, mul_inv_cancel₀ hm]; simp

lemma conj_image (m : ℝ) (hm : m ≠ 0) (e : Plane ≃ᵢ Plane) (P : Set Plane) :
    conj m hm e '' (m • P) = m • (e '' P) := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨e p, ⟨p, hp, rfl⟩, by simp [conj, smul_smul, hm]⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨m • p, ⟨p, hp, rfl⟩, by simp [conj, smul_smul, hm]⟩

lemma int_image (e : Plane ≃ᵢ Plane) (S : Set Plane) : interior (e '' S) = e '' interior S :=
  (e.toHomeomorph.image_interior S).symm

lemma tiles_mul {P : Set Plane} {m n : ℕ} (h1 : Tiles P m) (h2 : Tiles P n) :
    Tiles P (m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h1
  have hm' : (m : ℝ) ≠ 0 := by positivity
  obtain ⟨e, he, he'⟩ := h1
  obtain ⟨d, hd, hd'⟩ := h2
  refine tiles_of (ι := Fin (n ^ 2) × Fin (m ^ 2)) (by simp; ring)
    (fun q => (e q.2).trans (conj m hm' (d q.1))) ?_ ?_
  · have : ((m * n : ℕ) : ℝ) • P = ⋃ i, conj m hm' (d i) '' ((m : ℝ) • P) := by
      rw [Nat.cast_mul, mul_smul, hd, Set.smul_set_iUnion]
      simp only [conj_image]
    rw [this, he, Set.iUnion_prod']
    refine Set.iUnion_congr fun i => ?_
    rw [Set.image_iUnion]
    refine Set.iUnion_congr fun j => ?_
    rw [← Set.image_comp]; rfl
  · rintro ⟨i, j⟩ ⟨k, l⟩ hne
    have sub : ∀ i j, (⇑((e j).trans (conj m hm' (d i))) '' P) = conj m hm' (d i) '' (e j '' P) := by
      intro i j; rw [← Set.image_comp]; rfl
    rw [sub, sub]
    by_cases hik : i = k
    · subst hik
      have hjl : j ≠ l := fun h => hne (by rw [h])
      rw [int_image (conj m hm' (d i)), int_image (conj m hm' (d i))]
      exact (Set.disjoint_image_iff (conj m hm' (d i)).injective).2 (he' hjl)
    · have hmono : ∀ i j, interior (conj m hm' (d i) '' (e j '' P)) ⊆ (m : ℝ) • interior (d i '' P) := by
        intro i j
        rw [← interior_smul₀ hm', ← conj_image m hm']
        refine interior_mono (Set.image_mono ?_)
        rw [he]; exact Set.subset_iUnion (fun j => e j '' P) j
      refine Set.disjoint_of_subset (hmono i j) (hmono k l) ?_
      exact (Set.disjoint_image_iff (MulAction.injective₀ hm')).2 (hd' hik)

/-- reflection in a coordinate, followed by the shift by 4 -/
noncomputable def fl (k : Fin 2) : Plane ≃ᵢ Plane where
  toFun x := WithLp.toLp 2 fun i => if i = k then 4 - x i else x i
  invFun x := WithLp.toLp 2 fun i => if i = k then 4 - x i else x i
  left_inv x := by ext i; by_cases h : i = k <;> simp [h]
  right_inv x := by ext i; by_cases h : i = k <;> simp [h]
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = k
    · simp only [h, if_true, Real.dist_eq, sq_abs]; ring
    · simp [h]

lemma fl_apply (k i : Fin 2) (x : Plane) : fl k x i = if i = k then 4 - x i else x i := rfl

lemma fl_fl (k : Fin 2) (x : Plane) : fl k (fl k x) = x := (fl k).left_inv x

lemma mem_fl (k : Fin 2) (x : Plane) (P : Set Plane) : x ∈ fl k '' P ↔ fl k x ∈ P := by
  constructor
  · rintro ⟨p, hp, rfl⟩; rwa [fl_fl]
  · intro h; exact ⟨_, h, fl_fl k x⟩

/-- coordinate functional -/
noncomputable def co (k : Fin 2) : Plane →ₗ[ℝ] ℝ := (EuclideanSpace.proj k : Plane →L[ℝ] ℝ).toLinearMap

lemma co_apply (k : Fin 2) (x : Plane) : co k x = x k := rfl

lemma disj_two (a b : ℝ) {S T : Set Plane} (h : ∀ p ∈ S, p ∈ T → p 0 = a ∨ p 1 = b) :
    Disjoint (interior S) (interior T) := by
  have h0 := int_hyp (co 0) (EuclideanSpace.single 0 1) (by simp [co_apply]) a
  have h1 := int_hyp (co 1) (EuclideanSpace.single 1 1) (by simp [co_apply]) b
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter, ← Set.subset_empty_iff, ← h1,
    ← interior_union_isClosed_of_interior_empty (s := {p : Plane | co 1 p = b}) 
      (t := {p : Plane | co 0 p = a}) ?_ h0]
  · exact interior_mono fun p hp => (h p hp.1 hp.2).symm
  · exact isClosed_eq (co 1).continuous_of_finiteDimensional continuous_const

/-- the four pieces of the doubled L -/
noncomputable def pc : Fin 4 → (Plane ≃ᵢ Plane) :=
  ![tr 0, tr (WithLp.toLp 2 ![1, 1]), fl 0, fl 1]

lemma ell_two : Tiles ell 2 := by
  have k0 : ∀ x, x ∈ pc 0 '' ell ↔ x ∈ ell := fun x => by
    show x ∈ tr 0 '' ell ↔ _
    rw [mem_tr, sub_zero]
  have k1 : ∀ x : Plane, x ∈ pc 1 '' ell ↔ 1 ≤ x 0 ∧ 1 ≤ x 1 ∧
      ((x 0 ≤ 3 ∧ x 1 ≤ 2) ∨ (x 0 ≤ 2 ∧ x 1 ≤ 3)) := fun x => by
    show x ∈ tr _ '' ell ↔ _
    rw [mem_tr]
    simp only [ell, Set.mem_ofPred_eq, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_nonneg, sub_le_iff_le_add]
    norm_num
  have k2 : ∀ x : Plane, x ∈ pc 2 '' ell ↔ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧
      ((2 ≤ x 0 ∧ x 1 ≤ 1) ∨ (3 ≤ x 0 ∧ x 1 ≤ 2)) := fun x => by
    show x ∈ fl 0 '' ell ↔ _
    rw [mem_fl]
    simp only [ell, Set.mem_ofPred_eq, fl_apply, if_true, one_ne_zero, if_false, sub_nonneg]
    constructor <;> rintro ⟨a, b, (⟨c, d⟩ | ⟨c, d⟩)⟩ <;> refine ⟨a, b, ?_⟩ <;>
      first
      | exact Or.inl ⟨by linarith, d⟩
      | exact Or.inr ⟨by linarith, d⟩
  have k3 : ∀ x : Plane, x ∈ pc 3 '' ell ↔ 0 ≤ x 0 ∧ x 1 ≤ 4 ∧
      ((x 0 ≤ 2 ∧ 3 ≤ x 1) ∨ (x 0 ≤ 1 ∧ 2 ≤ x 1)) := fun x => by
    show x ∈ fl 1 '' ell ↔ _
    rw [mem_fl]
    simp only [ell, Set.mem_ofPred_eq, fl_apply, if_true, zero_ne_one, if_false, sub_nonneg]
    constructor <;> rintro ⟨a, b, (⟨c, d⟩ | ⟨c, d⟩)⟩ <;> refine ⟨a, b, ?_⟩ <;>
      first
      | exact Or.inl ⟨c, by linarith⟩
      | exact Or.inr ⟨c, by linarith⟩
  refine tiles_of (ι := Fin 4) (by simp) pc ?_ ?_
  · ext x
    rw [mem_mag (by norm_num), Set.mem_iUnion]
    simp only [Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    change _ ↔ x ∈ pc 0 '' ell ∨ x ∈ pc 1 '' ell ∨ x ∈ pc 2 '' ell ∨ x ∈ pc 3 '' ell
    rw [k0, k1, k2, k3]
    simp only [ell, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    generalize x 0 = a
    generalize x 1 = b
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1' : 0 ≤ a := by linarith
      have h2' : 0 ≤ b := by linarith
      have h3' : (a ≤ 4 ∧ b ≤ 2) ∨ (a ≤ 2 ∧ b ≤ 4) := by
        rcases h3 with ⟨c, d⟩ | ⟨c, d⟩
        · left; constructor <;> linarith
        · right; constructor <;> linarith
      clear h1 h2 h3
      rcases h3' with ⟨c, d⟩ | ⟨c, d⟩
      · rcases le_total b 1 with e | e
        · rcases le_total a 2 with e' | e'
          · exact Or.inl ⟨h1', h2', Or.inl ⟨e', e⟩⟩
          · exact Or.inr (Or.inr (Or.inl ⟨c, h2', Or.inl ⟨e', e⟩⟩))
        · rcases le_total a 1 with e' | e'
          · exact Or.inl ⟨h1', h2', Or.inr ⟨e', d⟩⟩
          · rcases le_total a 3 with e'' | e''
            · exact Or.inr (Or.inl ⟨e', e, Or.inl ⟨e'', d⟩⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨c, h2', Or.inr ⟨e'', d⟩⟩))
      · rcases le_total a 1 with e | e
        · rcases le_total b 2 with e' | e'
          · exact Or.inl ⟨h1', h2', Or.inr ⟨e, e'⟩⟩
          · exact Or.inr (Or.inr (Or.inr ⟨h1', d, Or.inr ⟨e, e'⟩⟩))
        · rcases le_total b 1 with e' | e'
          · exact Or.inl ⟨h1', h2', Or.inl ⟨c, e'⟩⟩
          · rcases le_total b 3 with e'' | e''
            · exact Or.inr (Or.inl ⟨e, e', Or.inr ⟨c, e''⟩⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨h1', d, Or.inl ⟨c, e''⟩⟩))
    · rintro (⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ |
        ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩) <;>
      refine ⟨by linarith, by linarith, ?_⟩ <;>
      first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith⟩
  · have d01 : Disjoint (interior (pc 0 '' ell)) (interior (pc 1 '' ell)) := by
      refine disj_two 1 1 fun p h h' => ?_
      rw [k0] at h; rw [k1] at h'
      rcases h with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩
      · right; linarith [h'.2.1]
      · left; linarith [h'.1]
    have d02 : Disjoint (interior (pc 0 '' ell)) (interior (pc 2 '' ell)) := by
      refine disj_two 2 0 fun p h h' => ?_
      rw [k0] at h; rw [k2] at h'
      left
      rcases h with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> rcases h' with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> linarith
    have d03 : Disjoint (interior (pc 0 '' ell)) (interior (pc 3 '' ell)) := by
      refine disj_two 0 2 fun p h h' => ?_
      rw [k0] at h; rw [k3] at h'
      right
      rcases h with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> rcases h' with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> linarith
    have d12 : Disjoint (interior (pc 1 '' ell)) (interior (pc 2 '' ell)) := by
      refine disj_two 3 1 fun p h h' => ?_
      rw [k1] at h; rw [k2] at h'
      rcases h' with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩
      · right; linarith [h.2.1]
      · left; rcases h with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> linarith
    have d13 : Disjoint (interior (pc 1 '' ell)) (interior (pc 3 '' ell)) := by
      refine disj_two 1 3 fun p h h' => ?_
      rw [k1] at h; rw [k3] at h'
      rcases h' with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩
      · right; rcases h with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> linarith
      · left; linarith [h.1]
    have d23 : Disjoint (interior (pc 2 '' ell)) (interior (pc 3 '' ell)) := by
      refine disj_two 2 2 fun p h h' => ?_
      rw [k2] at h; rw [k3] at h'
      left
      rcases h with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> rcases h' with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> linarith
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact d01
      | exact d02
      | exact d03
      | exact d12
      | exact d13
      | exact d23
      | exact d01.symm
      | exact d02.symm
      | exact d03.symm
      | exact d12.symm
      | exact d13.symm
      | exact d23.symm

lemma tiles_one (P : Set Plane) : Tiles P 1 := by
  refine tiles_of (ι := Unit) (by simp) (fun _ => tr 0) ?_ fun i j h => absurd rfl h
  ext x
  rw [Set.mem_iUnion]
  simp only [mem_tr, sub_zero, Nat.cast_one, one_smul, exists_const]

end RepTile

theorem OMA.solution : type_of% @OMA.S_mo_325829_c2.main := by
  refine ⟨fun A B C h n hn => RepTile.tri_tiles (RepTile.lin_of_aff h) hn,
    fun A u v h n hn => RepTile.para_tiles h hn, fun P m n => RepTile.tiles_mul, fun k => ?_⟩
  induction k with
  | zero => exact RepTile.tiles_one _
  | succ k ih => rw [pow_succ]; exact RepTile.tiles_mul ih RepTile.ell_two

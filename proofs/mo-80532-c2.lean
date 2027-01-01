import OMAStatements.S_mo_80532_c2
import Mathlib

namespace W80532
open OMA.S_mo_80532_c2 Finset

def det (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

lemma seg_apex {P Q R x : Plane} (h : det (Q - P) (R - P) ≠ 0)
    (h1 : x ∈ segment ℝ P Q) (h2 : x ∈ segment ℝ P R) : x = P := by
  rw [segment_eq_image'] at h1 h2
  obtain ⟨s, -, rfl⟩ := h1
  obtain ⟨t, -, ht⟩ := h2
  have e : t • (R - P) = s • (Q - P) := by simpa using ht
  have e0 : t * (R 0 - P 0) = s * (Q 0 - P 0) := by
    have := congrArg (fun z : Plane => z 0) e
    simpa using this
  have e1 : t * (R 1 - P 1) = s * (Q 1 - P 1) := by
    have := congrArg (fun z : Plane => z 1) e
    simpa using this
  have hs : s * det (Q - P) (R - P) = 0 := by
    simp only [det, PiLp.sub_apply]
    linear_combination (-(R 1 - P 1)) * e0 + (R 0 - P 0) * e1
  rcases mul_eq_zero.mp hs with h0 | h0
  · simp [h0]
  · exact absurd h0 h

lemma seg_dist {P R x : Plane} (h : x ∈ segment ℝ P R) : dist x P ≤ dist R P := by
  have := (convex_closedBall P (dist R P)).segment_subset
    (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl) h
  exact Metric.mem_closedBall.mp this

lemma closed_seg (P Q : Plane) : IsClosed (segment ℝ P Q) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

lemma exists_pos_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 0 < f i) :
    ∃ ε > 0, ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, h'⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    refine ⟨min ε (f a), lt_min hε (h a (mem_insert_self a s)), ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h' i hi)

lemma exists_dirs (B : Finset Plane) (hB : ∀ w ∈ B, w ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∃ d : ℕ → Plane, (∀ i, ‖d i‖ = r) ∧ (∀ i j, i ≠ j → det (d i) (d j) ≠ 0) ∧
      ∀ i, ∀ w ∈ B, det (d i) w ≠ 0 := by
  classical
  set T : ℝ := ∑ w ∈ B, |w 1 / w 0| + 1 with hT
  let u : ℕ → Plane := fun i => !₂[1, T + i]
  have hu0 : ∀ i, u i 0 = 1 := fun i => by simp [u]
  have hu1 : ∀ i, u i 1 = T + i := fun i => by simp [u]
  have hune : ∀ i, u i ≠ 0 := fun i h => by
    have := congrArg (fun z : Plane => z 0) h
    simp [hu0] at this
  let c : ℕ → ℝ := fun i => r * ‖u i‖⁻¹
  have hc : ∀ i, 0 < c i := fun i =>
    mul_pos hr (inv_pos.mpr (norm_pos_iff.mpr (hune i)))
  refine ⟨fun i => c i • u i, ?_, ?_, ?_⟩
  · intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc i)]
    show r * ‖u i‖⁻¹ * ‖u i‖ = r
    rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hune i)), mul_one]
  · intro i j hij
    have : det (c i • u i) (c j • u j) = c i * c j * ((j : ℝ) - i) := by
      simp only [det, PiLp.smul_apply, smul_eq_mul, hu0, hu1]; ring
    rw [this]
    refine mul_ne_zero (mul_ne_zero (hc i).ne' (hc j).ne') ?_
    intro h
    have : (j : ℝ) = i := by linarith
    exact hij (by exact_mod_cast this.symm)
  · intro i w hw
    have : det (c i • u i) w = c i * (w 1 - (T + i) * w 0) := by
      simp only [det, PiLp.smul_apply, smul_eq_mul, hu0, hu1]; ring
    rw [this]
    refine mul_ne_zero (hc i).ne' ?_
    intro h
    by_cases h0 : w 0 = 0
    · have h1 : w 1 = 0 := by rw [h0] at h; linarith
      apply hB w hw
      ext j
      fin_cases j
      · simpa using h0
      · simpa using h1
    · have hq : w 1 / w 0 = T + i := by field_simp; linarith
      have hle : |w 1 / w 0| ≤ ∑ w ∈ B, |w 1 / w 0| :=
        Finset.single_le_sum (f := fun w : Plane => |w 1 / w 0|) (fun _ _ => abs_nonneg _) hw
      have := le_abs_self (w 1 / w 0)
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith

lemma planar_of_swap {V : Type} (q : V → Plane) (G : Finset (V × V)) (G' : Set (V × V))
    (hG : ∀ e ∈ G, e ∈ G' ∨ e.swap ∈ G')
    (H2 : ∀ a b c, (a,b) ∈ G' → c ≠ a → c ≠ b → q c ∉ segment ℝ (q a) (q b))
    (H3 : ∀ a b c d, (a,b) ∈ G' → (c,d) ∈ G' → (a ≠ c ∨ b ≠ d) → (a ≠ d ∨ b ≠ c) →
      ∀ x, x ∈ segment ℝ (q a) (q b) → x ∈ segment ℝ (q c) (q d) →
        (x = q a ∨ x = q b) ∧ (x = q c ∨ x = q d)) :
    (∀ a b c, (a,b) ∈ G → c ≠ a → c ≠ b → q c ∉ segment ℝ (q a) (q b)) ∧
    (∀ a b c d, (a,b) ∈ G → (c,d) ∈ G → (a ≠ c ∨ b ≠ d) → (a ≠ d ∨ b ≠ c) →
      ∀ x, x ∈ segment ℝ (q a) (q b) → x ∈ segment ℝ (q c) (q d) →
        (x = q a ∨ x = q b) ∧ (x = q c ∨ x = q d)) := by
  constructor
  · intro a b c hab hca hcb
    rcases hG _ hab with h | h
    · exact H2 a b c h hca hcb
    · rw [segment_symm]; exact H2 b a c h hcb hca
  · intro a b c d hab hcd n1 n2 x hx1 hx2
    have hx1' : x ∈ segment ℝ (q b) (q a) := by rw [segment_symm]; exact hx1
    have hx2' : x ∈ segment ℝ (q d) (q c) := by rw [segment_symm]; exact hx2
    rcases hG _ hab with h | h <;> rcases hG _ hcd with h' | h'
    · exact H3 a b c d h h' n1 n2 x hx1 hx2
    · have := H3 a b d c h h' n2 n1 x hx1 hx2'
      exact ⟨this.1, this.2.symm⟩
    · have := H3 b a c d h h' n2.symm n1.symm x hx1' hx2
      exact ⟨this.1.symm, this.2⟩
    · have := H3 b a d c h h' n1.symm n2.symm x hx1' hx2'
      exact ⟨this.1.symm, this.2.symm⟩

lemma planar_gadget {n : ℕ} (A : Finset (Fin n × Fin n)) (hloop : ∀ e ∈ A, e.1 ≠ e.2)
    (h : Planar A) : Planar (gadget A) := by
  classical
  obtain ⟨p, h2, h3⟩ := h
  obtain ⟨ε1, hε1, hD1⟩ := exists_pos_le
    ((univ : Finset (Fin n × Fin n)).filter fun vw => vw.1 ≠ vw.2)
    (fun vw => dist (p vw.1) (p vw.2) / 2) (by
      intro vw hvw
      have h1 := (mem_filter.mp hvw).2
      have : 0 < dist (p vw.1) (p vw.2) := dist_pos.mpr (fun e => h1 (p.injective e))
      positivity)
  obtain ⟨ε2, hε2, hD2⟩ := exists_pos_le
    (((univ : Finset (Fin n)) ×ˢ A).filter fun ve => ve.1 ≠ ve.2.1 ∧ ve.1 ≠ ve.2.2)
    (fun ve => Metric.infDist (p ve.1) (segment ℝ (p ve.2.1) (p ve.2.2))) (by
      intro ve hve
      obtain ⟨hm, hne1, hne2⟩ := mem_filter.mp hve
      have hA : (ve.2.1, ve.2.2) ∈ A := (mem_product.mp hm).2
      exact ((closed_seg _ _).notMem_iff_infDist_pos ⟨_, left_mem_segment ℝ _ _⟩).mp
        (h2 _ _ _ hA hne1 hne2))
  set ε := min ε1 ε2 with hεdef
  have hε : 0 < ε := lt_min hε1 hε2
  have D1 : ∀ v w, v ≠ w → 2 * ε ≤ dist (p v) (p w) := by
    intro v w hvw
    have := hD1 (v, w) (mem_filter.mpr ⟨mem_univ _, hvw⟩)
    have h' : ε ≤ ε1 := min_le_left _ _
    simp only at this
    linarith
  have D2 : ∀ a b v, (a, b) ∈ A → v ≠ a → v ≠ b → ∀ x ∈ segment ℝ (p a) (p b),
      ε ≤ dist x (p v) := by
    intro a b v hab hva hvb x hx
    have := hD2 (v, (a, b)) (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, hab⟩, hva, hvb⟩)
    have h' : ε ≤ ε2 := min_le_right _ _
    have h'' := Metric.infDist_le_dist_of_mem (x := p v) hx
    simp only at this
    rw [dist_comm]
    linarith
  obtain ⟨d, hdn, hdd, hdB⟩ := exists_dirs
    (((univ : Finset (Fin n × Fin n)).filter fun vw => vw.1 ≠ vw.2).image
      fun vw => p vw.2 - p vw.1) (by
      intro w hw
      obtain ⟨vw, hvw, rfl⟩ := mem_image.mp hw
      have h1 := (mem_filter.mp hvw).2
      exact sub_ne_zero.mpr (fun e => h1 (p.injective e.symm))) (ε / 2) (by positivity)
  let idx : Option (Fin n) → ℕ := fun o => o.elim 0 (fun k => k.val + 1)
  have hidx : ∀ o o', o ≠ o' → idx o ≠ idx o' := by
    intro o o' hne he
    apply hne
    rcases o with _ | k <;> rcases o' with _ | k' <;> simp [idx] at he ⊢
    exact Fin.ext he
  let q : LeafVertex n → Plane := Sum.elim p (fun l => p l.1 + d (idx l.2))
  have ql : ∀ v, q (Sum.inl v) = p v := fun v => rfl
  have qr : ∀ v o, q (Sum.inr (v, o)) - p v = d (idx o) := fun v o => by simp [q]
  have Q1 : ∀ v o, dist (q (Sum.inr (v, o))) (p v) = ε / 2 := fun v o => by
    rw [dist_eq_norm, qr, hdn]
  have Q2 : ∀ v o b, b ≠ v → det (q (Sum.inr (v, o)) - p v) (p b - p v) ≠ 0 := by
    intro v o b hb
    rw [qr]
    exact hdB _ _ (mem_image.mpr ⟨(v, b), mem_filter.mpr ⟨mem_univ _, fun e => hb e.symm⟩, rfl⟩)
  have Q3 : ∀ v o o', o ≠ o' →
      det (q (Sum.inr (v, o)) - p v) (q (Sum.inr (v, o')) - p v) ≠ 0 := by
    intro v o o' hne
    rw [qr, qr]
    exact hdd _ _ (hidx o o' hne)
  -- an old arc and a pendant segment
  have OP : ∀ a b v o x, (a, b) ∈ A → x ∈ segment ℝ (p a) (p b) →
      x ∈ segment ℝ (p v) (q (Sum.inr (v, o))) → x = p v ∧ (v = a ∨ v = b) := by
    intro a b v o x hab hx1 hx2
    have hne : a ≠ b := hloop _ hab
    by_cases hva : v = a
    · subst hva
      exact ⟨seg_apex (Q2 v o b (Ne.symm hne)) hx2 hx1, Or.inl rfl⟩
    by_cases hvb : v = b
    · subst hvb
      rw [segment_symm] at hx1
      exact ⟨seg_apex (Q2 v o a hne) hx2 hx1, Or.inr rfl⟩
    exfalso
    have e1 := D2 a b v hab hva hvb x hx1
    have e2 := seg_dist hx2
    rw [Q1] at e2
    linarith
  have PP : ∀ v w o o' x, (v ≠ w ∨ o ≠ o') → x ∈ segment ℝ (p v) (q (Sum.inr (v, o))) →
      x ∈ segment ℝ (p w) (q (Sum.inr (w, o'))) → x = p v ∧ v = w := by
    intro v w o o' x hne hx1 hx2
    by_cases hvw : v = w
    · subst hvw
      have ho : o ≠ o' := by
        rcases hne with h | h
        · exact absurd rfl h
        · exact h
      exact ⟨seg_apex (Q3 v o o' ho) hx1 hx2, rfl⟩
    exfalso
    have e1 := seg_dist hx1
    have e2 := seg_dist hx2
    rw [Q1] at e1 e2
    have e3 := D1 v w hvw
    have e4 := dist_triangle_left (p v) (p w) x
    linarith
  have qinj : Function.Injective q := by
    intro x y hxy
    rcases x with v | ⟨v, o⟩ <;> rcases y with w | ⟨w, o'⟩
    · exact congrArg Sum.inl (p.injective hxy)
    · exfalso
      have e1 := Q1 w o'
      rw [← hxy, ql] at e1
      by_cases hvw : v = w
      · subst hvw; rw [dist_self] at e1; linarith
      · have := D1 v w hvw; linarith
    · exfalso
      have e1 := Q1 v o
      rw [hxy, ql] at e1
      by_cases hvw : w = v
      · subst hvw; rw [dist_self] at e1; linarith
      · have := D1 w v hvw; linarith
    · by_cases hvw : v = w
      · subst hvw
        by_contra hne
        have ho : o ≠ o' := fun e => hne (by rw [e])
        have := Q3 v o o' ho
        rw [hxy] at this
        exact this (by simp only [det]; ring)
      · exfalso
        have e1 := Q1 v o
        have e2 := Q1 w o'
        rw [hxy] at e1
        have e3 := D1 v w hvw
        have e4 := dist_triangle_left (p v) (p w) (q (Sum.inr (w, o')))
        linarith
  let G' : Set (LeafVertex n × LeafVertex n) :=
    {e | (∃ a b, (a, b) ∈ A ∧ e = (Sum.inl a, Sum.inl b)) ∨
         ∃ v o, e = (Sum.inl v, Sum.inr (v, o))}
  have hG : ∀ e ∈ gadget A, e ∈ G' ∨ e.swap ∈ G' := by
    intro e he
    simp only [gadget, mem_union, mem_image, mem_filter, mem_univ, true_and] at he
    rcases he with (⟨a, ha, rfl⟩ | ⟨v, -, rfl⟩) | ⟨vk, -, rfl⟩
    · exact Or.inl (Or.inl ⟨a.1, a.2, ha, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, none, rfl⟩)
    · exact Or.inr (Or.inr ⟨vk.1, some vk.2, rfl⟩)
  obtain ⟨R2, R3⟩ := planar_of_swap q (gadget A) G' hG (by
    intro a b c hab hca hcb hmem
    rcases hab with ⟨a', b', hA, he⟩ | ⟨v, o, he⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rcases c with w | ⟨w, o⟩
      · exact h2 a' b' w hA (fun e => hca (by rw [e])) (fun e => hcb (by rw [e])) hmem
      · have hx2 : q (Sum.inr (w, o)) ∈ segment ℝ (p w) (q (Sum.inr (w, o))) :=
          right_mem_segment ℝ _ _
        have e1 := (OP a' b' w o _ hA hmem hx2).1
        have e2 := Q1 w o
        rw [e1, dist_self] at e2
        linarith
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rcases c with w | ⟨w, o'⟩
      · have hvw : w ≠ v := fun e => hca (by rw [e])
        have e1 : dist (p w) (p v) ≤ dist (q (Sum.inr (v, o))) (p v) := seg_dist hmem
        rw [Q1] at e1
        have e3 := D1 w v hvw
        linarith
      · have hne : (w ≠ v ∨ o' ≠ o) := by
          by_contra hcon
          rw [not_or, not_not, not_not] at hcon
          exact hcb (by rw [hcon.1, hcon.2])
        have hx2 : q (Sum.inr (w, o')) ∈ segment ℝ (p w) (q (Sum.inr (w, o'))) :=
          right_mem_segment ℝ _ _
        have e1 := (PP w v o' o _ hne hx2 hmem).1
        have e2 := Q1 w o'
        rw [e1, dist_self] at e2
        linarith) (by
    intro a b c d hab hcd n1 n2 x hx1 hx2
    rcases hab with ⟨a', b', hA, he⟩ | ⟨v, o, he⟩ <;>
      rcases hcd with ⟨c', d', hA', he'⟩ | ⟨w, o', he'⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      exact h3 a' b' c' d' hA hA'
        (n1.imp (fun h e => h (by rw [e])) (fun h e => h (by rw [e])))
        (n2.imp (fun h e => h (by rw [e])) (fun h e => h (by rw [e]))) x hx1 hx2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      obtain ⟨e1, e2⟩ := OP a' b' w o' x hA hx1 hx2
      refine ⟨?_, Or.inl e1⟩
      rcases e2 with rfl | rfl
      · exact Or.inl e1
      · exact Or.inr e1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      obtain ⟨e1, e2⟩ := OP c' d' v o x hA' hx2 hx1
      refine ⟨Or.inl e1, ?_⟩
      rcases e2 with rfl | rfl
      · exact Or.inl e1
      · exact Or.inr e1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      have hne : (v ≠ w ∨ o ≠ o') := by
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        rcases n1 with h | h
        · exact h (by rw [hcon.1])
        · exact h (by rw [hcon.1, hcon.2])
      obtain ⟨e1, e2⟩ := PP v w o o' x hne hx1 hx2
      subst e2
      exact ⟨Or.inl e1, Or.inl e1⟩)
  exact ⟨⟨q, qinj⟩, R2, R3⟩

/-! Counting -/

lemma out_le {n : ℕ} (A : Finset (Fin n × Fin n)) (v : Fin n) : out A v ≤ n := by
  unfold out
  calc (A.filter fun e => e.1 = v).card ≤ (univ : Finset (Fin n)).card :=
        Finset.card_le_card_of_injOn Prod.snd (fun _ _ => by simp) (by
          intro x hx y hy hxy
          rw [mem_coe, mem_filter] at hx hy
          exact Prod.ext (hx.2.trans hy.2.symm) hxy)
    _ = n := by simp

lemma fin_count (n m : ℕ) (h : m ≤ n) :
    ((univ : Finset (Fin n)).filter fun k => k.val < m).card = m := by
  have : ((univ : Finset (Fin n)).filter fun k => k.val < m).map Fin.valEmbedding = range m := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map Fin.valEmbedding, this, card_range]

lemma pend_count {n : ℕ} (A : Finset (Fin n × Fin n)) (s' : Finset (Fin n)) :
    ((s' ×ˢ (univ : Finset (Fin n))).filter
      (fun vk : Fin n × Fin n => vk.2.val < out A vk.1 - 1)).card = ∑ v ∈ s', (out A v - 1) := by
  rw [card_filter, sum_product]
  refine sum_congr rfl fun v _ => ?_
  exact (card_filter _ _).symm.trans (fin_count n (out A v - 1) (by have := out_le A v; omega))

lemma fst_count {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n)) :
    (A.filter fun e => e.1 ∈ s).card = ∑ v ∈ s, out A v := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := s)
    (fun x hx => by rw [mem_coe, mem_filter] at hx; exact hx.2)]
  refine sum_congr rfl fun v hv => ?_
  unfold out
  congr 1
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hv⟩, h3⟩

def inner {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  A.filter fun e => e.1 ∈ s ∧ e.2 ∈ s

lemma comp_eq {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n)) :
    compensated A s + (inner A s).card = s.card + offset A := by
  classical
  have h1 := fst_count A s
  have h2 : (A.filter fun e => e.1 ∈ s).card =
      (A.filter fun e => e.1 ∈ s ∧ e.2 ∉ s).card + (inner A s).card := by
    rw [← card_filter_add_card_filter_not (s := A.filter fun e => e.1 ∈ s) (fun e => e.2 ∈ s),
      filter_filter, filter_filter, add_comm]
    rfl
  have h3 : ∑ v ∈ univ \ s, (out A v - 1) + ∑ v ∈ s, (out A v - 1) = offset A :=
    sum_sdiff (subset_univ s)
  have h4 : ∑ v ∈ s, out A v + ∑ v ∈ s, (1 - out A v) = s.card + ∑ v ∈ s, (out A v - 1) := by
    rw [card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by omega
  unfold compensated
  omega

lemma cut_split {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n))
    (t : Finset (LeafVertex n)) (hp : projects s t) :
    cut (gadget A) t = (A.filter fun e => e.1 ∈ s ∧ e.2 ∉ s).card +
      ((s.filter fun v => out A v = 0).filter fun v => Sum.inr (v, none) ∉ t).card +
      ((((univ \ s) ×ˢ (univ : Finset (Fin n))).filter
        (fun vk : Fin n × Fin n => vk.2.val < out A vk.1 - 1)).filter
        fun vk => Sum.inr (vk.1, some vk.2) ∈ t).card := by
  classical
  have hp' : ∀ v, Sum.inl v ∈ t ↔ v ∈ s := hp
  unfold cut gadget
  rw [filter_union, filter_union, card_union_of_disjoint, card_union_of_disjoint]
  · congr 1
    · congr 1
      · rw [filter_image, card_image_of_injective]
        · congr 1
          ext e
          simp only [mem_filter, hp']
        · intro e e' h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at h
          exact Prod.ext h.1 h.2
      · rw [filter_image, card_image_of_injective]
        · congr 1
          ext v
          simp only [mem_filter, mem_univ, true_and, hp']
          tauto
        · intro v v' h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at h
          exact h.1
    · rw [filter_image, card_image_of_injective]
      · congr 1
        ext vk
        simp only [mem_filter, mem_univ, true_and, and_true, hp', mem_product, mem_sdiff]
        tauto
      · intro vk vk' h
        simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq] at h
        exact Prod.ext h.1.1 h.1.2
  · rw [disjoint_left]
    intro e h1 h2
    obtain ⟨a, -, rfl⟩ := mem_image.mp (mem_filter.mp h1).1
    obtain ⟨v, -, h⟩ := mem_image.mp (mem_filter.mp h2).1
    simp at h
  · rw [disjoint_left]
    intro e h1 h2
    obtain ⟨vk, -, rfl⟩ := mem_image.mp (mem_filter.mp h2).1
    rcases mem_union.mp h1 with h1 | h1
    · obtain ⟨a, -, h⟩ := mem_image.mp (mem_filter.mp h1).1
      simp at h
    · obtain ⟨a, -, h⟩ := mem_image.mp (mem_filter.mp h1).1
      simp at h

lemma comp_split {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n)) :
    compensated A s = (A.filter fun e => e.1 ∈ s ∧ e.2 ∉ s).card +
      (s.filter fun v => out A v = 0).card +
      (((univ \ s) ×ˢ (univ : Finset (Fin n))).filter
        (fun vk : Fin n × Fin n => vk.2.val < out A vk.1 - 1)).card := by
  have e : ∑ v ∈ s, (1 - out A v) = (s.filter fun v => out A v = 0).card := by
    rw [card_filter]
    exact sum_congr rfl fun v _ => by split_ifs <;> omega
  unfold compensated
  rw [pend_count, e]

lemma cut_le {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n))
    (t : Finset (LeafVertex n)) (hp : projects s t) : cut (gadget A) t ≤ compensated A s := by
  rw [cut_split A s t hp, comp_split]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (card_le_card (filter_subset _ _)))
    (card_le_card (filter_subset _ _))

lemma cut_best {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n)) :
    ∃ t : Finset (LeafVertex n), projects s t ∧ cut (gadget A) t = compensated A s := by
  classical
  let t : Finset (LeafVertex n) := s.image Sum.inl ∪
    (univ : Finset (Fin n × Fin n)).image fun vk => Sum.inr (vk.1, some vk.2)
  have hp : projects s t := by
    intro v
    simp [t]
  refine ⟨t, hp, ?_⟩
  rw [cut_split A s t hp, comp_split]
  congr 1
  · congr 2
    apply filter_true_of_mem
    intro v _
    simp [t]
  · congr 1
    apply filter_true_of_mem
    intro vk _
    simp [t]

end W80532

open OMA.S_mo_80532_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_80532_c2.main := by
  classical
  intro n A hA
  refine ⟨W80532.planar_gadget A (fun e he => (hA e he).1), ?_, ?_, ?_⟩
  · have e1 : ((univ : Finset (Fin n × Fin n)).filter
        fun vk => vk.2.val < out A vk.1 - 1).card = ∑ v, (out A v - 1) := by
      rw [← W80532.pend_count A univ, univ_product_univ]
    have e2 : ∑ v : Fin n, (out A v - 1) ≤ A.card := by
      have := W80532.fst_count A univ
      rw [filter_true_of_mem (fun _ _ => mem_univ _)] at this
      rw [this]
      exact sum_le_sum fun v _ => Nat.sub_le _ _
    have e3 : ((univ : Finset (Fin n)).filter fun v => out A v = 0).card ≤ n := by
      simpa using card_filter_le (univ : Finset (Fin n)) (fun v => out A v = 0)
    unfold gadget
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) card_image_le).trans ?_
    rw [e1]
    omega
  · intro k
    constructor
    · rintro ⟨t, ht⟩
      let s : Finset (Fin n) := univ.filter fun v => Sum.inl v ∈ t
      have hp : projects s t := fun v => by simp [s]
      have h1 := W80532.cut_le A s t hp
      have h2 := W80532.comp_eq A s
      refine ⟨s \ (W80532.inner A s).image Prod.fst, ?_, ?_⟩
      · have h3 := le_card_sdiff ((W80532.inner A s).image Prod.fst) s
        have h4 : ((W80532.inner A s).image Prod.fst).card ≤ (W80532.inner A s).card :=
          card_image_le
        omega
      · intro e he
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        obtain ⟨c1, c2⟩ := hcon
        have m1 := mem_sdiff.mp c1
        have m2 := mem_sdiff.mp c2
        exact m1.2 (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, m1.1, m2.1⟩, rfl⟩)
    · rintro ⟨s, hk, hs⟩
      obtain ⟨t, -, ht⟩ := W80532.cut_best A s
      refine ⟨t, ?_⟩
      have h2 := W80532.comp_eq A s
      have h3 : (W80532.inner A s).card = 0 := by
        rw [card_eq_zero, W80532.inner, filter_eq_empty_iff]
        intro e he hcon
        rcases hs e he with h | h
        · exact h hcon.1
        · exact h hcon.2
      omega
  · intro s
    exact ⟨W80532.cut_best A s, fun t hp => W80532.cut_le A s t hp⟩

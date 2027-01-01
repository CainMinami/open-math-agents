import OMAStatements.S_mo_198847_c2

open OMA.S_mo_198847_c2

namespace OMA.P_mo_198847_c2

/-- An explicit isometry of `ℝ³`: a rotation about the first axis followed by a shift. -/
noncomputable def G (a b c0 c1 c2 : ℝ) (p : E3) : E3 :=
  !₂[p 0 + c0, a * p 1 - b * p 2 + c1, b * p 1 + a * p 2 + c2]

lemma V0 (x y z : ℝ) : (!₂[x, y, z] : E3) 0 = x := rfl
lemma V1 (x y z : ℝ) : (!₂[x, y, z] : E3) 1 = y := rfl
lemma V2 (x y z : ℝ) : (!₂[x, y, z] : E3) 2 = z := rfl

lemma G0 (a b c0 c1 c2 : ℝ) (p : E3) : G a b c0 c1 c2 p 0 = p 0 + c0 := rfl
lemma G1 (a b c0 c1 c2 : ℝ) (p : E3) : G a b c0 c1 c2 p 1 = a * p 1 - b * p 2 + c1 := rfl
lemma G2 (a b c0 c1 c2 : ℝ) (p : E3) : G a b c0 c1 c2 p 2 = b * p 1 + a * p 2 + c2 := rfl

lemma ext3 {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  exacts [h0, h1, h2]

lemma iso (a b c0 c1 c2 : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : Isometry (G a b c0 c1 c2) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, G0, G1, G2]
  linear_combination ((x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) * hab

def px : Fin 6 → ℝ := ![0, 2, 1, 0, 2, 1]
def py (s : ℝ) : Fin 6 → ℝ := ![0, 0, s, 0, 0, s]
def hz (ε : ℝ) : Fin 6 → ℝ := ![0, 0, 0, 2 * ε, 2 * ε, 2 * ε]

noncomputable def TC (s ε : ℝ) (k : Fin 6) : Set E3 :=
  G 1 0 (px k) (py s k) (hz ε k) '' stdThinCoin ε

lemma mem_thin (c0 c1 c2 ε : ℝ) (p : E3) :
    p ∈ G 1 0 c0 c1 c2 '' stdThinCoin ε ↔
      (p 0 - c0) ^ 2 + (p 1 - c1) ^ 2 ≤ 1 ∧ |p 2 - c2| ≤ ε := by
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    rw [G0, G1, G2]
    have e1 : q 0 + c0 - c0 = q 0 := by ring
    have e2 : 1 * q 1 - 0 * q 2 + c1 - c1 = q 1 := by ring
    have e3 : 0 * q 1 + 1 * q 2 + c2 - c2 = q 2 := by ring
    rw [e1, e2, e3]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨!₂[p 0 - c0, p 1 - c1, p 2 - c2], ?_, ?_⟩
    · rw [stdThinCoin, Set.mem_ofPred_eq, V0, V1, V2]
      exact ⟨h1, h2⟩
    · apply ext3 <;> simp [G0, G1, G2]

lemma mem_TC (s ε : ℝ) (k : Fin 6) (p : E3) :
    p ∈ TC s ε k ↔ (p 0 - px k) ^ 2 + (p 1 - py s k) ^ 2 ≤ 1 ∧ |p 2 - hz ε k| ≤ ε :=
  mem_thin _ _ _ _ _

lemma f1 (s : ℝ) (hs : s ^ 2 = 3) (i j : Fin 6) :
    (px i - px j) ^ 2 + (py s i - py s j) ^ 2 ≤ 4 := by
  fin_cases i <;> fin_cases j <;> norm_num [px, py] <;> nlinarith [hs]

lemma f2 (ε : ℝ) (hε : 0 < ε) (i j : Fin 6) :
    -(2 * ε) ≤ hz ε i - hz ε j ∧ hz ε i - hz ε j ≤ 2 * ε := by
  fin_cases i <;> fin_cases j <;> norm_num [hz] <;> linarith

lemma f3 (s : ℝ) (hs : s ^ 2 = 3) (ε : ℝ) (i j : Fin 6) (hij : i ≠ j) :
    (px i - px j) ^ 2 + (py s i - py s j) ^ 2 = 4 ∨
      hz ε i - hz ε j = 2 * ε ∨ hz ε i - hz ε j = -(2 * ε) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (left; norm_num [px, py] <;> nlinarith [hs])
    | (right; left; norm_num [hz]; done)
    | (right; right; norm_num [hz]; done)

lemma eq_mid {x y a1 b1 a2 b2 : ℝ} (h1 : (x - a1) ^ 2 + (y - b1) ^ 2 ≤ 1)
    (h2 : (x - a2) ^ 2 + (y - b2) ^ 2 ≤ 1) (hd : (a1 - a2) ^ 2 + (b1 - b2) ^ 2 = 4) :
    x = (a1 + a2) / 2 := by
  have h : (x - (a1 + a2) / 2) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (y - (b1 + b2) / 2)]) (sq_nonneg _)
  have := (pow_eq_zero_iff two_ne_zero).mp h
  linarith

lemma shift {S : Set E3} {p : E3} (hp : p ∈ interior S) (k : Fin 3) :
    ∃ δ : ℝ, 0 < δ ∧ p + EuclideanSpace.single k δ ∈ S := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
  obtain ⟨r, hr, hb⟩ := hp
  refine ⟨r / 2, by linarith, hb ?_⟩
  rw [Metric.mem_ball, dist_self_add_left, EuclideanSpace.norm_single, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  linarith

lemma C00 (p : E3) (δ : ℝ) : (p + EuclideanSpace.single 0 δ : E3) 0 = p 0 + δ := by simp
lemma C01 (p : E3) (δ : ℝ) : (p + EuclideanSpace.single 0 δ : E3) 1 = p 1 := by simp
lemma C02 (p : E3) (δ : ℝ) : (p + EuclideanSpace.single 0 δ : E3) 2 = p 2 := by simp
lemma C20 (p : E3) (δ : ℝ) : (p + EuclideanSpace.single 2 δ : E3) 0 = p 0 := by simp
lemma C21 (p : E3) (δ : ℝ) : (p + EuclideanSpace.single 2 δ : E3) 1 = p 1 := by simp
lemma C22 (p : E3) (δ : ℝ) : (p + EuclideanSpace.single 2 δ : E3) 2 = p 2 + δ := by simp

lemma thin_exist (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Fin 6 → Set E3, (∀ i, IsThinCoin ε (C i)) ∧
        ∀ i j, i ≠ j → (C i ∩ C j).Nonempty ∧
          Disjoint (interior (C i)) (interior (C j)) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨TC (Real.sqrt 3) ε, fun k => ⟨_, iso 1 0 _ _ _ (by norm_num), rfl⟩, ?_⟩
  intro i j hij
  have h1 := f1 _ hs i j
  have h2 := f2 ε hε i j
  refine ⟨⟨!₂[(px i + px j) / 2, (py (Real.sqrt 3) i + py (Real.sqrt 3) j) / 2,
      (hz ε i + hz ε j) / 2], ?_, ?_⟩, ?_⟩
  · rw [mem_TC, V0, V1, V2, abs_le]
    exact ⟨by nlinarith [h1], by constructor <;> linarith [h2.1, h2.2]⟩
  · rw [mem_TC, V0, V1, V2, abs_le]
    exact ⟨by nlinarith [h1], by constructor <;> linarith [h2.1, h2.2]⟩
  · rw [Set.disjoint_left]
    intro p hpi hpj
    have hp : p ∈ interior (TC (Real.sqrt 3) ε i ∩ TC (Real.sqrt 3) ε j) := by
      rw [interior_inter]
      exact ⟨hpi, hpj⟩
    have hp' := interior_subset hp
    rw [Set.mem_inter_iff, mem_TC, mem_TC] at hp'
    rcases f3 _ hs ε i j hij with hP | hH | hH
    · obtain ⟨δ, hδ, hq⟩ := shift hp 0
      rw [Set.mem_inter_iff, mem_TC, mem_TC, C00, C01, C02] at hq
      have e1 := eq_mid hp'.1.1 hp'.2.1 hP
      have e2 := eq_mid hq.1.1 hq.2.1 hP
      linarith
    · obtain ⟨δ, hδ, hq⟩ := shift hp 2
      rw [Set.mem_inter_iff, mem_TC, mem_TC, C20, C21, C22] at hq
      have a1 := abs_le.mp hp'.1.2
      have a2 := abs_le.mp hp'.2.2
      have b1 := abs_le.mp hq.1.2
      have b2 := abs_le.mp hq.2.2
      linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
    · obtain ⟨δ, hδ, hq⟩ := shift hp 2
      rw [Set.mem_inter_iff, mem_TC, mem_TC, C20, C21, C22] at hq
      have a1 := abs_le.mp hp'.1.2
      have a2 := abs_le.mp hp'.2.2
      have b1 := abs_le.mp hq.1.2
      have b2 := abs_le.mp hq.2.2
      linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]

end OMA.P_mo_198847_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198847_c2.main) := by
  rintro ⟨ε₀, hε₀, h⟩
  exact h (ε₀ / 2) (by linarith) (by linarith)
    (OMA.P_mo_198847_c2.thin_exist (ε₀ / 2) (by linarith))

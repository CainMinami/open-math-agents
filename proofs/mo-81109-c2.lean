import OMAStatements.S_mo_81109_c2

namespace OMA.S_mo_81109_c2
open MvPolynomial
variable {n : ℕ} {A : Fin n → Point} {S : Finset (Fin n)}
  {w : Fin n → ℝ} {z : Fin n → ℤ}

private def SignTest (A : Fin n → Point) (S : Finset (Fin n)) (w : Fin n → ℝ) :=
  ∀ z, Relation A z → (∀ i ∉ S, 0 ≤ z i) →
    0 ≤ weight w z ∧ (weight w z = 0 → ∀ i ∉ S, z i = 0)

private theorem relNeg (h : Relation A z) : Relation A (-z) := by
  unfold Relation at *
  simp [neg_mul, Finset.sum_neg_distrib, h.1, h.2.1, h.2.2]

private theorem wtNeg : weight w (-z) = -weight w z := by
  simp [weight, neg_mul, Finset.sum_neg_distrib]

private theorem vanish {x : Fin n → ℂ} (hx : ∀ i ∉ S, x i = 0)
    (h : ¬ ∀ i ∉ S, z i ≤ 0) : eval x (term z) = 0 := by
  push Not at h
  obtain ⟨i, hi, hz⟩ := h
  rw [term, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [map_pow, eval_X, hx i hi, zero_pow (by omega : (z i).toNat ≠ 0)]

private theorem fromSign (h : SignTest A S w) :
    cellVariety A S ⊆ initialVariety A w := by
  rintro x ⟨hx, he⟩ z hz
  have hp (ht : ∀ i ∉ S, z i ≤ 0) :
      weight w z ≤ 0 ∧ (weight w z = 0 → ∀ i ∉ S, z i = 0) := by
    simpa [wtNeg] using h (-z) (relNeg hz) (by simpa using ht)
  unfold initial
  split_ifs with h₁ h₂
  · exact vanish hx fun ht => h₁.not_ge (hp ht).1
  · rw [map_neg, neg_eq_zero]
    apply vanish hx
    intro ht
    exact h₂.not_ge (h z hz (by simpa using ht)).1
  · have hw : weight w z = 0 := by linarith
    by_cases hs : ∀ i ∉ S, z i = 0
    · exact he z hz hs
    rw [map_sub, vanish hx (fun ht => hs ((hp ht).2 hw))]
    rw [vanish (z := -z) hx (fun ht => hs ((h z hz (by simpa using ht)).2 hw)), sub_zero]

private def mark (S : Finset (Fin n)) (i : Fin n) : ℂ := if i ∈ S then 1 else 0

private theorem markEval (ht : ∀ i ∉ S, z i ≤ 0) :
    eval (mark S) (term z) = 1 := by
  rw [term, map_prod]
  apply Finset.prod_eq_one
  intro i _
  rw [map_pow, eval_X]
  by_cases hi : i ∈ S
  · simp [mark, hi]
  · rw [Int.toNat_eq_zero.mpr (ht i hi), pow_zero]

private theorem toSign (h : cellVariety A S ⊆ initialVariety A w) :
    SignTest A S w := by
  have hm : ∀ i ∉ S, mark S i = 0 := fun i hi => if_neg hi
  have hc : mark S ∈ cellVariety A S := by
    refine ⟨hm, ?_⟩
    intro z _ hs
    rw [map_sub, markEval (fun i hi => (hs i hi).le),
      markEval (z := -z) (by intro i hi; simp [hs i hi]), sub_self]
  intro z hz ht
  have he := h hc z hz
  have hn : eval (mark S) (term (-z)) = 1 := markEval (by simpa using ht)
  unfold initial at he
  have hw : 0 ≤ weight w z := by
    by_contra! hnw
    simp [hnw, hnw.not_gt, hn] at he
  refine ⟨hw, ?_⟩
  intro hw0 i hi
  by_contra hne
  have hv : eval (mark S) (term z) = 0 :=
    vanish hm fun ht' => hne (le_antisymm (ht' i hi) (ht i hi))
  simp [hw0, hv, hn] at he

private theorem planeSign (p q r : ℝ)
    (hl : ∀ i, (i ∈ S → p * (A i).1 + q * (A i).2 + r = w i) ∧
      (i ∉ S → p * (A i).1 + q * (A i).2 + r < w i)) : SignTest A S w := by
  rintro z ⟨h₀,h₁,h₂⟩ hz
  have e₀ : ∑ i, (z i : ℝ) = 0 := by exact_mod_cast h₀
  have e₁ : ∑ i, (z i : ℝ) * (A i).1 = 0 := by exact_mod_cast h₁
  have e₂ : ∑ i, (z i : ℝ) * (A i).2 = 0 := by exact_mod_cast h₂
  let d := fun i => w i - (p * (A i).1 + q * (A i).2 + r)
  have eq : weight w z = ∑ i, (z i : ℝ) * d i := by
    calc
      _ = weight w z - p * (∑ i, (z i : ℝ) * (A i).1) - q * (∑ i, (z i : ℝ) * (A i).2) - r * (∑ i, (z i : ℝ)) := by simp [e₁, e₂, e₀]
      _ = _ := by
        simp only [weight, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [d]
        ring
  have nn : ∀ i ∈ Finset.univ, 0 ≤ (z i : ℝ) * d i := by
    intro i _
    by_cases hi : i ∈ S
    · simp [d, (hl i).1 hi]
    · exact mul_nonneg (by exact_mod_cast hz i hi) (sub_nonneg.mpr ((hl i).2 hi).le)
  rw [eq]
  refine ⟨Finset.sum_nonneg nn, ?_⟩
  intro he i hi
  by_contra hne
  have hpos : 0 < (z i : ℝ) := by exact_mod_cast lt_of_le_of_ne (hz i hi) (Ne.symm hne)
  exact (Finset.sum_pos' nn ⟨i, Finset.mem_univ i,
    mul_pos hpos (sub_pos.mpr ((hl i).2 hi))⟩).ne' he

private def dep (A : Fin n → Point) (a b c i : Fin n) : Fin n → ℤ :=
  Pi.single i (area (A a) (A b) (A c)) -
  Pi.single a (area (A i) (A b) (A c)) -
  Pi.single b (area (A a) (A i) (A c)) -
  Pi.single c (area (A a) (A b) (A i))

private theorem depRel (a b c i : Fin n) : Relation A (dep A a b c i) := by
  simp [Relation, dep, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul]
  unfold area
  constructor
  · ring
  constructor <;> ring

private theorem depWeight (a b c i : Fin n) :
    weight w (dep A a b c i) =
    area (A a) (A b) (A c) * w i - area (A i) (A b) (A c) * w a -
    area (A a) (A i) (A c) * w b - area (A a) (A b) (A i) * w c := by
  simp [weight, dep, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, apply_ite Int.cast]

private theorem signPlane (h : SignTest A S w) (a b c : Fin n)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : 0 < area (A a) (A b) (A c)) :
    ∃ p q r : ℝ, ∀ i, (i ∈ S → p * (A i).1 + q * (A i).2 + r = w i) ∧
      (i ∉ S → p * (A i).1 + q * (A i).2 + r < w i) := by
  let x := fun j => ((A j).1 : ℝ)
  let y := fun j => ((A j).2 : ℝ)
  let D : ℝ := area (A a) (A b) (A c)
  have hD : 0 < D := by unfold D; exact_mod_cast hd
  let p := ((y b - y c)*w a + (y c - y a)*w b + (y a - y b)*w c) / D
  let q := ((x c - x b)*w a + (x a - x c)*w b + (x b - x a)*w c) / D
  let r := ((x b*y c - x c*y b)*w a + (x c*y a - x a*y c)*w b +
    (x a*y b - x b*y a)*w c) / D
  refine ⟨p, q, r, ?_⟩
  intro i
  have eq : weight w (dep A a b c i) = D * (w i - (p*x i + q*y i + r)) := by
    rw [depWeight]
    change D * w i - _ - _ - _ = _
    dsimp only [p, q, r]
    field_simp
    dsimp [x, y, area, D]
    push_cast
    ring
  have out (j : Fin n) (hj : j ∉ S) :
      dep A a b c i j = if j = i then area (A a) (A b) (A c) else 0 := by
    simp [dep, Pi.single_apply, show j ≠ a from fun e => hj (e ▸ ha),
      show j ≠ b from fun e => hj (e ▸ hb), show j ≠ c from fun e => hj (e ▸ hc)]
  have hs := h _ (depRel a b c i) (by
    intro j hj
    rw [out j hj]
    split <;> omega)
  constructor
  · intro hi
    have hn := (h _ (relNeg (depRel a b c i)) (by
      intro j hj
      simp [out j hj, show j ≠ i from fun e => hj (e ▸ hi)])).1
    rw [wtNeg, neg_nonneg] at hn
    have he := le_antisymm hn hs.1
    rw [eq] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hD.ne')).symm
  · intro hi
    have hp : 0 < weight w (dep A a b c i) := by
      refine lt_of_le_of_ne hs.1 fun he => ?_
      have hz := hs.2 he.symm i hi
      rw [out i hi, if_pos rfl] at hz
      exact hd.ne' hz
    rw [eq] at hp
    exact sub_pos.mp (pos_of_mul_pos_right hp hD.le)

end OMA.S_mo_81109_c2

open OMA.S_mo_81109_c2

theorem OMA.solution : type_of% @OMA.S_mo_81109_c2.main := by
  intro n A T h
  apply not_congr
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    intro S hs
    obtain ⟨p,q,r,hl⟩ := hw S hs
    exact fromSign (planeSign p q r hl)
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    intro S hs
    obtain ⟨a,ha,b,hb,c,hc,hd⟩ := h.2.2.1 S hs
    exact signPlane (toSign (hw S hs)) a b c ha hb hc hd

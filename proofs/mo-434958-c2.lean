import OMAStatements.S_mo_434958_c2

-- Problem: mo-434958-c2
-- Upstream: open-math-agents statements/mo-434958-c2.lean (declaration OMA.S_mo_434958_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Take `δ = 2 / 9`. For `0 < c₁, c₂ < 2 / 9` and `D : ℕ`, set `d = max D 4`,
`u = (2/3, 2/3, 1/3, 0, ..., 0)`, and `v = (1/3, 1/3, -2/3, √(1/3), 0, ..., 0)`.
Then `dot u u = dot v v = 1`, `dot u v = 2 / 9 > c₁`, `(event u c₂).Nonempty`, and
factoring `Cube d ≃ (Fin (d - 4) → Bool) × (Fin 4 → Bool)` shows
`∑ z ∈ event u c₂, proj v z = 0`, refuting any `L > 0`.
-/

namespace OMA.P1

open OMA.S_mo_434958_c2

private noncomputable def uVec (d : ℕ) : Fin d → ℝ :=
  fun i =>
    if i.val = 0 then 2 / 3
    else if i.val = 1 then 2 / 3
    else if i.val = 2 then 1 / 3
    else 0

private noncomputable def vVec (d : ℕ) : Fin d → ℝ :=
  fun i =>
    if i.val = 0 then 1 / 3
    else if i.val = 1 then 1 / 3
    else if i.val = 2 then -(2 / 3)
    else if i.val = 3 then Real.sqrt (1 / 3)
    else 0

private lemma sum_first4 {d : ℕ} (hd : 4 ≤ d) (f : Fin d → ℝ)
    (hzero : ∀ i : Fin d, 4 ≤ i.val → f i = 0) :
    (∑ i : Fin d, f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let i2 : Fin d := ⟨2, by omega⟩
  let i3 : Fin d := ⟨3, by omega⟩
  let S : Finset (Fin d) := {i0, i1, i2, i3}
  have hsub : (∑ i : Fin d, f i) = ∑ i ∈ S, f i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hiS
    apply hzero i
    by_contra hlt
    have : i = i0 ∨ i = i1 ∨ i = i2 ∨ i = i3 := by
      simp only [i0, i1, i2, i3, Fin.ext_iff]; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [S] at hiS
  rw [hsub]
  have h0 : i0 ∉ ({i1, i2, i3} : Finset (Fin d)) := by simp [i0, i1, i2, i3, Fin.ext_iff]
  have h1 : i1 ∉ ({i2, i3} : Finset (Fin d)) := by simp [i1, i2, i3, Fin.ext_iff]
  have h2 : i2 ∉ ({i3} : Finset (Fin d)) := by simp [i2, i3, Fin.ext_iff]
  dsimp only [S]
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

private lemma dot_u_u {d : ℕ} (hd : 4 ≤ d) : dot (uVec d) (uVec d) = 1 := by
  unfold dot
  rw [sum_first4 hd]
  · simp [uVec]; norm_num
  · intro i hi
    have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    simp [uVec, h0, h1, h2]

private lemma dot_v_v {d : ℕ} (hd : 4 ≤ d) : dot (vVec d) (vVec d) = 1 := by
  unfold dot
  rw [sum_first4 hd]
  · have hsq : Real.sqrt (1 / 3) * Real.sqrt (1 / 3) = 1 / 3 :=
      Real.mul_self_sqrt (by norm_num)
    have h0 : vVec d ⟨0, by omega⟩ = 1 / 3 := by simp [vVec]
    have h1 : vVec d ⟨1, by omega⟩ = 1 / 3 := by simp [vVec]
    have h2 : vVec d ⟨2, by omega⟩ = -(2 / 3) := by simp [vVec]
    have h3 : vVec d ⟨3, by omega⟩ = Real.sqrt (1 / 3) := by simp [vVec]
    rw [h0, h1, h2, h3, hsq]
    norm_num
  · intro i hi
    have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    simp [vVec, h0, h1, h2, h3]

private lemma dot_u_v {d : ℕ} (hd : 4 ≤ d) : dot (uVec d) (vVec d) = 2 / 9 := by
  unfold dot
  rw [sum_first4 hd]
  · simp [uVec, vVec]; norm_num
  · intro i hi
    have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    simp [uVec, h0, h1, h2]

private lemma proj_u_eq {d : ℕ} (hd : 4 ≤ d) (z : Cube d) :
    proj (uVec d) z =
      (2 / 3) * (if z ⟨0, by omega⟩ then 1 else -1) +
      (2 / 3) * (if z ⟨1, by omega⟩ then 1 else -1) +
      (1 / 3) * (if z ⟨2, by omega⟩ then 1 else -1) := by
  unfold proj dot
  rw [sum_first4 hd]
  · dsimp only [uVec]; norm_num
  · intro i hi
    have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    simp [uVec, h0, h1, h2]

private lemma proj_v_eq {d : ℕ} (hd : 4 ≤ d) (z : Cube d) :
    proj (vVec d) z =
      (1 / 3) * (if z ⟨0, by omega⟩ then 1 else -1) +
      (1 / 3) * (if z ⟨1, by omega⟩ then 1 else -1) -
      (2 / 3) * (if z ⟨2, by omega⟩ then 1 else -1) +
      Real.sqrt (1 / 3) * (if z ⟨3, by omega⟩ then 1 else -1) := by
  unfold proj dot
  rw [sum_first4 hd]
  · have h0 : vVec d ⟨0, by omega⟩ = 1 / 3 := by simp [vVec]
    have h1 : vVec d ⟨1, by omega⟩ = 1 / 3 := by simp [vVec]
    have h2 : vVec d ⟨2, by omega⟩ = -(2 / 3) := by simp [vVec]
    have h3 : vVec d ⟨3, by omega⟩ = Real.sqrt (1 / 3) := by simp [vVec]
    rw [h0, h1, h2, h3]
    ring
  · intro i hi
    have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    simp [vVec, h0, h1, h2, h3]

private lemma mem_event_u_iff {d : ℕ} (hd : 4 ≤ d) {c₂ : ℝ}
    (hc0 : 0 < c₂) (hc1 : c₂ < 2 / 9) (z : Cube d) :
    z ∈ event (uVec d) c₂ ↔
      ((z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = true) ∨
       (z ⟨0, by omega⟩ = true ∧ z ⟨2, by omega⟩ = true) ∨
       (z ⟨1, by omega⟩ = true ∧ z ⟨2, by omega⟩ = true)) := by
  rw [event, Finset.mem_filter, proj_u_eq hd z]
  simp only [Finset.mem_univ, true_and]
  cases h0 : z ⟨0, by omega⟩ <;> cases h1 : z ⟨1, by omega⟩ <;> cases h2 : z ⟨2, by omega⟩ <;>
    simp <;> linarith

private lemma sum_proj_v_zero {d : ℕ} (hd : 4 ≤ d) {c₂ : ℝ}
    (hc0 : 0 < c₂) (hc1 : c₂ < 2 / 9) :
    (∑ z ∈ event (uVec d) c₂, proj (vVec d) z) = 0 := by
  let equiv : Cube d ≃ (Fin (d - 4) → Bool) × (Fin 4 → Bool) :=
    { toFun := fun z => (fun j => z ⟨j.val + 4, by omega⟩, fun i => z ⟨i.val, by omega⟩)
      invFun := fun p k =>
        if hk : k.val < 4 then p.2 ⟨k.val, hk⟩ else p.1 ⟨k.val - 4, by omega⟩
      left_inv := fun z => by
        ext k
        by_cases hk : k.val < 4
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun p => by
        rcases p with ⟨p1, p2⟩
        ext i
        · have hnot : ¬ (i.val + 4 < 4) := by omega
          change (if hk : i.val + 4 < 4 then p2 ⟨i.val + 4, hk⟩ else p1 ⟨i.val + 4 - 4, _⟩) = p1 i
          rw [dif_neg hnot]
          simp
        · change (if hk : i.val < 4 then p2 ⟨i.val, hk⟩ else p1 ⟨i.val - 4, _⟩) = p2 i
          rw [dif_pos i.isLt] }
  have hrew : (∑ z ∈ event (uVec d) c₂, proj (vVec d) z) =
      ∑ z : Cube d, (if z ∈ event (uVec d) c₂ then proj (vVec d) z else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hrew, Fintype.sum_equiv equiv _ (fun p =>
    if equiv.symm p ∈ event (uVec d) c₂ then proj (vVec d) (equiv.symm p) else 0)
    (fun z => by simp)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro tail _
  have hp_eval : ∀ p1 : Fin 4 → Bool,
      (if equiv.symm (tail, p1) ∈ event (uVec d) c₂ then
        proj (vVec d) (equiv.symm (tail, p1)) else 0) =
      if ((p1 0 = true ∧ p1 1 = true) ∨ (p1 0 = true ∧ p1 2 = true) ∨ (p1 1 = true ∧ p1 2 = true))
      then
        ((1 / 3) * (if p1 0 then 1 else -1) +
         (1 / 3) * (if p1 1 then 1 else -1) -
         (2 / 3) * (if p1 2 then 1 else -1) +
         Real.sqrt (1 / 3) * (if p1 3 then 1 else -1))
      else 0 := by
    intro p1
    have hbit0 : equiv.symm (tail, p1) ⟨0, by omega⟩ = p1 0 := rfl
    have hbit1 : equiv.symm (tail, p1) ⟨1, by omega⟩ = p1 1 := rfl
    have hbit2 : equiv.symm (tail, p1) ⟨2, by omega⟩ = p1 2 := rfl
    have hbit3 : equiv.symm (tail, p1) ⟨3, by omega⟩ = p1 3 := rfl
    simp only [mem_event_u_iff hd hc0 hc1, proj_v_eq hd, hbit0, hbit1, hbit2, hbit3]
  simp_rw [hp_eval]
  let bEquiv : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool :=
    { toFun := fun p => (p 0, p 1, p 2, p 3)
      invFun := fun q i =>
        if i.val = 0 then q.1
        else if i.val = 1 then q.2.1
        else if i.val = 2 then q.2.2.1
        else q.2.2.2
      left_inv := fun p => by
        ext i; fin_cases i <;> rfl
      right_inv := fun ⟨b0, b1, b2, b3⟩ => rfl }
  refine (Fintype.sum_equiv bEquiv _ (fun q =>
    if ((q.1 = true ∧ q.2.1 = true) ∨ (q.1 = true ∧ q.2.2.1 = true) ∨ (q.2.1 = true ∧ q.2.2.1 = true))
    then
      ((1 / 3) * (if q.1 then 1 else -1) +
       (1 / 3) * (if q.2.1 then 1 else -1) -
       (2 / 3) * (if q.2.2.1 then 1 else -1) +
       Real.sqrt (1 / 3) * (if q.2.2.2 then 1 else -1))
    else 0) (fun p => rfl)).trans ?_
  simp [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem sol_aux :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < δ → 0 < c₂ → c₂ < δ →
      ∀ D : ℕ, ¬ ∃ L : ℝ, 0 < L ∧
        ∀ d : ℕ, D ≤ d → ∀ u v : Fin d → ℝ,
          dot u u = 1 → dot v v = 1 → c₁ ≤ dot u v → (event u c₂).Nonempty →
          L ≤ (∑ z ∈ event u c₂, proj v z) / ((event u c₂).card : ℝ) := by
  refine ⟨2 / 9, by norm_num, ?_⟩
  intro c₁ c₂ hc1_pos hc1_lt hc2_pos hc2_lt D
  rintro ⟨L, hL_pos, hL⟩
  let d : ℕ := max D 4
  have hd_D : D ≤ d := le_max_left D 4
  have hd_4 : 4 ≤ d := le_max_right D 4
  have hne : (event (uVec d) c₂).Nonempty := by
    refine ⟨fun _ => true, ?_⟩
    rw [mem_event_u_iff hd_4 hc2_pos hc2_lt]
    simp
  have hspec := hL d hd_D (uVec d) (vVec d)
    (dot_u_u hd_4) (dot_v_v hd_4) (le_trans (le_of_lt hc1_lt) (le_of_eq (dot_u_v hd_4).symm)) hne
  rw [sum_proj_v_zero hd_4 hc2_pos hc2_lt, zero_div] at hspec
  linarith

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_434958_c2.main := OMA.P1.sol_aux

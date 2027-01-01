import OMAStatements.S_mo_354319

open OMA.S_mo_354319

namespace Layers
variable {m : ℕ}
private abbrev V (m : ℕ) := Fin (4 * (m + 1))

-- At each level there are two points and two selectors. Selectors form
-- a clique. A selector allows its matching point or the previous pair.
private def fits (x y : ℕ) : Prop :=
  (x % 4 < 2 ∧ y % 4 < 2 ∧ x / 4 = y / 4) ∨
  (x % 4 < 2 ∧ 2 ≤ y % 4 ∧ (x + 2 = y ∨ x / 4 + 1 = y / 4)) ∨
  (y % 4 < 2 ∧ 2 ≤ x % 4 ∧ (y + 2 = x ∨ y / 4 + 1 = x / 4))

private def graph (m : ℕ) : SimpleGraph (V m) where
  Adj x y := x ≠ y ∧ ¬fits x.val y.val
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, fun f => h.2 (by unfold fits at f ⊢; omega)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def p (m k : ℕ) (hk : k ≤ m) (i : ℕ) (hi : i < 4) : V m :=
  ⟨4*k+i, by omega⟩

private def W (m : ℕ) (v : V m) : ℕ :=
  if v.val % 4 < 2 then 2^(v.val / 4) else 2^(m+1) - 2^(v.val / 4)

private lemma wp (k : ℕ) (hk : k ≤ m) (i : ℕ) (hi : i < 4) :
    W m (p m k hk i hi) = if i < 2 then 2^k else 2^(m+1) - 2^k := by
  simp only [W, p, show (4*k+i)%4 = i by omega, show (4*k+i)/4 = k by omega]

private lemma cover (S : Finset (V m)) (h : (graph m).IsIndepSet (S : Set _)) :
    ∑ v ∈ S, W m v ≤ 2^(m+1) := by
  have compat (x : V m) (hx : x ∈ S) (y : V m) (hy : y ∈ S) :
      x.val = y.val ∨ fits x.val y.val := by
    by_contra! e
    exact h hx hy (Fin.ne_of_val_ne e.1) ⟨Fin.ne_of_val_ne e.1, e.2⟩
  by_cases hs : ∃ z ∈ S, 2 ≤ z.val % 4
  · obtain ⟨z,hz,hsel⟩ := hs
    let k := z.val / 4
    have hk : k ≤ m := by unfold k; omega
    have hw : W m z = 2^(m+1) - 2^k := if_neg (by omega)
    have hpow : 2^k ≤ 2^(m+1) := Nat.pow_le_pow_right (by decide) (by omega)
    by_cases ha : ∃ x ∈ S, x.val + 2 = z.val
    · obtain ⟨x,hx,he⟩ := ha
      have sub : S ⊆ {z,x} := by
        intro y hy
        have a := compat z hz y hy
        have b := compat x hx y hy
        unfold fits at a b
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      have wx : W m x = 2^k := by
        rw [W, if_pos (by omega), show x.val / 4 = k by unfold k; omega]
      apply le_trans (Finset.sum_le_sum_of_subset sub)
      rw [Finset.sum_pair (show z ≠ x by intro e; subst x; omega), hw, wx]
      omega
    · let j := k - 1
      have hj : j ≤ m := by unfold j; omega
      by_cases hk0 : k = 0
      · have sub : S ⊆ {z} := by
          intro y hy
          have a := compat z hz y hy
          have b : y.val + 2 ≠ z.val := fun e => ha ⟨y,hy,e⟩
          unfold fits at a
          unfold k at hk0
          rw [Finset.mem_singleton, Fin.ext_iff]
          omega
        apply le_trans (Finset.sum_le_sum_of_subset sub)
        rw [Finset.sum_singleton, hw]
        exact Nat.sub_le _ _
      have sub : S ⊆ {z,p m j hj 0 (by decide),p m j hj 1 (by decide)} := by
        intro y hy
        have a := compat z hz y hy
        have b : y.val + 2 ≠ z.val := fun e => ha ⟨y,hy,e⟩
        unfold fits at a
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p, j, k]
        unfold k at hk0
        omega
      apply le_trans (Finset.sum_le_sum_of_subset sub)
      have hd : 2^k = 2^j * 2 := by rw [← pow_succ, show j + 1 = k by unfold j; omega]
      simp (disch := simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p]; omega)
        only [Finset.sum_insert, Finset.sum_singleton, hw, wp, if_pos (show 0 < 2 by decide), if_pos (show 1 < 2 by decide)]
      omega
  · by_cases hn : S.Nonempty
    · obtain ⟨x,hx⟩ := hn
      let k := x.val / 4
      have hk : k ≤ m := by unfold k; omega
      push Not at hs
      have sub : S ⊆ {p m k hk 0 (by decide),p m k hk 1 (by decide)} := by
        intro y hy
        have a := compat x hx y hy
        have b := hs x hx
        have c := hs y hy
        unfold fits at a
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p, k]
        omega
      apply le_trans (Finset.sum_le_sum_of_subset sub)
      rw [Finset.sum_pair (by simp [p]), wp, wp, if_pos (by decide), if_pos (by decide),
        ← mul_two, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
private lemma double (w : V m → ℕ) (ho : optima (graph m) w = optima (graph m) (W m))
    (k : ℕ) (hk : k+1 ≤ m) (i : ℕ) (hi : i < 2) :
    w (p m (k+1) hk i (by omega)) =
      w (p m k (by omega) 0 (by decide)) + w (p m k (by omega) 1 (by decide)) := by
  let z := p m (k+1) hk (i+2) (by omega)
  let x := p m (k+1) hk i (by omega)
  let a := p m k (by omega) 0 (by decide)
  let b := p m k (by omega) 1 (by decide)
  have hz : W m z = 2^(m+1) - 2^(k+1) := (wp _ hk _ _).trans (if_neg (by omega))
  have hpow : 2^(k+1) ≤ 2^(m+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have best (S : Finset (V m)) (h : (graph m).IsIndepSet (S : Set _))
      (hs : ∑ v ∈ S, W m v = 2^(m+1)) : S ∈ optima (graph m) w := by
    rw [ho]
    exact ⟨h,fun T ht => (cover T ht).trans_eq hs.symm⟩
  have one : {z,x} ∈ optima (graph m) w := by
    apply best
    · intro u hu v hv e he
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      apply he.2
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
        first | exact (e rfl).elim | (simp only [fits, z, x, p]; omega)
    · rw [Finset.sum_pair (by simp [z,x,p]), hz, show W m x = 2^(k+1) from
        (wp _ hk _ _).trans (if_pos hi), Nat.sub_add_cancel hpow]
  have two : {z,a,b} ∈ optima (graph m) w := by
    apply best
    · intro u hu v hv e he
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      apply he.2
      rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
        first | exact (e rfl).elim | (simp only [fits, z, a, b, p]; omega)
    · rw [Finset.sum_insert (by simp [z,a,b,p,Fin.ext_iff]; omega),
        Finset.sum_pair (by simp [a,b,p]), hz]
      unfold a b
      rw [wp, wp, if_pos (by decide), if_pos (by decide), ← mul_two, ← pow_succ,
        Nat.sub_add_cancel hpow]
  have H := le_antisymm (two.2 _ one.1) (one.2 _ two.1)
  rw [Finset.sum_pair (by simp [z,x,p]), Finset.sum_insert (by simp [z,a,b,p,Fin.ext_iff]; omega),
    Finset.sum_pair (by simp [a,b,p])] at H
  exact Nat.add_left_cancel H

end Layers
open Layers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354319.main) := by
  rintro ⟨B, _, hs, hb⟩
  obtain ⟨N,hN⟩ := hs 5 (by decide)
  let m := N + 5
  obtain ⟨w, hw, ho⟩ := hb _ (graph m) (W m) (by
    intro v
    unfold W
    split
    · positivity
    · exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have lower (k : ℕ) (hk : k ≤ m) (i : ℕ) (hi : i < 2) :
      2^k ≤ w (p m k hk i (by omega)) := by
    induction k generalizing i with
    | zero => exact (hw _).1
    | succ k ih =>
      rw [double w ho k hk i hi, pow_succ, mul_two]
      exact Nat.add_le_add (ih (by omega) 0 (by decide)) (ih (by omega) 1 (by decide))
  have bound := (lower m le_rfl 0 (by decide)).trans (hw _).2
  have e := (Nat.pow_le_pow_left bound 5).trans (hN _ (by unfold m; omega))
  rw [← pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at e
  unfold m at e
  omega


import OMAStatements.S_oeis_a008368
import Mathlib.Tactic

namespace OMA.P_oeis_a008368

open OMA.S_oeis_a008368 PowerSeries

private lemma fcc_bound {k p} (h : FccReachable k p) : 2 ∣ p.1 + p.2.1 + p.2.2 ∧
    p.2.2.natAbs ≤ k ∧ p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs ≤ 2 * k := by
  induction h with
  | zero => simp
  | step _ hs ih =>
    rcases hs with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

private lemma fcc_rep (v : ℤ × ℤ × ℤ) (hv : ∀ p, IsFccStep p (p + v)) (j : ℕ) {k p}
    (h : FccReachable k p) : FccReachable (k + j) (p + j • v) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [succ_nsmul, ← add_assoc p]
    exact .step ih (hv _)

private lemma atFccDist_iff (n x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) :
    AtFccDist n (x, y, z) ↔ (x + y + z) % 2 = 0 ∧ max z ((x + y + z) / 2) = n := by
  have hr : (x + y + z) % 2 = 0 → FccReachable (max z ((x + y + z) / 2)) (x, y, z) := fun he => by
    let a := (x + y - z) / 2
    let d := (z - x - y) / 2
    convert fcc_rep (-1, 0, 1) (fun _ => by simp [IsFccStep]) d <|
      fcc_rep (0, 1, 1) (fun _ => by simp [IsFccStep]) (y - a) <|
      fcc_rep (1, 0, 1) (fun _ => by simp [IsFccStep]) (x - a + d) <|
      fcc_rep (1, 1, 0) (fun _ => by simp [IsFccStep]) a .zero using 1
    · omega
    · simp [Prod.ext_iff]
      omega
  have hb : ∀ k, FccReachable k (x, y, z) →
      (x + y + z) % 2 = 0 ∧ max z ((x + y + z) / 2) ≤ k := fun k h => by
    have := fcc_bound h
    dsimp only at this
    omega
  refine ⟨fun ⟨h, hmin⟩ => ?_,
    fun ⟨h1, h2⟩ => ⟨h2 ▸ hr h1, fun k hk h => by have := hb _ h; omega⟩⟩
  have h1 := hb _ h
  exact ⟨h1.1, h1.2.antisymm (not_lt.1 fun hlt => hmin _ hlt (hr h1.1))⟩

private noncomputable def ind (P : ℕ → Prop) [DecidablePred P] : PowerSeries ℤ :=
  mk fun n => if P n then 1 else 0

private lemma one_sub_mul_ind (d : ℕ) (hd : 0 < d) :
    (1 - (X : PowerSeries ℤ) ^ d) * ind (d ∣ ·) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_one, coeff_X_pow_mul']
  simp only [ind, coeff_mk]
  rcases eq_or_ne n 0 with rfl | h0
  · simp [hd.ne']
  rcases le_or_gt d n with h | h
  · simp [h, h0, Nat.dvd_sub_iff_left h dvd_rfl]
  · simp [h.not_ge, h0, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) h]

private lemma coeff_ind (P Q R : ℕ → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (n : ℕ) : coeff n (ind P * ind Q * ind R) =
      (((Finset.antidiagonal n).sigma fun p => Finset.antidiagonal p.1).filter
        fun t => (P t.2.1 ∧ Q t.2.2) ∧ R t.1.2).card := by
  simp only [ind, coeff_mul, coeff_mk, Finset.sum_mul, Finset.sum_sigma', ite_zero_mul_ite_zero,
    mul_one]
  rw [Finset.sum_boole]

private lemma prove_main :
    ((1 - X) * (1 - X ^ 2) ^ 2 * (1 - X ^ 3)) *
      mk (fun n => (A008368 n : ℤ)) =
      1 - X ^ 5 := by
  have hA : mk (fun n => (A008368 n : ℤ)) = ind (2 ∣ ·) * ind (1 ∣ ·) * ind (2 ∣ ·) +
      (ind (3 ∣ ·) - 1) * ind (2 ∣ ·) * ind (1 ∣ ·) := by
    have h3 : ind (3 ∣ ·) - 1 = ind fun i => 3 ∣ i ∧ 0 < i := by
      ext (_|i) <;> simp [ind]
    ext n
    let F := (Finset.Iic (n, n, n)).filter fun t : ℕ × ℕ × ℕ => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      (t.1 + t.2.1 + t.2.2) % 2 = 0 ∧ max t.2.2 ((t.1 + t.2.1 + t.2.2) / 2) = n
    have hF : A008368 n = F.card := by
      rw [A008368, ← Set.ncard_coe_finset]
      congr 1
      ext ⟨x, y, z⟩
      simp [F, Prod.le_def]
      grind [atFccDist_iff]
    rw [coeff_mk, hF, ← F.card_filter_add_card_filter_not (fun t => t.2.2 = n), Nat.cast_add,
      map_add, h3, coeff_ind, coeff_ind]
    congr 2
    · refine Finset.card_nbij'
        (fun t => ⟨(t.1 + t.2.1, n - t.1 - t.2.1), (2 * t.1, t.2.1 - t.1)⟩)
        (fun s => (s.2.1 / 2, s.2.1 / 2 + s.2.2, n)) ?_ ?_ ?_ ?_ <;>
        intro t h <;> simp [F, Prod.ext_iff, Sigma.ext_iff, Prod.le_def] at h ⊢ <;> omega
    · refine Finset.card_nbij'
        (fun t => ⟨(3 * (n - t.2.2) + 2 * (t.2.2 - t.2.1), t.2.1 - t.1),
          (3 * (n - t.2.2), 2 * (t.2.2 - t.2.1))⟩)
        (fun s => (n - s.2.1 / 3 - s.2.2 / 2 - s.1.2, n - s.2.1 / 3 - s.2.2 / 2, n - s.2.1 / 3))
        ?_ ?_ ?_ ?_ <;>
        intro t h <;> simp [F, Prod.ext_iff, Sigma.ext_iff, Prod.le_def] at h ⊢ <;> omega
  have h1 := one_sub_mul_ind 1 one_pos
  have h2 := one_sub_mul_ind 2 two_pos
  have h3 := one_sub_mul_ind 3 three_pos
  rw [hA]
  grind

end OMA.P_oeis_a008368

theorem OMA.solution : type_of% @OMA.S_oeis_a008368.main :=
  OMA.P_oeis_a008368.prove_main

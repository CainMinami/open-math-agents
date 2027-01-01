import OMAStatements.S_mo_467929_c2

open Finset OMA.S_mo_467929_c2
namespace DeckFourier
variable {n : ℕ}

private theorem orth (n m : ℕ) :
    (∑ j : Fin (n+1), phase n j ^ m) =
      if n+1 ∣ m then (↑(n+1 : ℕ) : ℂ) else 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (↑(n+1 : ℕ) : ℂ))
  have hz : IsPrimitiveRoot z (n+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have flip (j : Fin (n+1)) : phase n j ^ m = (z ^ m) ^ j.val := by
    change (z ^ j.val) ^ m = _
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [flip]
  rw [Fin.sum_univ_eq_sum_range (fun k => (z ^ m) ^ k)]
  split_ifs with h
  · simp [(hz.pow_eq_one_iff_dvd m).mpr h]
  · rw [geom_sum_eq (mt (hz.pow_eq_one_iff_dvd m).mp h), ← pow_mul,
      Nat.mul_comm, pow_mul, hz.pow_eq_one]
    simp

private theorem kernel (hn : 3 ≤ n) (m : ℕ) (hm : m ≤ n) :
    (∑ j : Fin (n+1), (1 + phase n j ^ 3) / (↑(n+1 : ℕ) : ℂ) * phase n j ^ m) =
      if m = 0 ∨ m = n-2 then 1 else 0 := by
  have a : n+1 ∣ m ↔ m = 0 := by
    constructor
    · intro h
      by_contra h'
      have := Nat.le_of_dvd (by omega : 0 < m) h
      omega
    · rintro rfl
      exact dvd_zero _
  have c : n+1 ∣ 3+m ↔ m = n-2 := by
    constructor
    · intro h
      have l := Nat.le_of_dvd (by omega : 0 < 3+m) h
      have t := Nat.dvd_sub h (dvd_refl (n+1))
      by_contra h'
      have := Nat.le_of_dvd (by omega : 0 < 3+m-(n+1)) t
      omega
    · intro h
      rw [show 3+m = n+1 by omega]
  simp_rw [div_mul_eq_mul_div, add_mul, one_mul, ← pow_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib, orth, orth, if_congr a rfl rfl,
    if_congr c rfl rfl]
  have ne : (↑(n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs <;> first | omega | simp only [zero_add, add_zero, zero_div, div_self ne]

variable (G : SimpleGraph (V n)) (d : Lab n) (b : Tuple n)

private theorem small (i : V n) (p : Lab n) (e : Pos n) :
    cardBit G d b i p e ≤ 1 := by
  unfold cardBit
  split <;> omega

private theorem transform (hn : 3 ≤ n) (W : V n → Lab n → ℂ) :
    (∑ u ∈ Coh G d b, ∏ i, W i (u i)) = spectral G d b W := by
  classical
  unfold spectral Coh
  rw [sum_filter]
  simp_rw [Fintype.prod_sum (κ := fun _ : V n => Lab n), Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (Pos n → Fin (n+1))))]
  apply sum_congr rfl
  intro u _
  have bound (e : Pos n) : hits G d b u e ≤ n := by
    unfold hits
    exact (sum_le_sum (fun i _ => small G d b i (u i) e)).trans (by simp [V])
  have collapse (f : Pos n → Fin (n+1)) :
      (∏ i, W i (u i) * ∏ e, phase n (f e) ^ cardBit G d b i (u i) e) =
      (∏ i, W i (u i)) * ∏ e, phase n (f e) ^ hits G d b u e := by
    rw [prod_mul_distrib, Finset.prod_comm (s := (univ : Finset (V n)))]
    simp_rw [prod_pow_eq_pow_sum, hits]
  simp_rw [collapse, mul_left_comm _ (∏ i, W i (u i)), ← prod_mul_distrib]
  rw [← Finset.mul_sum, ← Fintype.prod_sum
    (fun (e : Pos n) (j : Fin (n+1)) =>
      (1 + phase n j ^ 3) / (↑(n+1 : ℕ) : ℂ) * phase n j ^ hits G d b u e)]
  simp_rw [fun e => kernel hn _ (bound e)]
  rw [prod_boole]
  simp [mul_ite]

private theorem mem (u : Tuple n) : u ∈ Coh G d b ↔
    ∀ e, hits G d b u e = 0 ∨ hits G d b u e = n-2 := by
  simp [Coh]

private theorem boxes (hn : 4 ≤ n) (u : Tuple n) (hu : u ∈ Coh G d b)
    (B : V n → Finset (Lab n)) (hb : ∀ i, u i ∈ B i) :
    (∀ v : Tuple n, (∀ i, v i ∈ B i) → v ∈ Coh G d b) ↔
      ∀ i, ∀ p ∈ B i, cardBit G d b i p = cardBit G d b i (u i) := by
  constructor
  · intro h i p hp
    let v : Tuple n := Function.update u i p
    have hv := h v (by
      intro j
      by_cases hj : j = i
      · subst j
        simpa [v] using hp
      · simpa [v, hj] using hb j)
    funext e
    have hu' := (mem G d b u).mp hu e
    have hv' := (mem G d b v).mp hv e
    unfold hits at hu' hv'
    have eq : ∑ j ∈ univ.erase i, cardBit G d b j (v j) e =
        ∑ j ∈ univ.erase i, cardBit G d b j (u j) e := by
      apply sum_congr rfl
      intro j hj
      rw [show v j = u j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
    rw [← sum_erase_add _ _ (mem_univ i)] at hu' hv'
    rw [eq, show v i = p from Function.update_self ..] at hv'
    have := small G d b i p e
    have := small G d b i (u i) e
    omega
  · intro h v hv
    rw [mem]
    intro e
    have eq : hits G d b v e = hits G d b u e := by
      apply sum_congr rfl
      intro j _
      rw [h j (v j) (hv j)]
    rw [eq]
    exact (mem G d b u).mp hu e

private theorem three (hn : n = 3) (u : Tuple n) : u ∈ Coh G d b ↔
    ∀ e i j, cardBit G d b i (u i) e = 1 → cardBit G d b j (u j) e = 1 → i = j := by
  rw [mem]
  apply forall_congr'
  intro e
  let s := univ.filter fun i => cardBit G d b i (u i) e = 1
  have he : hits G d b u e = s.card := by
    unfold hits s
    have h := sum_boole (R := ℕ) (fun i => cardBit G d b i (u i) e = 1) univ
    rw [Nat.cast_id] at h
    rw [← h]
    apply sum_congr rfl
    intro i _
    have := small G d b i (u i) e
    split <;> omega
  rw [he, show s.card = 0 ∨ s.card = n-2 ↔ s.card ≤ 1 by omega, card_le_one]
  simp [s, imp_forall_iff]

end DeckFourier

theorem OMA.solution : type_of% @OMA.S_mo_467929_c2.main := by
  intro n hn G d b
  refine ⟨DeckFourier.transform G d b hn, ?_, DeckFourier.boxes G d b,
    DeckFourier.three G d b⟩
  simpa using DeckFourier.transform G d b hn (fun _ _ => 1)

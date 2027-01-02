import OMAReductions.R_oeis_a065713_c2_R1_H2_R1_H1_R1

-- Block grouping step of @thatoneguy006's reduction for @kumagi's even-exponent estimate.
-- Only the block at index (digit count / m) can be nonempty and short.
open Finset

private lemma block_bound (l : List ℝ) (m : ℕ) (hl : l.length ≤ m)
    (hw : ∀ x ∈ l, -3 ≤ x ∧ x ≤ 3) : l.sum ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
  have hlen : (l.length : ℝ) ≤ m := by exact_mod_cast hl
  have lo := l.card_nsmul_le_sum (-3) fun x hx => (hw x hx).1
  have hi := l.sum_le_card_nsmul 3 fun x hx => (hw x hx).2
  rw [nsmul_eq_mul] at lo hi
  rw [show 9 * (m : ℝ) ^ 2 = (3 * (m : ℝ)) ^ 2 by ring]
  exact sq_le_sq' (by linarith) (by linarith)

private lemma full_block (b : List ℕ) (w : ℕ → ℝ) {m : ℕ}
    (hlen : b.length = m) (hd : ∀ d ∈ b, d < 10) :
    (b.map w).sum ^ 2 ≤ ∑ v : Fin m → Fin 10,
      if b = List.ofFn (fun j => (v j).val) then (∑ j, w (v j).val) ^ 2 else 0 := by
  subst m
  let v : Fin b.length → Fin 10 := fun j => ⟨b.get j, hd _ (b.get_mem j)⟩
  have hv : b = List.ofFn (fun j => (v j).val) := (List.ofFn_get b).symm
  have hs : (b.map w).sum = ∑ j, w (v j).val := by
    calc
      _ = ((List.ofFn b.get).map w).sum := by rw [List.ofFn_get]
      _ = _ := by rw [List.map_ofFn, List.sum_ofFn]; rfl
  refine le_trans ?_ (single_le_sum (fun u _ => ?_) (mem_univ v))
  · rw [if_pos hv, hs]
  · split <;> positivity

theorem OMA.solution : OMA.R_oeis_a065713_c2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a065713_c2_R1_H2_R1_H1_R1.H2
  intro w n m hm L count
  let digits := Nat.digits 10 (4 ^ n)
  let block := fun i : ℕ => (digits.drop (i * m)).take m
  let S := range (n / m + 1)
  let score := fun v : Fin m → Fin 10 => (∑ j, w (v j).val) ^ 2
  let term := fun (i : ℕ) (v : Fin m → Fin 10) =>
    if block i = List.ofFn (fun j => (v j).val) then score v else 0
  have regroup : (∑ v, (count v : ℝ) * score v) = ∑ i ∈ S, ∑ v, term i v := by
    rw [sum_comm (s := S)]
    refine sum_congr rfl fun v _ => ?_
    unfold count
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  let err := fun i : ℕ => if i = digits.length / m then 9 * (m : ℝ) ^ 2 else 0
  have herr : ∑ i ∈ S, err i ≤ 9 * (m : ℝ) ^ 2 := by
    unfold err
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  change (∑ i ∈ S, ((L.drop (i * m)).take m).sum ^ 2) ≤
    (∑ v, (count v : ℝ) * score v) + 9 * (m : ℝ) ^ 2
  rw [regroup]
  refine le_trans ?_ (add_le_add le_rfl herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hn : 0 ≤ ∑ v, term i v := by
    refine sum_nonneg fun v _ => ?_
    unfold term score
    split <;> positivity
  have he : 0 ≤ err i := by unfold err; split <;> positivity
  change (((digits.map w).drop (i * m)).take m).sum ^ 2 ≤ _
  rw [← List.map_drop, ← List.map_take]
  rcases lt_trichotomy i (digits.length / m) with hi | hi | hi
  · have h := (Nat.le_div_iff_mul_le hm).mp (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at h
    have hlen : (block i).length = m := by
      simp only [block, List.length_take, List.length_drop]
      omega
    refine le_add_of_le_of_nonneg (full_block (block i) w hlen ?_) he
    intro d hd
    exact Nat.digits_lt_base (by decide : 1 < 10)
      (List.mem_of_mem_drop (List.mem_of_mem_take hd))
  · refine le_add_of_nonneg_of_le hn ?_
    rw [show err i = 9 * (m : ℝ) ^ 2 from if_pos hi]
    apply block_bound
    · rw [List.length_map]
      exact List.length_take_le _ _
    intro x hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
    have hmod : (↑(d % 2) : ℝ) ≤ 1 := by exact_mod_cast (show d % 2 ≤ 1 by omega)
    have hz : (0 : ℝ) ≤ ↑(d % 2) := by positivity
    unfold w
    split <;> constructor <;> linarith
  · have h := (Nat.div_lt_iff_lt_mul hm).mp hi
    rw [List.drop_eq_nil_of_le h.le]
    simpa using add_nonneg hn he

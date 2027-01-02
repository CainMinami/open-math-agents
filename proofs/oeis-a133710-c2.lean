import OMAStatements.S_oeis_a133710_c2
open PowerSeries Finset OMA.S_oeis_a133710_c2
namespace Barker
def supports := univ.filter (fun s => valid s = true)
def count (k : ℕ) := (supports.filter (fun s => s.card = k)).card

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma counts :
    [count 0,count 1,count 2,count 3,count 4,count 5,count 6,count 7] =
    [0,0,3,29,35,21,7,1] := by decide +kernel

def term (n k : ℕ) : ℤ :=
  if k ≤ n then (k.multichoose (n-k) : ℤ) else 0

lemma grouped (n : ℕ) :
    a n = ∑ k ∈ range 8, (count k : ℤ) * term n k := by
  have h : a n = ∑ s ∈ supports, term n s.card := by
    unfold supports
    rw [sum_filter]
    unfold a
    apply sum_congr rfl
    intro s _
    simp [Sym.card_sym_eq_multichoose, term, ← ite_and]
  rw [h, ← sum_fiberwise_of_maps_to (t := range 8) (g := Finset.card)]
  · apply sum_congr rfl
    intro k _
    rw [← nsmul_eq_mul, count, ← sum_const]
    apply sum_congr rfl
    intro s hs
    rw [(mem_filter.mp hs).2]
  · intro s _
    have := card_le_univ s
    simp at this
    exact mem_range.mpr (by omega)

noncomputable def block (k : ℕ) : ℚ⟦X⟧ :=
  (invOneSubPow ℚ k).val * X ^ k

lemma block_coeff (k n : ℕ) (hk : 0 < k) :
    coeff n (block k) = (term n k : ℚ) := by
  rw [block, coeff_mul_X_pow', invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ k hk,
    coeff_mk, term, Nat.multichoose_eq]
  split
  · rw [← Nat.choose_symm (show k-1 ≤ k-1+(n-k) by omega),
        show k-1+(n-k)-(k-1) = n-k by omega,
        show k-1+(n-k) = k+(n-k)-1 by omega]
    norm_cast
  · simp


noncomputable def series : ℚ⟦X⟧ :=
  PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ))

lemma decomp : series =
    3 • block 2 + 29 • block 3 + 35 • block 4 + 21 • block 5 + 7 • block 6 + block 7 := by
  have hc := counts
  simp only [List.cons.injEq] at hc
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩ := hc
  ext n
  simp only [series, coeff_mk, map_add, map_nsmul, block_coeff 2 n (by decide), block_coeff 3 n (by decide), block_coeff 4 n (by decide), block_coeff 5 n (by decide), block_coeff 6 n (by decide), block_coeff 7 n (by decide),
    grouped, sum_range_succ, sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7]
  split
  · subst n
    norm_num [term]
  · push_cast
    simp [nsmul_eq_mul]

lemma cancel (k : ℕ) (hk : k ≤ 7) :
    block k * (1-X)^7 = (1-X)^ (7-k) * X^k := by
  unfold block
  rw [mul_right_comm, mul_comm (invOneSubPow ℚ k).val]
  simpa only [Nat.sub_add_cancel hk] using
    congrArg (fun p : ℚ⟦X⟧ => p * X^k)
      (one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow ℚ (7-k) k)

end Barker
open Barker

theorem OMA.solution : type_of% @OMA.S_oeis_a133710_c2.main := by
  have gf : series * (1-X)^7 =
      X^2 * (3 + 14*X - 51*X^2 + 60*X^3 - 31*X^4 + 6*X^5) := by
    rw [decomp]
    simp only [add_mul, smul_mul_assoc, cancel 2 (by decide), cancel 3 (by decide), cancel 4 (by decide), cancel 5 (by decide), cancel 6 (by decide), cancel 7 (by decide)]
    simp only [nsmul_eq_mul]
    ring
  refine ⟨?_, gf⟩
  intro n hn
  have e : series - 7 • (series * X^1) + 21 • (series * X^2) -
      35 • (series * X^3) + 35 • (series * X^4) - 21 • (series * X^5) +
      7 • (series * X^6) - series * X^7 =
      3 • (X^2 : ℚ⟦X⟧) + 14 • (X^3 : ℚ⟦X⟧) - 51 • (X^4 : ℚ⟦X⟧) +
      60 • (X^5 : ℚ⟦X⟧) - 31 • (X^6 : ℚ⟦X⟧) + 6 • (X^7 : ℚ⟦X⟧) := by
    convert gf using 1 <;> simp only [nsmul_eq_mul] <;> ring
  have h := congrArg (coeff n) e
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow,
    series, coeff_mk] at h
  simp (disch := omega) only [if_pos, if_neg] at h
  norm_num [nsmul_eq_mul] at h
  exact_mod_cast (show (a n : ℚ) = 7 * a (n-1) - 21 * a (n-2) + 35 * a (n-3) -
    35 * a (n-4) + 21 * a (n-5) - 7 * a (n-6) + a (n-7) by linarith)

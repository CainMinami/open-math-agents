import OMAStatements.S_oeis_a001845_c2

namespace OMA.P_oeis_a001845_c2

open Finset OMA.S_oeis_a001845_c2

/-- Sum of `f (n - |x|)` over `x ∈ Icc (-n) n` equals `f n + 2 * ∑ r ∈ range n, f r`. -/
private lemma sum_Icc_neg_self (n : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f (n - x.natAbs) =
      f n + 2 * ∑ r ∈ Finset.range n, f r := by
  induction n generalizing f with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have h1 : -((m + 1 : ℕ) : ℤ) ∉ insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [mem_insert, mem_Icc]
      omega
    have h2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [mem_Icc]
      omega
    rw [hsplit, sum_insert h1, sum_insert h2]
    have hnat1 : (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
    have hnat2 : (((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
    rw [hnat1, hnat2, Nat.sub_self]
    have hinner : ∑ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), f (m + 1 - x.natAbs) =
        ∑ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), f ((m - x.natAbs) + 1) := by
      refine sum_congr rfl fun x hx => ?_
      have hxle : x.natAbs ≤ m := by
        rw [mem_Icc] at hx
        omega
      congr 1
      omega
    rw [hinner, ih (fun r => f (r + 1))]
    rw [sum_range_succ' f m]
    ring

/-- The 1D `L¹`-ball `{x ∈ ℤ | |x| ≤ k}` has cardinality `2*k + 1`. -/
private lemma card_Icc_neg_self (k : ℕ) :
    (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
  rw [Int.card_Icc]
  omega

/-- The 2D `L¹`-ball `{(x, y) ∈ ℤ^2 | |x| + |y| ≤ k}` has cardinality `2*k^2 + 2*k + 1`. -/
private lemma card_l1_2d (k : ℕ) :
    ((Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      fun p => |p.1| + |p.2| ≤ (k : ℤ)).card = 2 * k ^ 2 + 2 * k + 1 := by
  rw [card_filter, sum_product]
  have hfiber : ∀ x ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
      (∑ y ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), if |x| + |y| ≤ (k : ℤ) then 1 else 0) =
        2 * (k - x.natAbs) + 1 := fun x hx => by
    rw [← card_filter]
    have hset : (Finset.Icc (-(k : ℤ)) (k : ℤ)).filter (fun y => |x| + |y| ≤ (k : ℤ)) =
        Finset.Icc (-((k - x.natAbs : ℕ) : ℤ)) ((k - x.natAbs : ℕ) : ℤ) := by
      ext y
      simp only [mem_filter, mem_Icc] at hx ⊢
      have hxk : x.natAbs ≤ k := by omega
      have hcast : ((k - x.natAbs : ℕ) : ℤ) = (k : ℤ) - |x| := by
        rw [Nat.cast_sub hxk, Int.natCast_natAbs]
      rw [hcast]
      constructor
      · intro ⟨_, hxy⟩
        exact ⟨by linarith [neg_abs_le y, abs_nonneg x], by linarith [le_abs_self y]⟩
      · intro ⟨hlo, hhi⟩
        have hy : |y| ≤ (k : ℤ) - |x| := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩, by linarith⟩
    rw [hset, card_Icc_neg_self]
  rw [sum_congr rfl hfiber, sum_Icc_neg_self k (fun r => 2 * r + 1)]
  have hodd : ∑ r ∈ Finset.range k, (2 * r + 1) = k ^ 2 := by
    clear hfiber
    induction k with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  rw [hodd]
  ring

/-- The 3D `L¹`-ball `{(x, y, z) ∈ ℤ^3 | |x| + |y| + |z| ≤ n}` satisfies
`3 * centeredOctahedral n = (2*n + 1) * (2*n^2 + 2*n + 3)`. -/
private lemma three_mul_centeredOctahedral (n : ℕ) :
    3 * centeredOctahedral n = (2 * n + 1) * (2 * n ^ 2 + 2 * n + 3) := by
  unfold centeredOctahedral
  rw [card_filter, sum_product]
  have hfiber : ∀ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (∑ q ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
        if |x| + |q.1| + |q.2| ≤ (n : ℤ) then 1 else 0) =
        2 * (n - x.natAbs) ^ 2 + 2 * (n - x.natAbs) + 1 := fun x hx => by
    rw [← card_filter]
    set r : ℕ := n - x.natAbs
    have hxn : x.natAbs ≤ n := by rw [mem_Icc] at hx; omega
    have hr : (r : ℤ) = (n : ℤ) - |x| := by
      rw [Nat.cast_sub hxn, Int.natCast_natAbs]
    have hset : ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
        fun q => |x| + |q.1| + |q.2| ≤ (n : ℤ)) =
        ((Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).filter
          fun q => |q.1| + |q.2| ≤ (r : ℤ)) := by
      ext ⟨y, z⟩
      simp only [mem_filter, mem_product, mem_Icc, hr]
      constructor
      · intro ⟨_, hxyz⟩
        have hy : |y| ≤ (n : ℤ) - |x| := by linarith [abs_nonneg z]
        have hz : |z| ≤ (n : ℤ) - |x| := by linarith [abs_nonneg y]
        exact ⟨⟨abs_le.mp hy, abs_le.mp hz⟩, by linarith⟩
      · intro ⟨⟨⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, hyz⟩
        exact ⟨⟨⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩,
                ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩⟩, by linarith⟩
    rw [hset, card_l1_2d r]
  rw [sum_congr rfl hfiber, sum_Icc_neg_self n (fun r => 2 * r ^ 2 + 2 * r + 1)]
  have hsum : 3 * ∑ r ∈ Finset.range n, (2 * r ^ 2 + 2 * r + 1) = 2 * n ^ 3 + n := by
    clear hfiber
    induction n with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih]
      ring
  linarith

private lemma closed_form (n : ℕ) :
    (centeredOctahedral n : ℚ) =
      (2 * (n : ℚ) + 1) * (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + 3) / 3 := by
  have h : (3 : ℚ) * (centeredOctahedral n : ℚ) =
      (2 * (n : ℚ) + 1) * (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + 3) := by
    exact_mod_cast three_mul_centeredOctahedral n
  linarith

end OMA.P_oeis_a001845_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a001845_c2.main := by
  refine ⟨OMA.P_oeis_a001845_c2.closed_form, ?_⟩
  have h1 : (1 - PowerSeries.X : PowerSeries ℚ) ^ 4 =
      1 + PowerSeries.C (-4) * PowerSeries.X + PowerSeries.C 6 * PowerSeries.X ^ 2 +
        PowerSeries.C (-4) * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
    simp only [map_neg, map_ofNat]; ring
  have h2 : (1 + PowerSeries.X : PowerSeries ℚ) ^ 3 =
      1 + PowerSeries.C 3 * PowerSeries.X + PowerSeries.C 3 * PowerSeries.X ^ 2 +
        PowerSeries.X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [h1, h2]
  ext n
  simp only [mul_add, map_add, ← mul_assoc, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, PowerSeries.coeff_one,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul_X_pow]
  rcases n with _ | _ | _ | _ | n <;>
    simp [OMA.P_oeis_a001845_c2.closed_form] <;> ring

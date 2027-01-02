import OMAStatements.S_mo_320080_c2
import Mathlib

/-!
Let `N` be the contraction of `T` with `x` once and `Q` twice. Contracting the relation with
`x_i x_j` gives `Q·T + 2 N·N = c Q`; contracting it once more with `x_k x_l` gives
`3 |Q|² = c · (quartic form at x)`. If the quartic form vanishes at `x`, then `Q = 0`, and then the
diagonal entries of the first identity say `2 |N|² = 0`.
-/

namespace OMA.P_mo_320080_c2

open OMA.S_mo_320080_c2 Finset

variable {n : ℕ} {T : Tensor4 n} {c : ℝ}

/-- One contraction with `x`. -/
def N (T : Tensor4 n) (x : Fin n → ℝ) (j k l : Fin n) : ℝ := ∑ i, T i j k l * x i

/-- Two contractions with `x`. -/
def Q (T : Tensor4 n) (x : Fin n → ℝ) (k l : Fin n) : ℝ := ∑ i, N T x i k l * x i

lemma pair_swap (hT : IsTotallySymmetric T) (i j k l : Fin n) : T i j k l = T k l i j := by
  rw [(hT i j k l).2.1, (hT i k j l).1, (hT k i j l).2.2, (hT k i l j).2.1]

lemma comm4 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ m, ∑ p, f i j m p = ∑ m, ∑ p, ∑ i, ∑ j, f i j m p := by
  simpa only [Fintype.sum_prod_type] using
    sum_comm (s := univ) (t := univ) (f := fun a u : Fin n × Fin n => f a.1 a.2 u.1 u.2)

lemma quartic_eq (x : Fin n → ℝ) : quartic T x = ∑ k, ∑ l, Q T x k l * (x k * x l) := by
  unfold quartic Q N
  rw [sum_comm, comm4]
  simp only [sum_mul]
  ring_nf

/-- `T` times `F`, contracted twice with `x`: the first term of the relation, and also `|Q|²`. -/
lemma term1 (x : Fin n → ℝ) (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, (∑ m, ∑ p, T i j m p * F m p) * (x i * x j) = ∑ m, ∑ p, Q T x m p * F m p := by
  simp only [Q, N, sum_mul]
  rw [sum_comm, comm4]
  ac_nf

/-- The other two terms of the relation, contracted twice. -/
lemma term2 (hT : IsTotallySymmetric T) (x : Fin n → ℝ) (k l : Fin n) :
    ∑ i, ∑ j, (∑ m, ∑ p, T i k m p * T m p j l) * (x i * x j) =
      ∑ m, ∑ p, N T x k m p * N T x l m p := by
  simp only [N, sum_mul_sum]
  simp only [sum_mul]
  rw [comm4]
  simp only [pair_swap hT]
  ac_nf

lemma contract (hT : IsTotallySymmetric T) (hR : SatisfiesRelation T c) (x : Fin n → ℝ)
    (k l : Fin n) :
    (∑ m, ∑ p, Q T x m p * T m p k l) + 2 * (∑ m, ∑ p, N T x k m p * N T x l m p) =
      c * Q T x k l := by
  have h := Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j =>
    congr($(hR i j k l) * (x i * x j))
  simp only [add_mul, sum_add_distrib, term1, term2 hT, mul_comm (N T x l _ _)] at h
  have e : ∑ i, ∑ j, c * T i j k l * (x i * x j) = c * Q T x k l := by
    simp only [Q, N, sum_mul, mul_sum]
    rw [sum_comm]
    ring_nf
  linarith

lemma square (hT : IsTotallySymmetric T) (hR : SatisfiesRelation T c) (x : Fin n → ℝ) :
    3 * ∑ m, ∑ p, Q T x m p * Q T x m p = c * quartic T x := by
  have h := Fintype.sum_congr _ _ fun k => Fintype.sum_congr _ _ fun l =>
    congr($(contract hT hR x k l) * (x k * x l))
  simp only [add_mul, sum_add_distrib, mul_assoc c, ← mul_sum, ← quartic_eq] at h
  have a1 : ∑ k, ∑ l, (∑ m, ∑ p, Q T x m p * T m p k l) * (x k * x l) =
      ∑ m, ∑ p, Q T x m p * Q T x m p := by
    rw [← term1 x (Q T x)]
    simp only [pair_swap hT, mul_comm]
  have a2 : ∑ k, ∑ l, 2 * (∑ m, ∑ p, N T x k m p * N T x l m p) * (x k * x l) =
      2 * ∑ m, ∑ p, Q T x m p * Q T x m p := by
    simp only [Q, sum_mul_sum]
    simp only [sum_mul, mul_sum]
    rw [comm4]
    ac_nf
  linarith

lemma sum_sq_zero {f : Fin n → Fin n → ℝ} (h : ∑ m, ∑ p, f m p * f m p = 0) (m p : Fin n) :
    f m p = 0 := by
  rw [← Fintype.sum_prod_type'] at h
  exact (sum_mul_self_eq_zero_iff _ _).1 h (m, p) (mem_univ _)

lemma zero_iff (hT : IsTotallySymmetric T) (hR : SatisfiesRelation T c) (x : Fin n → ℝ) :
    quartic T x = 0 ↔ IgnoresDirection T x := by
  constructor
  · intro h0 k m p
    have hQ : ∀ m p, Q T x m p = 0 := sum_sq_zero (by simpa [h0] using square hT hR x)
    refine sum_sq_zero (f := N T x k) ?_ m p
    simpa [hQ] using contract hT hR x k k
  · intro (h : ∀ i k l, N T x i k l = 0)
    simp [quartic_eq, Q, h]

end OMA.P_mo_320080_c2

open OMA.P_mo_320080_c2 OMA.S_mo_320080_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_320080_c2.main := by
  refine ⟨fun _ _ _ => zero_iff, fun _ _ _ hT hR hnd hpos x hx =>
    (hpos x).lt_of_ne' fun h => hx (hnd x ((zero_iff hT hR x).1 h)), ?_⟩
  -- the example of the former edition's proof (@xor2k)
  rintro (_ | _ | m) h <;> try omega
  let e : Fin (m + 2) → ℝ := Pi.single 0 1
  refine ⟨fun i j k l => e i * e j * e k * e l, 3, fun _ _ _ _ => by split_ands <;> ring,
    fun h => by simpa [e] using congr($h 0 0 0 0),
    fun i j k l => by simp [e, Pi.single_apply]; split_ifs <;> norm_num,
    fun x => by simp [quartic, e, Pi.single_apply]; ring_nf; positivity,
    Pi.single 1 1, by simp, by simp [quartic, e, Pi.single_apply]⟩

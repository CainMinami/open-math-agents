import OMAStatements.S_mo_392341_c2

open OMA.S_mo_392341_c2

namespace Coordinate

private lemma close_rem (a b D W : ℤ) (hw : 0 < W)
    (h : a % D / W = b % D / W) : |a % D - b % D| ≤ W := by
  have ha := Int.emod_add_mul_ediv (a % D) W
  rw [h] at ha
  have hb := Int.emod_add_mul_ediv (b % D) W
  have := Int.emod_lt_of_pos (a % D) hw
  have := Int.emod_lt_of_pos (b % D) hw
  have := Int.emod_nonneg (a % D) hw.ne'
  have := Int.emod_nonneg (b % D) hw.ne'
  rw [abs_le]
  constructor <;> omega

/-- Two multiples have residues in the same box of side W. -/
private lemma approx {n Q : ℕ} (hQ : 0 < Q) (x : Fin n → ℤ)
    (W : ℤ) (hw : 0 < W) :
    let P : ℤ := ↑(Q ^ n)
    ∃ (t : ℤ) (d e : Fin n → ℤ), 1 ≤ t ∧ t ≤ P ∧
      ∀ j, t * x j = (Q : ℤ) * W * d j + e j ∧ |e j| ≤ W := by
  let P := Q ^ n
  let D : ℤ := Q * W
  have hd : 0 < D := by unfold D; positivity
  let a (k : Fin (P+1)) (j : Fin n) : ℤ := k.val * x j
  let box (k : Fin (P+1)) (j : Fin n) : Fin Q :=
    ⟨((a k j % D) / W).toNat, by
      have hlt : a k j % D / W < (Q : ℤ) := by
        apply (Int.ediv_lt_iff_lt_mul hw).2
        exact Int.emod_lt_of_pos _ hd
      omega⟩
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt box
    (by simp [P])
  obtain ⟨k,l,hkl,heq⟩ : ∃ k l, l < k ∧ box k = box l := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨v,u,h,he.symm⟩
    · exact ⟨u,v,h,he⟩
  refine ⟨(k.val : ℤ) - l.val, fun j => a k j / D - a l j / D,
    fun j => a k j % D - a l j % D, by omega, ?_, ?_⟩
  · change (k.val : ℤ) - l.val ≤ (P : ℤ)
    omega
  intro j
  constructor
  · change _ = D * _ + _
    rw [sub_mul]
    change a k j - a l j = _
    linear_combination -(Int.emod_add_mul_ediv (a k j) D) +
      Int.emod_add_mul_ediv (a l j) D
  · apply close_rem _ _ _ _ hw
    have h := congrArg Fin.val (congrFun heq j)
    change (a k j % D / W).toNat = (a l j % D / W).toNat at h
    have := Int.ediv_nonneg (Int.emod_nonneg (a k j) hd.ne') hw.le
    have := Int.ediv_nonneg (Int.emod_nonneg (a l j) hd.ne') hw.le
    omega

private lemma estimate {m n H : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hr : noRay A) (ha : ∀ i j, (A i j).natAbs ≤ H) (hb : ∀ i, (b i).natAbs ≤ H)
    (x : Fin n → ℤ) (hx : feasible A b x) (j : Fin n) :
    |x j| ≤ (bound n H : ℤ) := by
  let Q := 2 * n * H + 1
  let P : ℤ := ↑(Q ^ n)
  let W : ℤ := P * (↑H + 1)
  have hq : 0 < Q := by unfold Q; omega
  have pos : 0 < P := by unfold P; positivity
  have hq' : (Q : ℤ) = 2 * (n : ℤ) * H + 1 := by simp [Q]
  have hw : 0 < W := by unfold W; positivity
  obtain ⟨t,d,e,ht,htp,he⟩ := approx hq x W hw
  change t ≤ P at htp
  have hd : feasible A 0 d := by
    intro i
    change (∑ k, A i k * d k) ≤ (0 : ℤ)
    have err : -(↑n * ((H : ℤ) * W)) ≤ ∑ k, A i k * e k := by
      have hsum : (∑ _k : Fin n, -((H : ℤ) * W)) ≤ ∑ k, A i k * e k := by
        apply Finset.sum_le_sum
        intro k _
        apply (abs_le.mp (show |A i k * e k| ≤ (H : ℤ) * W from ?_)).1
        rw [abs_mul]
        exact mul_le_mul (by rw [← Int.natCast_natAbs]; exact_mod_cast ha i k) (he k).2 (abs_nonneg _) (by positivity)
      simpa using hsum
    have ident : (Q : ℤ) * W * (∑ k, A i k * d k) + (∑ k, A i k * e k) =
        t * (∑ k, A i k * x k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have hh : t * x k = (Q : ℤ) * W * d k + e k := (he k).1
      linear_combination -A i k * hh
    have upper : t * (∑ k, A i k * x k) ≤ P * H := by
      apply le_trans (mul_le_mul_of_nonneg_left ((hx i).trans
        (show b i ≤ (H : ℤ) by have := hb i; omega)) (by omega : 0 ≤ t))
      exact mul_le_mul_of_nonneg_right htp (by positivity)
    by_contra! h
    have low := mul_le_mul_of_nonneg_left (show 1 ≤ ∑ k, A i k * d k by omega)
      (show 0 ≤ (Q : ℤ) * W by positivity)
    have aux := mul_nonneg (show (0 : ℤ) ≤ ↑n * (H : ℤ) by positivity) hw.le
    have eq : (Q : ℤ) * W = 2 * (↑n * (↑H * W)) + P * H + P := by
      rw [hq']; unfold W; ring
    linarith
  have hz := hr d hd
  have h := (he j).1
  rw [hz, Pi.zero_apply, mul_zero, zero_add] at h
  calc
    |x j| ≤ |t * x j| := by
      rw [abs_mul, abs_of_pos (by omega : 0 < t)]
      exact le_mul_of_one_le_left (abs_nonneg _) ht
    _ ≤ W := by rw [h]; exact (he j).2
    _ ≤ (Q : ℤ) * W := le_mul_of_one_le_left hw.le (by omega)
    _ = (bound n H : ℤ) := by simp [P, W, Q, bound]

private lemma necessary {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {B : ℤ} (hx : ∃ x, feasible A b x)
    (hb : ∀ x, feasible A b x → ∀ j, |x j| ≤ B) : noRay A := by
  obtain ⟨x,hx⟩ := hx
  intro d hd
  funext j
  change d j = 0
  have hj := abs_le.mp (hb x hx j)
  let t := 2 * B + 1
  have ht : 0 < t := by unfold t; omega
  have hy : feasible A b (fun k => x k + t * d k) := by
    intro i
    have hi : (∑ k, A i k * d k) ≤ 0 := hd i
    calc
      _ = (∑ k, A i k * x k) + t * (∑ k, A i k * d k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ b i := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hi)
        |>.trans (hx i)
  have hyj := abs_le.mp (hb _ hy j)
  have he : t = 2 * B + 1 := rfl
  rcases lt_trichotomy (d j) 0 with h | h | h
  · have := mul_le_mul_of_nonneg_left (show d j ≤ -1 by omega) ht.le
    linarith
  · exact h
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ d j by omega) ht.le
    linarith

private lemma size {z : ℤ} {L : ℕ} (h : bits z ≤ L) : z.natAbs ≤ 2 ^ L := by
  unfold bits at h
  exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

end Coordinate

open Coordinate

theorem OMA.solution : type_of% @OMA.S_mo_392341_c2.main := by
  refine ⟨?_, fun f m n A b hr ha hb => estimate hr ha hb, ?_⟩
  · intro m n L A b hl hx
    refine ⟨necessary hx, fun hr => estimate hr ?_ ?_⟩
    · intro i j
      apply size
      have hi : bits (b i) + (∑ k, bits (A i k)) ≤ lengthBits A b :=
        Finset.single_le_sum (f := fun r => bits (b r) + ∑ k, bits (A r k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hj : bits (A i j) ≤ ∑ k, bits (A i k) :=
        Finset.single_le_sum (f := fun k => bits (A i k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    · intro i
      apply size
      have hi : bits (b i) + (∑ k, bits (A i k)) ≤ lengthBits A b :=
        Finset.single_le_sum (f := fun r => bits (b r) + ∑ k, bits (A r k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  · intro B
    let c := |B| + 1
    refine ⟨fun i _ => if i = 0 then 1 else -1,
      fun i => if i = 0 then c else -c, fun _ => c, ?_, ?_⟩
    · intro y
      constructor
      · intro h
        have h₀ := h 0
        have h₁ := h 1
        simp at h₀ h₁
        funext j
        fin_cases j
        exact le_antisymm h₀ h₁
      · rintro rfl i
        fin_cases i <;> simp
    · exact lt_of_lt_of_le (by unfold c; linarith [le_abs_self B] : B < c) (le_abs_self c)

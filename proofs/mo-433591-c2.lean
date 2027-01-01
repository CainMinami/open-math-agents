import OMAStatements.S_mo_433591_c2
import Mathlib

namespace Torus433591

open OMA.S_mo_433591_c2

/-- column of the `t`-th vertex of the boustrophedon walk. -/
def col (n t : ℕ) : ℕ := if (t / n) % 2 = 0 then t % n else n - 1 - t % n

/-- the boustrophedon walk. -/
def walk (a n : ℕ) (t : ℕ) : ZMod (2 * a) × ZMod n := (((t / n : ℕ) : ZMod (2 * a)), ((col n t : ℕ) : ZMod n))

lemma dm (n r q : ℕ) (hq : q < n) : (n * r + q) / n = r ∧ (n * r + q) % n = q := by
  have hn : 0 < n := by omega
  exact (Nat.div_mod_unique hn).mpr ⟨by ring, hq⟩

lemma col_lt (n t : ℕ) (hn : 0 < n) : col n t < n := by
  have := Nat.mod_lt t hn
  unfold col; split_ifs <;> omega

lemma natCast_inj {k : ℕ} (x y : ℕ) (hx : x < k) (hy : y < k) (h : (x : ZMod k) = (y : ZMod k)) :
    x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

lemma inj (a n : ℕ) (hn : 2 ≤ n) : Set.InjOn (walk a n) (Set.Iio (2 * a * n)) := by
  intro t ht t' ht' h
  simp only [Set.mem_Iio] at ht ht'
  have hn0 : 0 < n := by omega
  simp only [walk, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hr : t / n < 2 * a := (Nat.div_lt_iff_lt_mul hn0).mpr ht
  have hr' : t' / n < 2 * a := (Nat.div_lt_iff_lt_mul hn0).mpr ht'
  have er := natCast_inj _ _ hr hr' h1
  have ec := natCast_inj _ _ (col_lt n t hn0) (col_lt n t' hn0) h2
  have hq := Nat.mod_lt t hn0
  have hq' := Nat.mod_lt t' hn0
  have eq : t % n = t' % n := by
    unfold col at ec
    rw [er] at ec
    split_ifs at ec <;> omega
  rw [← Nat.div_add_mod t n, ← Nat.div_add_mod t' n, er, eq]

lemma surj (a n : ℕ) (ha : 1 ≤ a) (hn : 2 ≤ n) (x : ZMod (2 * a) × ZMod n) :
    ∃ t, t < 2 * a * n ∧ walk a n t = x := by
  have : NeZero (2 * a) := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u, v⟩ := x
  have hu := ZMod.val_lt u
  have hv := ZMod.val_lt v
  set r := u.val
  set w := v.val
  let q := if r % 2 = 0 then w else n - 1 - w
  have hq : q < n := by simp only [q]; split_ifs <;> omega
  obtain ⟨d1, d2⟩ := dm n r q hq
  refine ⟨n * r + q, ?_, ?_⟩
  · have : n * r + q < n * (r + 1) := by rw [mul_add, mul_one]; omega
    calc n * r + q < n * (r + 1) := this
      _ ≤ n * (2 * a) := Nat.mul_le_mul_left n (by omega)
      _ = 2 * a * n := by ring
  · have hc : col n (n * r + q) = w := by
      unfold col
      rw [d1, d2]
      simp only [q]
      split_ifs <;> omega
    simp only [walk, d1, hc, Prod.mk.injEq]
    exact ⟨ZMod.natCast_zmod_val u, ZMod.natCast_zmod_val v⟩

lemma step (a n : ℕ) (hn : 2 ≤ n) (t : ℕ) : Adj (walk a n t) (walk a n (t + 1)) := by
  have hn0 : 0 < n := by omega
  set r := t / n with hr
  set q := t % n with hqdef
  have hq : q < n := Nat.mod_lt t hn0
  have ht : t = n * r + q := (Nat.div_add_mod t n).symm
  by_cases hlast : q + 1 < n
  · -- inside a row
    obtain ⟨d1, d2⟩ := dm n r (q + 1) hlast
    have ht1 : t + 1 = n * r + (q + 1) := by omega
    unfold Adj walk col
    rw [ht1, d1, d2, ← hr, ← hqdef]
    by_cases hpar : r % 2 = 0
    · right; right; left
      simp only [hpar, if_true, Prod.mk_sub_mk, sub_self, Prod.mk.injEq, true_and]
      push_cast; ring
    · right; right; right
      simp only [hpar, if_false, Prod.mk_sub_mk, sub_self, Prod.mk.injEq, true_and]
      have e : n - 1 - q = (n - 1 - (q + 1)) + 1 := by omega
      rw [e]; push_cast; ring
  · -- end of a row
    have hqe : q = n - 1 := by omega
    obtain ⟨d1, d2⟩ := dm n (r + 1) 0 hn0
    have ht1 : t + 1 = n * (r + 1) + 0 := by
      rw [ht, hqe, mul_add, mul_one]; omega
    unfold Adj walk col
    rw [ht1, d1, d2, ← hr, ← hqdef, hqe]
    left
    have hc : (if r % 2 = 0 then n - 1 else n - 1 - (n - 1)) =
        (if (r + 1) % 2 = 0 then 0 else n - 1 - 0) := by
      split_ifs <;> omega
    rw [hc, Prod.mk_sub_mk, sub_self]
    push_cast; ring_nf

lemma close (a n : ℕ) (ha : 1 ≤ a) (hn : 2 ≤ n) : Adj (walk a n (2 * a * n - 1)) (walk a n 0) := by
  have hn0 : 0 < n := by omega
  obtain ⟨d1, d2⟩ := dm n (2 * a - 1) (n - 1) (by omega)
  have ht : 2 * a * n - 1 = n * (2 * a - 1) + (n - 1) := by
    have : 2 * a * n = n * (2 * a - 1) + n := by
      rw [Nat.mul_sub, mul_one, mul_comm]
      have : n ≤ n * (2 * a) := Nat.le_mul_of_pos_right n (by omega)
      omega
    omega
  have hodd : (2 * a - 1) % 2 ≠ 0 := by omega
  unfold Adj walk col
  rw [ht, d1, d2, if_neg hodd]
  left
  simp only [Nat.zero_div, Nat.zero_mod, Nat.cast_zero, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨?_, by simp⟩
  have h2a : ((2 * a - 1 : ℕ) : ZMod (2 * a)) + 1 = 0 := by
    have : ((2 * a - 1 + 1 : ℕ) : ZMod (2 * a)) = 0 := by
      rw [show 2 * a - 1 + 1 = 2 * a by omega]; exact ZMod.natCast_self _
    exact_mod_cast this
  linear_combination -h2a

end Torus433591

theorem OMA.solution : type_of% @OMA.S_mo_433591_c2.main := by
  intro a n ha hn
  exact ⟨Torus433591.walk a n, Torus433591.inj a n hn, Torus433591.surj a n ha hn,
    fun t _ => Torus433591.step a n hn t, Torus433591.close a n ha hn⟩

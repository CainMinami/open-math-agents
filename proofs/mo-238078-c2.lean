import OMAStatements.S_mo_238078_c2
import Mathlib

namespace W14P
open OMA.S_mo_238078_c2 Finset

/-! The dynamics of one coordinate of `(p - 1) x`. -/

/-- The digit belonging to the coefficient `m` of `(p - 1) x`. -/
def dg (p : ℕ) (m : ℤ) : ℤ := (-m) % p
/-- The next coefficient. -/
def T (p : ℕ) (m : ℤ) : ℤ := (m - (p - 1) * dg p m) / p

variable {p : ℕ}

lemma dg_bd (hp : 0 < p) (m : ℤ) : 0 ≤ dg p m ∧ dg p m < p :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

lemma T_eq (m : ℤ) : p * T p m = m - (p - 1) * dg p m := by
  refine Int.mul_ediv_cancel' ?_
  have h : (p : ℤ) ∣ -m - dg p m := Int.dvd_self_sub_emod
  have h2 : m - (p - 1) * dg p m = -(-m - dg p m) - p * dg p m := by ring
  rw [h2]
  exact dvd_sub (dvd_neg.2 h) (dvd_mul_right _ _)

lemma T_fix (hp : 0 < p) {m : ℤ} (h1 : -((p : ℤ) - 1) ≤ m) (h2 : m ≤ 0) : T p m = m := by
  have hd : dg p m = -m := Int.emod_eq_of_lt (by omega) (by omega)
  have h := T_eq (p := p) m
  rw [hd] at h
  have hp' : (p : ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ hp'
  rw [h]; ring

lemma T_step (hp : 2 ≤ p) (m : ℤ) :
    (-((p : ℤ) - 1) ≤ T p m ∧ T p m ≤ 0) ∨ (T p m).natAbs < m.natAbs := by
  have h := T_eq (p := p) m
  obtain ⟨h0, h1⟩ := dg_bd (p := p) (by omega) m
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
  by_cases hT : 0 < T p m
  · right
    have : T p m < m := by nlinarith
    omega
  · by_cases hT2 : -((p : ℤ) - 1) ≤ T p m
    · left; exact ⟨hT2, by omega⟩
    · right
      have : m < T p m := by
        have h3 : ((p : ℤ) - 1) * dg p m ≤ (p - 1) * (p - 1) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        nlinarith
      omega

lemma T_iter_fix (hp : 2 ≤ p) {m : ℤ} (h1 : -((p : ℤ) - 1) ≤ m) (h2 : m ≤ 0) (n : ℕ) :
    (T p)^[n] m = m := Function.iterate_fixed (T_fix (by omega) h1 h2) n

lemma T_iter (hp : 2 ≤ p) : ∀ (n : ℕ) (m : ℤ), m.natAbs ≤ n →
    -((p : ℤ) - 1) ≤ (T p)^[n + 1] m ∧ (T p)^[n + 1] m ≤ 0 := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this
    rw [T_iter_fix hp (by omega) le_rfl]
    omega
  | succ n ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    rcases T_step hp m with h | h
    · rw [T_iter_fix hp h.1 h.2]; exact h
    · exact ih _ (by omega)

variable {R ι : Type} [CommRing R] {B : ι → R}


lemma digit_unique (hB : IsBasisModP p B) {s t : R} (hs : s ∈ Digits p B) (ht : t ∈ Digits p B)
    (h : (p : R) ∣ s - t) : s = t := by
  obtain ⟨m, hm, rfl⟩ := hs
  obtain ⟨n, hn, rfl⟩ := ht
  rw [← map_sub] at h
  have := hB.2 _ h
  congr 1
  ext i
  have h1 := this i
  rw [Finsupp.sub_apply] at h1
  have h2 : m i - n i = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by
    rw [abs_lt]; constructor <;> linarith [(hm i).1, (hm i).2, (hn i).1, (hn i).2])
  omega

lemma digit_exists (hp : 0 < p) (hB : IsBasisModP p B) (x : R) :
    ∃ s, s ∈ Digits p B ∧ (p : R) ∣ x - s := by
  obtain ⟨m, hm⟩ := hB.1 x
  refine ⟨Finsupp.linearCombination ℤ B (m.mapRange (· % (p : ℤ)) (by simp)), ⟨_, fun i => ?_, rfl⟩, ?_⟩
  · rw [Finsupp.mapRange_apply]
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  · have h : m = m.mapRange (· % (p : ℤ)) (by simp) + (p : ℤ) • m.mapRange (· / (p : ℤ)) (by simp) := by
      ext i
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact (Int.emod_add_mul_ediv _ _).symm
    have h2 : Finsupp.linearCombination ℤ B m = Finsupp.linearCombination ℤ B (m.mapRange (· % (p : ℤ)) (by simp)) +
        p * Finsupp.linearCombination ℤ B (m.mapRange (· / (p : ℤ)) (by simp)) := by
      conv_lhs => rw [h, map_add, map_smul, zsmul_eq_mul, Int.cast_natCast]
    rw [h2] at hm
    have h3 := dvd_add hm (dvd_mul_right (p : R) (Finsupp.linearCombination ℤ B (m.mapRange (· / (p : ℤ)) (by simp))))
    convert! h3 using 1
    ring

/-- A chain `x_k = s_k + p x_{k+1}` gives an expansion of `x_0`. -/
lemma expansion_of_chain (x s : ℕ → R) (hs : ∀ k, s k ∈ Digits p B) (h : ∀ k, x k = s k + p * x (k + 1)) :
    IsExpansion p B (x 0) s := by
  refine ⟨hs, fun n => ⟨x n, ?_⟩⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← sub_sub, ih, h n]; ring

lemma expansion_exists (hp : 0 < p) (hB : IsBasisModP p B) (x : R) : ∃ s, IsExpansion p B x s := by
  choose d hd hq using digit_exists hp hB
  choose q hq using hq
  refine ⟨fun k => d (q^[k] x), expansion_of_chain (fun k => q^[k] x) _ (fun k => hd _) fun k => ?_⟩
  rw [Function.iterate_succ_apply', ← hq]; ring

lemma expansion_unique (hreg : ∀ x : R, (p : R) * x = 0 → x = 0) (hB : IsBasisModP p B) {x : R}
    {s t : ℕ → R} (hs : IsExpansion p B x s) (ht : IsExpansion p B x t) : s = t := by
  have hregn : ∀ n (x : R), (p : R) ^ n * x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; exact hreg _ (ih _ (by rw [← hx]; ring))
  ext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    apply digit_unique hB (hs.1 k) (ht.1 k)
    have h1 := dvd_sub (ht.2 (k + 1)) (hs.2 (k + 1))
    have h2 : ∑ j ∈ range k, s j * (p : R) ^ j = ∑ j ∈ range k, t j * (p : R) ^ j :=
      sum_congr rfl fun j hj => by rw [ih j (mem_range.1 hj)]
    rw [sum_range_succ, sum_range_succ, h2] at h1
    obtain ⟨c, hc⟩ := h1
    refine ⟨c, ?_⟩
    rw [← sub_eq_zero]
    apply hregn k
    have : (p : R) ^ k * (s k - t k - p * c) = (x - (∑ j ∈ range k, t j * (p : R) ^ j + t k * p ^ k) -
      (x - (∑ j ∈ range k, t j * (p : R) ^ j + s k * p ^ k))) - p ^ (k + 1) * c := by ring
    rw [this, hc, sub_self]

lemma digit_span {s : R} (hs : s ∈ Digits p B) : s ∈ Submodule.span ℤ (Set.range B) := by
  obtain ⟨m, -, rfl⟩ := hs
  rw [← Finsupp.range_linearCombination]
  exact ⟨m, rfl⟩

lemma span_mul {y : R} (hy : y ∈ Submodule.span ℤ (Set.range B)) (c : ℤ) :
    (c : R) * y ∈ Submodule.span ℤ (Set.range B) := by
  rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ c hy

lemma span_of_const (hsep : ∀ x : R, (∀ n : ℕ, (p : R) ^ n ∣ x) → x = 0) {x : R}
    (h : EventuallyConstant p B x) : ((p : R) - 1) * x ∈ Submodule.span ℤ (Set.range B) := by
  obtain ⟨s, hs, N, hN⟩ := h
  set F := ∑ k ∈ range N, s k * (p : R) ^ k with hF
  have hFs : F ∈ Submodule.span ℤ (Set.range B) := Submodule.sum_mem _ fun k _ => by
    have := span_mul (digit_span (hs.1 k)) ((p : ℤ) ^ k)
    rw [mul_comm]; exact_mod_cast this
  have key : ((p : R) - 1) * x - (((p : R) - 1) * F - p ^ N * s N) = 0 := by
    apply hsep
    intro m
    have h1 := hs.2 (N + m)
    have h2 : ((p : R) - 1) * ∑ k ∈ range (N + m), s k * (p : R) ^ k =
        (p - 1) * F + p ^ N * s N * (p ^ m - 1) := by
      have h4 : ∑ j ∈ range m, s (N + j) * (p : R) ^ (N + j) =
          p ^ N * s N * ∑ j ∈ range m, (p : R) ^ j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [hN (N + j) (by omega)]; ring
      rw [sum_range_add, h4, ← hF]
      linear_combination (p : R) ^ N * s N * geom_sum_mul (p : R) m
    have h3 := dvd_add (dvd_mul_of_dvd_right h1 ((p : R) - 1))
      (dvd_mul_right ((p : R) ^ (N + m)) (s N))
    rw [mul_sub, h2] at h3
    refine (pow_dvd_pow (p : R) (Nat.le_add_left m N)).trans ?_
    convert! h3 using 1
    ring
  rw [sub_eq_zero.1 key]
  refine Submodule.sub_mem (Submodule.span ℤ (Set.range B)) ?_ ?_
  · have := span_mul hFs ((p : ℤ) - 1)
    exact_mod_cast this
  · have := span_mul (digit_span (hs.1 N)) ((p : ℤ) ^ N)
    exact_mod_cast this

lemma const_of_span (hp : 2 ≤ p) {x : R}
    (h : ((p : R) - 1) * x ∈ Submodule.span ℤ (Set.range B)) : EventuallyConstant p B x := by
  rw [← Finsupp.range_linearCombination (R := ℤ)] at h
  obtain ⟨m, hm⟩ := h
  have hT0 : T p 0 = 0 := T_fix (by omega) (by omega) le_rfl
  have hd0 : dg p 0 = 0 := by simp [dg]
  let M : ℕ → ι →₀ ℤ := fun k => (Finsupp.mapRange (T p) hT0)^[k] m
  let D : ℕ → R := fun k => Finsupp.linearCombination ℤ B ((M k).mapRange (dg p) hd0)
  let X : ℕ → R := fun k => Nat.rec x (fun k y => y - D k - Finsupp.linearCombination ℤ B (M (k + 1))) k
  have hM : ∀ k, M (k + 1) = (M k).mapRange (T p) hT0 := fun k => Function.iterate_succ_apply' _ _ _
  have hMi : ∀ k i, M k i = (T p)^[k] (m i) := by
    intro k i
    induction k with
    | zero => rfl
    | succ k ih => rw [hM, Finsupp.mapRange_apply, ih, Function.iterate_succ_apply']
  have hX : ∀ k, X (k + 1) = X k - D k - Finsupp.linearCombination ℤ B (M (k + 1)) := fun _ => rfl
  have hrel : ∀ k, (p : R) * Finsupp.linearCombination ℤ B (M (k + 1)) = Finsupp.linearCombination ℤ B (M k) - (p - 1) * D k := by
    intro k
    have e : (p : ℤ) • M (k + 1) = M k - ((p : ℤ) - 1) • (M k).mapRange (dg p) hd0 := by
      ext i
      simp only [hM, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact T_eq _
    have e2 := congrArg (fun v => Finsupp.linearCombination ℤ B v) e
    rw [map_sub, map_smul, map_smul, zsmul_eq_mul, zsmul_eq_mul] at e2
    push_cast at e2
    exact e2
  have hinv : ∀ k, ((p : R) - 1) * X k = Finsupp.linearCombination ℤ B (M k) := by
    intro k
    induction k with
    | zero => exact hm.symm
    | succ k ih =>
      rw [hX]
      linear_combination ih - hrel k
  have hchain : ∀ k, X k = D k + p * X (k + 1) := by
    intro k
    have h1 := hinv (k + 1)
    have h2 := hX k
    linear_combination (-1 : R) * h1 - h2
  refine ⟨D, expansion_of_chain X D (fun k => ⟨_, fun i => ?_, rfl⟩) hchain,
    m.support.sup (fun i => (m i).natAbs) + 1, fun n hn => ?_⟩
  · rw [Finsupp.mapRange_apply]; exact dg_bd (by omega) _
  · have : M n = M (m.support.sup (fun i => (m i).natAbs) + 1) := by
      ext i
      rw [hMi, hMi]
      have hi : (m i).natAbs ≤ m.support.sup (fun i => (m i).natAbs) := by
        by_cases h0 : i ∈ m.support
        · exact le_sup (f := fun i => (m i).natAbs) h0
        · simp [Finsupp.notMem_support_iff.1 h0]
      obtain ⟨h1, h2⟩ := T_iter hp _ _ hi
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm, Function.iterate_add_apply, T_iter_fix hp h1 h2]
    change Finsupp.linearCombination ℤ B _ = Finsupp.linearCombination ℤ B _
    rw [this]

end W14P

open W14P OMA.S_mo_238078_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_238078_c2.main := by
  intro p hp R ι _ B hreg hsep hB
  have hiff : ∀ x : R, EventuallyConstant p B x ↔
      ((p : R) - 1) * x ∈ Submodule.span ℤ (Set.range B) :=
    fun x => ⟨span_of_const hsep, const_of_span hp.two_le⟩
  have hBd : ∀ i, B i ∈ Digits p B := fun i => ⟨Finsupp.single i 1, fun j => by
    have := hp.two_le
    rcases eq_or_ne i j with rfl | h
    · simp only [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne' h]; omega, by simp⟩
  refine ⟨⟨⟨0, fun i => ?_, by simp⟩, fun x => ?_⟩, fun x => ?_, hiff, fun a ha b hb => ?_, ?_⟩
  · have := hp.pos; simpa using this
  · obtain ⟨s, hs, h⟩ := digit_exists hp.pos hB x
    refine ⟨s, ⟨hs, h⟩, fun t ht => digit_unique hB ht.1 hs ?_⟩
    have := dvd_sub h ht.2
    convert! this using 1
    ring
  · obtain ⟨s, hs⟩ := expansion_exists hp.pos hB x
    exact ⟨s, hs, fun t ht => expansion_unique hreg hB ht hs⟩
  · rw [hiff]
    have := span_mul (Submodule.add_mem _ (digit_span ha) (digit_span hb)) ((p : ℤ) - 1)
    exact_mod_cast this
  · constructor
    · intro h i j
      exact (hiff _).1 (h _ (hBd i) _ (hBd j))
    · intro h a ha b hb
      rw [hiff]
      replace ha := digit_span ha
      replace hb := digit_span hb
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        induction hb using Submodule.span_induction with
        | mem b hb => obtain ⟨j, rfl⟩ := hb; exact h i j
        | zero => simp
        | add b b' _ _ h1 h2 => rw [mul_add, mul_add]; exact Submodule.add_mem _ h1 h2
        | smul c b _ h1 => rw [mul_smul_comm, mul_smul_comm]; exact Submodule.smul_mem _ c h1
      | zero => simp
      | add a a' _ _ h1 h2 => rw [add_mul, mul_add]; exact Submodule.add_mem _ h1 h2
      | smul c a _ h1 => rw [smul_mul_assoc, mul_smul_comm]; exact Submodule.smul_mem _ c h1

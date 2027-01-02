import OMAStatements.S_mo_512461_c2

open Finset
namespace OMA.S_mo_512461_c2

private def shift (S : Finset ℕ) (k : ℕ) := S.image fun i => i + k

private lemma mass_pos {S : Finset ℕ} (h : 0 ∈ S) {x : ℝ} (hx : 0 < x) :
    0 < mass S x :=
  sum_pos' (fun _ _ => by positivity) ⟨0, h, by simp⟩

private lemma log_test {n k : ℕ} {S : Finset ℕ} (h : 0 ∈ S) {x : ℝ} (hx : 0 < x) :
    0 ≤ value n (shift S k) x ↔
    (k : ℝ) * Real.log x ≤ Real.log (mass (range (n+1)) x) - Real.log (2 * mass S x) := by
  have hm : mass (shift S k) x = mass S x * x^k := by
    unfold mass shift
    rw [sum_image (by intro a _ b _ he; exact Nat.add_right_cancel he), sum_mul]
    simp only [pow_add]
  have hp := mass_pos h hx
  have hg : 0 < mass (range (n+1)) x := mass_pos (by simp) hx
  unfold value
  rw [hm, sub_nonneg, ← mul_assoc, ← Real.log_le_log_iff (by positivity) hg,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  constructor <;> intro ht <;> linarith

private lemma lo {n k : ℕ} {S : Finset ℕ} (h : 0 ∈ S) (hk : k ≤ n) :
    ⌈lower n S⌉₊ ≤ k ↔ ∀ x : ℝ, 0 < x → x < 1 → 0 ≤ value n (shift S k) x := by
  rw [Nat.ceil_le, lower, csSup_le_iff _ (Set.insert_nonempty _ _)]
  · simp only [Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Ioo, and_imp,
      Nat.cast_nonneg, true_and]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    apply forall_congr'
    intro hx1
    have hc : (k : ℝ) ≤ n := by exact_mod_cast hk
    rw [min_le_iff, or_iff_right (by linarith : ¬ (n : ℝ)+1 ≤ k), boundary,
      div_le_iff_of_neg (Real.log_neg hx hx1), log_test h hx]
  · refine ⟨(n : ℝ)+1, ?_⟩
    simp only [mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_image]
    exact ⟨by positivity, fun _ _ => min_le_left _ _⟩

private lemma hi {n k : ℕ} {S : Finset ℕ} (h : 0 ∈ S) :
    k < ⌊upper n S + 1⌋₊ ↔ k ≤ n - S.sup id ∧
      ∀ x : ℝ, 1 < x → 0 ≤ value n (shift S k) x := by
  have hf : k < ⌊upper n S + 1⌋₊ ↔ (k : ℝ) ≤ upper n S := by
    constructor
    · intro ht
      have hp : 0 ≤ upper n S + 1 := by
        by_contra! hn
        rw [Nat.floor_of_nonpos hn.le] at ht
        omega
      have hc : (k : ℝ) + 1 ≤ (⌊upper n S + 1⌋₊ : ℝ) := by exact_mod_cast ht
      linarith [Nat.floor_le hp]
    · intro ht
      apply Nat.le_floor
      push_cast
      linarith
  rw [hf, upper, le_csInf_iff _ (Set.insert_nonempty _ _)]
  · simp only [Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Ioi, Nat.cast_le]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    rw [le_max_iff, or_iff_right (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      ¬ (k : ℝ) ≤ -1), boundary, le_div_iff₀ (Real.log_pos hx), log_test h (by linarith)]
  · refine ⟨-1, ?_⟩
    simp only [mem_lowerBounds, Set.forall_mem_insert, Set.forall_mem_image]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (n - S.sup id)], fun _ _ => le_max_left _ _⟩

private lemma fit {n k : ℕ} {S : Finset ℕ} (h : 0 ∈ S) :
    shift S k ⊆ range (n+1) ↔ S ⊆ range (n+1) ∧ k ≤ n - S.sup id := by
  have aux : ∀ m, S ⊆ range (m+1) ↔ S.sup id ≤ m := by
    intro m
    simp [Finset.subset_iff]
  rw [aux]
  constructor
  · intro hs
    have hh : ∀ i ∈ S, i + k ≤ n := fun i hi =>
      Nat.lt_succ_iff.mp (mem_range.mp (hs (mem_image.mpr ⟨i, hi, rfl⟩)))
    have hb : S.sup id ≤ n - k := Finset.sup_le_iff.mpr fun i hi => by
      change i ≤ n - k
      have := hh i hi
      omega
    have := hh 0 h
    omega
  · rintro ⟨hs, hk⟩ i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hj' : j ≤ S.sup id := le_sup (f := id) hj
    rw [mem_range]
    omega

private lemma good {n k : ℕ} {S : Finset ℕ} (h : 0 ∈ S) :
    (shift S k ⊆ range (n+1) ∧ ∀ x : ℝ, 0 ≤ x → 0 ≤ value n (shift S k) x) ↔
    S ∈ shapes n ∧ k ∈ Ico ⌈lower n S⌉₊ ⌊upper n S + 1⌋₊ := by
  have one : 0 ≤ value n (shift S k) 1 ↔ 2 * S.card ≤ n+1 := by
    simp only [value, mass, one_pow, sum_const, nsmul_eq_mul, mul_one, card_range,
      shift, card_image_of_injective _ (add_left_injective k), sub_nonneg]
    norm_cast
  rw [fit h, shapes, mem_filter, mem_powerset, mem_Ico, hi h]
  constructor
  · rintro ⟨⟨hs,hk⟩, hv⟩
    exact ⟨⟨hs,h,one.mp (hv 1 zero_le_one)⟩, (lo h (by omega : k ≤ n)).mpr
      (fun x hx _ => hv x hx.le), hk, fun x hx => hv x (by linarith)⟩
  · rintro ⟨⟨hs,_,hc⟩, hl,hk,hu⟩
    refine ⟨⟨hs,hk⟩, ?_⟩
    have hp : Set.Ioi (0 : ℝ) ⊆ {x | 0 ≤ value n (shift S k) x} := by
      intro x hx
      change 0 < x at hx
      change 0 ≤ value n (shift S k) x
      rcases lt_trichotomy x 1 with ht|rfl|ht
      · exact (lo h (by omega : k ≤ n)).mp hl x hx ht
      · exact one.mpr hc
      · exact hu x ht
    have hc' : Continuous (value n (shift S k)) := by
      unfold value mass
      fun_prop
    have hh := closure_minimal hp (isClosed_le continuous_const hc')
    rw [closure_Ioi] at hh
    exact fun _ hx => hh hx

private lemma unique_shift {S T : Finset ℕ} {k l : ℕ} (hs : 0 ∈ S) (ht : 0 ∈ T)
    (he : shift S k = shift T l) : S = T ∧ k = l := by
  have hk : k ∈ shift T l := he ▸ (show k ∈ shift S k from
    mem_image.mpr ⟨0, hs, zero_add _⟩)
  have hl : l ∈ shift S k := he.symm ▸ (show l ∈ shift T l from
    mem_image.mpr ⟨0, ht, zero_add _⟩)
  obtain ⟨a,_,ha⟩ := mem_image.mp hk
  obtain ⟨b,_,hb⟩ := mem_image.mp hl
  have eq : k = l := by omega
  clear ha hb
  subst l
  refine ⟨?_,rfl⟩
  ext i
  have eqi := Finset.ext_iff.mp he (i+k)
  simpa [shift] using eqi

private lemma normalize (T : Finset ℕ) (ht : T.Nonempty) :
    ∃ S : Finset ℕ, ∃ k, 0 ∈ S ∧ shift S k = T := by
  let k := T.min' ht
  refine ⟨T.image (fun i => i-k), k, mem_image.mpr ⟨k,T.min'_mem ht,Nat.sub_self k⟩, ?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    rwa [Nat.sub_add_cancel (show k ≤ m from T.min'_le m hm)]
  · intro hi
    exact mem_image.mpr ⟨i-k, mem_image.mpr ⟨i,hi,rfl⟩, Nat.sub_add_cancel (T.min'_le i hi)⟩

private theorem count (n : ℕ) : f n = 1 + ∑ S ∈ shapes n,
    (⌊upper n S + 1⌋₊ - ⌈lower n S⌉₊) := by
  classical
  let A := (range (n+1)).powerset.filter fun S => ∀ x : ℝ, 0 ≤ x → 0 ≤ value n S x
  let B := (shapes n).sigma fun S => Ico ⌈lower n S⌉₊ ⌊upper n S + 1⌋₊
  have ha : ∅ ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun x hx => ?_⟩
    simp only [value, mass, sum_empty, mul_zero, sub_zero]
    exact sum_nonneg fun _ _ => by positivity
  have hb : ∀ p ∈ B, 0 ∈ p.1 := fun p hp =>
    (mem_filter.mp (mem_sigma.mp hp).1).2.1
  have bij : B.card = (A.erase ∅).card := by
    apply card_bij (fun p _ => shift p.1 p.2)
    · intro p hp
      have hz := hb p hp
      have hg := (good hz).mpr (mem_sigma.mp hp)
      exact mem_erase.mpr ⟨(show (shift p.1 p.2).Nonempty from
        ⟨_,mem_image.mpr ⟨0,hz,rfl⟩⟩).ne_empty, mem_filter.mpr ⟨mem_powerset.mpr hg.1,hg.2⟩⟩
    · rintro ⟨S,k⟩ hp ⟨T,l⟩ hq he
      obtain ⟨rfl,rfl⟩ := unique_shift (hb ⟨S,k⟩ hp) (hb ⟨T,l⟩ hq) he
      rfl
    · intro T ht
      obtain ⟨hne,hm⟩ := mem_erase.mp ht
      obtain ⟨S,k,hz,rfl⟩ := normalize T (nonempty_iff_ne_empty.mpr hne)
      obtain ⟨hs,hv⟩ := mem_filter.mp hm
      exact ⟨⟨S,k⟩,mem_sigma.mpr ((good hz).mp ⟨mem_powerset.mp hs,hv⟩),rfl⟩
  change A.card = _
  rw [← card_erase_add_one ha, ← bij, add_comm]
  simp [B, card_sigma, Nat.card_Ico]

end OMA.S_mo_512461_c2

theorem OMA.solution : type_of% @OMA.S_mo_512461_c2.main :=
  OMA.S_mo_512461_c2.count

import OMAStatements.S_mo_44817_c2

open OMA.S_mo_44817_c2
open Finset Filter Polynomial
open scoped Topology

namespace GridWords

private theorem count_words (n j k : ℕ) : (words n j k).card = (j*k)^n := by
  simp [words]

private theorem count (n j k : ℕ) :
    (missed n j k : ℝ) =
      (((j : ℝ)+1)*k)^n + ((j : ℝ)*(k+1))^n - ((j : ℝ)*k)^n := by
  have hi : words n (j+1) k ∩ words n j (k+1) = words n j k := by
    unfold words
    rw [← Fintype.piFinset_inter]
    have he : (range (j+1) ×ˢ range k) ∩ (range j ×ˢ range (k+1)) = range j ×ˢ range k := by
      ext ⟨x,y⟩
      simp only [mem_inter, mem_product, mem_range]
      omega
    simp_rw [he]
  have hc := card_union_add_card_inter (words n (j+1) k) (words n j (k+1))
  rw [hi, count_words, count_words, count_words] at hc
  rw [eq_sub_iff_add_eq]
  unfold missed
  exact_mod_cast hc

private theorem expand_diff (n j k : ℕ) (a b : ℝ) :
    diff₂ missed n j k a b =
      ((((j : ℝ)+1)*k)-a) * (((j+1 : ℝ)*k)-b) * ((j+1 : ℝ)*k)^n +
      ((j : ℝ)*(k+1)-a) * ((j : ℝ)*(k+1)-b) * ((j : ℝ)*(k+1))^n -
      ((j : ℝ)*k-a) * ((j : ℝ)*k-b) * ((j : ℝ)*k)^n := by
  simp only [diff₂, count, pow_add]
  ring

private theorem width : WidthRecurrence missed := by
  intro n j k
  rw [expand_diff, expand_diff]
  push_cast
  simp only [sub_self, zero_mul, mul_zero, add_zero, sub_zero]
  ring

private theorem symmetry : (fun n j k => missed n k j) = missed := by
  funext n j k
  apply Nat.cast_injective (R := ℝ)
  rw [count, count]
  simp only [mul_comm, add_comm]

/- 非零系数可以先在行数上、再在任意大的列数上特化，仍为非零多项式。 -/
private theorem specialize_far {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    {p : Polynomial R} (hp : p ≠ 0) :
    ∀ᶠ n : ℕ in atTop, p.eval (n : R) ≠ 0 := by
  have ht : Tendsto (Nat.cast : ℕ → R) atTop cofinite :=
    (Nat.cast_injective (R := R)).tendsto_cofinite.mono_left atTop_le_cofinite
  exact ht.eventually (show ∀ᶠ x in cofinite, ¬p.IsRoot x from
    (finite_setOfPred_isRoot hp).compl_mem_cofinite)

private theorem poly_zero {p : ℝ[X]}
    (ht : Tendsto (fun n : ℕ => p.eval (n : ℝ)) atTop (𝓝 0)) : p = 0 := by
  by_cases hd : 0 < p.degree
  · have h := (p.abs_tendsto_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (not_tendsto_nhds_of_tendsto_atTop h _ ht.abs).elim
  · have he := eq_C_of_degree_le_zero (le_of_not_gt hd)
    have hc : Tendsto (fun _ : ℕ => p.coeff 0) atTop (𝓝 (0 : ℝ)) := by
      rw [he] at ht
      simpa only [eval_C] using ht
    have h0 := tendsto_nhds_unique tendsto_const_nhds hc
    exact he.trans (by rw [h0, map_zero])

private theorem decay (p : ℝ[X]) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (fun n : ℕ => p.eval (n : ℝ) * r^n) atTop (𝓝 0) := by
  have hm (a : ℝ) (m : ℕ) :
      Tendsto (fun n : ℕ => (C a * X^m).eval (n : ℝ) * r^n) atTop (𝓝 0) := by
    simpa only [eval_mul, eval_C, eval_pow, eval_X, mul_assoc, mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one m hr hr').const_mul a
  induction p using Polynomial.induction_on with
  | C a => simpa using hm a 0
  | add p q ihp ihq =>
    simpa only [eval_add, add_mul, add_zero] using ihp.add ihq
  | monomial m a _ => exact hm a (m+1)

/-- 每个指数项除以最大底数的 n 次幂，d 是随平移量给定的长度增量。 -/
private noncomputable def part (p : ℝ[X]) (b M d n : ℕ) : ℝ :=
  p.eval (n : ℝ) * (b : ℝ)^(n+d) / (M : ℝ)^n

private theorem small (p : ℝ[X]) {b M : ℕ} (d : ℕ) (hb : b < M) :
    Tendsto (part p b M d) atTop (𝓝 0) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_of_lt hb)
  have hr : (b : ℝ) / M < 1 := (div_lt_one hM).mpr (by exact_mod_cast hb)
  have ht := (decay p (by positivity) hr).mul_const ((b : ℝ)^d)
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards with n
  rw [part, pow_add, div_pow]
  ring

private theorem top_nonzero {p : ℝ[X]} (hp : p ≠ 0) {M : ℕ} (hM : 0 < M) (d : ℕ) :
    ¬ Tendsto (part p M M d) atTop (𝓝 0) := by
  intro ht
  have hm : (M : ℝ) ≠ 0 := by positivity
  have hh := ht.div_const ((M : ℝ)^d)
  rw [zero_div] at hh
  apply hp
  apply poly_zero
  apply hh.congr'
  filter_upwards with n
  rw [part, pow_add]
  field_simp

private theorem last_shift {s : Finset (ℕ × ℕ)} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ u ∈ s, u ≠ m → u.1 < m.1 ∨ (u.1 = m.1 ∧ u.2 < m.2) := by
  obtain ⟨w, hw, hw'⟩ := s.exists_max_image Prod.fst hs
  let t := s.filter (fun u => u.1 = w.1)
  obtain ⟨m, hm, hm'⟩ := t.exists_max_image Prod.snd ⟨w, mem_filter.mpr ⟨hw,rfl⟩⟩
  obtain ⟨hms, hmw⟩ := mem_filter.mp hm
  refine ⟨m, hms, fun u hu hne => ?_⟩
  rcases (hw' u hu).lt_or_eq with hl | he
  · exact Or.inl (hmw.symm ▸ hl : u.1 < m.1)
  · have h1 := he.trans hmw.symm
    have h2 := hm' u (mem_filter.mpr ⟨hu, he⟩)
    exact Or.inr ⟨h1, h2.lt_of_ne (fun e => hne (Prod.ext h1 e))⟩

private theorem separate (j : ℕ) (u m : ℕ × ℕ)
    (hu : u.1 < m.1 ∨ (u.1 = m.1 ∧ u.2 < m.2)) :
    ∀ᶠ k : ℕ in atTop, (j+u.1+1)*(k+u.2) < (j+m.1+1)*(k+m.2) := by
  filter_upwards [eventually_gt_atTop ((j+u.1+1)*u.2)] with k hk
  rcases hu with h | ⟨h,e⟩
  · nlinarith [Nat.mul_le_mul_right k (show j+u.1+1+1 ≤ j+m.1+1 by omega)]
  · rw [h]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/- 对有限支集按字典序取最后的平移量 m。固定合适的 j 后，令 k 足够大，
   则 (j+m.1+1)(k+m.2) 是整个容斥展开中唯一最大的底数。 -/
private theorem transverse : ¬ TransverseRecurrence missed := by
  rintro ⟨s, c, h, hs, hc, recn⟩
  obtain ⟨m, hm, hlast⟩ := last_shift hs
  obtain ⟨j, hj⟩ := (specialize_far (hc m hm)).exists
  have wide : ∀ᶠ k : ℕ in atTop, ∀ u ∈ s, j+u.1 < k+u.2 := by
    apply (eventually_all_finset s).mpr
    intro u _
    filter_upwards [eventually_gt_atTop (j+u.1)] with k hk
    omega
  have sep : ∀ᶠ k : ℕ in atTop, ∀ u ∈ s.erase m,
      (j+u.1+1)*(k+u.2) < (j+m.1+1)*(k+m.2) := by
    apply (eventually_all_finset (s.erase m)).mpr
    intro u hu
    obtain ⟨hne, hus⟩ := mem_erase.mp hu
    exact separate j u m (hlast u hus hne)
  obtain ⟨k, hk, hw, hsep⟩ := ((specialize_far hj).and (wide.and sep)).exists
  let p := fun u => specialize (c u) j k
  let x := fun u : ℕ × ℕ => (j+u.1+1)*(k+u.2)
  let y := fun u : ℕ × ℕ => (j+u.1)*(k+u.2+1)
  let z := fun u : ℕ × ℕ => (j+u.1)*(k+u.2)
  let M := x m
  have hy (u) (hu : u ∈ s) : y u < x u := by
    dsimp [x,y]
    nlinarith [hw u hu]
  have hz (u) (hu : u ∈ s) : z u < x u := by
    dsimp [x,z]
    nlinarith [hw u hu]
  have hM : 0 < M := Nat.zero_lt_of_lt (hy m hm)
  let term := fun u n => part (p u) (x u) M (h u) n + part (p u) (y u) M (h u) n -
      part (p u) (z u) M (h u) n
  have hsum (n : ℕ) : ∑ u ∈ s, term u n = 0 := by
    calc
      _ = (∑ u ∈ s, (p u).eval (n : ℝ) *
          (missed (n+h u) (j+u.1) (k+u.2) : ℝ)) / (M : ℝ)^n := by
        rw [Finset.sum_div]
        apply sum_congr rfl
        intro u _
        rw [count]
        dsimp only [term, part, x, y, z]
        push_cast
        ring
      _ = 0 := by rw [show (∑ u ∈ s, (p u).eval (n : ℝ) *
          (missed (n+h u) (j+u.1) (k+u.2) : ℝ)) = 0 from recn n j k, zero_div]
  have hrest : Tendsto (fun n => ∑ u ∈ s.erase m, term u n) atTop (𝓝 0) := by
    have hterm (u) (hu : u ∈ s.erase m) : Tendsto (term u) atTop (𝓝 0) := by
      have hx : x u < M := hsep u hu
      have hus := (mem_erase.mp hu).2
      simpa only [term, add_zero, sub_zero] using
        ((small (p u) (h u) hx).add (small (p u) (h u) ((hy u hus).trans hx))).sub
          (small (p u) (h u) ((hz u hus).trans hx))
    simpa only [sum_const_zero] using
      (tendsto_finsetSum (f := term) (a := fun _ => (0 : ℝ)) (s.erase m) hterm)
  have ht := ((small (p m) (h m) (hz m hm)).sub (small (p m) (h m) (hy m hm))).sub hrest
  simp only [sub_zero] at ht
  apply top_nonzero (p := p m) hk hM (h m)
  apply ht.congr'
  filter_upwards with n
  have he := hsum n
  rw [← add_sum_erase s (fun u => term u n) hm] at he
  change part (p m) (x m) M (h m) n + part (p m) (y m) M (h m) n -
    part (p m) (z m) M (h m) n + (∑ u ∈ s.erase m, term u n) = 0 at he
  change part (p m) (z m) M (h m) n - part (p m) (y m) M (h m) n -
    (∑ u ∈ s.erase m, term u n) = part (p m) (x m) M (h m) n
  linear_combination -he

end GridWords

open GridWords in
theorem OMA.solution : type_of% @OMA.S_mo_44817_c2.main := by
  exact ⟨width, by rw [symmetry]; exact width, transverse⟩

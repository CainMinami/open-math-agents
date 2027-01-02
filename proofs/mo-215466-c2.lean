import OMAStatements.S_mo_215466_c2

namespace OMA.S_mo_215466_c2
variable {n m : ℕ} {A : Fin m → Fin n → ℝ} {b : Fin m → ℝ}

private theorem bound {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hf : fits A b w) (j : Fin m) : support A w j ≤ b j := by
  let x := fun i => if 0 ≤ A j i then w i else -w i
  have hx : ∀ i, |x i| ≤ w i := by
    intro i
    unfold x
    split <;> simp [abs_of_nonneg (hw i)]
  refine le_trans (le_of_eq ?_) (hf x hx j)
  apply Finset.sum_congr rfl
  intro i _
  unfold x
  split
  · next h => rw [abs_of_nonneg h]
  · next h => rw [abs_of_neg (lt_of_not_ge h), neg_mul, mul_neg]

private theorem monoRow (A : Fin m → Fin n → ℝ) {u v : Fin n → ℝ}
    (h : u ≤ v) (j : Fin m) : support A u j ≤ support A v j :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

private theorem scan (h : ∀ i, (rows A i).Nonempty) (l : List (Fin n))
    (u : Fin n → ℝ) (hu : ∀ j, support A u j ≤ b j) :
    let w := l.foldl (grow A b h) u
    u ≤ w ∧ (∀ j, support A w j ≤ b j) ∧
    ∀ i ∈ l, ∃ j, 0 < |A j i| ∧ support A w j = b j := by
  induction l generalizing u with
  | nil => exact ⟨le_rfl, hu, by simp⟩
  | cons i l ih =>
    let f := fun j => (b j - support A u j) / |A j i|
    let d := (rows A i).inf' (h i) f
    let v := grow A b h u i
    have hd : 0 ≤ d := Finset.le_inf' _ _ fun j _ =>
      div_nonneg (sub_nonneg.mpr (hu j)) (abs_nonneg _)
    have uv : u ≤ v := by
      intro k
      change u k ≤ u k + (if k = i then d else 0)
      split <;> linarith
    have eq (j) : support A v j = support A u j + d * |A j i| := by
      simp [support, v, grow, mul_add, Finset.sum_add_distrib, d, f, mul_comm]
    have hv (j) : support A v j ≤ b j := by
      rw [eq]
      rcases (abs_nonneg (A j i)).eq_or_lt with z | p
      · rw [← z, mul_zero, add_zero]
        exact hu j
      have hj : j ∈ rows A i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p⟩
      have t : d ≤ f j := Finset.inf'_le f hj
      have := (le_div_iff₀ p).mp t
      linarith
    obtain ⟨vw, hw, tight⟩ := ih v hv
    refine ⟨uv.trans vw, hw, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' (h k) f
      have p := (Finset.mem_filter.mp hj).2
      refine ⟨j, p, le_antisymm (hw j) (le_trans ?_ (monoRow A vw j))⟩
      rw [eq, show d = f j from he]
      unfold f
      rw [div_mul_cancel₀ _ p.ne']
      linarith
    · exact tight k hk

end OMA.S_mo_215466_c2

open OMA.S_mo_215466_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_215466_c2.main := by
  intro n m A b s _ hs hb ball
  let c : Fin n → ℝ := fun _ => s
  have hc : fits A b c := by
    intro x hx
    apply ball
    calc
      _ ≤ ∑ _i : Fin n, s ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = _ := by simp
  have h (i) : (rows A i).Nonempty := by
    by_contra hn
    obtain ⟨R, hr⟩ := hb
    let x := fun k => if k = i then |R| + 1 else (0 : ℝ)
    have hx : inside A b x := by
      intro j
      have z : A j i = 0 := by
        by_contra nz
        exact hn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, abs_pos.mpr nz⟩⟩
      have hz := hc (fun _ => 0) (fun k => by simpa [c] using hs.le) j
      simpa [x, z] using hz
    have t := hr x hx i
    simp only [x, if_true] at t
    linarith [le_abs_self R, le_abs_self (|R| + 1)]
  refine ⟨h, ?_⟩
  let w := (List.finRange n).foldl (grow A b h) c
  obtain ⟨cw, hw, tight⟩ := scan h (List.finRange n) c (bound (fun _ => hs.le) hc)
  have maximal : ∀ v, w ≤ v → fits A b v → v = w := by
    intro v hv hf
    funext i
    apply le_antisymm _ (hv i)
    by_contra! hi
    obtain ⟨j, p, e⟩ := tight i (List.mem_finRange i)
    have lt : support A w j < support A v j :=
      Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hv k) (abs_nonneg _))
        ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hi p⟩
    exact (lt.trans_le (bound (fun k => hs.le.trans ((cw k).trans (hv k))) hf j)).ne e
  have pos (i) : 0 < 2 * c i := mul_pos (by norm_num) hs
  have cmp (i) : 2 * c i ≤ 2 * w i := by exact mul_le_mul_of_nonneg_left (cw i) (by norm_num)
  refine ⟨?_, cw, Finset.prod_le_prod (fun i _ => (pos i).le) (fun i _ => cmp i), maximal, ?_⟩
  · intro x hx j
    refine le_trans (Finset.sum_le_sum ?_) (hw j)
    intro i _
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _))
  · rintro ⟨v, cv, hf⟩
    apply Finset.prod_lt_prod (fun i _ => pos i) (fun i _ => cmp i)
    by_contra! hn
    have wc : w ≤ c := fun i => by
      have t : 2 * w i ≤ 2 * c i := hn i (Finset.mem_univ _)
      linarith
    exact cv.not_ge ((maximal v (wc.trans cv.le) hf).le.trans wc)

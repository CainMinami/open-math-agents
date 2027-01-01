import OMAStatements.S_mo_192035_c2

open OMA.S_mo_192035_c2

private theorem prepend {n : ℕ} {a : ℕ} {t : Fin n → ℕ}
    (ht : StrictMono t) (h : ∀ i, a < t i) :
    StrictMono (Fin.cons a t : Fin (n+1) → ℕ) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Fin.cons_zero, Fin.cons_succ, h, ht.lt_iff_lt]

private theorem lower {n : ℕ} {a b : ℕ} {t : Fin n → ℕ}
    (hab : a < b) (h : ∀ i, b < t i) :
    ∀ i, a < (Fin.cons b t : Fin (n+1) → ℕ) i := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using hab
  | succ j => simpa using hab.trans (h j)

private theorem sortedBlock {n a b c d e f : ℕ} {t : Fin n → ℕ}
    (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d)
    (he : d < e) (hf : e < f) (ht : StrictMono t) (hl : ∀ i, f < t i) :
    StrictMono (block a b c d e f t) ∧ ∀ i, 0 < block a b c d e f t i := by
  have l₅ := lower hf hl
  have l₄ := lower he l₅
  have l₃ := lower hd l₄
  have l₂ := lower hc l₃
  have l₁ := lower hb l₂
  exact ⟨prepend (prepend (prepend (prepend (prepend (prepend ht hl) l₅) l₄) l₃) l₂) l₁,
    lower ha l₁⟩

private noncomputable def term (s u : ℝ) := (u/s) * Real.logb 2 (u/s)

private theorem splitCost (s u : ℝ) (hs : 0 < s) (hu : 0 < u) :
    term s u + term s (2*u) - term s (3*u) =
      u/s * (2 * Real.logb 2 2 - 3 * Real.logb 2 3) := by
  unfold term Real.logb
  rw [mul_div_assoc, mul_div_assoc,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (div_pos hu hs).ne',
    Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (div_pos hu hs).ne']
  ring

theorem OMA.solution : type_of% @OMA.S_mo_192035_c2.main := by
  intro n x y z w t hx hxz hz hy h ht hl a b
  obtain ⟨sa,pa⟩ : StrictMono a ∧ ∀ i, 0 < a i := by
    apply sortedBlock <;> first | exact ht | omega | intro i; specialize hl i; omega
  obtain ⟨sb,pb⟩ : StrictMono b ∧ ∀ i, 0 < b i := by
    apply sortedBlock <;> first | exact ht | omega | exact hl
  have mass : (∑ i, a i) = ∑ i, b i := by
    simp only [a,b,block,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    omega
  refine ⟨sa,pa,sb,pb,mass,?_ ,?_⟩
  · have eq : (∑ i, (a i : ℝ)) = ∑ i, (b i : ℝ) := by exact_mod_cast mass
    have pos : 0 < ∑ i, (b i : ℝ) :=
      Finset.sum_pos (fun i _ => by exact_mod_cast pb i) Finset.univ_nonempty
    intro he
    have he0 := congrFun he 0
    unfold prob at he0
    rw [eq] at he0
    have he' := (div_left_inj' pos.ne').mp he0
    simp only [a,b,block,Fin.cons_zero] at he'
    exact (ne_of_lt hxz) (by exact_mod_cast he')
  · have eq : (∑ i, (a i : ℝ)) = ∑ i, (b i : ℝ) := by exact_mod_cast mass
    let s := ∑ i, (b i : ℝ)
    have hs : 0 < s :=
      Finset.sum_pos (fun i _ => by exact_mod_cast pb i) Finset.univ_nonempty
    unfold entropy prob
    rw [eq]
    change -(∑ i, term s (a i)) = -(∑ i, term s (b i))
    simp only [a,b,block,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Nat.cast_mul,
      Nat.cast_ofNat]
    have bal : (x:ℝ)+y = z+w := by exact_mod_cast h
    have aux := congrArg (fun r : ℝ => r/s * (2 * Real.logb 2 2 - 3 * Real.logb 2 3)) bal
    rw [add_div, add_div, add_mul, add_mul] at aux
    have py : 0 < y := by omega
    have pz : 0 < z := by omega
    have hw : 0 < w := by omega
    linarith only [aux, splitCost s x hs (by positivity), splitCost s y hs (by positivity),
      splitCost s z hs (by positivity), splitCost s w hs (by positivity)]

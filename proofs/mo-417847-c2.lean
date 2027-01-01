import OMAStatements.S_mo_417847_c2

open Filter Topology

namespace OMA.S_mo_417847_c2

private def splice {α : Type} (N : ℕ) (x : α) (f : ℕ → α) (i : ℕ) : α :=
  if i < N then f i else if i = N then x else f (i - 1)

private def eraseAt (N : ℕ) (d : ℕ → ℂ) (i : ℕ) : ℂ :=
  d (if i < N then i else i + 1)

private lemma erase_splice (N : ℕ) (x : ℂ) (d : ℕ → ℂ) :
    eraseAt N (splice N x d) = d := by
  funext i
  by_cases hi : i < N
  · simp [eraseAt, splice, hi]
  · simp [eraseAt, splice, hi, show ¬ i + 1 < N by omega, show i + 1 ≠ N by omega]

private lemma splice_erase (N : ℕ) (d : ℕ → ℂ) :
    splice N (d N) (eraseAt N d) = d := by
  funext i
  unfold splice eraseAt
  split_ifs <;> first | rfl | (congr 1; omega)

private lemma sums (N : ℕ) (F : Family) (d : ℕ → ℂ) (z : ℂ)
    (k : ℕ) (hk : N ≤ k) :
    (∑ i ∈ Finset.range (k + 1), d i * splice N 0 F i z) =
      ∑ i ∈ Finset.range k, eraseAt N d i * F i z := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ]
    simp only [splice, lt_self_iff_false, ↓reduceIte, Pi.zero_apply, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    simp [eraseAt, Finset.mem_range.mp hi]
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp [splice, eraseAt, not_lt.mpr hk, show ¬ k + 1 < N by omega,
      show k + 1 ≠ N by omega]

private lemma membership (Ω : Set ℂ) (N : ℕ) (F : Family) (d : ℕ → ℂ) :
    d ∈ solutions Ω (splice N 0 F) ↔ eraseAt N d ∈ solutions Ω F := by
  change (∀ z ∈ Ω, Tendsto (fun k : ℕ =>
    ∑ i ∈ Finset.range k, d i * splice N 0 F i z) atTop (𝓝 0)) ↔
    (∀ z ∈ Ω, Tendsto (fun k : ℕ =>
    ∑ i ∈ Finset.range k, eraseAt N d i * F i z) atTop (𝓝 0))
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_congr' ((eventually_ge_atTop N).mono fun k hk => sums N F d z k hk)

private noncomputable def splitSolution (Ω : Set ℂ) (N : ℕ) (F : Family) :
    solutions Ω (splice N 0 F) ≃ₗ[ℂ] (solutions Ω F × ℂ) where
  toFun d := (⟨eraseAt N d.val, (membership Ω N F _).mp d.property⟩, d.val N)
  invFun p := ⟨splice N p.2 p.1.val, (membership Ω N F _).mpr (by
    rw [erase_splice]
    exact p.1.property)⟩
  left_inv d := Subtype.ext (splice_erase N d.val)
  right_inv p := Prod.ext (Subtype.ext (erase_splice N p.2 p.1.val))
    (by change splice N p.2 p.1.val N = p.2; simp [splice])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def shiftedAnswers (N : ℕ) (a : Oracle) : Oracle :=
  fun q => splice N (0, 0) (fun i => a (i, q.2)) q.1

private lemma shiftedValid {Ω : Set ℂ} {F : Family} {a : Oracle}
    (h : Admissible Ω F a) (N : ℕ) :
    Admissible Ω (splice N 0 F) (shiftedAnswers N a) := by
  obtain ⟨hd, ⟨C, r, hc, hr, hr', bound⟩, ha, hf⟩ := h
  refine ⟨?_, ⟨C / r, r, by positivity, hr, hr', ?_⟩, ?_, ?_⟩
  · intro n
    unfold splice
    split_ifs
    · exact hd _
    · exact differentiableOn_const _
    · exact hd _
  · intro n z hz
    unfold splice
    split_ifs with hn he
    · exact (bound n z hz).trans (mul_le_mul_of_nonneg_right
        (le_div_iff₀ hr |>.mpr (mul_le_of_le_one_right hc.le hr'.le)) (by positivity))
    · rw [Pi.zero_apply, norm_zero]
      positivity
    · apply (bound (n - 1) z hz).trans
      have e : r ^ n = r ^ (n - 1) * r := by
        rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
      rw [e]
      exact le_of_eq (by field_simp)
  · intro n z p hz
    simp only [shiftedAnswers, splice]
    split_ifs
    · exact ha _ _ _ hz
    · simp only [Rat.cast_zero, zero_mul, add_zero, Pi.zero_apply, sub_zero, norm_zero]
      positivity
    · exact ha _ _ _ hz
  · let : FiniteDimensional ℂ (solutions Ω F) := hf
    exact FiniteDimensional.of_injective (splitSolution Ω N F).toLinearMap
      (splitSolution Ω N F).injective

end OMA.S_mo_417847_c2

open OMA.S_mo_417847_c2

theorem OMA.solution : type_of% @OMA.S_mo_417847_c2.main := by
  intro Ω _ _ F a h
  let : FiniteDimensional ℂ (solutions Ω F) := h.2.2.2
  constructor
  · intro N
    refine ⟨splice N 0 F, shiftedAnswers N a, shiftedValid h N, ?_, ?_⟩
    · intro n hn
      simp [shiftedAnswers, splice, hn]
    · rw [(splitSolution Ω N F).finrank_eq, Module.finrank_prod, Module.finrank_self]
  · rintro ⟨output, access, correct⟩
    obtain ⟨s, hs⟩ := access F a h
    let N := s.sup Prod.fst + 1
    have hg := shiftedValid h N
    have e := hs _ _ hg (by
      intro q hq
      have lt : q.1 < N := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hq)
      simp [shiftedAnswers, splice, lt])
    rw [correct F a h, correct _ _ hg, (splitSolution Ω N F).finrank_eq,
      Module.finrank_prod, Module.finrank_self] at e
    omega

import OMAStatements.S_mo_208882_c2

open Finset Matrix OMA.S_mo_208882_c2
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (a b : E → V)

private def inc (s : Finset E) :=
  Fintype.linearCombination (ZMod 2) (fun e : ↥s => col a b e)

omit [Fintype V] [DecidableEq E] in
private theorem dims (s : Finset E) :
    rk a b s + Module.finrank (ZMod 2) (inc a b s).ker = s.card := by
  have hr : Set.range (fun e : ↥s => col a b e) = col a b '' (s : Set E) := by
    ext
    simp
  have he : (inc a b s).range = Submodule.span (ZMod 2) (col a b '' (s : Set E)) := by
    rw [← hr]
    exact Fintype.range_linearCombination _ _
  have h := (inc a b s).finrank_range_add_finrank_ker
  rw [he] at h
  simpa [rk] using h

omit [DecidableEq E] in
private theorem bounds (s : Finset E) :
    rk a b s ≤ rk a b univ ∧ rk a b s ≤ s.card := by
  constructor
  · exact Submodule.finrank_mono (Submodule.span_mono
      (Set.image_mono (show (s : Set E) ⊆ ↑(univ : Finset E) by simp)))
  · exact Nat.le.intro (dims a b s)

private theorem curve {R : Type} [CommRing R] (x y : R) (h : (x-1)*(y-1) = 1) :
    (pencil a b x y).det = tutte a b x y := by
  simp only [pencil, det_diagonal, Fintype.prod_sum_type, Sum.elim_inl,
    Sum.elim_inr, prod_const, card_univ, Fintype.card_fin]
  have hy : y ^ Fintype.card E = ∑ s : Finset E, (y-1)^s.card := by
    simpa using (prod_one_add (f := fun _ : E => y-1) univ)
  rw [hy, mul_sum]
  apply sum_congr rfl
  intro s _
  obtain ⟨h₁,h₂⟩ := bounds a b s
  have ha := pow_sub_mul_pow (x-1) h₁
  have hb := pow_sub_mul_pow (y-1) h₂
  calc
    _ = ((x-1)^(rk a b univ-rk a b s) * (y-1)^(s.card-rk a b s)) *
        ((x-1)^rk a b s * (y-1)^rk a b s) := by
          rw [mul_mul_mul_comm, ha, hb]
    _ = _ := by rw [← mul_pow, h, one_pow, mul_one]

private def bits (s t : Finset E) : ↥s → ZMod 2 :=
  fun i => if i.val ∈ t then 1 else 0

omit [Fintype V] [Fintype E] in
private theorem evalBits (s t : Finset E) (ht : t ⊆ s) :
    inc a b s (bits s t) = ∑ i ∈ t, col a b i := by
  have hf : s.filter (· ∈ t) = t := by ext i; simp; exact fun h => ht h
  rw [show (∑ i ∈ t, col a b i) = ∑ i ∈ s, if i ∈ t then col a b i else 0 by
        rw [← sum_filter, hf], sum_subtype s (F := inferInstanceAs (Fintype ↥s)) (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  simp [inc, Fintype.linearCombination_apply, bits, ite_smul]

private theorem countEven (s : Finset E) :
    (2 : ℤ)^(s.card - rk a b s) =
      ∑ t ∈ s.powerset, if ∑ i ∈ t, col a b i = 0 then (1 : ℤ) else 0 := by
  classical
  have hd := dims a b s
  have hk : Fintype.card (inc a b s).ker = 2^(s.card - rk a b s) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
        show s.card - rk a b s = Module.finrank (ZMod 2) (inc a b s).ker by omega]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  norm_cast
  rw [← hk, ← card_univ]
  symm
  let f (t : Finset E) (h : t ∈ s.powerset.filter (fun t => ∑ i ∈ t, col a b i = 0)) :
      (inc a b s).ker := ⟨bits s t, by
    obtain ⟨ht,hz⟩ := mem_filter.mp h
    rw [LinearMap.mem_ker, evalBits a b s t (mem_powerset.mp ht), hz]⟩
  apply card_bij f
  · intros; exact mem_univ _
  · intro t ht u hu he
    have hs := mem_powerset.mp (mem_filter.mp ht).1
    have hs' := mem_powerset.mp (mem_filter.mp hu).1
    ext i
    by_cases hi : i ∈ s
    · have eq : bits s t ⟨i,hi⟩ = bits s u ⟨i,hi⟩ := congrFun (congrArg Subtype.val he) _
      by_cases h : i ∈ t <;> by_cases h' : i ∈ u <;> simp_all [bits]
    · exact iff_of_false (fun h => hi (hs h)) (fun h => hi (hs' h))
  · intro z _
    let t := s.filter fun i => ∃ h : i ∈ s, z.val ⟨i,h⟩ = 1
    have ht : t ⊆ s := filter_subset _ _
    have he : bits s t = z.val := by
      funext i
      have hz : z.val i = 0 ∨ z.val i = 1 := by
        generalize z.val i = n
        fin_cases n
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases i with ⟨i,hi⟩
      rcases hz with hz | hz <;> simp [bits, t, hi, hz]
    refine ⟨t, mem_filter.mpr ⟨mem_powerset.mpr ht, ?_⟩, Subtype.ext he⟩
    rw [← evalBits a b s t ht, he]
    exact z.property

private theorem invert (g : Finset E → ℤ) :
    (∑ s : Finset E, (-1 : ℤ)^s.card * ∑ t ∈ s.powerset, g t) =
      (-1 : ℤ)^Fintype.card E * g univ := by
  have hh (s : Finset E) : s.powerset = univ.filter (fun t => t ⊆ s) := by
    ext; simp
  simp_rw [hh, sum_filter, mul_sum]
  rw [sum_comm, sum_eq_single (univ : Finset E)]
  · simp [univ_subset_iff]
  · intro t _ ht
    have hn : ¬ ∀ i, i ∈ t := fun h => ht (eq_univ_of_forall h)
    obtain ⟨i,hi⟩ := not_forall.mp hn
    rw [← powerset_univ, ← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase i univ),
      ← sum_add_distrib]
    apply sum_eq_zero
    intro s hs
    have h : i ∉ s := fun he => notMem_erase i univ (mem_powerset.mp hs he)
    rw [card_insert_of_notMem h, pow_succ]
    by_cases hts : t ⊆ s <;> simp [subset_insert_iff_of_notMem hi, hts]
  · simp

private theorem special :
    (parityMatrix a b).det = tutte a b (0 : ℤ) (-1) := by
  classical
  let g (t : Finset E) : ℤ := if ∑ i ∈ t, col a b i = 0 then 1 else 0
  have hp : (∏ v, if (∑ e, col a b e) v = 0 then (1 : ℤ) else 0) = g univ := by
    rw [prod_ite_zero]
    simp [g, funext_iff]
  simp only [parityMatrix, det_diagonal, Fintype.prod_sum_type, Sum.elim_inl,
    Sum.elim_inr, prod_const, card_univ, Fintype.card_sum, Fintype.card_fin, pow_add, hp]
  rw [mul_assoc, ← invert g, mul_sum]
  apply sum_congr rfl
  intro s _
  obtain ⟨h₁,h₂⟩ := bounds a b s
  dsimp only [g]
  rw [← countEven, zero_sub, show (-1 : ℤ)-1 = -1 * 2 by norm_num, mul_pow]
  have he : (-1 : ℤ)^rk a b s * (-1)^rk a b s = 1 := by
    rw [← mul_pow]; simp
  calc
    _ = ((-1 : ℤ)^(rk a b univ - rk a b s) * (-1)^rk a b s) *
        (((-1 : ℤ)^(s.card - rk a b s) * (-1)^rk a b s) * 2^(s.card - rk a b s)) := by
          rw [pow_sub_mul_pow _ h₁, pow_sub_mul_pow _ h₂]
    _ = _ := by
      have rearrange (u v w z : ℤ) (hv : v * v = 1) :
          (u * v) * ((w * v) * z) = u * (w * z) := by
        calc
          _ = u * (w * z) * (v * v) := by ring
          _ = _ := by rw [hv, mul_one]
      exact rearrange _ _ _ _ he

theorem OMA.solution : type_of% @OMA.S_mo_208882_c2.main := by
  intro V E _ _ _ _ _ a b _
  exact ⟨fun x y h => curve a b x y h, special a b⟩
end

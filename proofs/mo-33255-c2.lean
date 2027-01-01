import OMAStatements.S_mo_33255_c2
open Matrix Polynomial
open OMA.S_mo_33255_c2
noncomputable section
variable {V : Type} (G : SimpleGraph V)

private theorem recover (x : V → ℝ) : readOut (encode G x) = x := rfl

private def plane : AffineSubspace ℝ (Spectra (Index V)) where
  carrier := Set.range (encode G)
  smul_vsub_vadd_mem' := by
    rintro c _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨z,rfl⟩
    refine ⟨c • (x - y) + z, ?_⟩
    have h (s : Slot V) : slack G (c • (x-y) + z) s =
        c * (slack G x s - slack G y s) + slack G z s := by
      rcases s with v | v | ⟨u,v⟩
      · simp [slack]
      · simp [slack]; ring
      · by_cases e : G.Adj u v <;> simp [slack,e]; ring
    funext ⟨s,b⟩
    cases b <;> apply Prod.ext <;>
      simp [encode, vsub_eq_sub, vadd_eq_add, h]; ring

private def D (r : ℝ) : M := diagonal ![(r : ℂ), 0]

variable [Fintype V]
private theorem feasible (x : V → ℝ) :
    encode G x ∈ LR (Index V) ↔ x ∈ fractional G := by
  classical
  constructor
  · rintro ⟨A,_,ha⟩
    have h (s : Slot V) : 0 ≤ slack G x s := (ha (s,false)).2.1
    constructor
    · intro v
      exact ⟨h (.inl v), sub_nonneg.mp (h (.inr (.inl v)))⟩
    · intro u v e
      have t := h (.inr (.inr (u,v)))
      simp [slack,e] at t
      linarith
  · rintro ⟨hx,he⟩
    have h (s : Slot V) : 0 ≤ slack G x s := by
      rcases s with v | v | ⟨u,v⟩
      · exact (hx v).1
      · exact sub_nonneg.mpr (hx v).2
      · simp only [slack]
        split
        next e => linarith [he u v e]
        next => exact le_rfl
    refine ⟨fun (s,b) => D (if b then -slack G x s else slack G x s), ?_, ?_⟩
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero
      intro s _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D]
    · rintro ⟨s,b⟩
      refine ⟨isHermitian_diagonal_of_self_adjoint _ ?_, ?_, ?_⟩
      · unfold IsSelfAdjoint
        funext i
        fin_cases i <;> simp
      · cases b <;> simp [encode,h]
      · cases b <;> simp [D,charpoly_diagonal,Fin.prod_univ_two,encode,mul_comm]

omit [Fintype V] in
private theorem discrete (S : Set V) :
    independent G S ↔ point S ∈ fractional G := by
  classical
  constructor
  · intro hs
    constructor
    · intro v
      by_cases hv : v ∈ S <;> simp [point,hv]
    · intro u v e
      by_cases hu : u ∈ S
      · simp [point,hu,hs u v e hu]
      · by_cases hv : v ∈ S <;> simp [point,hu,hv]
  · intro h u v e hu hv
    have t := h.2 u v e
    norm_num [point,hu,hv] at t

omit [Fintype V] in
private theorem compactFrac : IsCompact (fractional G) := by
  have eq : fractional G = Set.Icc (0 : V → ℝ) 1 ∩
      ⋂ u, ⋂ v, ⋂ (_ : G.Adj u v), {x : V → ℝ | x u + x v ≤ 1} := by
    ext x
    simp [fractional,Set.mem_Icc,Pi.le_def,forall_and]
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_iInter fun u => isClosed_iInter fun v =>
    isClosed_iInter fun _ => isClosed_le ((continuous_apply u).add (continuous_apply v)) continuous_const)

private def obj (w : V → ℝ) : Spectra (Index V) →ₗ[ℝ] ℝ where
  toFun a := weight w (readOut a)
  map_add' a b := by simp [weight,readOut,mul_add,Finset.sum_add_distrib]
  map_smul' c a := by
    simp [weight,readOut,Finset.mul_sum,mul_left_comm]

private theorem solveGraph (w : V → ℝ) : relaxation G w := by
  classical
  let F := LR (Index V) ∩ (plane G : Set (Spectra (Index V)))
  have mem (x : V → ℝ) : encode G x ∈ F ↔ x ∈ fractional G :=
    ⟨fun h => (feasible G x).mp h.1, fun h => ⟨(feasible G x).mpr h, ⟨x,rfl⟩⟩⟩
  have proj (a) (ha : a ∈ F) : readOut a ∈ fractional G := by
    obtain ⟨x,rfl⟩ := (show a ∈ Set.range (encode G) from ha.2)
    exact (mem x).mp ha
  refine ⟨plane G,obj w,fun _ => rfl,?_,fun S => (discrete G S).trans (mem _).symm,?_⟩
  · exact Set.Subset.antisymm (Set.image_subset_iff.mpr fun a ha => proj a ha)
      (fun x hx => ⟨encode G x,(mem x).mpr hx,recover G x⟩)
  · have hn : (fractional G).Nonempty := ⟨0,by simp [fractional]⟩
    have hc : Continuous (weight w) := by unfold weight; fun_prop
    obtain ⟨x,hx,hm⟩ := (compactFrac G).exists_isMaxOn hn hc.continuousOn
    exact ⟨encode G x,(mem x).mpr hx,fun b hb => hm (proj b hb),
      fun S hS => hm ((discrete G S).mp hS)⟩

theorem OMA.solution : type_of% @OMA.S_mo_33255_c2.main := by
  classical
  refine ⟨fun V _ G w => solveGraph G w, ?_⟩
  intro n
  dsimp only
  refine ⟨(feasible _ _).mpr ?_, ?_, ?_⟩
  · norm_num [fractional]
  · rw [recover]
    simp [weight,div_eq_mul_inv]
  · intro S h
    by_cases hs : S.Nonempty
    · obtain ⟨v,hv⟩ := hs
      unfold weight
      rw [Finset.sum_eq_single v]
      · simp [point,hv]
      · intro u _ huv
        have hu : u ∉ S := h v u (by simpa using Ne.symm huv) hv
        simp [point,hu]
      · simp
    · rw [Set.not_nonempty_iff_eq_empty.mp hs]
      simp [weight,point]
end

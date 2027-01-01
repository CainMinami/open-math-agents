import OMAStatements.S_mo_209709_c2

open OMA.S_mo_209709_c2 Filter Topology

private abbrev T : Network 2 where
  v := 3
  m := 3
  left := ![0,1,0]
  right := ![2,2,1]
  source := ![0,1]
  sink := 2
  k := fun _ => 2
  route := fun i b => if i = 0 then (if b = 0 then {0} else {2,1})
                      else (if b = 0 then {1} else {2,0})

private lemma paths : AllPaths T := by
  unfold AllPaths Function.Injective connects
  change ∀ i : Fin 2, (∀ ⦃a b : Fin 2⦄, T.route i a = T.route i b → a = b) ∧
    ∀ S : Finset (Fin 3), _
  intro i
  constructor
  · intro a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> decide
  · intro S
    have cuts (P : (Fin 3 → Bool) → Prop) :
        (∀ C, P C) ↔ ∀ x y z, P ![x,y,z] := by
      refine ⟨fun h _ _ _ => h _, fun h C => ?_⟩
      have eq : ![C 0,C 1,C 2] = C := by ext j; fin_cases j <;> rfl
      exact eq ▸ h (C 0) (C 1) (C 2)
    fin_cases i <;>
      simp [T, cuts, Bool.forall_bool, Finset.ext_iff, Fin.exists_fin_succ,
        Fin.forall_fin_succ, Fin.succ, Finset.mem_erase, Matrix.cons_val] <;> grind

private noncomputable def cost (e : Fin 3) : ℝ := if e = 2 then 3 else 4

private lemma two (r : ℝ) (hr : WorstBound 2 r) : 1 < r := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have valid : Valid T cost := by
    refine ⟨paths, ?_, ⟨fun _ => (0 : Fin 2)⟩, ?_⟩
    · intro e
      unfold cost
      split <;> norm_num
    · change ∀ p : Fin 2 → Fin 2, _
      intro p
      have eq : p = ![p 0, p 1] := by ext j; fin_cases j <;> rfl
      rw [eq]
      generalize p 0 = x, p 1 = y
      fin_cases x <;> fin_cases y <;>
        simp only [social, used, T] <;> norm_num [T, Finset.univ_fin2, Finset.biUnion_insert, cost,
          h02, h12, h02.symm, h12.symm, Finset.sum_insert, Finset.insert_union]
  obtain ⟨p, hp, h⟩ := hr T cost valid
  change Fin 2 → Fin 2 at p
  have eq : p = ![p 0, p 1] := by ext j; fin_cases j <;> rfl
  have c := h (![0,1] : Fin 2 → Fin 2)
  have a := hp 0 (0 : Fin 2)
  have b := hp 1 (0 : Fin 2)
  rw [eq] at a b c
  generalize p 0 = x, p 1 = y at a b c
  fin_cases x <;> fin_cases y <;>
    simp only [social, used, bill, users, T] at a b c <;>
    norm_num [Finset.univ_fin2, Finset.biUnion_insert, Finset.insert_union,
      cost, h02, h12, h02.symm, h12.symm, Finset.sum_insert] at c <;>
    norm_num [Finset.univ_fin2, Finset.filter_insert, Function.update, cost,
      Finset.filter_singleton, h02, h12, h02.symm, h12.symm, Finset.sum_insert] at a <;>
    norm_num [Finset.univ_fin2, Finset.filter_insert, Function.update, cost,
      Finset.filter_singleton, h02, h12, h02.symm, h12.symm, Finset.sum_insert] at b
  linarith

private lemma stable {n : ℕ} (G : Network n) (w : Fin G.m → ℝ)
    (v : ℝ → Fin G.m → ℝ) (hv : ∀ e, Continuous (fun t => v t e)) (hz : v 0 = w) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q, Nash G (v t) q → Nash G w q := by
  have cont (q : Profile G) (i : Fin n) : Continuous (fun t => bill G (v t) q i) := by
    unfold bill
    exact continuous_finsetSum _ fun e _ => (hv e).div_const _
  apply eventually_all.mpr
  intro q
  by_cases h : Nash G w q
  · exact Eventually.of_forall fun _ _ => h
  unfold Nash at h
  push Not at h
  obtain ⟨i,b,hb⟩ := h
  have he : ∀ᶠ t in 𝓝 (0 : ℝ),
      bill G (v t) (Function.update q i b) i < bill G (v t) q i :=
    (isOpen_lt (cont (Function.update q i b) i) (cont q i)).eventually_mem
      (by simpa only [Set.mem_ofPred_eq, hz] using hb)
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ ht hn => (ht.not_ge (hn i b)).elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_209709_c2.main) := by
  intro h
  obtain ⟨r,G,w,valid,bound,p,o,_,unique,_,ratio⟩ := h 2 (by decide)
  obtain ⟨paths,hw,ne,pos⟩ := valid
  have gap : social G w o < social G w p := by
    rw [ratio]
    exact lt_mul_of_one_lt_left (pos o) (two r bound)
  obtain ⟨e,ep,eo⟩ : ∃ e ∈ used G p, e ∉ used G o := by
    by_contra! hs
    exact gap.not_ge (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hw i))
  let v := fun (t : ℝ) (d : Fin G.m) => w d + if d = e then t else 0
  have cv (d) : Continuous (fun t => v t d) := by
    by_cases hd : d = e <;> simp [v, hd] <;> fun_prop
  have hz : v 0 = w := by funext d; simp [v]
  obtain ⟨t,ht,keep⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (stable G w v cv hz)).exists
  change 0 < t at ht
  have inc (d) : w d ≤ v t d := by
    unfold v
    split <;> linarith
  have good : Valid G (v t) :=
    ⟨paths, fun d => (hw d).trans (inc d), ne, fun q =>
      (pos q).trans_le (Finset.sum_le_sum fun d _ => inc d)⟩
  obtain ⟨q,hq,hcost⟩ := bound G (v t) good
  have eq := unique q (keep q hq)
  subst q
  have same : social G (v t) o = social G w o := by
    apply Finset.sum_congr rfl
    intro d hd
    have de : d ≠ e := by rintro rfl; contradiction
    simp [v,de]
  have more : social G w p < social G (v t) p :=
    Finset.sum_lt_sum (fun d _ => inc d) ⟨e,ep,by simp [v,ht]⟩
  exact more.not_ge (by simpa only [same, ← ratio] using hcost o)

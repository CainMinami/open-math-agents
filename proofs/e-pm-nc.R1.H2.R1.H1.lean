import OMAReductions.R_e_pm_nc_R1_H2_R1

open OMA.S_e_pm_nc

namespace EpmNcH1Proof

/-! ### Part A: Input-position pigeonhole bound and output-length polynomial bound -/

private lemma run_add (M : Machine) (x : List Bool) (a b : ℕ) :
    run M x (a + b) = Nat.iterate (step M x) b (run M x a) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, run, ih, Function.iterate_succ_apply']

private lemma step_of_halted {M : Machine} {x : List Bool} {c : Config M} {b : Bool}
    (h : c.halted = some b) : step M x c = c := by
  simp [step, h]

private lemma run_of_halted {M : Machine} {x : List Bool} {t : ℕ} {b : Bool}
    (h : (run M x t).halted = some b) (k : ℕ) : run M x (t + k) = run M x t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, run, ih, step_of_halted h]

private lemma halted_mono {M : Machine} {x : List Bool} {t1 t2 : ℕ} {b : Bool}
    (hle : t1 ≤ t2) (h : (run M x t1).halted = some b) :
    (run M x t2).halted = some b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [run_of_halted h k, h]

private lemma visited_step_sub (M : Machine) (x : List Bool) (c : Config M) :
    c.visited ⊆ (step M x c).visited := by
  unfold step
  cases c.halted with
  | some _ => exact Finset.Subset.rfl
  | none => exact Finset.subset_union_left

private lemma visited_mono {M : Machine} {x : List Bool} {t1 t2 : ℕ} (hle : t1 ≤ t2) :
    (run M x t1).visited ⊆ (run M x t2).visited := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    exact ih.trans (by rw [← Nat.add_assoc, run]; exact visited_step_sub M x _)

private lemma workPos_mem_visited (M : Machine) (x : List Bool) (t : ℕ) (i : Fin M.workTapes) :
    (i, (run M x t).workPos i) ∈ (run M x t).visited := by
  induction t with
  | zero =>
    simp [run, initialConfig]
  | succ t ih =>
    rw [run]
    unfold step
    cases (run M x t).halted with
    | some _ => exact ih
    | none =>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

private lemma workTape_blank_of_not_visited (M : Machine) (x : List Bool) (t : ℕ)
    (i : Fin M.workTapes) (p : ℕ) (h : (i, p) ∉ (run M x t).visited) :
    (run M x t).workTape i p = M.blankSymbol := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run] at h ⊢
    unfold step at h ⊢
    cases hhalt : (run M x t).halted with
    | some _ =>
      simp only [hhalt] at h ⊢
      exact ih h
    | none =>
      simp only [hhalt] at h ⊢
      have hnot : (i, p) ∉ (run M x t).visited := fun hm => h (Finset.mem_union_left _ hm)
      have hne : p ≠ (run M x t).workPos i := by
        intro heq
        subst heq
        exact hnot (workPos_mem_visited M x t i)
      rw [if_neg hne]
      exact ih hnot

private lemma inputPos_step_le (M : Machine) (x : List Bool) (t : ℕ) :
    (run M x (t + 1)).inputPos ≤ (run M x t).inputPos + 1 := by
  rw [run]
  unfold step
  cases h : (run M x t).halted with
  | some _ => simp only; omega
  | none =>
    simp only
    cases (M.transition (run M x t).state x[(run M x t).inputPos]?
      (fun i => (run M x t).workTape i ((run M x t).workPos i))).inputMove <;>
      simp [Move.apply] <;> omega

private lemma inputPos_step_ge (M : Machine) (x : List Bool) (t : ℕ) :
    (run M x t).inputPos ≤ (run M x (t + 1)).inputPos + 1 := by
  rw [run]
  unfold step
  cases h : (run M x t).halted with
  | some _ => simp only; omega
  | none =>
    simp only
    cases (M.transition (run M x t).state x[(run M x t).inputPos]?
      (fun i => (run M x t).workTape i ((run M x t).workPos i))).inputMove <;>
      simp [Move.apply] <;> omega

private lemma exists_last_inputPos_eq (M : Machine) (x : List Bool) {t : ℕ} {m : ℕ}
    (hm : m ≤ (run M x t).inputPos) :
    ∃ τ ≤ t, (run M x τ).inputPos = m ∧ ∀ u, τ < u → u ≤ t → m < (run M x u).inputPos := by
  have hex : ∃ u ≤ t, (run M x u).inputPos ≤ m := ⟨0, Nat.zero_le t, by simp [run, initialConfig]⟩
  let S := (Finset.range (t + 1)).filter (fun u => (run M x u).inputPos ≤ m)
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [run, initialConfig]⟩⟩
  let τ := S.max' hSne
  have hτmem : τ ∈ S := Finset.max'_mem S hSne
  have hτle : τ ≤ t := by
    have := (Finset.mem_filter.mp hτmem).1
    rw [Finset.mem_range] at this
    omega
  have hτpos : (run M x τ).inputPos ≤ m := (Finset.mem_filter.mp hτmem).2
  have hgt : ∀ u, τ < u → u ≤ t → m < (run M x u).inputPos := by
    intro u htu hut
    by_contra hle
    push_neg at hle
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
    have := Finset.le_max' S u huS
    omega
  have hτeq : (run M x τ).inputPos = m := by
    by_cases hlt : τ < t
    · have h1 := hgt (τ + 1) (by omega) (by omega)
      have h2 := inputPos_step_le M x τ
      omega
    · have hEq : τ = t := by omega
      rw [hEq] at hτpos ⊢
      exact le_antisymm hτpos hm
  exact ⟨τ, hτle, hτeq, hgt⟩

private lemma inputPos_bound (M : Machine) (n t : ℕ)
    (ht : (run M (List.replicate n true) t).halted = some true) :
    let V := (run M (List.replicate n true) t).visited
    ∀ u ≤ t, (run M (List.replicate n true) u).inputPos ≤
      n + M.stateCount * (V.card + 1) ^ M.workTapes * M.symbolCount ^ V.card := by
  intro V u hu
  let x := List.replicate n true
  let N := M.stateCount * (V.card + 1) ^ M.workTapes * M.symbolCount ^ V.card
  by_contra hgt
  push_neg at hgt
  -- For each k : Fin (N + 1), let τ k be the last time ≤ u with inputPos = n + k
  have hτex : ∀ k : Fin (N + 1),
      ∃ τ ≤ u, (run M x τ).inputPos = n + k.val ∧
        ∀ v, τ < v → v ≤ u → n + k.val < (run M x v).inputPos :=
    fun k => exists_last_inputPos_eq M x (by have hgt' : n + N < (run M x u).inputPos := hgt; have := k.isLt; omega)
  choose τ hτle hτeq hτgt using hτex
  -- Define configuration snapshot into a finite type of card ≤ N
  let P : Finset ℕ := V.image Prod.snd ∪ {0}
  let PosType := Fin M.workTapes → {p : ℕ // p ∈ P}
  let TapeType := {c : Fin M.workTapes × ℕ // c ∈ V} → Fin M.symbolCount
  let Snap := Fin M.stateCount × PosType × TapeType
  have hcard : Fintype.card Snap ≤ N := by
    simp only [Snap, PosType, TapeType, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
    have hpos : Fintype.card {p : ℕ // p ∈ P} ≤ V.card + 1 := by
      rw [Fintype.card_coe]
      exact (Finset.card_union_le _ _).trans (by
        have := Finset.card_image_le (f := Prod.snd) (s := V)
        simp only [Finset.card_singleton]
        omega)
    have hpi1 : (∏ _ : Fin M.workTapes, Fintype.card {p : ℕ // p ∈ P}) ≤
        (V.card + 1) ^ M.workTapes := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left hpos _
    have hpi2 : (∏ _ : {c : Fin M.workTapes × ℕ // c ∈ V}, M.symbolCount) = M.symbolCount ^ V.card := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [hpi2, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpi1)
  let snap : Fin (N + 1) → Snap := fun k =>
    let c := run M x (τ k)
    (c.state,
     fun i => ⟨c.workPos i, Finset.mem_union_left _ (Finset.mem_image.mpr
       ⟨(i, c.workPos i), visited_mono ((hτle k).trans hu) (workPos_mem_visited M x (τ k) i), rfl⟩)⟩,
     fun q => c.workTape q.1.1 q.1.2)
  have hnotinj : ¬ Function.Injective snap := by
    intro hinj
    have := Fintype.card_le_of_injective snap hinj
    rw [Fintype.card_fin] at this
    omega
  rw [Function.Injective] at hnotinj
  push_neg at hnotinj
  obtain ⟨k1, k2, hsnap, hne⟩ := hnotinj
  wlog hlt : k1.val < k2.val generalizing k1 k2
  · exact this k2 k1 hsnap.symm hne.symm (by omega)
  have hτlt : τ k1 < τ k2 := by
    by_contra hge
    push_neg at hge
    rcases hge.eq_or_lt with heq | hlt2
    · have h1 := hτeq k1
      have h2 := hτeq k2
      rw [heq] at h2
      omega
    · have := hτgt k2 (τ k1) hlt2 (hτle k1)
      rw [hτeq k1] at this
      omega
  have hsame_state : (run M x (τ k1)).state = (run M x (τ k2)).state := congrArg Prod.fst hsnap
  have hsame_pos : (run M x (τ k1)).workPos = (run M x (τ k2)).workPos := by
    funext i
    exact congrArg Subtype.val (congrFun (congrArg (fun s => s.2.1) hsnap) i)
  have hsame_tape : (run M x (τ k1)).workTape = (run M x (τ k2)).workTape := by
    funext i p
    by_cases hm : (i, p) ∈ V
    · exact congrFun (congrArg (fun s => s.2.2) hsnap) ⟨(i, p), hm⟩
    · have h1 : (i, p) ∉ (run M x (τ k1)).visited := fun h => hm (visited_mono ((hτle k1).trans hu) h)
      have h2 : (i, p) ∉ (run M x (τ k2)).visited := fun h => hm (visited_mono ((hτle k2).trans hu) h)
      rw [workTape_blank_of_not_visited M x (τ k1) i p h1,
          workTape_blank_of_not_visited M x (τ k2) i p h2]
  have hnot_halt : ∀ v, τ k1 ≤ v → v ≤ τ k2 → (run M x v).halted = none := by
    intro v hv1 hv2
    by_contra hne_none
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne_none
    have hrun := run_of_halted hb (u - v)
    rw [Nat.add_sub_cancel' (hv2.trans (hτle k2))] at hrun
    have hpos_eq : (run M x u).inputPos = (run M x v).inputPos := congrArg Config.inputPos hrun
    have hrun2 := run_of_halted hb (τ k2 - v)
    rw [Nat.add_sub_cancel' hv2] at hrun2
    have hpos_eq2 : (run M x (τ k2)).inputPos = (run M x v).inputPos := congrArg Config.inputPos hrun2
    rw [hτeq k2] at hpos_eq2
    have hgt' : n + N < (run M x u).inputPos := hgt
    have := k2.isLt
    omega
  let Δ := τ k2 - τ k1
  let δ := k2.val - k1.val
  have hΔ : 0 < Δ := by omega
  have hδ : 0 < δ := by omega
  have hshift : ∀ j : ℕ,
      (run M x (τ k1 + j)).halted = none ∧
      n + k1.val ≤ (run M x (τ k1 + j)).inputPos ∧
      (run M x (τ k2 + j)).state = (run M x (τ k1 + j)).state ∧
      (run M x (τ k2 + j)).workPos = (run M x (τ k1 + j)).workPos ∧
      (run M x (τ k2 + j)).workTape = (run M x (τ k1 + j)).workTape ∧
      (run M x (τ k2 + j)).halted = none ∧
      (run M x (τ k2 + j)).inputPos = (run M x (τ k1 + j)).inputPos + δ := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero =>
        refine ⟨hnot_halt (τ k1) le_rfl hτlt.le, ?_, hsame_state.symm, hsame_pos.symm,
          hsame_tape.symm, hnot_halt (τ k2) hτlt.le le_rfl, ?_⟩
        · simp only [Nat.add_zero, hτeq k1]; exact le_rfl
        · rw [Nat.add_zero, Nat.add_zero, hτeq k1, hτeq k2]; omega
      | succ j =>
        obtain ⟨hh1, hge1, hst, hwp, hwt, hh2, hip⟩ := ih j (Nat.lt_succ_self j)
        have hx1 : x[(run M x (τ k1 + j)).inputPos]? = none := by
          rw [List.getElem?_eq_none]
          simp only [x, List.length_replicate]
          exact Nat.le_trans (Nat.le_add_right n k1.val) hge1
        have hx2 : x[(run M x (τ k2 + j)).inputPos]? = none := by
          rw [List.getElem?_eq_none]
          simp [x]; linarith
        have hstep1 : run M x (τ k1 + (j + 1)) = step M x (run M x (τ k1 + j)) := by
          rw [← Nat.add_assoc, run]
        have hstep2 : run M x (τ k2 + (j + 1)) = step M x (run M x (τ k2 + j)) := by
          rw [← Nat.add_assoc, run]
        have hnh1 : (run M x (τ k1 + (j + 1))).halted = none := by
          by_cases hle : j + 1 ≤ Δ
          · exact hnot_halt (τ k1 + (j + 1)) (by omega) (by omega)
          · have hprev := (ih (j + 1 - Δ) (by omega)).2.2.2.2.2.1
            have heq : τ k2 + (j + 1 - Δ) = τ k1 + (j + 1) := by omega
            rwa [heq] at hprev
        have hge_next : n + k1.val < (run M x (τ k1 + (j + 1))).inputPos := by
          by_cases hle : j + 1 ≤ Δ
          · have hle2 := hτle k2
            exact hτgt k1 (τ k1 + (j + 1)) (by omega) (by omega)
          · have hprev := (ih (j + 1 - Δ) (by omega)).2.2.2.2.2.2
            have hprev_ge := (ih (j + 1 - Δ) (by omega)).2.1
            have heq : τ k2 + (j + 1 - Δ) = τ k1 + (j + 1) := by omega
            rw [heq] at hprev
            omega
        have hge_next' : n + k1.val ≤ (run M x (τ k1 + (j + 1))).inputPos := by omega
        have hpos_step : (run M x (τ k2 + (j + 1))).inputPos = (run M x (τ k1 + (j + 1))).inputPos + δ := by
          rw [hstep1] at hge_next ⊢
          rw [hstep2]
          simp only [step, hh1, hh2, hx1, hx2, hst, hwp, hwt] at hge_next ⊢
          rw [hip]
          cases hmv : (M.transition (run M x (τ k1 + j)).state none
            (fun i => (run M x (τ k1 + j)).workTape i ((run M x (τ k1 + j)).workPos i))).inputMove with
          | left =>
            rw [hmv] at hge_next
            simp only [Move.apply] at hge_next ⊢
            omega
          | stay => simp [Move.apply]
          | right => simp [Move.apply]; omega
        refine ⟨hnh1, hge_next', ?_, ?_, ?_, ?_, hpos_step⟩
        · rw [hstep1, hstep2]; simp only [step, hh1, hh2, hx1, hx2, hst, hwp, hwt]
        · rw [hstep1, hstep2]; simp only [step, hh1, hh2, hx1, hx2, hst, hwp, hwt]
        · rw [hstep1, hstep2]; simp only [step, hh1, hh2, hx1, hx2, hst, hwp, hwt]
        · rw [hstep1] at hnh1; rw [hstep2]
          simp only [step, hh1, hh2, hx1, hx2, hst, hwp, hwt] at hnh1 ⊢
          exact hnh1
  -- Contradiction with halted at t
  have hle_t : τ k1 ≤ t := (hτle k1).trans hu
  have hnever := (hshift (t - τ k1)).1
  rw [Nat.add_sub_cancel' hle_t, ht] at hnever
  simp at hnever

private def encodeJ {n : ℕ} (L : List (Option (ℕ × (Fin n → Fin n → ℕ)))) : List Bool :=
  L.flatMap fun
    | none => [false]
    | some (k, E) => true :: (codeNat k ++ (List.finRange n).flatMap fun i =>
        (List.finRange n).flatMap fun j => codeNat (E i j))

private lemma length_codeNat (q : ℕ) : (codeNat q).length = q + 1 := by
  simp [codeNat]

private lemma length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hf a (by simp)
    have h2 := ih (fun x hx => hf x (by simp [hx]))
    calc (f a).length + (t.flatMap f).length
      _ ≤ B + t.length * B := Nat.add_le_add h1 h2
      _ = (t.length + 1) * B := by ring

private lemma output_length_bound (d : ℕ) :
    ∃ c : ℕ, ∀ (n : ℕ) (W : List (Fin n → Fin n → ℕ)),
      W.length ≤ (n + 2) ^ d →
      (∀ w ∈ W, ∀ i j, w i j ≤ (n + 2) ^ d) →
      let R := 2 * (n + 2) * ((n + 2) ^ d + 1)
      let J := W.flatMap fun w =>
        (List.range R).flatMap fun s => (List.range R).flatMap fun x =>
        (List.range (R ^ 3)).flatMap fun k => none :: (List.finRange n).flatMap fun u =>
        (List.finRange n).map fun v => some (k, fun i j =>
          if (j = u → i = v) ∧ (i = u → j = v) then
            R ^ 2 * w i j + (i.val * x ^ j.val + j.val * x ^ i.val) % (s + 1) + 1 else 0)
      (encodeJ J).length ≤ (c + 1) * (n + 2) ^ c := by
  refine ⟨12 * d + 28, ?_⟩
  intro n W hWlen hWbd R J
  have hn2 : 2 ≤ n + 2 := by omega
  have hpow_ge : 1 ≤ (n + 2) ^ d := Nat.one_le_pow d (n + 2) (by omega)
  have hR_le : R ≤ 4 * (n + 2) ^ (d + 1) := by
    dsimp only [R]
    have : (n + 2) ^ d + 1 ≤ 2 * (n + 2) ^ d := by omega
    calc 2 * (n + 2) * ((n + 2) ^ d + 1)
      _ ≤ 2 * (n + 2) * (2 * (n + 2) ^ d) := Nat.mul_le_mul_left _ this
      _ = 4 * (n + 2) ^ (d + 1) := by rw [pow_succ]; ring
  have hR_le2 : R ≤ (n + 2) ^ (d + 3) := by
    calc R ≤ 4 * (n + 2) ^ (d + 1) := hR_le
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ (d + 1) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (n + 2) ^ (d + 3) := by rw [← pow_add]; congr 1; omega
  have hJ_item : ∀ item ∈ J, (match item with
      | none => [false]
      | some (k, E) => true :: (codeNat k ++ (List.finRange n).flatMap fun i =>
          (List.finRange n).flatMap fun j => codeNat (E i j))).length ≤
      2 + R ^ 3 + n * n * (R ^ 2 * (n + 2) ^ d + R + 2) := by
    intro item hitem
    simp only [J, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map] at hitem
    rcases hitem with ⟨w, hw, s, hs, x, hx, k, hk, rfl | ⟨u, _, v, _, rfl⟩⟩
    · simp; omega
    · simp only [List.length_cons, List.length_append, length_codeNat]
      have hinner : ((List.finRange n).flatMap fun i =>
          (List.finRange n).flatMap fun j => codeNat (
            if (j = u → i = v) ∧ (i = u → j = v) then
              R ^ 2 * w i j + (i.val * x ^ j.val + j.val * x ^ i.val) % (s + 1) + 1 else 0)).length ≤
          n * (n * (R ^ 2 * (n + 2) ^ d + R + 2)) := by
        refine (length_flatMap_le _ _ _ ?_).trans (by rw [List.length_finRange])
        intro i _
        refine (length_flatMap_le _ _ _ ?_).trans (by rw [List.length_finRange])
        intro j _
        rw [length_codeNat]
        split_ifs
        · have hwij := hWbd w hw i j
          have hmod : (i.val * x ^ j.val + j.val * x ^ i.val) % (s + 1) < s + 1 :=
            Nat.mod_lt _ (Nat.succ_pos s)
          have hmul : R ^ 2 * w i j ≤ R ^ 2 * (n + 2) ^ d := Nat.mul_le_mul_left _ hwij
          omega
        · omega
      calc k + 1 + ((List.finRange n).flatMap fun i =>
            (List.finRange n).flatMap fun j => codeNat _).length + 1
        _ ≤ R ^ 3 + n * (n * (R ^ 2 * (n + 2) ^ d + R + 2)) + 1 := by omega
        _ ≤ 2 + R ^ 3 + n * n * (R ^ 2 * (n + 2) ^ d + R + 2) := by
          rw [Nat.mul_assoc]; omega
  have hJlen : J.length ≤ W.length * (R * (R * (R ^ 3 * (1 + n * n)))) := by
    dsimp only [J]
    refine (length_flatMap_le W _ _ ?_).trans le_rfl
    intro w _
    refine (length_flatMap_le (List.range R) _ _ ?_).trans (by rw [List.length_range])
    intro s _
    refine (length_flatMap_le (List.range R) _ _ ?_).trans (by rw [List.length_range])
    intro x _
    refine (length_flatMap_le (List.range (R ^ 3)) _ _ ?_).trans (by rw [List.length_range])
    intro k _
    simp only [List.length_cons]
    have h1 : ((List.finRange n).flatMap fun u =>
        (List.finRange n).map fun v => (some (k, fun i j =>
          if (j = u → i = v) ∧ (i = u → j = v) then
            R ^ 2 * w i j + (i.val * x ^ j.val + j.val * x ^ i.val) % (s + 1) + 1 else 0) :
          Option (ℕ × (Fin n → Fin n → ℕ)))).length ≤ n * n := by
      refine (length_flatMap_le (List.finRange n) _ n ?_).trans (by rw [List.length_finRange])
      intro u _
      rw [List.length_map, List.length_finRange]
    omega
  have hEnc := length_flatMap_le J _ _ hJ_item
  have hitem_bd : 2 + R ^ 3 + n * n * (R ^ 2 * (n + 2) ^ d + R + 2) ≤ 4 * (n + 2) ^ (3 * d + 11) := by
    have h1 : R ^ 3 ≤ (n + 2) ^ (3 * d + 9) := by
      calc R ^ 3 ≤ ((n + 2) ^ (d + 3)) ^ 3 := Nat.pow_le_pow_left hR_le2 3
        _ = (n + 2) ^ (3 * d + 9) := by rw [← pow_mul]; congr 1; omega
    have h2 : R ^ 2 * (n + 2) ^ d ≤ (n + 2) ^ (3 * d + 6) := by
      calc R ^ 2 * (n + 2) ^ d ≤ ((n + 2) ^ (d + 3)) ^ 2 * (n + 2) ^ d :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hR_le2 2)
        _ = (n + 2) ^ (3 * d + 6) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    have h3 : R ^ 2 * (n + 2) ^ d + R + 2 ≤ 3 * (n + 2) ^ (3 * d + 9) := by
      have ha : R ≤ (n + 2) ^ (3 * d + 9) := hR_le2.trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hb : 2 ≤ (n + 2) ^ (3 * d + 9) := by
        calc 2 ≤ (n + 2) ^ 1 := by simp
          _ ≤ (n + 2) ^ (3 * d + 9) := Nat.pow_le_pow_right (by omega) (by omega)
      have hc : R ^ 2 * (n + 2) ^ d ≤ (n + 2) ^ (3 * d + 9) :=
        h2.trans (Nat.pow_le_pow_right (by omega) (by omega))
      linarith only [ha, hb, hc]
    have h4 : n * n * (R ^ 2 * (n + 2) ^ d + R + 2) ≤ 3 * (n + 2) ^ (3 * d + 11) := by
      calc n * n * (R ^ 2 * (n + 2) ^ d + R + 2)
        _ ≤ (n + 2) ^ 2 * (3 * (n + 2) ^ (3 * d + 9)) :=
          Nat.mul_le_mul (by nlinarith) h3
        _ = 3 * (n + 2) ^ (3 * d + 11) := by
          rw [mul_left_comm, ← pow_add]; congr 2; omega
    have h5 : 2 + R ^ 3 ≤ (n + 2) ^ (3 * d + 11) := by
      have h2le : 2 ≤ (n + 2) ^ (3 * d + 9) := by
        calc 2 ≤ (n + 2) ^ 1 := by simp
          _ ≤ (n + 2) ^ (3 * d + 9) := Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega) (show 1 ≤ 3 * d + 9 by omega)
      calc 2 + R ^ 3 ≤ 2 * (n + 2) ^ (3 * d + 9) := by linarith only [h1, h2le]
        _ ≤ (n + 2) ^ 2 * (n + 2) ^ (3 * d + 9) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (n + 2) ^ (3 * d + 11) := by rw [← pow_add]; congr 1; omega
    linarith only [h4, h5]
  have hJlen_bd : J.length ≤ 2 * (n + 2) ^ (6 * d + 17) := by
    have hR5 : R * (R * R ^ 3) ≤ (n + 2) ^ (5 * d + 15) := by
      have : R * (R * R ^ 3) = R ^ 5 := by ring
      rw [this]
      calc R ^ 5 ≤ ((n + 2) ^ (d + 3)) ^ 5 := Nat.pow_le_pow_left hR_le2 5
        _ = (n + 2) ^ (5 * d + 15) := by rw [← pow_mul]; congr 1; omega
    have hnn : 1 + n * n ≤ 2 * (n + 2) ^ 2 := by nlinarith
    calc J.length ≤ W.length * (R * (R * (R ^ 3 * (1 + n * n)))) := hJlen
      _ = W.length * ((R * (R * R ^ 3)) * (1 + n * n)) := by ring
      _ ≤ (n + 2) ^ d * ((n + 2) ^ (5 * d + 15) * (2 * (n + 2) ^ 2)) :=
        Nat.mul_le_mul hWlen (Nat.mul_le_mul hR5 hnn)
      _ = 2 * (n + 2) ^ (6 * d + 17) := by
        have : (n + 2) ^ d * ((n + 2) ^ (5 * d + 15) * (2 * (n + 2) ^ 2)) =
            2 * ((n + 2) ^ d * (n + 2) ^ (5 * d + 15) * (n + 2) ^ 2) := by ring
        rw [this, ← pow_add, ← pow_add, show d + (5 * d + 15) + 2 = 6 * d + 17 by omega]
  calc (encodeJ J).length
    _ ≤ J.length * (2 + R ^ 3 + n * n * (R ^ 2 * (n + 2) ^ d + R + 2)) := hEnc
    _ ≤ (2 * (n + 2) ^ (6 * d + 17)) * (4 * (n + 2) ^ (3 * d + 11)) := Nat.mul_le_mul hJlen_bd hitem_bd
    _ = 8 * (n + 2) ^ (9 * d + 28) := by
      have : (2 * (n + 2) ^ (6 * d + 17)) * (4 * (n + 2) ^ (3 * d + 11)) =
          8 * ((n + 2) ^ (6 * d + 17) * (n + 2) ^ (3 * d + 11)) := by ring
      rw [this, ← pow_add, show 6 * d + 17 + (3 * d + 11) = 9 * d + 28 by omega]
    _ ≤ (12 * d + 28 + 1) * (n + 2) ^ (12 * d + 28) :=
      Nat.mul_le_mul (show 8 ≤ 12 * d + 28 + 1 by omega) (Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega) (show 9 * d + 28 ≤ 12 * d + 28 by omega))


/-! ### Part B: Register Machine with Sub-Machine Oracle & Compiler to `Machine` -/

private inductive Instr (K : ℕ) where
  | inc (r : Fin K) (next : ℕ)
  | dec (r : Fin K) (ifZero ifPos : ℕ)
  | emit (b : Bool) (next : ℕ)
  | readInput (r : Fin K) (next : ℕ)
  | mReset (next : ℕ)
  | mStep (rInbit : Fin K) (onHalted : ℕ) (onStep : Option Bool → Move → ℕ)
  | halt

private structure RegState (M : Machine) (K : ℕ) where
  pc : ℕ
  regs : Fin K → ℕ
  inputPos : ℕ
  mState : Fin M.stateCount
  mPos : Fin M.workTapes → ℕ
  mTape : Fin M.workTapes → ℕ → Fin M.symbolCount
  mHalted : Option Bool
  output : List Bool
  maxReg : Fin K → ℕ
  mMaxPos : Fin M.workTapes → ℕ
  halted : Bool

private def initRegState (M : Machine) (K : ℕ) : RegState M K where
  pc := 0
  regs := fun _ => 0
  inputPos := 0
  mState := M.startState
  mPos := fun _ => 0
  mTape := fun _ _ => M.blankSymbol
  mHalted := none
  output := []
  maxReg := fun _ => 0
  mMaxPos := fun _ => 0
  halted := false

private def regStep (M : Machine) (K : ℕ) (prog : List (Instr K)) (n : ℕ)
    (s : RegState M K) : RegState M K :=
  if s.halted then s
  else match prog[s.pc]? with
  | none | some .halt => { s with halted := true }
  | some (.inc r next) =>
    let v := s.regs r + 1
    { s with
      pc := next
      regs := Function.update s.regs r v
      maxReg := Function.update s.maxReg r (max (s.maxReg r) v) }
  | some (.dec r ifZero ifPos) =>
    if s.regs r = 0 then { s with pc := ifZero }
    else
      { s with
        pc := ifPos
        regs := Function.update s.regs r (s.regs r - 1) }
  | some (.emit b next) =>
    { s with pc := next, output := s.output ++ [b] }
  | some (.readInput r next) =>
    let add := n - s.inputPos
    let v := s.regs r + add
    { s with
      pc := next
      inputPos := max s.inputPos n
      regs := Function.update s.regs r v
      maxReg := Function.update s.maxReg r (max (s.maxReg r) v) }
  | some (.mReset next) =>
    { s with
      pc := next
      mState := M.startState
      mPos := fun _ => 0
      mTape := fun _ _ => M.blankSymbol
      mHalted := none }
  | some (.mStep rInbit onHalted onStep) =>
    match s.mHalted with
    | some _ => { s with pc := onHalted }
    | none =>
      let inSym : Option Bool := if s.regs rInbit = 0 then none else some true
      let a := M.transition s.mState inSym (fun i => s.mTape i (s.mPos i))
      let newPos := fun i => (a.workMove i).apply (s.mPos i)
      let newTape := fun i p => if p = s.mPos i then a.write i else s.mTape i p
      { s with
        pc := onStep a.output a.inputMove
        mState := a.nextState
        mPos := newPos
        mTape := newTape
        mHalted := a.halt
        mMaxPos := fun i => max (s.mMaxPos i) (newPos i) }

private def regRun (M : Machine) (K : ℕ) (prog : List (Instr K)) (n : ℕ) :
    ℕ → RegState M K → RegState M K
  | 0, s => s
  | t + 1, s => regRun M K prog n t (regStep M K prog n s)

private def regTapeVal (v p : ℕ) : ℕ :=
  if v = 0 then
    if p = 0 then 3 else 0
  else
    if p = 0 then
      if v % 2 = 0 then 4 else 5
    else
      if v / 2 ^ p = 0 then 0
      else if (v / 2 ^ p) % 2 = 0 then 1 else 2

private lemma regTapeVal_lt_six (v p : ℕ) : regTapeVal v p < 6 := by
  unfold regTapeVal
  split_ifs <;> omega

private lemma regTapeVal_ge_three_iff (v p : ℕ) : 3 ≤ regTapeVal v p ↔ p = 0 := by
  unfold regTapeVal
  split_ifs <;> omega

private lemma regTapeVal_zero_iff (v : ℕ) : regTapeVal v 0 = 3 ↔ v = 0 := by
  unfold regTapeVal
  split_ifs <;> omega

private lemma regTapeVal_eq_zero_of_gt_log2 {v p : ℕ} (h : Nat.log2 v < p) :
    regTapeVal v p = 0 := by
  unfold regTapeVal
  by_cases hv : v = 0
  · subst hv
    simp only [↓reduceIte]
    have hp : p ≠ 0 := by omega
    simp [hp]
  · simp only [hv, ↓reduceIte]
    have hp : p ≠ 0 := by omega
    simp only [hp, ↓reduceIte]
    have hlt : v < 2 ^ p := by
      have h1 : v < 2 ^ (Nat.log2 v + 1) := (Nat.log2_lt hv).mp (Nat.lt_succ_self _)
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [Nat.div_eq_of_lt hlt]

private lemma regTapeVal_ne_zero_of_le_log2 {v p : ℕ} (hv : v ≠ 0) (hp : p ≤ Nat.log2 v) :
    regTapeVal v p ≠ 0 := by
  unfold regTapeVal
  simp only [hv, ↓reduceIte]
  by_cases hp0 : p = 0
  · subst hp0; simp only [↓reduceIte]; split_ifs <;> omega
  · simp only [hp0, ↓reduceIte]
    have hge : 2 ^ p ≤ v := by
      have h1 : 2 ^ Nat.log2 v ≤ v := Nat.log2_self_le hv
      exact le_trans (Nat.pow_le_pow_right (by norm_num) hp) h1
    have hpos : 0 < v / 2 ^ p := Nat.div_pos hge (by positivity)
    have hne : v / 2 ^ p ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    split_ifs <;> omega

private abbrev symCount (M : Machine) : ℕ := max 6 (1 + 2 * M.symbolCount)

private def mkRegSym (M : Machine) (v : ℕ) (hv : v < 6) : Fin (symCount M) :=
  ⟨v, by unfold symCount; omega⟩

private def mkMSym0 (M : Machine) (s : Fin M.symbolCount) : Fin (symCount M) :=
  ⟨1 + M.symbolCount + s.val, by unfold symCount; omega⟩

private def mkMSymPos (M : Machine) (s : Fin M.symbolCount) : Fin (symCount M) :=
  ⟨1 + s.val, by unfold symCount; omega⟩

private def decodeMSym (M : Machine) (s : Fin (symCount M)) : Fin M.symbolCount :=
  if h0 : s.val = 0 then M.blankSymbol
  else if h1 : s.val ≤ M.symbolCount then ⟨s.val - 1, by omega⟩
  else if h2 : s.val ≤ 2 * M.symbolCount then ⟨s.val - 1 - M.symbolCount, by omega⟩
  else M.blankSymbol

private lemma decodeMSym_zero (M : Machine) :
    decodeMSym M ⟨0, by unfold symCount; omega⟩ = M.blankSymbol := by
  simp [decodeMSym]

private lemma decodeMSym_pos (M : Machine) (s : Fin M.symbolCount) :
    decodeMSym M (mkMSymPos M s) = s := by
  ext
  unfold decodeMSym mkMSymPos
  have h1 : ¬ (1 + s.val = 0) := by omega
  have h2 : 1 + s.val ≤ M.symbolCount := by omega
  simp [h2]

private lemma decodeMSym_zeroPos (M : Machine) (s : Fin M.symbolCount) :
    decodeMSym M (mkMSym0 M s) = s := by
  ext
  unfold decodeMSym mkMSym0
  have h1 : ¬ (1 + M.symbolCount + s.val = 0) := by omega
  have h2 : ¬ (1 + M.symbolCount + s.val ≤ M.symbolCount) := by omega
  have h3 : 1 + M.symbolCount + s.val ≤ 2 * M.symbolCount := by omega
  simp [h2, h3]; omega

private def regTapeIdx {K W : ℕ} (r : Fin K) : Fin (K + W) :=
  ⟨r.val, by omega⟩

private def mTapeIdx {K W : ℕ} (i : Fin W) : Fin (K + W) :=
  ⟨K + i.val, by omega⟩

private abbrev TMState (M : Machine) (P : ℕ) :=
  Unit ⊕ (Fin (P + 1) × Fin 15 × Fin M.stateCount × Option Bool)

private noncomputable def stateEquiv (M : Machine) (P : ℕ) :
    TMState M P ≃ Fin (Fintype.card (TMState M P)) :=
  Fintype.equivFin (TMState M P)

private def clampPC (P pc : ℕ) : Fin (P + 1) :=
  ⟨min pc P, Nat.lt_succ_of_le (Nat.min_le_right pc P)⟩

private def mkAct {W Q S : ℕ} (next : Fin Q) (workSyms : Fin W → Fin S)
    (write : Fin W → Fin S := workSyms)
    (workMove : Fin W → Move := fun _ => .stay)
    (inputMove : Move := .stay)
    (output : Option Bool := none)
    (halt : Option Bool := none) : Action W Q S :=
  { nextState := next, write := write, workMove := workMove,
    inputMove := inputMove, output := output, halt := halt }

private noncomputable abbrev compile (M : Machine) (K : ℕ) (prog : List (Instr K)) : Machine :=
  let P := prog.length
  let e := stateEquiv M P
  let Q := Fintype.card (TMState M P)
  let S := symCount M
  let W := K + M.workTapes
  let mkS (pc : ℕ) (ph : Fin 15) (ms : Fin M.stateCount) (mh : Option Bool) : Fin Q :=
    e (Sum.inr (clampPC P pc, ph, ms, mh))
  { workTapes := W
    stateCount := Q
    symbolCount := S
    startState := e (Sum.inl ())
    blankSymbol := ⟨0, by unfold S symCount; omega⟩
    transition := fun q inSym workSyms =>
      match e.symm q with
      | Sum.inl () =>
        let wr : Fin W → Fin S := fun idx =>
          if h : idx.val < K then mkRegSym M 3 (by decide)
          else mkMSym0 M M.blankSymbol
        mkAct (mkS 0 0 M.startState none) workSyms (write := wr)
      | Sum.inr (pc, ph, ms, mh) =>
        match prog[pc.val]? with
        | none | some .halt =>
          mkAct q workSyms (halt := some true)
        | some (.emit b next) =>
          mkAct (mkS next 0 ms mh) workSyms (output := some b)
        | some (.inc r next) =>
          let t : Fin W := regTapeIdx r
          let sv := (workSyms t).val
          if ph.val = 0 then
            if sv = 3 ∨ sv = 4 then
              mkAct (mkS next 0 ms mh) workSyms
                (write := Function.update workSyms t (mkRegSym M 5 (by decide)))
            else
              mkAct (mkS pc.val 1 ms mh) workSyms
                (write := Function.update workSyms t (mkRegSym M 4 (by decide)))
                (workMove := Function.update (fun _ => .stay) t .right)
          else if ph.val = 1 then
            if sv = 0 ∨ sv = 1 then
              mkAct (mkS pc.val 2 ms mh) workSyms
                (write := Function.update workSyms t (mkRegSym M 2 (by decide)))
                (workMove := Function.update (fun _ => .stay) t .left)
            else
              mkAct (mkS pc.val 1 ms mh) workSyms
                (write := Function.update workSyms t (mkRegSym M 1 (by decide)))
                (workMove := Function.update (fun _ => .stay) t .right)
          else
            if 3 ≤ sv then
              mkAct (mkS next 0 ms mh) workSyms
            else
              mkAct (mkS pc.val 2 ms mh) workSyms
                (workMove := Function.update (fun _ => .stay) t .left)
        | some (.dec r ifZero ifPos) =>
          let t : Fin W := regTapeIdx r
          let sv := (workSyms t).val
          if ph.val = 0 then
            if sv = 3 then
              mkAct (mkS ifZero 0 ms mh) workSyms
            else if sv = 4 then
              mkAct (mkS pc.val 3 ms mh) workSyms
                (write := Function.update workSyms t (mkRegSym M 5 (by decide)))
                (workMove := Function.update (fun _ => .stay) t .right)
            else
              mkAct (mkS pc.val 4 ms mh) workSyms
                (workMove := Function.update (fun _ => .stay) t .right)
          else if ph.val = 3 then
            if sv = 1 then
              mkAct (mkS pc.val 3 ms mh) workSyms
                (write := Function.update workSyms t (mkRegSym M 2 (by decide)))
                (workMove := Function.update (fun _ => .stay) t .right)
            else
              mkAct (mkS pc.val 5 ms mh) workSyms
                (workMove := Function.update (fun _ => .stay) t .right)
          else if ph.val = 4 ∨ ph.val = 5 then
            if sv = 0 then
              mkAct (mkS pc.val 6 ms mh) workSyms
                (workMove := Function.update (fun _ => .stay) t .left)
            else
              mkAct (mkS pc.val 7 ms mh) workSyms
                (workMove := Function.update (fun _ => .stay) t .left)
          else if ph.val = 6 then
            if 3 ≤ sv then
              mkAct (mkS ifPos 0 ms mh) workSyms
                (write := Function.update workSyms t (mkRegSym M 3 (by decide)))
            else
              mkAct (mkS pc.val 8 ms mh) workSyms
                (write := Function.update workSyms t (mkRegSym M 0 (by decide)))
                (workMove := Function.update (fun _ => .stay) t .left)
          else if ph.val = 7 then
            if 3 ≤ sv then
              mkAct (mkS ifPos 0 ms mh) workSyms
                (write := Function.update workSyms t (mkRegSym M 4 (by decide)))
            else
              mkAct (mkS pc.val 8 ms mh) workSyms
                (write := Function.update workSyms t (mkRegSym M 1 (by decide)))
                (workMove := Function.update (fun _ => .stay) t .left)
          else
            if 3 ≤ sv then
              mkAct (mkS ifPos 0 ms mh) workSyms
            else
              mkAct (mkS pc.val 8 ms mh) workSyms
                (workMove := Function.update (fun _ => .stay) t .left)
        | some (.readInput r next) =>
          let t : Fin W := regTapeIdx r
          let sv := (workSyms t).val
          if ph.val = 0 then
            match inSym with
            | none => mkAct (mkS next 0 ms mh) workSyms
            | some _ =>
              if sv = 3 ∨ sv = 4 then
                mkAct (mkS pc.val 0 ms mh) workSyms
                  (write := Function.update workSyms t (mkRegSym M 5 (by decide)))
                  (inputMove := .right)
              else
                mkAct (mkS pc.val 10 ms mh) workSyms
                  (write := Function.update workSyms t (mkRegSym M 4 (by decide)))
                  (workMove := Function.update (fun _ => .stay) t .right)
                  (inputMove := .right)
          else if ph.val = 10 then
            if sv = 0 ∨ sv = 1 then
              mkAct (mkS pc.val 11 ms mh) workSyms
                (write := Function.update workSyms t (mkRegSym M 2 (by decide)))
                (workMove := Function.update (fun _ => .stay) t .left)
            else
              mkAct (mkS pc.val 10 ms mh) workSyms
                (write := Function.update workSyms t (mkRegSym M 1 (by decide)))
                (workMove := Function.update (fun _ => .stay) t .right)
          else
            if 3 ≤ sv then
              mkAct (mkS pc.val 0 ms mh) workSyms
            else
              mkAct (mkS pc.val 11 ms mh) workSyms
                (workMove := Function.update (fun _ => .stay) t .left)
        | some (.mReset next) =>
          if ph.val = 0 then
            if ∀ i : Fin M.workTapes, (workSyms (mTapeIdx i)).val = 0 then
              let mv : Fin W → Move := fun idx =>
                if idx.val < K then .stay else .left
              mkAct (mkS pc.val 14 M.startState none) workSyms (workMove := mv)
            else
              let mv : Fin W → Move := fun idx =>
                if h : idx.val < K then .stay
                else if (workSyms idx).val ≠ 0 then .right else .stay
              mkAct (mkS pc.val 0 M.startState none) workSyms (workMove := mv)
          else
            if ∀ i : Fin M.workTapes, M.symbolCount < (workSyms (mTapeIdx i)).val then
              let wr : Fin W → Fin S := fun idx =>
                if idx.val < K then workSyms idx else mkMSym0 M M.blankSymbol
              mkAct (mkS next 0 M.startState none) workSyms (write := wr)
            else
              let wr : Fin W → Fin S := fun idx =>
                if idx.val < K then workSyms idx
                else if M.symbolCount < (workSyms idx).val then mkMSym0 M M.blankSymbol
                else ⟨0, by unfold S symCount; omega⟩
              let mv : Fin W → Move := fun idx =>
                if idx.val < K then .stay
                else if M.symbolCount < (workSyms idx).val then .stay else .left
              mkAct (mkS pc.val 14 M.startState none) workSyms (write := wr) (workMove := mv)
        | some (.mStep rInbit onHalted onStep) =>
          match mh with
          | some _ => mkAct (mkS onHalted 0 ms mh) workSyms
          | none =>
            let mInSym : Option Bool :=
              if (workSyms (regTapeIdx rInbit)).val = 3 then none else some true
            let a := M.transition ms mInSym (fun i => decodeMSym M (workSyms (mTapeIdx i)))
            let wr : Fin W → Fin S := fun idx =>
              if h : idx.val < K then workSyms idx
              else
                let i : Fin M.workTapes := ⟨idx.val - K, by omega⟩
                if M.symbolCount < (workSyms idx).val then mkMSym0 M (a.write i)
                else mkMSymPos M (a.write i)
            let mv : Fin W → Move := fun idx =>
              if h : idx.val < K then .stay
              else
                let i : Fin M.workTapes := ⟨idx.val - K, by omega⟩
                a.workMove i
            mkAct (mkS (onStep a.output a.inputMove) 0 a.nextState a.halt) workSyms
              (write := wr) (workMove := mv) }


private def ProgValid {K : ℕ} (prog : List (Instr K)) : Prop :=
  ∀ ins ∈ prog, match ins with
    | .inc _ next => next ≤ prog.length
    | .dec _ z p => z ≤ prog.length ∧ p ≤ prog.length
    | .emit _ next => next ≤ prog.length
    | .readInput _ next => next ≤ prog.length
    | .mReset next => next ≤ prog.length
    | .mStep _ oh os => oh ≤ prog.length ∧ ∀ o m, os o m ≤ prog.length
    | .halt => True

private def mTapeEnc (M : Machine) (t : ℕ → Fin M.symbolCount) (L : ℕ)
    (w : ℕ → Fin (symCount M)) : Prop :=
  w 0 = mkMSym0 M (t 0) ∧
  (∀ p, 0 < p → p ≤ L → w p = mkMSymPos M (t p)) ∧
  (∀ p, L < p → (w p).val = 0 ∧ t p = M.blankSymbol)

private lemma mTapeEnc_decode {M : Machine} {t : ℕ → Fin M.symbolCount} {L : ℕ}
    {w : ℕ → Fin (symCount M)} (h : mTapeEnc M t L w) (p : ℕ) :
    decodeMSym M (w p) = t p := by
  by_cases hp0 : p = 0
  · subst hp0; rw [h.1, decodeMSym_zeroPos]
  · by_cases hle : p ≤ L
    · rw [h.2.1 p (by omega) hle, decodeMSym_pos]
    · obtain ⟨hw0, ht0⟩ := h.2.2 p (by omega)
      have hw : w p = ⟨0, by unfold symCount; omega⟩ := Fin.ext hw0
      rw [hw, decodeMSym_zero, ht0]

private lemma mTapeEnc_gt_iff {M : Machine} {t : ℕ → Fin M.symbolCount} {L : ℕ}
    {w : ℕ → Fin (symCount M)} (h : mTapeEnc M t L w) (p : ℕ) :
    M.symbolCount < (w p).val ↔ p = 0 := by
  by_cases hp0 : p = 0
  · subst hp0; rw [h.1]; simp [mkMSym0]; omega
  · by_cases hle : p ≤ L
    · rw [h.2.1 p (by omega) hle]; simp [mkMSymPos]; omega
    · rw [(h.2.2 p (by omega)).1]; simp [hp0]

private lemma mTapeEnc_eq_zero_iff {M : Machine} {t : ℕ → Fin M.symbolCount} {L : ℕ}
    {w : ℕ → Fin (symCount M)} (h : mTapeEnc M t L w) (p : ℕ) :
    (w p).val = 0 ↔ L < p := by
  by_cases hp0 : p = 0
  · subst hp0; rw [h.1]; simp [mkMSym0]
  · by_cases hle : p ≤ L
    · rw [h.2.1 p (by omega) hle]; simp [mkMSymPos]; omega
    · rw [(h.2.2 p (by omega)).1]; simp; omega

private structure SimInv (M : Machine) (K : ℕ) (prog : List (Instr K))
    (s : RegState M K) (cfg : Config (compile M K prog)) : Prop where
  halted_eq : cfg.halted = if s.halted then some true else none
  output_eq : cfg.output = s.output
  inputPos_eq : cfg.inputPos = s.inputPos
  pc_le : s.pc ≤ prog.length
  state_eq : s.halted = false →
    cfg.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 0, s.mState, s.mHalted))
  reg_pos : ∀ r : Fin K, cfg.workPos (regTapeIdx r) = 0
  reg_tape : ∀ (r : Fin K) (p : ℕ), (cfg.workTape (regTapeIdx r) p).val = regTapeVal (s.regs r) p
  reg_vis : ∀ (r : Fin K) (p : ℕ), (regTapeIdx r, p) ∈ cfg.visited → p ≤ Nat.log2 (s.maxReg r) + 1
  m_pos : ∀ i : Fin M.workTapes, cfg.workPos (mTapeIdx i) = s.mPos i
  m_tape : ∀ i : Fin M.workTapes,
    ∃ L ≤ s.mMaxPos i, s.mPos i ≤ L + 1 ∧ mTapeEnc M (s.mTape i) L (cfg.workTape (mTapeIdx i))
  m_vis : ∀ (i : Fin M.workTapes) (p : ℕ), (mTapeIdx i, p) ∈ cfg.visited → p ≤ s.mMaxPos i + 1
  m_pos_le : ∀ i : Fin M.workTapes, s.mPos i ≤ s.mMaxPos i
  reg_le_max : ∀ r : Fin K, s.regs r ≤ s.maxReg r

private lemma visited_card_le_of_simInv {M : Machine} {K : ℕ} {prog : List (Instr K)}
    {s : RegState M K} {cfg : Config (compile M K prog)} (h : SimInv M K prog s cfg) :
    cfg.visited.card ≤
      (∑ r : Fin K, (Nat.log2 (s.maxReg r) + 2)) +
      (∑ i : Fin M.workTapes, (s.mMaxPos i + 2)) := by
  let S1 : Finset (Fin (K + M.workTapes) × ℕ) :=
    Finset.univ.biUnion fun r : Fin K =>
      (Finset.range (Nat.log2 (s.maxReg r) + 2)).image fun p => (regTapeIdx r, p)
  let S2 : Finset (Fin (K + M.workTapes) × ℕ) :=
    Finset.univ.biUnion fun i : Fin M.workTapes =>
      (Finset.range (s.mMaxPos i + 2)).image fun p => (mTapeIdx i, p)
  have hsub : cfg.visited ⊆ S1 ∪ S2 := by
    intro ⟨t, p⟩ hmem
    by_cases ht : t.val < K
    · apply Finset.mem_union_left
      let r : Fin K := ⟨t.val, ht⟩
      have hrt : regTapeIdx r = t := Fin.ext rfl
      rw [← hrt] at hmem ⊢
      have hple := h.reg_vis r p hmem
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (by omega), rfl⟩⟩
    · apply Finset.mem_union_right
      let i : Fin M.workTapes := ⟨t.val - K, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt ht) t.isLt⟩
      have hit : mTapeIdx i = t := Fin.ext (by simp only [mTapeIdx, i]; exact Nat.add_sub_of_le (Nat.le_of_not_lt ht))
      rw [← hit] at hmem ⊢
      have hple := h.m_vis i p hmem
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (by omega), rfl⟩⟩
  have h1 : S1.card ≤ ∑ r : Fin K, (Nat.log2 (s.maxReg r) + 2) := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun r _ => ?_)
    exact (Finset.card_image_le).trans (by rw [Finset.card_range])
  have h2 : S2.card ≤ ∑ i : Fin M.workTapes, (s.mMaxPos i + 2) := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (Finset.card_image_le).trans (by rw [Finset.card_range])
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S1 S2).trans (Nat.add_le_add h1 h2))

private lemma sim_init (M : Machine) (K : ℕ) (prog : List (Instr K)) (n : ℕ) :
    SimInv M K prog (initRegState M K) (run (compile M K prog) (List.replicate n true) 1) := by
  let T := compile M K prog
  have hstep : run T (List.replicate n true) 1 = step T (List.replicate n true) (initialConfig T) := rfl
  rw [hstep]
  have hvis_zero : ∀ t p, (t, p) ∈ (step T (List.replicate n true) (initialConfig T)).visited → p = 0 := by
    intro t p hmem
    simp only [step, initialConfig, T, compile, Equiv.symm_apply_apply, mkAct, Move.apply] at hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · rw [Finset.mem_image] at h1
      obtain ⟨_, _, h⟩ := h1
      exact congrArg Prod.snd h.symm
    · rw [Finset.mem_image] at h2
      obtain ⟨_, _, h⟩ := h2
      exact congrArg Prod.snd h.symm
  refine ⟨?_, ?_, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => le_rfl, fun _ => le_rfl⟩
  · simp [step, initialConfig, T, compile, mkAct, initRegState]
  · simp [step, initialConfig, T, compile, mkAct, initRegState]
  · simp [step, initialConfig, T, compile, mkAct, Move.apply, initRegState]
  · intro _
    simp [step, initialConfig, T, compile, mkAct, initRegState, clampPC]
  · intro r
    simp [step, initialConfig, T, compile, mkAct, Move.apply]
  · intro r p
    simp only [step, initialConfig, T, compile, Equiv.symm_apply_apply, mkAct, initRegState]
    by_cases hp : p = 0
    · subst hp
      simp [regTapeIdx, mkRegSym, regTapeVal]
    · simp [hp, regTapeVal]
  · intro r p hmem
    have hp := hvis_zero (regTapeIdx r) p hmem
    omega
  · intro i
    simp [step, initialConfig, T, compile, mkAct, Move.apply, initRegState]
  · intro i
    refine ⟨0, le_rfl, by simp [initRegState], ?_, ?_, ?_⟩
    · simp only [step, initialConfig, T, compile, Equiv.symm_apply_apply, mkAct, initRegState]
      have hnot : ¬ (K + i.val < K) := by omega
      simp [mTapeIdx, hnot, mkMSym0]
    · intro p hp1 hp2; omega
    · intro p hp
      simp only [step, initialConfig, T, compile, Equiv.symm_apply_apply, mkAct, initRegState]
      have hp0 : p ≠ 0 := by omega
      simp [hp0]
  · intro i p hmem
    have hp := hvis_zero (mTapeIdx i) p hmem
    omega

private lemma iter_add {α : Type*} (f : α → α) (a b : ℕ) (x : α) :
    Nat.iterate f (a + b) x = Nat.iterate f b (Nat.iterate f a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, Function.iterate_succ_apply']

private lemma regTapeIdx_ne_mTapeIdx {K W : ℕ} (r : Fin K) (i : Fin W) :
    regTapeIdx (W := W) r ≠ mTapeIdx (K := K) i := by
  intro h
  have := congrArg Fin.val h
  simp [regTapeIdx, mTapeIdx] at this
  omega

private lemma regTapeIdx_inj {K W : ℕ} {r1 r2 : Fin K}
    (h : regTapeIdx (W := W) r1 = regTapeIdx r2) : r1 = r2 :=
  Fin.ext (by simpa [regTapeIdx] using congrArg Fin.val h)

private lemma mTapeIdx_inj {K W : ℕ} {i1 i2 : Fin W}
    (h : mTapeIdx (K := K) i1 = mTapeIdx i2) : i1 = i2 := by
  ext
  have := congrArg Fin.val h
  simp [mTapeIdx] at this
  omega

/-! Arithmetic helpers for binary carry/borrow on `regTapeVal` -/

private lemma div_pow_succ_add_one {v p : ℕ} (h : v % 2 ^ p = 2 ^ p - 1) :
    (v + 1) / 2 ^ p = v / 2 ^ p + 1 := by
  have hpos : 0 < 2 ^ p := by positivity
  have hdiv : v = 2 ^ p * (v / 2 ^ p) + (2 ^ p - 1) := by
    have := Nat.div_add_mod v (2 ^ p)
    omega
  have h1 : v + 1 = 2 ^ p * (v / 2 ^ p + 1) := by
    rw [Nat.mul_add, mul_one]; omega
  rw [h1, Nat.mul_div_cancel_left _ hpos]

private lemma div_pow_gt_add_one {v p q : ℕ} (hpq : p < q)
    (h : (v / 2 ^ p) % 2 = 0) (hlow : v % 2 ^ p = 2 ^ p - 1) :
    (v + 1) / 2 ^ q = v / 2 ^ q := by
  have h1 := div_pow_succ_add_one hlow
  have hq : q = p + (q - p) := by omega
  rw [hq, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1]
  have hqp : 1 ≤ q - p := by omega
  have h2 : 2 ^ (q - p) = 2 * 2 ^ (q - p - 1) := by
    conv_lhs => rw [show q - p = (q - p - 1) + 1 by omega, pow_succ, mul_comm]
  rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  omega

private lemma div_pow_sub_one_of_dvd {v p : ℕ} (hv : 0 < v) (h : 2 ^ p ∣ v) :
    (v - 1) / 2 ^ p = v / 2 ^ p - 1 := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 < k := by
    by_contra hc; simp only [not_lt, Nat.le_zero] at hc; subst hc; simp at hv
  have hpos : 0 < 2 ^ p := by positivity
  have h1 : 2 ^ p * k - 1 = 2 ^ p * (k - 1) + (2 ^ p - 1) := by
    have : 2 ^ p * k = 2 ^ p * (k - 1) + 2 ^ p := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.mul_add, mul_one]
    omega
  rw [h1, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : 2 ^ p - 1 < 2 ^ p), add_zero,
      Nat.mul_div_cancel_left _ hpos]

private lemma div_pow_gt_sub_one {v p q : ℕ} (hpq : p < q) (hv : 0 < v)
    (hodd : (v / 2 ^ p) % 2 = 1) (hdvd : 2 ^ p ∣ v) :
    (v - 1) / 2 ^ q = v / 2 ^ q := by
  have h1 := div_pow_sub_one_of_dvd hv hdvd
  have hq : q = p + (q - p) := by omega
  rw [hq, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1]
  have hqp : 1 ≤ q - p := by omega
  have h2 : 2 ^ (q - p) = 2 * 2 ^ (q - p - 1) := by
    conv_lhs => rw [show q - p = (q - p - 1) + 1 by omega, pow_succ, mul_comm]
  rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  have hodd' : (v / 2 ^ p) % 2 = 1 := hodd
  generalize v / 2 ^ p = a at hodd' ⊢
  omega

private lemma log2_le_of_div_pos {v p : ℕ} (h : 0 < v / 2 ^ p) : p ≤ Nat.log2 v := by
  have hge : 2 ^ p ≤ v := by
    by_contra hlt; push_neg at hlt
    rw [Nat.div_eq_of_lt hlt] at h; omega
  have hv : v ≠ 0 := by
    have : 0 < 2 ^ p := by positivity
    omega
  exact (Nat.le_log2 hv).mpr hge


/-! ### Simulation lemmas for each instruction -/

private lemma sim_rewind_gen {M : Machine} {K : ℕ} {prog : List (Instr K)} {n : ℕ}
    {r : Fin K} {pc : Fin (prog.length + 1)} {phRew : Fin 15} {nextPC : ℕ}
    {ms : Fin M.stateCount} {mh : Option Bool} {v : ℕ}
    (htrans : ∀ (cfg : Config (compile M K prog)),
      cfg.halted = none →
      cfg.state = stateEquiv M prog.length (Sum.inr (pc, phRew, ms, mh)) →
      (∀ p, (cfg.workTape (regTapeIdx r) p).val = regTapeVal v p) →
      step (compile M K prog) (List.replicate n true) cfg =
        if cfg.workPos (regTapeIdx r) = 0 then
          { cfg with
            state := stateEquiv M prog.length (Sum.inr (clampPC prog.length nextPC, 0, ms, mh))
            visited := cfg.visited ∪ Finset.univ.image (fun idx => (idx, cfg.workPos idx)) }
        else
          { cfg with
            workPos := Function.update cfg.workPos (regTapeIdx r) (cfg.workPos (regTapeIdx r) - 1)
            visited := cfg.visited ∪ Finset.univ.image (fun idx =>
              (idx, (Function.update cfg.workPos (regTapeIdx r) (cfg.workPos (regTapeIdx r) - 1)) idx)) })
    (cfg : Config (compile M K prog))
    (hh : cfg.halted = none)
    (hst : cfg.state = stateEquiv M prog.length (Sum.inr (pc, phRew, ms, mh)))
    (htape : ∀ p, (cfg.workTape (regTapeIdx r) p).val = regTapeVal v p)
    (hvis_cur : ∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited)
    (hpos_le : cfg.workPos (regTapeIdx r) ≤ Nat.log2 (max v 1) + 1) :
    ∃ k, let cfg' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k cfg
      cfg'.halted = none ∧
      cfg'.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length nextPC, 0, ms, mh)) ∧
      cfg'.output = cfg.output ∧
      cfg'.inputPos = cfg.inputPos ∧
      cfg'.workPos = Function.update cfg.workPos (regTapeIdx r) 0 ∧
      cfg'.workTape = cfg.workTape ∧
      (∀ idx p, (idx, p) ∈ cfg'.visited →
        (idx, p) ∈ cfg.visited ∨ (idx = regTapeIdx r ∧ p ≤ cfg.workPos (regTapeIdx r))) := by
  generalize hp : cfg.workPos (regTapeIdx r) = pos
  induction pos generalizing cfg with
  | zero =>
    refine ⟨1, ?_⟩
    simp only [Function.iterate_one]
    rw [htrans cfg hh hst htape, if_pos hp]
    refine ⟨hh, rfl, rfl, rfl, ?_, rfl, fun idx p hm => by
      rw [Finset.mem_union, Finset.mem_image] at hm
      rcases hm with hm0 | ⟨idx', _, heq⟩
      · exact Or.inl hm0
      · have h1 : idx' = idx := congrArg Prod.fst heq
        have h2 : p = cfg.workPos idx' := (congrArg Prod.snd heq).symm
        rcases h1 with rfl; subst h2; exact Or.inl (hvis_cur idx')⟩
    ext idx
    by_cases hidx : idx = regTapeIdx r
    · subst hidx; simp [hp]
    · simp [Function.update_of_ne hidx]
  | succ pos ih =>
    have hstep := htrans cfg hh hst htape
    rw [if_neg (by omega : cfg.workPos (regTapeIdx r) ≠ 0)] at hstep
    let cfg1 := step (compile M K prog) (List.replicate n true) cfg
    have hpos1 : cfg1.workPos (regTapeIdx r) = pos := by
      show (step _ _ cfg).workPos _ = pos
      rw [hstep]; simp [hp]
    have hvis1_cur : ∀ idx, (idx, cfg1.workPos idx) ∈ cfg1.visited := by
      intro idx
      show (idx, (step _ _ cfg).workPos idx) ∈ (step _ _ cfg).visited
      rw [hstep]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩)
    obtain ⟨k, hk⟩ := ih cfg1 (by show (step _ _ cfg).halted = none; rw [hstep]; exact hh)
      (by show (step _ _ cfg).state = _; rw [hstep]; exact hst)
      (by intro p; show ((step _ _ cfg).workTape _ p).val = _; rw [hstep]; exact htape p)
      hvis1_cur (by omega) hpos1
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    dsimp only at hk ⊢
    refine ⟨hk.1, hk.2.1, hk.2.2.1.trans (by show (step _ _ cfg).output = _; rw [hstep]),
      hk.2.2.2.1.trans (by show (step _ _ cfg).inputPos = _; rw [hstep]), ?_,
      hk.2.2.2.2.2.1.trans (by show (step _ _ cfg).workTape = _; rw [hstep]), ?_⟩
    · rw [hk.2.2.2.2.1]
      show Function.update (step _ _ cfg).workPos (regTapeIdx r) 0 = _
      rw [hstep]; dsimp only; exact Function.update_idem _ _ _
    · intro idx p hm
      rcases hk.2.2.2.2.2.2 idx p hm with hm1 | ⟨rfl, hple⟩
      · change (idx, p) ∈ (step _ _ cfg).visited at hm1
        rw [hstep, Finset.mem_union, Finset.mem_image] at hm1
        rcases hm1 with hm0 | ⟨idx', _, heq⟩
        · exact Or.inl hm0
        · have h1 : idx' = idx := congrArg Prod.fst heq
          have h2 : p = Function.update cfg.workPos (regTapeIdx r) (cfg.workPos (regTapeIdx r) - 1) idx' :=
            (congrArg Prod.snd heq).symm
          subst idx'
          by_cases hidx : idx = regTapeIdx r
          · subst hidx; simp [hp] at h2; right; exact ⟨rfl, by omega⟩
          · rw [Function.update_of_ne hidx] at h2; subst h2; exact Or.inl (hvis_cur idx)
      · right; exact ⟨rfl, by omega⟩

private lemma regTapeVal_inc_step_eq (v : ℕ) (p : ℕ)
    (hp : 0 < p) (hlow : v % 2 ^ p = 2 ^ p - 1) (hbit : (v / 2 ^ p) % 2 = 0) :
    ∀ q, (if q < p then (if q = 0 then 4 else 1)
          else if q = p then 2
          else regTapeVal v q) = regTapeVal (v + 1) q := by
  intro q
  have hvp : (v + 1) / 2 ^ p = v / 2 ^ p + 1 := div_pow_succ_add_one hlow
  by_cases hq0 : q = 0
  · subst hq0
    have hmod2 : v % 2 = 1 := by
      have h2dvd : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
      have := Nat.mod_mod_of_dvd v h2dvd
      rw [hlow] at this
      have hpow : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
      have hev : (2 ^ p) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
      omega
    have hmod2' : (v + 1) % 2 = 0 := by omega
    simp [hp, regTapeVal, hmod2']
  · by_cases hqp : q < p
    · have hqdiv : 0 < (v + 1) / 2 ^ q := by
        have h1 : 2 ^ q ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ p - 1 ≤ v := by
          have := Nat.mod_le v (2 ^ p); omega
        exact Nat.div_pos (by omega) (by positivity)
      have hqmod : ((v + 1) / 2 ^ q) % 2 = 0 := by
        have hpow : 2 ^ p = 2 ^ q * (2 * 2 ^ (p - q - 1)) := by
          have : 2 * 2 ^ (p - q - 1) = 2 ^ (p - q) := by
            conv_rhs => rw [show p - q = (p - q - 1) + 1 by omega, pow_succ, mul_comm]
          rw [this, ← pow_add, show q + (p - q) = p by omega]
        have hdiv : 2 ^ p ∣ v + 1 := by
          have := Nat.div_add_mod v (2 ^ p)
          have hpos : 0 < 2 ^ p := by positivity
          exact ⟨v / 2 ^ p + 1, by rw [Nat.mul_add, mul_one]; omega⟩
        obtain ⟨k, hk⟩ := hdiv
        rw [hk, hpow, mul_assoc, Nat.mul_div_cancel_left _ (by positivity), mul_assoc]
        exact Nat.mul_mod_right 2 _
      simp [hqp, hq0, regTapeVal, show (v + 1) / 2 ^ q ≠ 0 by omega, hqmod]
    · by_cases hqeq : q = p
      · subst hqeq
        simp [hq0, regTapeVal, hvp, show v / 2 ^ q + 1 ≠ 0 by omega, show (v / 2 ^ q + 1) % 2 ≠ 0 by omega]
      · have hgt : p < q := by omega
        have hdiv_eq := div_pow_gt_add_one hgt hbit hlow
        have hvne : v ≠ 0 := by
          have h1 : 2 ^ p - 1 ≤ v := by have := Nat.mod_le v (2 ^ p); omega
          have h2 : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
          omega
        simp [hqp, hqeq, hq0, regTapeVal, hvne, hdiv_eq]

private lemma sim_inc_carry_gen {M : Machine} {K : ℕ} {prog : List (Instr K)} {n : ℕ}
    {r : Fin K} {pc : Fin (prog.length + 1)} {phCarry phRew : Fin 15} {nextPC : ℕ}
    {ms : Fin M.stateCount} {mh : Option Bool} {v : ℕ}
    (htrans_carry : ∀ (cfg : Config (compile M K prog)) (p : ℕ),
      cfg.halted = none →
      cfg.state = stateEquiv M prog.length (Sum.inr (pc, phCarry, ms, mh)) →
      cfg.workPos (regTapeIdx r) = p →
      0 < p →
      step (compile M K prog) (List.replicate n true) cfg =
        if (cfg.workTape (regTapeIdx r) p).val = 0 ∨ (cfg.workTape (regTapeIdx r) p).val = 1 then
          { cfg with
            state := stateEquiv M prog.length (Sum.inr (pc, phRew, ms, mh))
            workPos := Function.update cfg.workPos (regTapeIdx r) (p - 1)
            workTape := Function.update cfg.workTape (regTapeIdx r)
              (fun q => if q = p then mkRegSym M 2 (by decide) else cfg.workTape (regTapeIdx r) q)
            visited := cfg.visited ∪ Finset.univ.image (fun idx =>
              (idx, (Function.update cfg.workPos (regTapeIdx r) (p - 1)) idx)) }
        else
          { cfg with
            workPos := Function.update cfg.workPos (regTapeIdx r) (p + 1)
            workTape := Function.update cfg.workTape (regTapeIdx r)
              (fun q => if q = p then mkRegSym M 1 (by decide) else cfg.workTape (regTapeIdx r) q)
            visited := cfg.visited ∪ Finset.univ.image (fun idx =>
              (idx, (Function.update cfg.workPos (regTapeIdx r) (p + 1)) idx)) })
    (htrans_rew : ∀ (cfg : Config (compile M K prog)),
      cfg.halted = none →
      cfg.state = stateEquiv M prog.length (Sum.inr (pc, phRew, ms, mh)) →
      (∀ p, (cfg.workTape (regTapeIdx r) p).val = regTapeVal (v + 1) p) →
      step (compile M K prog) (List.replicate n true) cfg =
        if cfg.workPos (regTapeIdx r) = 0 then
          { cfg with
            state := stateEquiv M prog.length (Sum.inr (clampPC prog.length nextPC, 0, ms, mh))
            visited := cfg.visited ∪ Finset.univ.image (fun idx => (idx, cfg.workPos idx)) }
        else
          { cfg with
            workPos := Function.update cfg.workPos (regTapeIdx r) (cfg.workPos (regTapeIdx r) - 1)
            visited := cfg.visited ∪ Finset.univ.image (fun idx =>
              (idx, (Function.update cfg.workPos (regTapeIdx r) (cfg.workPos (regTapeIdx r) - 1)) idx)) })
    (cfg : Config (compile M K prog)) (p : ℕ)
    (hp : 0 < p) (hlow : v % 2 ^ p = 2 ^ p - 1)
    (hh : cfg.halted = none)
    (hst : cfg.state = stateEquiv M prog.length (Sum.inr (pc, phCarry, ms, mh)))
    (hpos : cfg.workPos (regTapeIdx r) = p)
    (htape : ∀ q, (cfg.workTape (regTapeIdx r) q).val =
      if q < p then (if q = 0 then 4 else 1) else regTapeVal v q)
    (hvis_cur : ∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited)
    :
    ∃ k, let cfg' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k cfg
      cfg'.halted = none ∧
      cfg'.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length nextPC, 0, ms, mh)) ∧
      cfg'.output = cfg.output ∧
      cfg'.inputPos = cfg.inputPos ∧
      cfg'.workPos = Function.update cfg.workPos (regTapeIdx r) 0 ∧
      (∀ idx, idx ≠ regTapeIdx r → cfg'.workTape idx = cfg.workTape idx) ∧
      (∀ q, (cfg'.workTape (regTapeIdx r) q).val = regTapeVal (v + 1) q) ∧
      (∀ idx q, (idx, q) ∈ cfg'.visited →
        (idx, q) ∈ cfg.visited ∨ (idx = regTapeIdx r ∧ q ≤ Nat.log2 (v + 1) + 1)) := by
  have hp_le : p ≤ Nat.log2 (v + 1) := by
    have hdiv : 0 < (v + 1) / 2 ^ p := by
      rw [div_pow_succ_add_one hlow]; exact Nat.succ_pos _
    exact log2_le_of_div_pos hdiv
  generalize hrem : Nat.log2 (v + 1) - p = rem
  induction rem generalizing p cfg with
  | zero =>
    have hpeq : p = Nat.log2 (v + 1) := by omega
    have hbit : (v / 2 ^ p) % 2 = 0 := by
      have h1 : (v + 1) < 2 ^ (p + 1) := by
        rw [hpeq]; exact (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      have h2 := div_pow_succ_add_one hlow
      have h3 : (v + 1) / 2 ^ p < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, mul_comm] using h1
      have h4 : v / 2 ^ p = 0 := by rw [h2] at h3; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h3))
      simp [h4]
    have hsym0 : (cfg.workTape (regTapeIdx r) p).val = 0 ∨ (cfg.workTape (regTapeIdx r) p).val = 1 := by
      rw [htape p, if_neg (lt_irrefl p)]
      unfold regTapeVal
      split_ifs <;> omega
    have hstep := htrans_carry cfg p hh hst hpos hp
    rw [if_pos hsym0] at hstep
    let cfg1 := step (compile M K prog) (List.replicate n true) cfg
    have htape1 : ∀ q, (cfg1.workTape (regTapeIdx r) q).val = regTapeVal (v + 1) q := by
      intro q
      show ((step _ _ cfg).workTape (regTapeIdx r) q).val = _
      rw [hstep]; simp only [Function.update_self]
      by_cases hqp : q = p
      · subst hqp; simp [mkRegSym]
        have := regTapeVal_inc_step_eq v q hp hlow hbit q
        simpa using this
      · rw [if_neg hqp, htape q]
        have := regTapeVal_inc_step_eq v p hp hlow hbit q
        simpa [hqp] using this
    have hvis1_cur : ∀ idx, (idx, cfg1.workPos idx) ∈ cfg1.visited := by
      intro idx; show (idx, (step _ _ cfg).workPos idx) ∈ (step _ _ cfg).visited
      rw [hstep]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩)
    obtain ⟨k, hk⟩ := sim_rewind_gen htrans_rew cfg1
      (by show (step _ _ cfg).halted = none; rw [hstep]; exact hh)
      (by show (step _ _ cfg).state = _; rw [hstep])
      htape1 hvis1_cur
      (by show (step _ _ cfg).workPos _ ≤ _; rw [hstep]; simp only [Function.update_self]; simp [show max (v + 1) 1 = v + 1 by omega]; omega)
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    dsimp only at hk ⊢
    refine ⟨hk.1, hk.2.1, hk.2.2.1.trans (by show (step _ _ cfg).output = _; rw [hstep]),
      hk.2.2.2.1.trans (by show (step _ _ cfg).inputPos = _; rw [hstep]), ?_, ?_, ?_, ?_⟩
    · rw [hk.2.2.2.2.1]; show Function.update (step _ _ cfg).workPos (regTapeIdx r) 0 = _
      rw [hstep]; dsimp only; exact Function.update_idem _ _ _
    · intro idx hne; rw [hk.2.2.2.2.2.1]; show (step _ _ cfg).workTape idx = _; rw [hstep]; dsimp only; exact Function.update_of_ne hne _ _
    · intro q; rw [hk.2.2.2.2.2.1]; exact htape1 q
    · intro idx q hm
      rcases hk.2.2.2.2.2.2 idx q hm with hm1 | ⟨rfl, hqle⟩
      · change (idx, q) ∈ (step _ _ cfg).visited at hm1
        rw [hstep, Finset.mem_union, Finset.mem_image] at hm1
        rcases hm1 with hm0 | ⟨idx', _, heq⟩
        · exact Or.inl hm0
        · have h1 : idx' = idx := congrArg Prod.fst heq
          have h2 : q = Function.update cfg.workPos (regTapeIdx r) (p - 1) idx' := (congrArg Prod.snd heq).symm
          subst idx'
          by_cases hidx : idx = regTapeIdx r
          · subst hidx; simp at h2; right; exact ⟨rfl, by omega⟩
          · rw [Function.update_of_ne hidx] at h2; subst h2; exact Or.inl (hvis_cur idx)
      · right; 
        have : cfg1.workPos (regTapeIdx r) = p - 1 := by show (step _ _ cfg).workPos _ = _; rw [hstep]; dsimp only; exact Function.update_self _ _ _
        exact ⟨rfl, by omega⟩
  | succ rem ih =>
    by_cases hbit : (v / 2 ^ p) % 2 = 0
    · have hsym0 : (cfg.workTape (regTapeIdx r) p).val = 0 ∨ (cfg.workTape (regTapeIdx r) p).val = 1 := by
        rw [htape p, if_neg (lt_irrefl p)]
        unfold regTapeVal
        split_ifs <;> omega
      have hstep := htrans_carry cfg p hh hst hpos hp
      rw [if_pos hsym0] at hstep
      let cfg1 := step (compile M K prog) (List.replicate n true) cfg
      have htape1 : ∀ q, (cfg1.workTape (regTapeIdx r) q).val = regTapeVal (v + 1) q := by
        intro q
        show ((step _ _ cfg).workTape (regTapeIdx r) q).val = _
        rw [hstep]; simp only [Function.update_self]
        by_cases hqp : q = p
        · subst hqp; simp [mkRegSym]
          have := regTapeVal_inc_step_eq v q hp hlow hbit q
          simpa using this
        · rw [if_neg hqp, htape q]
          have := regTapeVal_inc_step_eq v p hp hlow hbit q
          simpa [hqp] using this
      have hvis1_cur : ∀ idx, (idx, cfg1.workPos idx) ∈ cfg1.visited := by
        intro idx; show (idx, (step _ _ cfg).workPos idx) ∈ (step _ _ cfg).visited
        rw [hstep]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩)
      obtain ⟨k, hk⟩ := sim_rewind_gen htrans_rew cfg1
        (by show (step _ _ cfg).halted = none; rw [hstep]; exact hh)
        (by show (step _ _ cfg).state = _; rw [hstep])
        htape1 hvis1_cur
        (by show (step _ _ cfg).workPos _ ≤ _; rw [hstep]; simp only [Function.update_self]; simp [show max (v + 1) 1 = v + 1 by omega]; omega)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      dsimp only at hk ⊢
      refine ⟨hk.1, hk.2.1, hk.2.2.1.trans (by show (step _ _ cfg).output = _; rw [hstep]),
        hk.2.2.2.1.trans (by show (step _ _ cfg).inputPos = _; rw [hstep]), ?_, ?_, ?_, ?_⟩
      · rw [hk.2.2.2.2.1]; show Function.update (step _ _ cfg).workPos (regTapeIdx r) 0 = _
        rw [hstep]; dsimp only; exact Function.update_idem _ _ _
      · intro idx hne; rw [hk.2.2.2.2.2.1]; show (step _ _ cfg).workTape idx = _; rw [hstep]; dsimp only; exact Function.update_of_ne hne _ _
      · intro q; rw [hk.2.2.2.2.2.1]; exact htape1 q
      · intro idx q hm
        rcases hk.2.2.2.2.2.2 idx q hm with hm1 | ⟨rfl, hqle⟩
        · change (idx, q) ∈ (step _ _ cfg).visited at hm1
          rw [hstep, Finset.mem_union, Finset.mem_image] at hm1
          rcases hm1 with hm0 | ⟨idx', _, heq⟩
          · exact Or.inl hm0
          · have h1 : idx' = idx := congrArg Prod.fst heq
            have h2 : q = Function.update cfg.workPos (regTapeIdx r) (p - 1) idx' := (congrArg Prod.snd heq).symm
            subst idx'
            by_cases hidx : idx = regTapeIdx r
            · subst hidx; simp at h2; right; exact ⟨rfl, by omega⟩
            · rw [Function.update_of_ne hidx] at h2; subst h2; exact Or.inl (hvis_cur idx)
        · right
          have : cfg1.workPos (regTapeIdx r) = p - 1 := by show (step _ _ cfg).workPos _ = _; rw [hstep]; dsimp only; exact Function.update_self _ _ _
          exact ⟨rfl, by omega⟩
    · have hsym2 : ¬ ((cfg.workTape (regTapeIdx r) p).val = 0 ∨ (cfg.workTape (regTapeIdx r) p).val = 1) := by
        rw [htape p, if_neg (lt_irrefl p)]
        have hv0 : v ≠ 0 := by intro h0; subst h0; simp at hbit
        have hdiv0 : v / 2 ^ p ≠ 0 := by intro h0; rw [h0] at hbit; simp at hbit
        unfold regTapeVal
        simp [hv0, show p ≠ 0 by omega, hdiv0, hbit]
      have hstep := htrans_carry cfg p hh hst hpos hp
      rw [if_neg hsym2] at hstep
      let cfg1 := step (compile M K prog) (List.replicate n true) cfg
      have hlow1 : v % 2 ^ (p + 1) = 2 ^ (p + 1) - 1 := by
        have h1 : v = 2 ^ p * (v / 2 ^ p) + v % 2 ^ p := (Nat.div_add_mod v (2 ^ p)).symm
        have h2 : v / 2 ^ p = 2 * (v / 2 ^ p / 2) + 1 := by omega
        have h3 : v = 2 ^ (p + 1) * (v / 2 ^ p / 2) + (2 ^ (p + 1) - 1) := by
          have hpos2 : 0 < 2 ^ p := by positivity
          have hpow : 2 ^ (p + 1) = 2 ^ p * 2 := pow_succ 2 p
          calc v = 2 ^ p * (2 * (v / 2 ^ p / 2) + 1) + (2 ^ p - 1) := by rw [← h2, ← hlow, ← h1]
            _ = 2 ^ p * 2 * (v / 2 ^ p / 2) + (2 ^ p + (2 ^ p - 1)) := by
              rw [Nat.mul_add, mul_one, ← mul_assoc, Nat.add_assoc]
            _ = 2 ^ (p + 1) * (v / 2 ^ p / 2) + (2 ^ (p + 1) - 1) := by
              rw [← hpow]; congr 1; omega
        have h4 : 2 ^ (p + 1) - 1 < 2 ^ (p + 1) := by
          have : 0 < 2 ^ (p + 1) := by positivity
          omega
        rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt h4]
      have htape1 : ∀ q, (cfg1.workTape (regTapeIdx r) q).val =
          if q < p + 1 then (if q = 0 then 4 else 1) else regTapeVal v q := by
        intro q
        show ((step _ _ cfg).workTape (regTapeIdx r) q).val = _
        rw [hstep]; simp only [Function.update_self]
        by_cases hqp : q = p
        · subst hqp; simp [mkRegSym, show q ≠ 0 by omega]
        · rw [if_neg hqp, htape q]
          by_cases hlt : q < p
          · simp [hlt, show q < p + 1 by omega]
          · simp [hlt, show ¬ q < p + 1 by omega]
      have hvis1_cur : ∀ idx, (idx, cfg1.workPos idx) ∈ cfg1.visited := by
        intro idx; show (idx, (step _ _ cfg).workPos idx) ∈ (step _ _ cfg).visited
        rw [hstep]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩)
      obtain ⟨k, hk⟩ := ih cfg1 (p + 1) (by omega) hlow1
        (by show (step _ _ cfg).halted = none; rw [hstep]; exact hh)
        (by show (step _ _ cfg).state = _; rw [hstep]; exact hst)
        (by show (step _ _ cfg).workPos _ = _; rw [hstep]; dsimp only; exact Function.update_self _ _ _)
        htape1 hvis1_cur (by omega) (by omega)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      dsimp only at hk ⊢
      refine ⟨hk.1, hk.2.1, hk.2.2.1.trans (by show (step _ _ cfg).output = _; rw [hstep]),
        hk.2.2.2.1.trans (by show (step _ _ cfg).inputPos = _; rw [hstep]), ?_, ?_, hk.2.2.2.2.2.2.1, ?_⟩
      · rw [hk.2.2.2.2.1]; show Function.update (step _ _ cfg).workPos (regTapeIdx r) 0 = _
        rw [hstep]; dsimp only; exact Function.update_idem _ _ _
      · intro idx hne
        rw [hk.2.2.2.2.2.1 idx hne]
        show (step _ _ cfg).workTape idx = _; rw [hstep]; dsimp only; exact Function.update_of_ne hne _ _
      · intro idx q hm
        rcases hk.2.2.2.2.2.2.2 idx q hm with hm1 | ⟨rfl, hqle⟩
        · change (idx, q) ∈ (step _ _ cfg).visited at hm1
          rw [hstep, Finset.mem_union, Finset.mem_image] at hm1
          rcases hm1 with hm0 | ⟨idx', _, heq⟩
          · exact Or.inl hm0
          · have h1 : idx' = idx := congrArg Prod.fst heq
            have h2 : q = Function.update cfg.workPos (regTapeIdx r) (p + 1) idx' := (congrArg Prod.snd heq).symm
            subst idx'
            by_cases hidx : idx = regTapeIdx r
            · subst hidx; simp at h2; right; exact ⟨rfl, by omega⟩
            · rw [Function.update_of_ne hidx] at h2; subst h2; exact Or.inl (hvis_cur idx)
        · exact Or.inr ⟨rfl, hqle⟩


private lemma regTapeVal_dec_step_eq (v p : ℕ) (hv : 0 < v) (hp : 0 < p)
    (hdvd : 2 ^ p ∣ v) (hodd : (v / 2 ^ p) % 2 = 1) :
    ∀ q, (if q < p then (if q = 0 then 5 else 2)
          else if q = p then (if v / 2 ^ (p + 1) = 0 then 0 else 1)
          else regTapeVal v q) = regTapeVal (v - 1) q := by
  intro q
  have hv2 : 2 ≤ v := by
    have h1 : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    exact le_trans h1 (Nat.le_of_dvd hv hdvd)
  have hv1ne : v - 1 ≠ 0 := by omega
  have hvp : (v - 1) / 2 ^ p = v / 2 ^ p - 1 := div_pow_sub_one_of_dvd hv hdvd
  by_cases hq0 : q = 0
  · subst hq0
    have h2dvd : 2 ∣ v := dvd_trans (dvd_pow_self 2 (by omega)) hdvd
    have hmod : (v - 1) % 2 = 1 := by
      obtain ⟨k, rfl⟩ := h2dvd; omega
    simp [hp, regTapeVal, hv1ne, hmod]
  · by_cases hqp : q < p
    · have hpow : 2 ^ p = 2 ^ q * 2 ^ (p - q) := by
        rw [← pow_add, show q + (p - q) = p by omega]
      have hqdvd : 2 ^ q ∣ v := dvd_trans ⟨2 ^ (p - q), hpow⟩ hdvd
      have hqdiv : (v - 1) / 2 ^ q = v / 2 ^ q - 1 := div_pow_sub_one_of_dvd hv hqdvd
      have hq2 : 2 ∣ v / 2 ^ q := by
        obtain ⟨k, rfl⟩ := hdvd
        rw [hpow, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) k
      have hqpos : 2 ≤ v / 2 ^ q := by
        have hpos : 0 < v / 2 ^ q := Nat.div_pos (Nat.le_of_dvd hv hqdvd) (by positivity)
        obtain ⟨k, hk⟩ := hq2
        omega
      have hqmod : ((v - 1) / 2 ^ q) % 2 = 1 := by
        rw [hqdiv]; obtain ⟨k, hk⟩ := hq2; omega
      simp [hqp, hq0, regTapeVal, hv1ne, show (v - 1) / 2 ^ q ≠ 0 by omega, hqmod]
    · by_cases hqeq : q = p
      · subst hqeq
        have hdivp1 : v / 2 ^ (q + 1) = (v / 2 ^ q) / 2 := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]
        simp only [lt_irrefl, ↓reduceIte, hq0, regTapeVal, hv1ne, hvp, hdivp1]
        by_cases h0 : v / 2 ^ q / 2 = 0
        · have : v / 2 ^ q = 1 := by omega
          simp [h0, this]
        · have hodd' : (v / 2 ^ q) % 2 = 1 := hodd
          have h0' : v / 2 ^ q / 2 ≠ 0 := h0
          generalize v / 2 ^ q = a at hodd' h0' ⊢
          have ha1 : a - 1 ≠ 0 := by omega
          have ha2 : (a - 1) % 2 = 0 := by omega
          simp [h0', ha1, ha2]
      · have hgt : p < q := by omega
        have hdiv_eq := div_pow_gt_sub_one hgt hv hodd hdvd
        simp [hqp, hqeq, hq0, regTapeVal, hv1ne, show v ≠ 0 by omega, hdiv_eq]


private lemma visited_union_cur {M : Machine} (cfg : Config M)
    (hvis : ∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited) :
    cfg.visited ∪ Finset.univ.image (fun idx => (idx, cfg.workPos idx)) = cfg.visited := by
  ext ⟨idx, p⟩
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, or_iff_left_iff_imp]
  rintro ⟨i, hi⟩
  have h1 : i = idx := congrArg Prod.fst hi
  have h2 : cfg.workPos i = p := congrArg Prod.snd hi
  subst h1; subst h2
  exact hvis i

private lemma step_visited_mem {M : Machine} {x : List Bool} {cfg : Config M}
    (hh : cfg.halted = none) (idx : Fin M.workTapes) :
    (idx, (step M x cfg).workPos idx) ∈ (step M x cfg).visited := by
  simp only [step, hh]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩)


private lemma upd_reg_self {M : Machine} {K : ℕ} {prog : List (Instr K)} {α : Type*}
    (f : Fin (compile M K prog).workTapes → α) (r : Fin K) (a : α) :
    Function.update f (regTapeIdx r) a (regTapeIdx r) = a :=
  Function.update_self (regTapeIdx r) a f

private lemma upd_reg_ne {M : Machine} {K : ℕ} {prog : List (Instr K)} {α : Type*}
    (f : Fin (compile M K prog).workTapes → α) (r : Fin K) (a : α)
    {idx : Fin (compile M K prog).workTapes} (h : idx ≠ regTapeIdx r) :
    Function.update f (regTapeIdx r) a idx = f idx :=
  Function.update_of_ne h a f

private lemma upd_reg_idem {M : Machine} {K : ℕ} {prog : List (Instr K)} {α : Type*}
    (f : Fin (compile M K prog).workTapes → α) (r : Fin K) (a b : α) :
    Function.update (Function.update f (regTapeIdx r) a) (regTapeIdx r) b =
      Function.update f (regTapeIdx r) b := by
  funext idx
  by_cases h : idx = regTapeIdx r <;> simp [h]

private lemma workPos_upd_reg {M : Machine} {K : ℕ} {prog : List (Instr K)}
    (wp : Fin (compile M K prog).workTapes → ℕ) (r : Fin K) (mv : Move) :
    (fun idx => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
        (regTapeIdx r) mv idx).apply (wp idx)) =
      Function.update wp (regTapeIdx r) (mv.apply (wp (regTapeIdx r))) := by
  funext idx
  by_cases h : idx = regTapeIdx r
  · subst h; simp
  · simp [Function.update_of_ne h, Move.apply]

private lemma workTape_upd_reg {M : Machine} {K : ℕ} {prog : List (Instr K)}
    (wt : Fin (compile M K prog).workTapes → ℕ → Fin (compile M K prog).symbolCount)
    (wp : Fin (compile M K prog).workTapes → ℕ)
    (r : Fin K) (sym : Fin (compile M K prog).symbolCount) :
    (fun idx q => if q = wp idx then
        Function.update (fun i => wt i (wp i)) (regTapeIdx r) sym idx else wt idx q) =
      Function.update wt (regTapeIdx r) (fun q => if q = wp (regTapeIdx r) then sym else wt (regTapeIdx r) q) := by
  funext idx q
  by_cases h : idx = regTapeIdx r
  · subst h; rw [upd_reg_self]; simp
  · rw [upd_reg_ne _ _ _ h, Function.update_of_ne h]; split_ifs with hq <;> simp [hq]

private lemma workTape_id {M : Machine}
    (wt : Fin M.workTapes → ℕ → Fin M.symbolCount) (wp : Fin M.workTapes → ℕ) :
    (fun idx q => if q = wp idx then wt idx (wp idx) else wt idx q) = wt := by
  funext idx q; split_ifs with hq <;> simp [hq]

private lemma visited_single_reg {M : Machine} {K : ℕ} {prog : List (Instr K)}
    {cfg : Config (compile M K prog)} {r : Fin K} {newP B : ℕ}
    (hvc : ∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited)
    (hnew : newP ≤ B)
    {idx : Fin (compile M K prog).workTapes} {q : ℕ}
    (hm : (idx, q) ∈ cfg.visited ∪ Finset.univ.image (fun i =>
      (i, Function.update cfg.workPos (regTapeIdx r) newP i))) :
    (idx, q) ∈ cfg.visited ∨ (idx = regTapeIdx r ∧ q ≤ B) := by
  rw [Finset.mem_union, Finset.mem_image] at hm
  rcases hm with hm0 | ⟨i, _, hi⟩
  · exact Or.inl hm0
  · have h1 : i = idx := congrArg Prod.fst hi; subst h1
    have h2 : Function.update cfg.workPos (regTapeIdx r) newP i = q := congrArg Prod.snd hi
    by_cases hidx : i = regTapeIdx r
    · subst hidx; rw [upd_reg_self] at h2; subst h2; exact Or.inr ⟨rfl, hnew⟩
    · rw [upd_reg_ne _ _ _ hidx] at h2; subst h2; exact Or.inl (hvc i)

private lemma clampPC_self (P : ℕ) (pc : Fin (P + 1)) : clampPC P pc.val = pc := by
  ext; simp [clampPC, show pc.val ≤ P from Nat.le_of_lt_succ pc.isLt]

private lemma config_ext {M : Machine} {c1 c2 : Config M}
    (h1 : c1.state = c2.state) (h2 : c1.inputPos = c2.inputPos)
    (h3 : c1.workPos = c2.workPos) (h4 : c1.workTape = c2.workTape)
    (h5 : c1.output = c2.output) (h6 : c1.visited = c2.visited)
    (h7 : c1.halted = c2.halted) : c1 = c2 := by
  cases c1; cases c2; simp only at h1 h2 h3 h4 h5 h6 h7
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; rfl

set_option maxHeartbeats 800000 in
private lemma sim_dec_borrow {M : Machine} {K : ℕ} {prog : List (Instr K)} {n : ℕ}
    {r : Fin K} {pc : Fin (prog.length + 1)} {ifZero ifPos : ℕ}
    {ms : Fin M.stateCount} {mh : Option Bool} {v : ℕ}
    (hprog : prog[pc.val]? = some (.dec r ifZero ifPos))
    (hv : 0 < v) (cfg : Config (compile M K prog)) (p : ℕ)
    (hp : 0 < p) (hdvd : 2 ^ p ∣ v)
    (hh : cfg.halted = none)
    (hst : cfg.state = stateEquiv M prog.length (Sum.inr (pc, 3, ms, mh)))
    (hpos : cfg.workPos (regTapeIdx r) = p)
    (htape : ∀ q, (cfg.workTape (regTapeIdx r) q).val =
      if q < p then (if q = 0 then 5 else 2) else regTapeVal v q)
    (hvis_cur : ∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited)
    :
    ∃ k, let cfg' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k cfg
      cfg'.halted = none ∧
      cfg'.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length ifPos, 0, ms, mh)) ∧
      cfg'.output = cfg.output ∧
      cfg'.inputPos = cfg.inputPos ∧
      cfg'.workPos = Function.update cfg.workPos (regTapeIdx r) 0 ∧
      (∀ idx, idx ≠ regTapeIdx r → cfg'.workTape idx = cfg.workTape idx) ∧
      (∀ q, (cfg'.workTape (regTapeIdx r) q).val = regTapeVal (v - 1) q) ∧
      (∀ idx q, (idx, q) ∈ cfg'.visited →
        (idx, q) ∈ cfg.visited ∨ (idx = regTapeIdx r ∧ q ≤ Nat.log2 v + 1)) := by
  have hp_le : p ≤ Nat.log2 v := log2_le_of_div_pos (Nat.div_pos (Nat.le_of_dvd hv hdvd) (by positivity))
  have hrew : ∀ (c : Config (compile M K prog)) (pos : ℕ),
      c.halted = none →
      c.state = stateEquiv M prog.length (Sum.inr (pc, 8, ms, mh)) →
      c.workPos (regTapeIdx r) = pos →
      pos ≤ Nat.log2 v + 1 →
      (∀ q, (c.workTape (regTapeIdx r) q).val = regTapeVal (v - 1) q) →
      (∀ idx, (idx, c.workPos idx) ∈ c.visited) →
      ∃ k, let c' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k c
        c'.halted = none ∧
        c'.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length ifPos, 0, ms, mh)) ∧
        c'.output = c.output ∧
        c'.inputPos = c.inputPos ∧
        c'.workPos = Function.update c.workPos (regTapeIdx r) 0 ∧
        c'.workTape = c.workTape ∧
        (∀ idx q, (idx, q) ∈ c'.visited →
          (idx, q) ∈ c.visited ∨ (idx = regTapeIdx r ∧ q ≤ pos)) := by
    intro c pos
    induction pos generalizing c with
    | zero =>
      intro chc hst' hpos' _ ht' hvc
      refine ⟨1, ?_⟩
      simp only [Function.iterate_one]
      have hge3 : 3 ≤ (c.workTape (regTapeIdx r) (c.workPos (regTapeIdx r))).val := by
        rw [ht', regTapeVal_ge_three_iff]; exact hpos'
      have hstep_eq : step (compile M K prog) (List.replicate n true) c =
          { c with state := stateEquiv M prog.length (Sum.inr (clampPC prog.length ifPos, 0, ms, mh)) } := by
        unfold step; rw [chc]
        simp only [compile, hst', Equiv.symm_apply_apply, hprog, mkAct, clampPC_self,
          show ¬ ((8 : Fin 15).val = 0) by decide, show ¬ ((8 : Fin 15).val = 3) by decide,
          show ¬ ((8 : Fin 15).val = 4 ∨ (8 : Fin 15).val = 5) by decide,
          show ¬ ((8 : Fin 15).val = 6) by decide, show ¬ ((8 : Fin 15).val = 7) by decide,
          ite_true, ite_false, hge3, Move.apply, Option.toList_none, List.append_nil]
        have hwt : (fun i p => if p = c.workPos i then c.workTape i (c.workPos i) else c.workTape i p) = c.workTape := by
          funext i p; split_ifs with h <;> [subst h; skip] <;> rfl
        exact config_ext rfl rfl rfl hwt rfl (visited_union_cur c hvc) rfl
      rw [hstep_eq]
      refine ⟨chc, rfl, rfl, rfl, ?_, rfl, fun _ _ hm => Or.inl hm⟩
      funext idx
      by_cases hidx : idx = regTapeIdx r
      · subst hidx; rw [upd_reg_self]; exact hpos'
      · rw [upd_reg_ne _ _ _ hidx]
    | succ pos ih =>
      intro chc hst' hpos' hposle ht' hvc
      have hlt3 : ¬ 3 ≤ (c.workTape (regTapeIdx r) (c.workPos (regTapeIdx r))).val := by
        rw [ht', regTapeVal_ge_three_iff]; omega
      let c1 := step (compile M K prog) (List.replicate n true) c
      have hstep_eq : c1 =
          { c with
            workPos := Function.update c.workPos (regTapeIdx r) pos
            visited := c.visited ∪ Finset.univ.image (fun idx =>
              (idx, (Function.update c.workPos (regTapeIdx r) pos) idx)) } := by
        dsimp only [c1]; unfold step; rw [chc]
        simp only [compile, hst', Equiv.symm_apply_apply, hprog, mkAct, clampPC_self,
          show ¬ ((8 : Fin 15).val = 0) by decide, show ¬ ((8 : Fin 15).val = 3) by decide,
          show ¬ ((8 : Fin 15).val = 4 ∨ (8 : Fin 15).val = 5) by decide,
          show ¬ ((8 : Fin 15).val = 6) by decide, show ¬ ((8 : Fin 15).val = 7) by decide,
          ite_true, ite_false, hlt3, Option.toList_none, List.append_nil]
        have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
            (regTapeIdx r) Move.left i).apply (c.workPos i)) = Function.update c.workPos (regTapeIdx r) pos := by
          funext i; by_cases h : i = regTapeIdx r
          · subst h; simp [Move.apply, hpos']
          · simp [Function.update_of_ne h, Move.apply]
        have hwt : (fun i p => if p = c.workPos i then c.workTape i (c.workPos i) else c.workTape i p) = c.workTape := by
          funext i p; split_ifs with h <;> [subst h; skip] <;> rfl
        exact config_ext rfl rfl hwp hwt rfl (congrArg (fun wp => c.visited ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp) rfl
      have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem chc
      obtain ⟨k, hk⟩ := ih c1 (by rw [hstep_eq]; exact chc) (by rw [hstep_eq]; exact hst')
        (by rw [hstep_eq]; exact upd_reg_self _ _ _) (by omega) (by rw [hstep_eq]; exact ht') hvc1
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      dsimp only at hk ⊢
      refine ⟨hk.1, hk.2.1, hk.2.2.1.trans (by rw [hstep_eq]),
        hk.2.2.2.1.trans (by rw [hstep_eq]), ?_, hk.2.2.2.2.2.1.trans (by rw [hstep_eq]), ?_⟩
      · rw [hk.2.2.2.2.1, hstep_eq]; exact upd_reg_idem _ _ _ _
      · intro idx q hm
        rcases hk.2.2.2.2.2.2 idx q hm with hm1 | ⟨rfl, hqle⟩
        · rw [hstep_eq] at hm1
          exact visited_single_reg hvc (by omega) hm1
        · exact Or.inr ⟨rfl, by omega⟩
  generalize hrem : Nat.log2 v - p = rem
  induction rem generalizing p cfg with
  | zero =>
    have hpeq : p = Nat.log2 v := by omega
    have hdiv_eq1 : v / 2 ^ p = 1 := by
      have hpos1 : 0 < v / 2 ^ p := Nat.div_pos (Nat.le_of_dvd hv hdvd) (by positivity)
      have hlt2 : v < 2 ^ (p + 1) := by
        rw [hpeq]; exact (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      have : v / 2 ^ p < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, mul_comm] using hlt2
      omega
    have hodd : (v / 2 ^ p) % 2 = 1 := by rw [hdiv_eq1]
    have hsym2 : (cfg.workTape (regTapeIdx r) p).val = 2 := by
      rw [htape p, if_neg (lt_irrefl p)]
      unfold regTapeVal; simp [show v ≠ 0 by omega, show p ≠ 0 by omega, hdiv_eq1]
    let c1 := step (compile M K prog) (List.replicate n true) cfg
    have hc1 : c1 = { cfg with
        state := stateEquiv M prog.length (Sum.inr (pc, 5, ms, mh))
        workPos := Function.update cfg.workPos (regTapeIdx r) (p + 1)
        visited := cfg.visited ∪ Finset.univ.image (fun idx =>
          (idx, Function.update cfg.workPos (regTapeIdx r) (p + 1) idx)) } := by
      dsimp only [c1]; unfold step; rw [hh]
      simp only [compile, hst, Equiv.symm_apply_apply, hprog, mkAct, clampPC_self,
        show ¬ ((3 : Fin 15).val = 0) by decide, show ((3 : Fin 15).val = 3) by decide,
        Nat.reduceEqDiff, ite_true, ite_false, or_true, or_false, hpos, hsym2, show ¬ (2 = 1) by decide, Option.toList_none, List.append_nil]
      have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
          (regTapeIdx r) Move.right i).apply (cfg.workPos i)) = Function.update cfg.workPos (regTapeIdx r) (p + 1) := by
        funext i; by_cases h : i = regTapeIdx r
        · subst h; simp [Move.apply, hpos]
        · simp [Function.update_of_ne h, Move.apply]
      have hwt : (fun i q => if q = cfg.workPos i then cfg.workTape i (cfg.workPos i) else cfg.workTape i q) = cfg.workTape := by
        funext i q; split_ifs with h <;> [subst h; skip] <;> rfl
      exact config_ext rfl rfl hwp hwt rfl (congrArg (fun wp => cfg.visited ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp) rfl
    have hsym_p1 : (c1.workTape (regTapeIdx r) (p + 1)).val = 0 := by
      rw [hc1, htape (p + 1), if_neg (by omega)]
      exact regTapeVal_eq_zero_of_gt_log2 (by omega)
    let c2 := step (compile M K prog) (List.replicate n true) c1
    have hc2 : c2 = { c1 with
        state := stateEquiv M prog.length (Sum.inr (pc, 6, ms, mh))
        workPos := Function.update c1.workPos (regTapeIdx r) p
        visited := c1.visited ∪ Finset.univ.image (fun idx =>
          (idx, Function.update c1.workPos (regTapeIdx r) p idx)) } := by
      dsimp only [c2]; unfold step
      have hh1 : c1.halted = none := by rw [hc1]; exact hh
      have hst1 : c1.state = stateEquiv M prog.length (Sum.inr (pc, 5, ms, mh)) := by rw [hc1]
      have hpos1 : c1.workPos (regTapeIdx r) = p + 1 := by rw [hc1]; exact upd_reg_self _ _ _
      rw [hh1]
      simp only [compile, hst1, Equiv.symm_apply_apply, hprog, mkAct, clampPC_self,
        show ¬ ((5 : Fin 15).val = 0) by decide, show ¬ ((5 : Fin 15).val = 3) by decide,
        show ((5 : Fin 15).val = 4 ∨ (5 : Fin 15).val = 5) by decide,
        Nat.reduceEqDiff, ite_true, ite_false, or_true, or_false, hpos1, hsym_p1, Option.toList_none, List.append_nil]
      have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
          (regTapeIdx r) Move.left i).apply (c1.workPos i)) = Function.update c1.workPos (regTapeIdx r) p := by
        funext i; by_cases h : i = regTapeIdx r
        · subst h; simp [Move.apply, hpos1]
        · simp [Function.update_of_ne h, Move.apply]
      have hwt : (fun i q => if q = c1.workPos i then c1.workTape i (c1.workPos i) else c1.workTape i q) = c1.workTape := by
        funext i q; split_ifs with h <;> [subst h; skip] <;> rfl
      exact config_ext rfl rfl hwp hwt rfl (congrArg (fun wp => _ ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp) rfl
    let c3 := step (compile M K prog) (List.replicate n true) c2
    have hsym_p : (c2.workTape (regTapeIdx r) p).val = 2 := by rw [hc2, hc1]; exact hsym2
    have hc3 : c3 = { c2 with
        state := stateEquiv M prog.length (Sum.inr (pc, 8, ms, mh))
        workPos := Function.update c2.workPos (regTapeIdx r) (p - 1)
        workTape := Function.update c2.workTape (regTapeIdx r)
          (fun q => if q = p then mkRegSym M 0 (by decide) else c2.workTape (regTapeIdx r) q)
        visited := c2.visited ∪ Finset.univ.image (fun idx =>
          (idx, Function.update c2.workPos (regTapeIdx r) (p - 1) idx)) } := by
      dsimp only [c3]; unfold step
      have hh2 : c2.halted = none := by rw [hc2, hc1]; exact hh
      have hst2 : c2.state = stateEquiv M prog.length (Sum.inr (pc, 6, ms, mh)) := by rw [hc2]
      have hpos2 : c2.workPos (regTapeIdx r) = p := by rw [hc2]; exact upd_reg_self _ _ _
      rw [hh2]
      simp only [compile, hst2, Equiv.symm_apply_apply, hprog, mkAct, clampPC_self,
        show ¬ ((6 : Fin 15).val = 0) by decide, show ¬ ((6 : Fin 15).val = 3) by decide,
        show ¬ ((6 : Fin 15).val = 4 ∨ (6 : Fin 15).val = 5) by decide,
        show ((6 : Fin 15).val = 6) by decide,
        Nat.reduceEqDiff, ite_true, ite_false, or_true, or_false, hpos2, hsym_p, show ¬ (3 ≤ 2) by decide, Option.toList_none, List.append_nil]
      have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
          (regTapeIdx r) Move.left i).apply (c2.workPos i)) = Function.update c2.workPos (regTapeIdx r) (p - 1) := by
        funext i; by_cases h : i = regTapeIdx r
        · subst h; simp [Move.apply, hpos2]
        · simp [Function.update_of_ne h, Move.apply]
      have hwt : (fun i q => if q = c2.workPos i then
          Function.update (fun j => c2.workTape j (c2.workPos j)) (regTapeIdx r) (mkRegSym M 0 (by decide)) i
          else c2.workTape i q) =
        Function.update c2.workTape (regTapeIdx r)
          (fun q => if q = p then mkRegSym M 0 (by decide) else c2.workTape (regTapeIdx r) q) := by
        funext i q; by_cases h : i = regTapeIdx r
        · subst h; simp [hpos2]
        · simp only [Function.update_of_ne h]; split_ifs with hq <;> [subst hq; skip] <;> rfl
      exact config_ext rfl rfl hwp hwt rfl (congrArg (fun wp => _ ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp) rfl
    have htape3 : ∀ q, (c3.workTape (regTapeIdx r) q).val = regTapeVal (v - 1) q := by
      intro q
      rw [hc3]; dsimp only; rw [upd_reg_self]
      have hdiv0 : v / 2 ^ (p + 1) = 0 := by rw [pow_succ, ← Nat.div_div_eq_div_mul, hdiv_eq1]
      have hmain := regTapeVal_dec_step_eq v p hv hp hdvd hodd q
      rw [hdiv0, if_pos rfl] at hmain
      by_cases hqp : q = p
      · subst hqp; simpa [mkRegSym] using hmain
      · rw [if_neg hqp, hc2, hc1]; dsimp only; rw [htape q]; simpa [hqp] using hmain
    have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh
    have hvc2 : ∀ idx, (idx, c2.workPos idx) ∈ c2.visited := step_visited_mem (by rw [hc1]; exact hh)
    have hvc3 : ∀ idx, (idx, c3.workPos idx) ∈ c3.visited := step_visited_mem (by rw [hc2, hc1]; exact hh)
    obtain ⟨k, hk⟩ := hrew c3 (p - 1) (by rw [hc3, hc2, hc1]; exact hh) (by rw [hc3])
      (by rw [hc3]; exact upd_reg_self _ _ _) (by omega) htape3 hvc3
    refine ⟨k + 3, ?_⟩
    have hiter : Nat.iterate (step (compile M K prog) (List.replicate n true)) (k + 3) cfg =
        Nat.iterate (step (compile M K prog) (List.replicate n true)) k c3 := by
      rw [Nat.add_comm k 3, iter_add]; rfl
    rw [hiter]
    refine ⟨hk.1, hk.2.1, hk.2.2.1.trans (by rw [hc3, hc2, hc1]),
      hk.2.2.2.1.trans (by rw [hc3, hc2, hc1]), ?_, ?_, ?_, ?_⟩
    · rw [hk.2.2.2.2.1, hc3, hc2, hc1]; dsimp only; rw [upd_reg_idem, upd_reg_idem, upd_reg_idem]
    · intro idx hne; rw [hk.2.2.2.2.2.1, hc3, hc2, hc1]; dsimp only; exact upd_reg_ne _ _ _ hne
    · intro q; rw [hk.2.2.2.2.2.1]; exact htape3 q
    · intro idx q hm
      rcases hk.2.2.2.2.2.2 idx q hm with hm3 | ⟨rfl, hqle⟩
      · rw [hc3] at hm3
        rcases visited_single_reg hvc2 (by omega : p - 1 ≤ Nat.log2 v + 1) hm3 with hm2 | hok
        · rw [hc2] at hm2
          rcases visited_single_reg hvc1 (by omega : p ≤ Nat.log2 v + 1) hm2 with hm1 | hok
          · rw [hc1] at hm1
            exact visited_single_reg hvis_cur (by omega : p + 1 ≤ Nat.log2 v + 1) hm1
          · exact Or.inr hok
        · exact Or.inr hok
      · exact Or.inr ⟨rfl, by omega⟩
  | succ rem ih =>
    have hdiv_pos : 0 < v / 2 ^ p := Nat.div_pos (Nat.le_of_dvd hv hdvd) (by positivity)
    by_cases hodd : (v / 2 ^ p) % 2 = 1
    · have hdivp1_pos : 0 < v / 2 ^ (p + 1) := by
        have hge : 2 ^ (p + 1) ≤ v := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.log2_self_le (by omega))
        exact Nat.div_pos hge (by positivity)
      have hsym2 : (cfg.workTape (regTapeIdx r) p).val = 2 := by
        rw [htape p, if_neg (lt_irrefl p)]
        unfold regTapeVal; simp [show v ≠ 0 by omega, show p ≠ 0 by omega, show v / 2 ^ p ≠ 0 by omega, show (v / 2 ^ p) % 2 ≠ 0 by omega]
      let c1 := step (compile M K prog) (List.replicate n true) cfg
      have hc1 : c1 = { cfg with
          state := stateEquiv M prog.length (Sum.inr (pc, 5, ms, mh))
          workPos := Function.update cfg.workPos (regTapeIdx r) (p + 1)
          visited := cfg.visited ∪ Finset.univ.image (fun idx =>
            (idx, Function.update cfg.workPos (regTapeIdx r) (p + 1) idx)) } := by
        dsimp only [c1]; unfold step; rw [hh]
        simp only [compile, hst, Equiv.symm_apply_apply, hprog, mkAct, clampPC_self,
          show ¬ ((3 : Fin 15).val = 0) by decide, show ((3 : Fin 15).val = 3) by decide,
          Nat.reduceEqDiff, ite_true, ite_false, or_true, or_false, hpos, hsym2, show ¬ (2 = 1) by decide, Option.toList_none, List.append_nil]
        have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
            (regTapeIdx r) Move.right i).apply (cfg.workPos i)) = Function.update cfg.workPos (regTapeIdx r) (p + 1) := by
          funext i; by_cases h : i = regTapeIdx r
          · subst h; simp [Move.apply, hpos]
          · simp [Function.update_of_ne h, Move.apply]
        have hwt : (fun i q => if q = cfg.workPos i then cfg.workTape i (cfg.workPos i) else cfg.workTape i q) = cfg.workTape := by
          funext i q; split_ifs with h <;> [subst h; skip] <;> rfl
        exact config_ext rfl rfl hwp hwt rfl (congrArg (fun wp => cfg.visited ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp) rfl
      have hsym_p1 : (c1.workTape (regTapeIdx r) (p + 1)).val ≠ 0 := by
        rw [hc1, htape (p + 1), if_neg (by omega)]
        exact regTapeVal_ne_zero_of_le_log2 (by omega) (by omega)
      let c2 := step (compile M K prog) (List.replicate n true) c1
      have hc2 : c2 = { c1 with
          state := stateEquiv M prog.length (Sum.inr (pc, 7, ms, mh))
          workPos := Function.update c1.workPos (regTapeIdx r) p
          visited := c1.visited ∪ Finset.univ.image (fun idx =>
            (idx, Function.update c1.workPos (regTapeIdx r) p idx)) } := by
        dsimp only [c2]; unfold step
        have hh1 : c1.halted = none := by rw [hc1]; exact hh
        have hst1 : c1.state = stateEquiv M prog.length (Sum.inr (pc, 5, ms, mh)) := by rw [hc1]
        have hpos1 : c1.workPos (regTapeIdx r) = p + 1 := by rw [hc1]; exact upd_reg_self _ _ _
        rw [hh1]
        simp only [compile, hst1, Equiv.symm_apply_apply, hprog, mkAct, clampPC_self,
          show ¬ ((5 : Fin 15).val = 0) by decide, show ¬ ((5 : Fin 15).val = 3) by decide,
          show ((5 : Fin 15).val = 4 ∨ (5 : Fin 15).val = 5) by decide,
          Nat.reduceEqDiff, ite_true, ite_false, or_true, or_false, hpos1, hsym_p1, Option.toList_none, List.append_nil]
        have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
            (regTapeIdx r) Move.left i).apply (c1.workPos i)) = Function.update c1.workPos (regTapeIdx r) p := by
          funext i; by_cases h : i = regTapeIdx r
          · subst h; simp [Move.apply, hpos1]
          · simp [Function.update_of_ne h, Move.apply]
        have hwt : (fun i q => if q = c1.workPos i then c1.workTape i (c1.workPos i) else c1.workTape i q) = c1.workTape := by
          funext i q; split_ifs with h <;> [subst h; skip] <;> rfl
        exact config_ext rfl rfl hwp hwt rfl (congrArg (fun wp => _ ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp) rfl
      let c3 := step (compile M K prog) (List.replicate n true) c2
      have hsym_p : (c2.workTape (regTapeIdx r) p).val = 2 := by rw [hc2, hc1]; exact hsym2
      have hc3 : c3 = { c2 with
          state := stateEquiv M prog.length (Sum.inr (pc, 8, ms, mh))
          workPos := Function.update c2.workPos (regTapeIdx r) (p - 1)
          workTape := Function.update c2.workTape (regTapeIdx r)
            (fun q => if q = p then mkRegSym M 1 (by decide) else c2.workTape (regTapeIdx r) q)
          visited := c2.visited ∪ Finset.univ.image (fun idx =>
            (idx, Function.update c2.workPos (regTapeIdx r) (p - 1) idx)) } := by
        dsimp only [c3]; unfold step
        have hh2 : c2.halted = none := by rw [hc2, hc1]; exact hh
        have hst2 : c2.state = stateEquiv M prog.length (Sum.inr (pc, 7, ms, mh)) := by rw [hc2]
        have hpos2 : c2.workPos (regTapeIdx r) = p := by rw [hc2]; exact upd_reg_self _ _ _
        rw [hh2]
        simp only [compile, hst2, Equiv.symm_apply_apply, hprog, mkAct, clampPC_self,
          show ¬ ((7 : Fin 15).val = 0) by decide, show ¬ ((7 : Fin 15).val = 3) by decide,
          show ¬ ((7 : Fin 15).val = 4 ∨ (7 : Fin 15).val = 5) by decide,
          show ¬ ((7 : Fin 15).val = 6) by decide, show ((7 : Fin 15).val = 7) by decide,
          Nat.reduceEqDiff, ite_true, ite_false, or_true, or_false, hpos2, hsym_p, show ¬ (3 ≤ 2) by decide, Option.toList_none, List.append_nil]
        have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
            (regTapeIdx r) Move.left i).apply (c2.workPos i)) = Function.update c2.workPos (regTapeIdx r) (p - 1) := by
          funext i; by_cases h : i = regTapeIdx r
          · subst h; simp [Move.apply, hpos2]
          · simp [Function.update_of_ne h, Move.apply]
        have hwt : (fun i q => if q = c2.workPos i then
            Function.update (fun j => c2.workTape j (c2.workPos j)) (regTapeIdx r) (mkRegSym M 1 (by decide)) i
            else c2.workTape i q) =
          Function.update c2.workTape (regTapeIdx r)
            (fun q => if q = p then mkRegSym M 1 (by decide) else c2.workTape (regTapeIdx r) q) := by
          funext i q; by_cases h : i = regTapeIdx r
          · subst h; simp [hpos2]
          · simp only [Function.update_of_ne h]; split_ifs with hq <;> [subst hq; skip] <;> rfl
        exact config_ext rfl rfl hwp hwt rfl (congrArg (fun wp => _ ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp) rfl
      have htape3 : ∀ q, (c3.workTape (regTapeIdx r) q).val = regTapeVal (v - 1) q := by
        intro q
        rw [hc3]; dsimp only; rw [upd_reg_self]
        have hmain := regTapeVal_dec_step_eq v p hv hp hdvd hodd q
        rw [if_neg (by omega : v / 2 ^ (p + 1) ≠ 0)] at hmain
        by_cases hqp : q = p
        · subst hqp; simpa [mkRegSym] using hmain
        · rw [if_neg hqp, hc2, hc1]; dsimp only; rw [htape q]; simpa [hqp] using hmain
      have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh
      have hvc2 : ∀ idx, (idx, c2.workPos idx) ∈ c2.visited := step_visited_mem (by rw [hc1]; exact hh)
      have hvc3 : ∀ idx, (idx, c3.workPos idx) ∈ c3.visited := step_visited_mem (by rw [hc2, hc1]; exact hh)
      obtain ⟨k, hk⟩ := hrew c3 (p - 1) (by rw [hc3, hc2, hc1]; exact hh) (by rw [hc3])
        (by rw [hc3]; exact upd_reg_self _ _ _) (by omega) htape3 hvc3
      refine ⟨k + 3, ?_⟩
      have hiter : Nat.iterate (step (compile M K prog) (List.replicate n true)) (k + 3) cfg =
          Nat.iterate (step (compile M K prog) (List.replicate n true)) k c3 := by
        rw [Nat.add_comm k 3, iter_add]; rfl
      rw [hiter]
      refine ⟨hk.1, hk.2.1, hk.2.2.1.trans (by rw [hc3, hc2, hc1]),
        hk.2.2.2.1.trans (by rw [hc3, hc2, hc1]), ?_, ?_, ?_, ?_⟩
      · rw [hk.2.2.2.2.1, hc3, hc2, hc1]; dsimp only; rw [upd_reg_idem, upd_reg_idem, upd_reg_idem]
      · intro idx hne; rw [hk.2.2.2.2.2.1, hc3, hc2, hc1]; dsimp only; exact upd_reg_ne _ _ _ hne
      · intro q; rw [hk.2.2.2.2.2.1]; exact htape3 q
      · intro idx q hm
        rcases hk.2.2.2.2.2.2 idx q hm with hm3 | ⟨rfl, hqle⟩
        · rw [hc3] at hm3
          rcases visited_single_reg hvc2 (by omega : p - 1 ≤ Nat.log2 v + 1) hm3 with hm2 | hok
          · rw [hc2] at hm2
            rcases visited_single_reg hvc1 (by omega : p ≤ Nat.log2 v + 1) hm2 with hm1 | hok
            · rw [hc1] at hm1
              exact visited_single_reg hvis_cur (by omega : p + 1 ≤ Nat.log2 v + 1) hm1
            · exact Or.inr hok
          · exact Or.inr hok
        · exact Or.inr ⟨rfl, by omega⟩
    · have heven : (v / 2 ^ p) % 2 = 0 := by omega
      have hsym1 : (cfg.workTape (regTapeIdx r) p).val = 1 := by
        rw [htape p, if_neg (lt_irrefl p)]
        unfold regTapeVal; simp [show v ≠ 0 by omega, show p ≠ 0 by omega, show v / 2 ^ p ≠ 0 by omega, heven]
      let c1 := step (compile M K prog) (List.replicate n true) cfg
      have hc1 : c1 = { cfg with
          workPos := Function.update cfg.workPos (regTapeIdx r) (p + 1)
          workTape := Function.update cfg.workTape (regTapeIdx r)
            (fun q => if q = p then mkRegSym M 2 (by decide) else cfg.workTape (regTapeIdx r) q)
          visited := cfg.visited ∪ Finset.univ.image (fun idx =>
            (idx, Function.update cfg.workPos (regTapeIdx r) (p + 1) idx)) } := by
        dsimp only [c1]; unfold step; rw [hh]
        simp only [compile, hst, Equiv.symm_apply_apply, hprog, mkAct, clampPC_self,
          show ¬ ((3 : Fin 15).val = 0) by decide, show ((3 : Fin 15).val = 3) by decide,
          Nat.reduceEqDiff, ite_true, ite_false, or_true, or_false, hpos, hsym1, Option.toList_none, List.append_nil]
        have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
            (regTapeIdx r) Move.right i).apply (cfg.workPos i)) = Function.update cfg.workPos (regTapeIdx r) (p + 1) := by
          funext i; by_cases h : i = regTapeIdx r
          · subst h; simp [Move.apply, hpos]
          · simp [Function.update_of_ne h, Move.apply]
        have hwt : (fun i q => if q = cfg.workPos i then
            Function.update (fun j => cfg.workTape j (cfg.workPos j)) (regTapeIdx r) (mkRegSym M 2 (by decide)) i
            else cfg.workTape i q) =
          Function.update cfg.workTape (regTapeIdx r)
            (fun q => if q = p then mkRegSym M 2 (by decide) else cfg.workTape (regTapeIdx r) q) := by
          funext i q; by_cases h : i = regTapeIdx r
          · subst h; simp [hpos]
          · simp only [Function.update_of_ne h]; split_ifs with hq <;> [subst hq; skip] <;> rfl
        exact config_ext rfl rfl hwp hwt rfl (congrArg (fun wp => cfg.visited ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp) rfl
      have hdvd1 : 2 ^ (p + 1) ∣ v := by
        obtain ⟨k, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left _ (by positivity)] at heven
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero heven
        exact ⟨m, by rw [pow_succ]; ring⟩
      have htape1 : ∀ q, (c1.workTape (regTapeIdx r) q).val =
          if q < p + 1 then (if q = 0 then 5 else 2) else regTapeVal v q := by
        intro q; rw [hc1]; dsimp only; rw [upd_reg_self]
        by_cases hqp : q = p
        · subst hqp; simp [mkRegSym, show q ≠ 0 by omega]
        · rw [if_neg hqp, htape q]
          by_cases hlt : q < p
          · simp [hlt, show q < p + 1 by omega]
          · simp [hlt, show ¬ q < p + 1 by omega]
      have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh
      obtain ⟨k, hk⟩ := ih c1 (p + 1) (by omega) hdvd1 (by rw [hc1]; exact hh) (by rw [hc1]; exact hst)
        (by rw [hc1]; exact upd_reg_self _ _ _) htape1 hvc1 (by omega) (by omega)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      dsimp only at hk ⊢
      refine ⟨hk.1, hk.2.1, hk.2.2.1.trans (by rw [hc1]), hk.2.2.2.1.trans (by rw [hc1]),
        ?_, ?_, hk.2.2.2.2.2.2.1, ?_⟩
      · rw [hk.2.2.2.2.1, hc1]; dsimp only; exact upd_reg_idem _ _ _ _
      · intro idx hne; rw [hk.2.2.2.2.2.1 idx hne, hc1]; dsimp only; exact upd_reg_ne _ _ _ hne
      · intro idx q hm
        rcases hk.2.2.2.2.2.2.2 idx q hm with hm1 | ⟨rfl, hqle⟩
        · rw [hc1] at hm1
          exact visited_single_reg hvis_cur (by omega : p + 1 ≤ Nat.log2 v + 1) hm1
        · exact Or.inr ⟨rfl, hqle⟩


private lemma step_visited_cases {M : Machine} {x : List Bool} {c : Config M}
    (hh : c.halted = none) {idx : Fin M.workTapes} {p : ℕ}
    (hm : (idx, p) ∈ (step M x c).visited) :
    (idx, p) ∈ c.visited ∨ p = (step M x c).workPos idx := by
  simp only [step, hh, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm ⊢
  rcases hm with hm | ⟨i, hi⟩
  · exact Or.inl hm
  · have h1 : i = idx := congrArg Prod.fst hi
    subst h1
    exact Or.inr (congrArg Prod.snd hi).symm

set_option maxHeartbeats 800000 in
private lemma sim_mReset {M : Machine} {K : ℕ} {prog : List (Instr K)} {n : ℕ}
    {next : ℕ} (hnext : next ≤ prog.length)
    {s : RegState M K} {cfg : Config (compile M K prog)}
    (hnh : s.halted = false)
    (hprog : prog[s.pc]? = some (.mReset next))
    (hinv : SimInv M K prog s cfg)
    (hvis_cur : ∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited) :
    ∃ k, let cfg' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k cfg
      SimInv M K prog (regStep M K prog n s) cfg' ∧
      (∀ idx, (idx, cfg'.workPos idx) ∈ cfg'.visited) := by
  have hpc_lt : s.pc < prog.length := by
    by_contra hge
    have : prog[s.pc]? = none := List.getElem?_eq_none (by omega)
    rw [this] at hprog; cases hprog
  have hpc_val : (clampPC prog.length s.pc).val = s.pc := Nat.min_eq_left (by omega)
  have hprog_pc : prog[(clampPC prog.length s.pc).val]? = some (.mReset next) := by
    rw [hpc_val]; exact hprog
  choose L hLmax hPosL hEnc using hinv.m_tape
  -- Phase 1: sweep right until every mTapeIdx i reaches L i + 1, then step left to L i in phase 14
  have hphase1 : ∀ (rem : ℕ) (c : Config (compile M K prog)),
      c.halted = none →
      (∃ ms mh, c.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 0, ms, mh))) →
      c.output = s.output →
      c.inputPos = s.inputPos →
      (∀ r : Fin K, c.workPos (regTapeIdx r) = 0) →
      (∀ (r : Fin K) (p : ℕ), (c.workTape (regTapeIdx r) p).val = regTapeVal (s.regs r) p) →
      (∀ (r : Fin K) (p : ℕ), (regTapeIdx r, p) ∈ c.visited → p ≤ Nat.log2 (s.maxReg r) + 1) →
      (∀ i : Fin M.workTapes, c.workPos (mTapeIdx i) ≤ L i + 1) →
      (∀ i : Fin M.workTapes, mTapeEnc M (s.mTape i) (L i) (c.workTape (mTapeIdx i))) →
      (∀ (i : Fin M.workTapes) (p : ℕ), (mTapeIdx i, p) ∈ c.visited → p ≤ s.mMaxPos i + 1) →
      (∀ idx, (idx, c.workPos idx) ∈ c.visited) →
      (∑ i : Fin M.workTapes, (L i + 1 - c.workPos (mTapeIdx i))) ≤ rem →
      ∃ k, let c' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k c
        c'.halted = none ∧
        c'.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 14, M.startState, none)) ∧
        c'.output = s.output ∧
        c'.inputPos = s.inputPos ∧
        (∀ r : Fin K, c'.workPos (regTapeIdx r) = 0) ∧
        (∀ (r : Fin K) (p : ℕ), (c'.workTape (regTapeIdx r) p).val = regTapeVal (s.regs r) p) ∧
        (∀ (r : Fin K) (p : ℕ), (regTapeIdx r, p) ∈ c'.visited → p ≤ Nat.log2 (s.maxReg r) + 1) ∧
        (∀ i : Fin M.workTapes, c'.workPos (mTapeIdx i) = L i) ∧
        (∀ i : Fin M.workTapes, mTapeEnc M (s.mTape i) (L i) (c'.workTape (mTapeIdx i))) ∧
        (∀ (i : Fin M.workTapes) (p : ℕ), (mTapeIdx i, p) ∈ c'.visited → p ≤ s.mMaxPos i + 1) ∧
        (∀ idx, (idx, c'.workPos idx) ∈ c'.visited) := by
    intro rem
    induction rem with
    | zero =>
      intro c chc ⟨ms, mh, hst⟩ hout hinp hrpos hrtape hrvis hmpos hmenc hmvis hvc hsum
      have hsum0 : (∑ i : Fin M.workTapes, (L i + 1 - c.workPos (mTapeIdx i))) = 0 := Nat.le_zero.mp hsum
      have hall_eq : ∀ i : Fin M.workTapes, c.workPos (mTapeIdx i) = L i + 1 := by
        intro i
        have h0 : L i + 1 - c.workPos (mTapeIdx i) = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
        have hle := hmpos i
        omega
      have hall_zero : ∀ i : Fin M.workTapes, (c.workTape (mTapeIdx i) (c.workPos (mTapeIdx i))).val = 0 := by
        intro i; rw [hall_eq i]; exact ((hmenc i).2.2 (L i + 1) (by omega)).1
      refine ⟨1, ?_⟩
      simp only [Function.iterate_one]
      let c1 := step (compile M K prog) (List.replicate n true) c
      have hst1 : c1.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 14, M.startState, none)) := by
        simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hall_zero, clampPC_self]
      have hh1 : c1.halted = none := by
        simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hall_zero]
      have hout1 : c1.output = s.output := by
        simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hall_zero, hout]
      have hinp1 : c1.inputPos = s.inputPos := by
        simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hall_zero, Move.apply, hinp]
      have hrpos1 : ∀ r : Fin K, c1.workPos (regTapeIdx r) = 0 := by
        intro r; have hrlt : (regTapeIdx (W := M.workTapes) r).val < K := r.isLt; simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hall_zero, hrlt, Move.apply, hrpos r]
      have hwt_eq : c1.workTape = c.workTape := by
        funext idx p
        simp only [c1, step, chc, compile, hst, Equiv.symm_apply_apply, hprog_pc, mkAct,
          Fin.val_zero, ↓reduceIte, if_pos hall_zero]
        by_cases h : p = c.workPos idx
        · subst h; simp
        · simp [h]
      have hmpos1 : ∀ i : Fin M.workTapes, c1.workPos (mTapeIdx i) = L i := by
        intro i
        have hnot : ¬ (mTapeIdx (K := K) i).val < K := by simp [mTapeIdx]
        simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hall_zero, hnot, Move.apply, hall_eq i]
      have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem chc
      have hrvis1 : ∀ (r : Fin K) (p : ℕ), (regTapeIdx r, p) ∈ c1.visited → p ≤ Nat.log2 (s.maxReg r) + 1 := by
        intro r p hm
        rcases step_visited_cases chc hm with hm | rfl
        · exact hrvis r p hm
        · change c1.workPos (regTapeIdx r) ≤ _; rw [hrpos1 r]; omega
      have hmvis1 : ∀ (i : Fin M.workTapes) (p : ℕ), (mTapeIdx i, p) ∈ c1.visited → p ≤ s.mMaxPos i + 1 := by
        intro i p hm
        rcases step_visited_cases chc hm with hm | rfl
        · exact hmvis i p hm
        · change c1.workPos (mTapeIdx i) ≤ _; rw [hmpos1 i]; have := hLmax i; omega
      exact ⟨hh1, hst1, hout1, hinp1, hrpos1, fun r p => by rw [hwt_eq]; exact hrtape r p,
        hrvis1, hmpos1, fun i => by rw [hwt_eq]; exact hmenc i, hmvis1, hvc1⟩
    | succ rem ih =>
      intro c chc ⟨ms, mh, hst⟩ hout hinp hrpos hrtape hrvis hmpos hmenc hmvis hvc hsum
      by_cases hsum0 : (∑ i : Fin M.workTapes, (L i + 1 - c.workPos (mTapeIdx i))) ≤ rem
      · exact ih c chc ⟨ms, mh, hst⟩ hout hinp hrpos hrtape hrvis hmpos hmenc hmvis hvc hsum0
      · have hex_nz : ∃ i : Fin M.workTapes, c.workPos (mTapeIdx i) < L i + 1 := by
          by_contra hall
          push_neg at hall
          have h0 : (∑ i : Fin M.workTapes, (L i + 1 - c.workPos (mTapeIdx i))) = 0 :=
            Finset.sum_eq_zero fun i _ => by have := hall i; omega
          omega
        have hnot_all : ¬ ∀ i : Fin M.workTapes, (c.workTape (mTapeIdx i) (c.workPos (mTapeIdx i))).val = 0 := by
          intro hall
          obtain ⟨i, hi⟩ := hex_nz
          have h0 := (mTapeEnc_eq_zero_iff (hmenc i) (c.workPos (mTapeIdx i))).mp (hall i)
          omega
        let c1 := step (compile M K prog) (List.replicate n true) c
        have hh1 : c1.halted = none := by
          simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hnot_all]
        have hst1 : c1.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 0, M.startState, none)) := by
          simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hnot_all, clampPC_self]
        have hout1 : c1.output = s.output := by
          simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hnot_all, hout]
        have hinp1 : c1.inputPos = s.inputPos := by
          simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hnot_all, Move.apply, hinp]
        have hrpos1 : ∀ r : Fin K, c1.workPos (regTapeIdx r) = 0 := by
          intro r; have hrlt : (regTapeIdx (W := M.workTapes) r).val < K := r.isLt; simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hnot_all, hrlt, Move.apply, hrpos r]
        have hwt_eq : c1.workTape = c.workTape := by
          funext idx p
          simp only [c1, step, chc, compile, hst, Equiv.symm_apply_apply, hprog_pc, mkAct,
            Fin.val_zero, ↓reduceIte, if_neg hnot_all]
          by_cases h : p = c.workPos idx
          · subst h; simp
          · simp [h]
        have hmpos1_eq : ∀ i : Fin M.workTapes,
            c1.workPos (mTapeIdx i) = if c.workPos (mTapeIdx i) ≤ L i then c.workPos (mTapeIdx i) + 1 else c.workPos (mTapeIdx i) := by
          intro i
          have hnot : ¬ (mTapeIdx (K := K) i).val < K := by simp [mTapeIdx]
          have hiff : (c.workTape (mTapeIdx i) (c.workPos (mTapeIdx i))).val ≠ 0 ↔ c.workPos (mTapeIdx i) ≤ L i := by
            rw [ne_eq, mTapeEnc_eq_zero_iff (hmenc i)]; omega
          by_cases hle : c.workPos (mTapeIdx i) ≤ L i
          · have hnz : (c.workTape (mTapeIdx i) (c.workPos (mTapeIdx i))).val ≠ 0 := hiff.mpr hle
            simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hnot_all, hnot, hnz, hle, Move.apply]
          · have hz : (c.workTape (mTapeIdx i) (c.workPos (mTapeIdx i))).val = 0 := by
              by_contra hnz; exact hle (hiff.mp hnz)
            simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hnot_all, hnot, hz, hle, Move.apply]
        have hmpos1 : ∀ i : Fin M.workTapes, c1.workPos (mTapeIdx i) ≤ L i + 1 := by
          intro i; rw [hmpos1_eq i]; split_ifs <;> have := hmpos i <;> omega
        have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem chc
        have hrvis1 : ∀ (r : Fin K) (p : ℕ), (regTapeIdx r, p) ∈ c1.visited → p ≤ Nat.log2 (s.maxReg r) + 1 := by
          intro r p hm
          rcases step_visited_cases chc hm with hm | rfl
          · exact hrvis r p hm
          · change c1.workPos (regTapeIdx r) ≤ _; rw [hrpos1 r]; omega
        have hmvis1 : ∀ (i : Fin M.workTapes) (p : ℕ), (mTapeIdx i, p) ∈ c1.visited → p ≤ s.mMaxPos i + 1 := by
          intro i p hm
          rcases step_visited_cases chc hm with hm | rfl
          · exact hmvis i p hm
          · change c1.workPos (mTapeIdx i) ≤ _; have := hmpos1 i; have := hLmax i; omega
        have hsum_le : (∑ i : Fin M.workTapes, (L i + 1 - c1.workPos (mTapeIdx i))) ≤ rem := by
          have hlt : (∑ i : Fin M.workTapes, (L i + 1 - c1.workPos (mTapeIdx i))) <
              (∑ i : Fin M.workTapes, (L i + 1 - c.workPos (mTapeIdx i))) := by
            apply Finset.sum_lt_sum
            · intro i _; rw [hmpos1_eq i]; split_ifs <;> omega
            · obtain ⟨i0, hi0⟩ := hex_nz
              refine ⟨i0, Finset.mem_univ i0, ?_⟩
              rw [hmpos1_eq i0, if_pos (by omega)]; omega
          omega
        obtain ⟨k, hk⟩ := ih c1 hh1 ⟨M.startState, none, hst1⟩ hout1 hinp1 hrpos1
          (fun r p => by rw [hwt_eq]; exact hrtape r p) hrvis1 hmpos1
          (fun i => by rw [hwt_eq]; exact hmenc i) hmvis1 hvc1 hsum_le
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  -- Phase 2: sweep left in phase 14 clearing cells > pos i until all pos i = 0
  have hphase2 : ∀ (rem : ℕ) (c : Config (compile M K prog)),
      c.halted = none →
      c.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 14, M.startState, none)) →
      c.output = s.output →
      c.inputPos = s.inputPos →
      (∀ r : Fin K, c.workPos (regTapeIdx r) = 0) →
      (∀ (r : Fin K) (p : ℕ), (c.workTape (regTapeIdx r) p).val = regTapeVal (s.regs r) p) →
      (∀ (r : Fin K) (p : ℕ), (regTapeIdx r, p) ∈ c.visited → p ≤ Nat.log2 (s.maxReg r) + 1) →
      (∀ i : Fin M.workTapes, c.workPos (mTapeIdx i) ≤ L i) →
      (∀ i : Fin M.workTapes,
        M.symbolCount < (c.workTape (mTapeIdx i) 0).val ∧
        (∀ p, 0 < p → p ≤ c.workPos (mTapeIdx i) → (c.workTape (mTapeIdx i) p).val ≤ M.symbolCount) ∧
        (∀ p, c.workPos (mTapeIdx i) < p → (c.workTape (mTapeIdx i) p).val = 0)) →
      (∀ (i : Fin M.workTapes) (p : ℕ), (mTapeIdx i, p) ∈ c.visited → p ≤ s.mMaxPos i + 1) →
      (∀ idx, (idx, c.workPos idx) ∈ c.visited) →
      (∑ i : Fin M.workTapes, c.workPos (mTapeIdx i)) ≤ rem →
      ∃ k, let c' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k c
        SimInv M K prog (regStep M K prog n s) c' ∧
        (∀ idx, (idx, c'.workPos idx) ∈ c'.visited) := by
    intro rem
    induction rem with
    | zero =>
      intro c chc hst hout hinp hrpos hrtape hrvis hmpos hmtape hmvis hvc hsum
      have hsum0 : (∑ i : Fin M.workTapes, c.workPos (mTapeIdx i)) = 0 := Nat.le_zero.mp hsum
      have hall0 : ∀ i : Fin M.workTapes, c.workPos (mTapeIdx i) = 0 :=
        fun i => (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
      have hall_gt : ∀ i : Fin M.workTapes, M.symbolCount < (c.workTape (mTapeIdx i) (c.workPos (mTapeIdx i))).val := by
        intro i; rw [hall0 i]; exact (hmtape i).1
      refine ⟨1, ?_⟩
      simp only [Function.iterate_one]
      let c1 := step (compile M K prog) (List.replicate n true) c
      have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem chc
      have hreg_eq : regStep M K prog n s =
          { s with
            pc := next
            mState := M.startState
            mPos := fun _ => 0
            mTape := fun _ _ => M.blankSymbol
            mHalted := none } := by
        simp [regStep, hnh, hprog]
      have hne14 : ¬ ((14 : Fin 15).val = 0) := by decide
      have hrpos1 : ∀ r : Fin K, c1.workPos (regTapeIdx r) = 0 := by
        intro r; simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hall_gt, Move.apply, hrpos r]
      have hmpos1 : ∀ i : Fin M.workTapes, c1.workPos (mTapeIdx i) = 0 := by
        intro i; simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hall_gt, Move.apply, hall0 i]
      refine ⟨?_, hvc1⟩
      rw [hreg_eq]
      refine ⟨?_, ?_, ?_, hnext, ?_, hrpos1, ?_, ?_, hmpos1, ?_, ?_, fun _ => Nat.zero_le _, hinv.reg_le_max⟩
      · simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hall_gt, hnh]
      · simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hall_gt, hout]
      · simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hall_gt, Move.apply, hinp]
      · intro _; simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hall_gt]
      · intro r p
        have hrlt : (regTapeIdx (W := M.workTapes) r).val < K := r.isLt
        by_cases hp : p = c.workPos (regTapeIdx r)
        · subst hp; simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hall_gt, hrlt, hrtape r]
        · simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hall_gt, hp, hrtape r]
      · intro r p hm
        rcases step_visited_cases chc hm with hm | rfl
        · exact hrvis r p hm
        · change c1.workPos (regTapeIdx r) ≤ _; rw [hrpos1 r]; omega
      · intro i
        refine ⟨0, Nat.zero_le _, Nat.zero_le _, ?_, ?_, ?_⟩
        · have hnot : ¬ (mTapeIdx (K := K) i).val < K := by simp [mTapeIdx]
          simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hall_gt, hnot, hall0 i]
        · intro p hp1 hp2; omega
        · intro p hp
          have hne0 : p ≠ 0 := by omega
          refine ⟨?_, rfl⟩
          have hne_pos : p ≠ c.workPos (mTapeIdx i) := by rw [hall0 i]; exact hne0
          simp only [c1, step, chc, compile, hst, Equiv.symm_apply_apply, hprog_pc, mkAct,
            hne14, ↓reduceIte, hall_gt, if_neg hne_pos]
          exact (hmtape i).2.2 p (by rw [hall0 i]; omega)
      · intro i p hm
        rcases step_visited_cases chc hm with hm | rfl
        · exact hmvis i p hm
        · change c1.workPos (mTapeIdx i) ≤ _; rw [hmpos1 i]; omega
    | succ rem ih =>
      intro c chc hst hout hinp hrpos hrtape hrvis hmpos hmtape hmvis hvc hsum
      by_cases hsum_le : (∑ i : Fin M.workTapes, c.workPos (mTapeIdx i)) ≤ rem
      · exact ih c chc hst hout hinp hrpos hrtape hrvis hmpos hmtape hmvis hvc hsum_le
      · have hex_pos : ∃ i : Fin M.workTapes, 0 < c.workPos (mTapeIdx i) := by
          by_contra hall
          push_neg at hall
          have h0 : (∑ i : Fin M.workTapes, c.workPos (mTapeIdx i)) = 0 :=
            Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hall i)
          omega
        have hnot_all : ¬ ∀ i : Fin M.workTapes, M.symbolCount < (c.workTape (mTapeIdx i) (c.workPos (mTapeIdx i))).val := by
          intro hall
          obtain ⟨i, hi⟩ := hex_pos
          have h1 := (hmtape i).2.1 (c.workPos (mTapeIdx i)) hi le_rfl
          have h2 := hall i
          omega
        have hne14 : ¬ ((14 : Fin 15).val = 0) := by decide
        let c1 := step (compile M K prog) (List.replicate n true) c
        have hh1 : c1.halted = none := by
          simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hnot_all]
        have hst1 : c1.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 14, M.startState, none)) := by
          simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hnot_all, clampPC_self]
        have hout1 : c1.output = s.output := by
          simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hnot_all, hout]
        have hinp1 : c1.inputPos = s.inputPos := by
          simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hnot_all, Move.apply, hinp]
        have hrpos1 : ∀ r : Fin K, c1.workPos (regTapeIdx r) = 0 := by
          intro r; have hrlt : (regTapeIdx (W := M.workTapes) r).val < K := r.isLt
          simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hnot_all, hrlt, Move.apply, hrpos r]
        have hrtape1 : ∀ (r : Fin K) (p : ℕ), (c1.workTape (regTapeIdx r) p).val = regTapeVal (s.regs r) p := by
          intro r p
          have hrlt : (regTapeIdx (W := M.workTapes) r).val < K := r.isLt
          by_cases hp : p = c.workPos (regTapeIdx r)
          · subst hp; simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hnot_all, hrlt, hrtape r]
          · simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hnot_all, hp, hrtape r]
        have hgt_iff : ∀ i : Fin M.workTapes,
            M.symbolCount < (c.workTape (mTapeIdx i) (c.workPos (mTapeIdx i))).val ↔ c.workPos (mTapeIdx i) = 0 := by
          intro i
          constructor
          · intro hgt
            by_contra hne0
            have := (hmtape i).2.1 (c.workPos (mTapeIdx i)) (by omega) le_rfl
            omega
          · intro h0; rw [h0]; exact (hmtape i).1
        have hmpos1_eq : ∀ i : Fin M.workTapes, c1.workPos (mTapeIdx i) = c.workPos (mTapeIdx i) - 1 := by
          intro i
          have hnot : ¬ (mTapeIdx (K := K) i).val < K := by simp [mTapeIdx]
          by_cases h0 : c.workPos (mTapeIdx i) = 0
          · have hgt := (hgt_iff i).mpr h0
            simp only [c1, step, chc, compile, hst, Equiv.symm_apply_apply, hprog_pc, mkAct,
              hne14, ↓reduceIte, if_neg hnot_all, if_neg hnot, if_pos hgt, Move.apply]
            rw [h0]
          · have hngt : ¬ M.symbolCount < (c.workTape (mTapeIdx i) (c.workPos (mTapeIdx i))).val :=
              fun h => h0 ((hgt_iff i).mp h)
            simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hnot_all, hnot, hngt, Move.apply]
        have hmpos1 : ∀ i : Fin M.workTapes, c1.workPos (mTapeIdx i) ≤ L i := by
          intro i; rw [hmpos1_eq i]; have := hmpos i; omega
        have hmtape1 : ∀ i : Fin M.workTapes,
            M.symbolCount < (c1.workTape (mTapeIdx i) 0).val ∧
            (∀ p, 0 < p → p ≤ c1.workPos (mTapeIdx i) → (c1.workTape (mTapeIdx i) p).val ≤ M.symbolCount) ∧
            (∀ p, c1.workPos (mTapeIdx i) < p → (c1.workTape (mTapeIdx i) p).val = 0) := by
          intro i
          have hnot : ¬ (mTapeIdx (K := K) i).val < K := by simp [mTapeIdx]
          refine ⟨?_, ?_, ?_⟩
          · by_cases h0 : 0 = c.workPos (mTapeIdx i)
            · have hgt := (hgt_iff i).mpr h0.symm
              simp only [c1, step, chc, compile, hst, Equiv.symm_apply_apply, hprog_pc, mkAct,
                hne14, ↓reduceIte, if_neg hnot_all, if_pos h0, if_neg hnot, if_pos hgt, mkMSym0]
              omega
            · simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hnot_all, h0]; exact (hmtape i).1
          · intro p hp1 hp2
            rw [hmpos1_eq i] at hp2
            have hne : p ≠ c.workPos (mTapeIdx i) := by omega
            simp only [c1, step, chc, compile, hst, Equiv.symm_apply_apply, hprog_pc, mkAct,
              hne14, ↓reduceIte, hnot_all, if_neg hne]
            exact (hmtape i).2.1 p hp1 (by omega)
          · intro p hp
            rw [hmpos1_eq i] at hp
            by_cases heq : p = c.workPos (mTapeIdx i)
            · have hne0 : c.workPos (mTapeIdx i) ≠ 0 := by omega
              have hngt : ¬ M.symbolCount < (c.workTape (mTapeIdx i) (c.workPos (mTapeIdx i))).val :=
                fun h => hne0 ((hgt_iff i).mp h)
              simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hnot_all, hnot, heq, hngt]
            · simp [c1, step, chc, compile, hst, hprog_pc, mkAct, hne14, hnot_all, heq]
              exact (hmtape i).2.2 p (by omega)
        have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem chc
        have hrvis1 : ∀ (r : Fin K) (p : ℕ), (regTapeIdx r, p) ∈ c1.visited → p ≤ Nat.log2 (s.maxReg r) + 1 := by
          intro r p hm
          rcases step_visited_cases chc hm with hm | rfl
          · exact hrvis r p hm
          · change c1.workPos (regTapeIdx r) ≤ _; rw [hrpos1 r]; omega
        have hmvis1 : ∀ (i : Fin M.workTapes) (p : ℕ), (mTapeIdx i, p) ∈ c1.visited → p ≤ s.mMaxPos i + 1 := by
          intro i p hm
          rcases step_visited_cases chc hm with hm | rfl
          · exact hmvis i p hm
          · change c1.workPos (mTapeIdx i) ≤ _; have := hmpos1 i; have := hLmax i; omega
        have hsum1 : (∑ i : Fin M.workTapes, c1.workPos (mTapeIdx i)) ≤ rem := by
          have hlt : (∑ i : Fin M.workTapes, c1.workPos (mTapeIdx i)) <
              (∑ i : Fin M.workTapes, c.workPos (mTapeIdx i)) := by
            apply Finset.sum_lt_sum
            · intro i _; rw [hmpos1_eq i]; omega
            · obtain ⟨i0, hi0⟩ := hex_pos
              refine ⟨i0, Finset.mem_univ i0, ?_⟩
              rw [hmpos1_eq i0]; omega
          omega
        obtain ⟨k, hk⟩ := ih c1 hh1 hst1 hout1 hinp1 hrpos1 hrtape1 hrvis1 hmpos1 hmtape1 hmvis1 hvc1 hsum1
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  -- Combine Phase 1 and Phase 2
  have hh0 : cfg.halted = none := by rw [hinv.halted_eq, hnh]; rfl
  obtain ⟨k1, hk1⟩ := hphase1 (∑ i : Fin M.workTapes, (L i + 1 - cfg.workPos (mTapeIdx i))) cfg
    hh0 ⟨s.mState, s.mHalted, hinv.state_eq hnh⟩ hinv.output_eq hinv.inputPos_eq
    hinv.reg_pos hinv.reg_tape hinv.reg_vis
    (fun i => by rw [hinv.m_pos i]; exact hPosL i) hEnc hinv.m_vis hvis_cur le_rfl
  let cfg1 := Nat.iterate (step (compile M K prog) (List.replicate n true)) k1 cfg
  have hmtape1 : ∀ i : Fin M.workTapes,
      M.symbolCount < (cfg1.workTape (mTapeIdx i) 0).val ∧
      (∀ p, 0 < p → p ≤ cfg1.workPos (mTapeIdx i) → (cfg1.workTape (mTapeIdx i) p).val ≤ M.symbolCount) ∧
      (∀ p, cfg1.workPos (mTapeIdx i) < p → (cfg1.workTape (mTapeIdx i) p).val = 0) := by
    intro i
    have he := hk1.2.2.2.2.2.2.2.2.1 i
    have hp := hk1.2.2.2.2.2.2.2.1 i
    refine ⟨(mTapeEnc_gt_iff he 0).mpr rfl, ?_, ?_⟩
    · intro p hp1 hp2
      rw [hp] at hp2
      rw [he.2.1 p hp1 hp2]; simp [mkMSymPos]; omega
    · intro p hp2
      rw [hp] at hp2
      exact (he.2.2 p hp2).1
  obtain ⟨k2, hk2⟩ := hphase2 (∑ i : Fin M.workTapes, cfg1.workPos (mTapeIdx i)) cfg1
    hk1.1 hk1.2.1 hk1.2.2.1 hk1.2.2.2.1 hk1.2.2.2.2.1 hk1.2.2.2.2.2.1 hk1.2.2.2.2.2.2.1
    (fun i => by rw [hk1.2.2.2.2.2.2.2.1 i]) hmtape1 hk1.2.2.2.2.2.2.2.2.2.1 hk1.2.2.2.2.2.2.2.2.2.2 le_rfl
  refine ⟨k1 + k2, ?_⟩
  rw [iter_add]
  exact hk2


private lemma regTapeVal_add_one_of_even {v : ℕ} (he : v % 2 = 0) (p : ℕ) :
    (if p = 0 then 5 else regTapeVal v p) = regTapeVal (v + 1) p := by
  by_cases hp : p = 0
  · subst hp
    have h1 : (v + 1) % 2 ≠ 0 := by omega
    simp [regTapeVal, h1]
  · have hdiv : (v + 1) / 2 ^ p = v / 2 ^ p := by
      have h2dvd : 2 ∣ 2 ^ p := dvd_pow_self 2 hp
      obtain ⟨k, hk⟩ := h2dvd
      rw [hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    by_cases hv : v = 0
    · subst hv
      have hpow : 2 ≤ 2 ^ p := Nat.le_self_pow hp 2
      have h0 : 1 / 2 ^ p = 0 := Nat.div_eq_of_lt (by omega)
      simp [hp, regTapeVal, h0]
    · simp [hp, regTapeVal, hv, hdiv]

private lemma regTapeVal_sub_one_of_odd {v : ℕ} (ho : v % 2 = 1) (p : ℕ) :
    (if p = 0 then (if v = 1 then 3 else 4) else regTapeVal v p) = regTapeVal (v - 1) p := by
  by_cases hp : p = 0
  · subst hp
    by_cases hv1 : v = 1
    · subst hv1; simp [regTapeVal]
    · have hne : v - 1 ≠ 0 := by omega
      have hev : (v - 1) % 2 = 0 := by omega
      simp [hv1, regTapeVal, hne, hev]
  · by_cases hv1 : v = 1
    · subst hv1
      have hpow : 2 ≤ 2 ^ p := Nat.le_self_pow hp 2
      have h0 : 1 / 2 ^ p = 0 := Nat.div_eq_of_lt (by omega)
      simp [hp, regTapeVal, h0]
    · have hne0 : v ≠ 0 := by omega
      have hne1 : v - 1 ≠ 0 := by omega
      have hdiv : (v - 1) / 2 ^ p = v / 2 ^ p := by
        have h2dvd : 2 ∣ 2 ^ p := dvd_pow_self 2 hp
        obtain ⟨k, hk⟩ := h2dvd
        rw [hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1; omega
      simp [hp, regTapeVal, hne0, hne1, hdiv]

private lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le ha) h)

private lemma iter_visited_mem {M : Machine} {x : List Bool} {cfg : Config M}
    (hvc : ∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited) (k : ℕ) :
    ∀ idx, (idx, (Nat.iterate (step M x) k cfg).workPos idx) ∈ (Nat.iterate (step M x) k cfg).visited := by
  induction k generalizing cfg with
  | zero => exact hvc
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases hh : cfg.halted with
    | some b =>
      have : step M x cfg = cfg := step_of_halted hh
      rw [this]; exact ih hvc
    | none =>
      exact ih (step_visited_mem hh)

set_option maxHeartbeats 800000 in
private lemma sim_inc {M : Machine} {K : ℕ} {prog : List (Instr K)} {n : ℕ}
    {r : Fin K} {next : ℕ} (hnext : next ≤ prog.length)
    {s : RegState M K} {cfg : Config (compile M K prog)}
    (hnh : s.halted = false)
    (hprog : prog[s.pc]? = some (.inc r next))
    (hinv : SimInv M K prog s cfg)
    (hvis_cur : ∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited) :
    ∃ k, let cfg' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k cfg
      SimInv M K prog (regStep M K prog n s) cfg' ∧
      (∀ idx, (idx, cfg'.workPos idx) ∈ cfg'.visited) := by
  have hpc_val : (clampPC prog.length s.pc).val = s.pc := Nat.min_eq_left hinv.pc_le
  have hprog_pc : prog[(clampPC prog.length s.pc).val]? = some (.inc r next) := by
    rw [hpc_val]; exact hprog
  have hh0 : cfg.halted = none := by rw [hinv.halted_eq, hnh]; rfl
  have hst0 := hinv.state_eq hnh
  have hreg_eq : regStep M K prog n s =
      { s with
        pc := next
        regs := Function.update s.regs r (s.regs r + 1)
        maxReg := Function.update s.maxReg r (max (s.maxReg r) (s.regs r + 1)) } := by
    simp [regStep, hnh, hprog]
  have hpos_r : cfg.workPos (regTapeIdx r) = 0 := hinv.reg_pos r
  have hsym0 : (cfg.workTape (regTapeIdx r) (cfg.workPos (regTapeIdx r))).val = regTapeVal (s.regs r) 0 := by
    rw [hpos_r]; exact hinv.reg_tape r 0
  have hreg_le_max' : ∀ r' : Fin K, Function.update s.regs r (s.regs r + 1) r' ≤
      Function.update s.maxReg r (max (s.maxReg r) (s.regs r + 1)) r' := by
    intro r'
    by_cases hr' : r' = r
    · subst hr'; simp [le_max_right]
    · simp [Function.update_of_ne hr', hinv.reg_le_max r']
  by_cases hev : s.regs r % 2 = 0
  · have h34 : (cfg.workTape (regTapeIdx r) (cfg.workPos (regTapeIdx r))).val = 3 ∨
        (cfg.workTape (regTapeIdx r) (cfg.workPos (regTapeIdx r))).val = 4 := by
      rw [hsym0]; unfold regTapeVal; split_ifs <;> omega
    refine ⟨1, ?_⟩
    simp only [Function.iterate_one]
    let c1 := step (compile M K prog) (List.replicate n true) cfg
    have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh0
    have hwp1 : c1.workPos = cfg.workPos := by
      funext idx; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, h34, Move.apply]
    refine ⟨?_, hvc1⟩
    rw [hreg_eq]
    refine ⟨?_, ?_, ?_, hnext, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hreg_le_max'⟩ <;> try dsimp only
    · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, h34, hnh]
    · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, h34, hinv.output_eq]
    · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, h34, Move.apply, hinv.inputPos_eq]
    · intro _; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, h34]
    · intro r'; rw [hwp1]; exact hinv.reg_pos r'
    · intro r' p
      by_cases hr' : r' = r
      · subst hr'; rw [Function.update_self]
        by_cases hp : p = 0
        · subst hp
          have h1 : (s.regs r' + 1) % 2 ≠ 0 := by omega
          have h34_0 : (cfg.workTape (regTapeIdx r') 0).val = 3 ∨ (cfg.workTape (regTapeIdx r') 0).val = 4 := by
            rwa [← hpos_r]
          simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, h34_0, mkRegSym, regTapeVal, h1]
        · have hne : p ≠ cfg.workPos (regTapeIdx r') := by rw [hpos_r]; exact hp
          have hval := hinv.reg_tape r' p
          have heq := regTapeVal_add_one_of_even hev p
          simp only [if_neg hp] at heq
          simp only [c1, step, hh0, compile, hst0, Equiv.symm_apply_apply, hprog_pc, mkAct,
            Fin.val_zero, ↓reduceIte, h34, if_neg hne]
          exact hval.trans heq
      · rw [Function.update_of_ne hr']
        have hidx_ne : regTapeIdx (W := M.workTapes) r' ≠ regTapeIdx r := fun h => hr' (regTapeIdx_inj h)
        by_cases hp : p = cfg.workPos (regTapeIdx r')
        · subst hp
          simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, h34, Function.update_of_ne hidx_ne, hinv.reg_tape r']
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, h34, hp, hinv.reg_tape r']
    · intro r' p hm
      rcases step_visited_cases hh0 hm with hm | rfl
      · have hle := hinv.reg_vis r' p hm
        by_cases hr' : r' = r
        · subst hr'; rw [Function.update_self]
          have : Nat.log2 (s.maxReg r') ≤ Nat.log2 (max (s.maxReg r') (s.regs r' + 1)) :=
            log2_mono (le_max_left _ _)
          omega
        · rw [Function.update_of_ne hr']; exact hle
      · change c1.workPos (regTapeIdx r') ≤ _; rw [hwp1, hinv.reg_pos r']; omega
    · intro i; rw [hwp1]; exact hinv.m_pos i
    · intro i
      obtain ⟨L, hL1, hL2, hEnc⟩ := hinv.m_tape i
      refine ⟨L, hL1, hL2, ?_⟩
      have hwt_i : c1.workTape (mTapeIdx i) = cfg.workTape (mTapeIdx i) := by
        funext p
        have hne : mTapeIdx (K := K) i ≠ regTapeIdx r := (regTapeIdx_ne_mTapeIdx r i).symm
        by_cases hp : p = cfg.workPos (mTapeIdx i)
        · subst hp; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, h34, Function.update_of_ne hne]
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, h34, hp]
      rw [hwt_i]; exact hEnc
    · intro i p hm
      rcases step_visited_cases hh0 hm with hm | rfl
      · exact hinv.m_vis i p hm
      · change c1.workPos (mTapeIdx i) ≤ _; rw [hwp1, hinv.m_pos i]; have := hinv.m_pos_le i; omega
  · have hodd : s.regs r % 2 = 1 := by omega
    have hnot34 : ¬ ((cfg.workTape (regTapeIdx r) (cfg.workPos (regTapeIdx r))).val = 3 ∨
        (cfg.workTape (regTapeIdx r) (cfg.workPos (regTapeIdx r))).val = 4) := by
      rw [hsym0]; unfold regTapeVal; split_ifs <;> omega
    have hnot34_0 : ¬ ((cfg.workTape (regTapeIdx r) 0).val = 3 ∨ (cfg.workTape (regTapeIdx r) 0).val = 4) := by
      rwa [← hpos_r]
    let c1 := step (compile M K prog) (List.replicate n true) cfg
    have hh1 : c1.halted = none := by
      simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hnot34]
    have hst1 : c1.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 1, s.mState, s.mHalted)) := by
      simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hnot34, clampPC_self]
    have hout1 : c1.output = s.output := by
      simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hnot34, hinv.output_eq]
    have hinp1 : c1.inputPos = s.inputPos := by
      simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hnot34, Move.apply, hinv.inputPos_eq]
    have hpos1 : c1.workPos = Function.update cfg.workPos (regTapeIdx r) 1 := by
      funext idx
      by_cases hidx : idx = regTapeIdx r
      · subst hidx; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hnot34_0, Move.apply]
      · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hnot34, Function.update_of_ne hidx, Move.apply]
    have hwt1_ne : ∀ idx, idx ≠ regTapeIdx r → c1.workTape idx = cfg.workTape idx := by
      intro idx hne; funext p
      by_cases hp : p = cfg.workPos idx
      · subst hp; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hnot34, Function.update_of_ne hne]
      · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hnot34, hp]
    have hwt1_r : ∀ q, (c1.workTape (regTapeIdx r) q).val =
        if q < 1 then (if q = 0 then 4 else 1) else regTapeVal (s.regs r) q := by
      intro q
      by_cases hq : q = 0
      · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hnot34_0, mkRegSym]
      · have hne : q ≠ cfg.workPos (regTapeIdx r) := by rw [hpos_r]; exact hq
        have hnotlt : ¬ q < 1 := by omega
        simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hnot34, hne, hnotlt, hinv.reg_tape r q]
    have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh0
    have htrans_carry : ∀ (c : Config (compile M K prog)) (p : ℕ),
        c.halted = none →
        c.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 1, s.mState, s.mHalted)) →
        c.workPos (regTapeIdx r) = p → 0 < p →
        step (compile M K prog) (List.replicate n true) c =
          if (c.workTape (regTapeIdx r) p).val = 0 ∨ (c.workTape (regTapeIdx r) p).val = 1 then
            { c with
              state := stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 2, s.mState, s.mHalted))
              workPos := Function.update c.workPos (regTapeIdx r) (p - 1)
              workTape := Function.update c.workTape (regTapeIdx r)
                (fun q => if q = p then mkRegSym M 2 (by decide) else c.workTape (regTapeIdx r) q)
              visited := c.visited ∪ Finset.univ.image (fun idx =>
                (idx, Function.update c.workPos (regTapeIdx r) (p - 1) idx)) }
          else
            { c with
              workPos := Function.update c.workPos (regTapeIdx r) (p + 1)
              workTape := Function.update c.workTape (regTapeIdx r)
                (fun q => if q = p then mkRegSym M 1 (by decide) else c.workTape (regTapeIdx r) q)
              visited := c.visited ∪ Finset.univ.image (fun idx =>
                (idx, Function.update c.workPos (regTapeIdx r) (p + 1) idx)) } := by
      intro c p chc hst' hpos' _
      have hne0 : ¬ ((1 : Fin 15).val = 0) := by decide
      have heq1 : (1 : Fin 15).val = 1 := rfl
      by_cases h01 : (c.workTape (regTapeIdx r) p).val = 0 ∨ (c.workTape (regTapeIdx r) p).val = 1
      · rw [if_pos h01]
        have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
            (regTapeIdx r) Move.left i).apply (c.workPos i)) = Function.update c.workPos (regTapeIdx r) (p - 1) := by
          funext i; by_cases h : i = regTapeIdx r
          · subst h; simp [Move.apply, hpos']
          · simp [Function.update_of_ne h, Move.apply]
        have hwt : (fun i q => if q = c.workPos i then
            Function.update (fun j => c.workTape j (c.workPos j)) (regTapeIdx r) (mkRegSym M 2 (by decide)) i
            else c.workTape i q) =
          Function.update c.workTape (regTapeIdx r)
            (fun q => if q = p then mkRegSym M 2 (by decide) else c.workTape (regTapeIdx r) q) := by
          funext i q; by_cases h : i = regTapeIdx r
          · subst h; simp [hpos']
          · simp only [Function.update_of_ne h]; split_ifs with hq <;> [subst hq; skip] <;> rfl
        unfold step; rw [chc]
        simp only [compile, hst', Equiv.symm_apply_apply, hprog_pc, mkAct, clampPC_self,
          hne0, eq_true heq1, ite_true, ite_false, hpos', h01, Move.apply, Option.toList_none, List.append_nil]
        exact config_ext rfl rfl hwp hwt rfl (congrArg (fun wp => c.visited ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp) rfl
      · rw [if_neg h01]
        have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
            (regTapeIdx r) Move.right i).apply (c.workPos i)) = Function.update c.workPos (regTapeIdx r) (p + 1) := by
          funext i; by_cases h : i = regTapeIdx r
          · subst h; simp [Move.apply, hpos']
          · simp [Function.update_of_ne h, Move.apply]
        have hwt : (fun i q => if q = c.workPos i then
            Function.update (fun j => c.workTape j (c.workPos j)) (regTapeIdx r) (mkRegSym M 1 (by decide)) i
            else c.workTape i q) =
          Function.update c.workTape (regTapeIdx r)
            (fun q => if q = p then mkRegSym M 1 (by decide) else c.workTape (regTapeIdx r) q) := by
          funext i q; by_cases h : i = regTapeIdx r
          · subst h; simp [hpos']
          · simp only [Function.update_of_ne h]; split_ifs with hq <;> [subst hq; skip] <;> rfl
        unfold step; rw [chc]
        simp only [compile, hst', Equiv.symm_apply_apply, hprog_pc, mkAct, clampPC_self,
          hne0, eq_true heq1, ite_true, ite_false, hpos', h01, Option.toList_none, List.append_nil]
        apply config_ext
        · simp only [hst']
        · simp [Move.apply]
        · exact hwp
        · exact hwt
        · rfl
        · exact congrArg (fun wp => c.visited ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp
        · rfl
    have htrans_rew : ∀ (c : Config (compile M K prog)),
        c.halted = none →
        c.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 2, s.mState, s.mHalted)) →
        (∀ p, (c.workTape (regTapeIdx r) p).val = regTapeVal (s.regs r + 1) p) →
        step (compile M K prog) (List.replicate n true) c =
          if c.workPos (regTapeIdx r) = 0 then
            { c with
              state := stateEquiv M prog.length (Sum.inr (clampPC prog.length next, 0, s.mState, s.mHalted))
              visited := c.visited ∪ Finset.univ.image (fun idx => (idx, c.workPos idx)) }
          else
            { c with
              workPos := Function.update c.workPos (regTapeIdx r) (c.workPos (regTapeIdx r) - 1)
              visited := c.visited ∪ Finset.univ.image (fun idx =>
                (idx, Function.update c.workPos (regTapeIdx r) (c.workPos (regTapeIdx r) - 1) idx)) } := by
      intro c chc hst' htp
      have hne0 : ¬ ((2 : Fin 15).val = 0) := by decide
      have hne1 : ¬ ((2 : Fin 15).val = 1) := by decide
      have hwt : (fun i q => if q = c.workPos i then c.workTape i (c.workPos i) else c.workTape i q) = c.workTape := by
        funext i q; split_ifs with hq <;> [subst hq; skip] <;> rfl
      by_cases hp0 : c.workPos (regTapeIdx r) = 0
      · have h3 : 3 ≤ (c.workTape (regTapeIdx r) (c.workPos (regTapeIdx r))).val := by
          rw [htp, hp0]; exact (regTapeVal_ge_three_iff _ _).mpr rfl
        rw [if_pos hp0]
        unfold step; rw [chc]
        simp only [compile, hst', Equiv.symm_apply_apply, hprog_pc, mkAct, clampPC_self,
          hne0, hne1, ite_true, ite_false, h3, Move.apply, Option.toList_none, List.append_nil]
        exact config_ext rfl rfl rfl hwt rfl rfl rfl
      · have h3 : ¬ (3 ≤ (c.workTape (regTapeIdx r) (c.workPos (regTapeIdx r))).val) := by
          rw [htp]; exact (regTapeVal_ge_three_iff _ _).not.mpr hp0
        rw [if_neg hp0]
        have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
            (regTapeIdx r) Move.left i).apply (c.workPos i)) =
            Function.update c.workPos (regTapeIdx r) (c.workPos (regTapeIdx r) - 1) := by
          funext i; by_cases h : i = regTapeIdx r
          · subst h; simp [Move.apply]
          · simp [Function.update_of_ne h, Move.apply]
        unfold step; rw [chc]
        simp only [compile, hst', Equiv.symm_apply_apply, hprog_pc, mkAct, clampPC_self,
          hne0, hne1, ite_true, ite_false, h3, Move.apply, Option.toList_none, List.append_nil]
        exact config_ext rfl rfl hwp hwt rfl (congrArg (fun wp => c.visited ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp) rfl
    obtain ⟨k, hk⟩ := sim_inc_carry_gen (v := s.regs r) htrans_carry htrans_rew c1 1
      (by omega) (by simpa using hodd) hh1 hst1 (by rw [hpos1]; exact upd_reg_self _ _ _) hwt1_r hvc1
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    dsimp only at hk ⊢
    refine ⟨?_, iter_visited_mem hvc1 k⟩
    rw [hreg_eq]
    refine ⟨?_, hk.2.2.1.trans hout1, hk.2.2.2.1.trans hinp1, hnext, fun _ => hk.2.1, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hreg_le_max'⟩ <;> try dsimp only
    · rw [hk.1, hnh]; rfl
    · intro r'
      rw [hk.2.2.2.2.1, hpos1, upd_reg_idem]
      by_cases hr' : r' = r
      · subst hr'; exact upd_reg_self _ _ _
      · rw [upd_reg_ne _ _ _ (fun h => hr' (regTapeIdx_inj h))]; exact hinv.reg_pos r'
    · intro r' q
      by_cases hr' : r' = r
      · subst hr'; rw [Function.update_self]; exact hk.2.2.2.2.2.2.1 q
      · rw [Function.update_of_ne hr']
        have hne : regTapeIdx (W := M.workTapes) r' ≠ regTapeIdx r := fun h => hr' (regTapeIdx_inj h)
        rw [hk.2.2.2.2.2.1 _ hne, hwt1_ne _ hne]; exact hinv.reg_tape r' q
    · intro r' q hm
      rcases hk.2.2.2.2.2.2.2 (regTapeIdx r') q hm with hm1 | ⟨heq, hqle⟩
      · rcases step_visited_cases hh0 hm1 with hm0 | rfl
        · have hle := hinv.reg_vis r' q hm0
          by_cases hr' : r' = r
          · subst hr'; rw [Function.update_self]
            have : Nat.log2 (s.maxReg r') ≤ Nat.log2 (max (s.maxReg r') (s.regs r' + 1)) :=
              log2_mono (le_max_left _ _)
            omega
          · rw [Function.update_of_ne hr']; exact hle
        · change c1.workPos (regTapeIdx r') ≤ _
          rw [hpos1]
          by_cases hr' : r' = r
          · subst hr'; rw [upd_reg_self, Function.update_self]; omega
          · rw [upd_reg_ne _ _ _ (fun h => hr' (regTapeIdx_inj h)), Function.update_of_ne hr', hinv.reg_pos r']; omega
      · have hr' : r' = r := regTapeIdx_inj heq
        subst hr'; rw [Function.update_self]
        have : Nat.log2 (s.regs r' + 1) ≤ Nat.log2 (max (s.maxReg r') (s.regs r' + 1)) :=
          log2_mono (le_max_right _ _)
        omega
    · intro i
      rw [hk.2.2.2.2.1, hpos1, upd_reg_idem, upd_reg_ne _ _ _ (regTapeIdx_ne_mTapeIdx r i).symm]
      exact hinv.m_pos i
    · intro i
      obtain ⟨L, hL1, hL2, hEnc⟩ := hinv.m_tape i
      refine ⟨L, hL1, hL2, ?_⟩
      rw [hk.2.2.2.2.2.1 _ (regTapeIdx_ne_mTapeIdx r i).symm, hwt1_ne _ (regTapeIdx_ne_mTapeIdx r i).symm]
      exact hEnc
    · intro i q hm
      rcases hk.2.2.2.2.2.2.2 (mTapeIdx i) q hm with hm1 | ⟨heq, _⟩
      · rcases step_visited_cases hh0 hm1 with hm0 | rfl
        · exact hinv.m_vis i q hm0
        · change c1.workPos (mTapeIdx i) ≤ _
          rw [hpos1, upd_reg_ne _ _ _ (regTapeIdx_ne_mTapeIdx r i).symm, hinv.m_pos i]
          have := hinv.m_pos_le i; omega
      · exact absurd heq.symm (regTapeIdx_ne_mTapeIdx r i)


set_option maxHeartbeats 1200000 in
private lemma sim_dec {M : Machine} {K : ℕ} {prog : List (Instr K)} {n : ℕ}
    {s : RegState M K} {cfg : Config (compile M K prog)}
    {r : Fin K} {ifZero ifPos : ℕ}
    (hnh : s.halted = false)
    (hinv : SimInv M K prog s cfg)
    (hvc : ∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited)
    (hprog : prog[s.pc]? = some (.dec r ifZero ifPos))
    (hz : ifZero ≤ prog.length) (hpos_valid : ifPos ≤ prog.length) :
    ∃ k, let cfg' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k cfg
      SimInv M K prog (regStep M K prog n s) cfg' ∧
      (∀ idx, (idx, cfg'.workPos idx) ∈ cfg'.visited) := by
  have hpc_val : (clampPC prog.length s.pc).val = s.pc := by
    simp [clampPC, hinv.pc_le]
  have hprog_pc : prog[(clampPC prog.length s.pc).val]? = some (.dec r ifZero ifPos) := by
    rw [hpc_val]; exact hprog
  have hh0 : cfg.halted = none := by
    have := hinv.halted_eq; rw [hnh] at this; exact this
  have hst0 := hinv.state_eq hnh
  have hpos_r : cfg.workPos (regTapeIdx r) = 0 := hinv.reg_pos r
  have hsym0 : (cfg.workTape (regTapeIdx r) 0).val = regTapeVal (s.regs r) 0 := hinv.reg_tape r 0
  by_cases hv0 : s.regs r = 0
  · have hreg_eq : regStep M K prog n s = { s with pc := ifZero } := by
      simp [regStep, hnh, hprog, hv0]
    have hsym3 : (cfg.workTape (regTapeIdx r) 0).val = 3 := by
      rw [hsym0, hv0]; simp [regTapeVal]
    refine ⟨1, ?_⟩
    simp only [Function.iterate_one]
    let c1 := step (compile M K prog) (List.replicate n true) cfg
    have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh0
    have hwp1 : c1.workPos = cfg.workPos := by
      funext idx; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym3, Move.apply]
    have hwt1 : c1.workTape = cfg.workTape := by
      funext idx q
      by_cases hq : q = cfg.workPos idx
      · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym3]
      · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym3, hq]
    refine ⟨?_, hvc1⟩
    rw [hreg_eq]
    refine ⟨?_, ?_, ?_, hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hinv.reg_le_max⟩ <;> try dsimp only
    · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym3, hnh]
    · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym3, hinv.output_eq]
    · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym3, Move.apply, hinv.inputPos_eq]
    · intro _; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym3]
    · intro r'; rw [hwp1]; exact hinv.reg_pos r'
    · intro r' q; rw [hwt1]; exact hinv.reg_tape r' q
    · intro r' q hm
      rcases step_visited_cases hh0 hm with hm0 | rfl
      · exact hinv.reg_vis r' q hm0
      · change c1.workPos (regTapeIdx r') ≤ _; rw [hwp1, hinv.reg_pos r']; omega
    · intro i; rw [hwp1]; exact hinv.m_pos i
    · intro i; rw [hwt1]; exact hinv.m_tape i
    · intro i q hm
      rcases step_visited_cases hh0 hm with hm0 | rfl
      · exact hinv.m_vis i q hm0
      · change c1.workPos (mTapeIdx i) ≤ _; rw [hwp1, hinv.m_pos i]; have := hinv.m_pos_le i; omega
  · have hvpos : 0 < s.regs r := Nat.pos_of_ne_zero hv0
    have hreg_eq : regStep M K prog n s =
        { s with pc := ifPos, regs := Function.update s.regs r (s.regs r - 1) } := by
      simp [regStep, hnh, hprog, hv0]
    have hreg_le_max' : ∀ r' : Fin K, Function.update s.regs r (s.regs r - 1) r' ≤ s.maxReg r' := by
      intro r'
      by_cases hr' : r' = r
      · subst hr'; simp; have := hinv.reg_le_max r'; omega
      · simp [Function.update_of_ne hr', hinv.reg_le_max r']
    by_cases hodd : s.regs r % 2 = 1
    · have hsym5 : (cfg.workTape (regTapeIdx r) 0).val = 5 := by
        rw [hsym0]; unfold regTapeVal; simp [hv0, show s.regs r % 2 ≠ 0 by omega]
      let c1 := step (compile M K prog) (List.replicate n true) cfg
      have hh1 : c1.halted = none := by
        simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym5]
      have hst1 : c1.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 4, s.mState, s.mHalted)) := by
        simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym5, clampPC_self]
      have hout1 : c1.output = s.output := by
        simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym5, hinv.output_eq]
      have hinp1 : c1.inputPos = s.inputPos := by
        simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym5, Move.apply, hinv.inputPos_eq]
      have hpos1 : c1.workPos = Function.update cfg.workPos (regTapeIdx r) 1 := by
        funext idx
        by_cases hidx : idx = regTapeIdx r
        · subst hidx; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym5, Move.apply]
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym5, Function.update_of_ne hidx, Move.apply]
      have hwt1 : c1.workTape = cfg.workTape := by
        funext idx q
        by_cases hq : q = cfg.workPos idx
        · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym5]
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym5, hq]
      have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh0
      have hpos1_r : c1.workPos (regTapeIdx r) = 1 := by rw [hpos1]; exact upd_reg_self _ _ _
      let c2 := step (compile M K prog) (List.replicate n true) c1
      have hvc2 : ∀ idx, (idx, c2.workPos idx) ∈ c2.visited := step_visited_mem hh1
      let c3 := step (compile M K prog) (List.replicate n true) c2
      have hh2_gen : c2.halted = none := by
        dsimp only [c2]; unfold step; rw [hh1]
        simp only [compile, hst1, Equiv.symm_apply_apply, hprog_pc, mkAct]
        split_ifs <;> rfl
      have hvc3 : ∀ idx, (idx, c3.workPos idx) ∈ c3.visited := step_visited_mem hh2_gen
      refine ⟨3, ?_⟩
      have hiter3 : Nat.iterate (step (compile M K prog) (List.replicate n true)) 3 cfg = c3 := rfl
      rw [hiter3]
      refine ⟨?_, hvc3⟩
      rw [hreg_eq]
      by_cases hv1 : s.regs r = 1
      · have hsym1_0 : (c1.workTape (regTapeIdx r) 1).val = 0 := by
          rw [hwt1, hinv.reg_tape r 1, hv1]; simp [regTapeVal]
        have hh2 : c2.halted = none := by
          simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_0]
        have hst2 : c2.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 6, s.mState, s.mHalted)) := by
          simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_0, clampPC_self]
        have hout2 : c2.output = s.output := by
          simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_0, hout1]
        have hinp2 : c2.inputPos = s.inputPos := by
          simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_0, Move.apply, hinp1]
        have hpos2 : c2.workPos = cfg.workPos := by
          funext idx
          by_cases hidx : idx = regTapeIdx r
          · subst hidx; simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_0, Move.apply, hpos_r]
          · simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_0, Function.update_of_ne hidx, Move.apply, hpos1]
        have hwt2 : c2.workTape = cfg.workTape := by
          funext idx q
          have : c2.workTape idx q = c1.workTape idx q := by
            by_cases hq : q = c1.workPos idx
            · subst hq; simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_0]
            · simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_0, hq]
          rw [this, hwt1]
        have hpos2_r : c2.workPos (regTapeIdx r) = 0 := by rw [hpos2]; exact hpos_r
        have hsym2_5 : (c2.workTape (regTapeIdx r) 0).val = 5 := by rw [hwt2]; exact hsym5
        have hwp3 : c3.workPos = cfg.workPos := by
          funext idx; have : c3.workPos idx = c2.workPos idx := by simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, Move.apply]
          rw [this, hpos2]
        refine ⟨?_, ?_, ?_, hpos_valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hreg_le_max'⟩ <;> try dsimp only
        · simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, hnh]
        · simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, hout2]
        · simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, Move.apply, hinp2]
        · intro _; simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5]
        · intro r'; rw [hwp3]; exact hinv.reg_pos r'
        · intro r' q
          by_cases hr' : r' = r
          · subst hr'; rw [Function.update_self, hv1]
            by_cases hq : q = 0
            · subst hq; simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, mkRegSym, regTapeVal]
            · have hne : q ≠ c2.workPos (regTapeIdx r') := by rw [hpos2_r]; exact hq
              simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, hne, hwt2, hinv.reg_tape r' q, hv1, regTapeVal, hq]
          · rw [Function.update_of_ne hr']
            have hidx_ne : regTapeIdx (W := M.workTapes) r' ≠ regTapeIdx r := fun h => hr' (regTapeIdx_inj h)
            by_cases hq : q = c2.workPos (regTapeIdx r')
            · subst hq
              have : c3.workTape (regTapeIdx r') (c2.workPos (regTapeIdx r')) = c2.workTape (regTapeIdx r') (c2.workPos (regTapeIdx r')) := by
                simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, Function.update_of_ne hidx_ne]
              rw [this, hwt2]; exact hinv.reg_tape r' _
            · have : c3.workTape (regTapeIdx r') q = c2.workTape (regTapeIdx r') q := by
                simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, hq]
              rw [this, hwt2]; exact hinv.reg_tape r' q
        · intro r' q hm
          rcases step_visited_cases hh2 hm with hm2 | rfl
          · rcases step_visited_cases hh1 hm2 with hm1 | rfl
            · rcases step_visited_cases hh0 hm1 with hm0 | rfl
              · exact hinv.reg_vis r' q hm0
              · change c1.workPos (regTapeIdx r') ≤ _
                rw [hpos1]
                by_cases hr' : r' = r
                · subst hr'; rw [upd_reg_self]; omega
                · rw [upd_reg_ne _ _ _ (fun h => hr' (regTapeIdx_inj h)), hinv.reg_pos r']; omega
            · change c2.workPos (regTapeIdx r') ≤ _; rw [hpos2, hinv.reg_pos r']; omega
          · change c3.workPos (regTapeIdx r') ≤ _; rw [hwp3, hinv.reg_pos r']; omega
        · intro i; rw [hwp3]; exact hinv.m_pos i
        · intro i
          obtain ⟨L, hL1, hL2, hEnc⟩ := hinv.m_tape i
          refine ⟨L, hL1, hL2, ?_⟩
          have hwt3_i : c3.workTape (mTapeIdx i) = cfg.workTape (mTapeIdx i) := by
            funext q
            have hne : mTapeIdx (K := K) i ≠ regTapeIdx r := (regTapeIdx_ne_mTapeIdx r i).symm
            by_cases hq : q = c2.workPos (mTapeIdx i)
            · subst hq
              have : c3.workTape (mTapeIdx i) (c2.workPos (mTapeIdx i)) = c2.workTape (mTapeIdx i) (c2.workPos (mTapeIdx i)) := by
                simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, Function.update_of_ne hne]
              rw [this, hwt2]
            · have : c3.workTape (mTapeIdx i) q = c2.workTape (mTapeIdx i) q := by
                simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, hq]
              rw [this, hwt2]
          rw [hwt3_i]; exact hEnc
        · intro i q hm
          rcases step_visited_cases hh2 hm with hm2 | rfl
          · rcases step_visited_cases hh1 hm2 with hm1 | rfl
            · rcases step_visited_cases hh0 hm1 with hm0 | rfl
              · exact hinv.m_vis i q hm0
              · change c1.workPos (mTapeIdx i) ≤ _
                rw [hpos1, upd_reg_ne _ _ _ (regTapeIdx_ne_mTapeIdx r i).symm, hinv.m_pos i]
                have := hinv.m_pos_le i; omega
            · change c2.workPos (mTapeIdx i) ≤ _; rw [hpos2, hinv.m_pos i]; have := hinv.m_pos_le i; omega
          · change c3.workPos (mTapeIdx i) ≤ _; rw [hwp3, hinv.m_pos i]; have := hinv.m_pos_le i; omega
      · have hsym1_ne0 : (c1.workTape (regTapeIdx r) 1).val ≠ 0 := by
          rw [hwt1, hinv.reg_tape r 1]
          exact regTapeVal_ne_zero_of_le_log2 hv0 ((Nat.le_log2 hv0).mpr (by omega))
        have hh2 : c2.halted = none := by
          simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_ne0]
        have hst2 : c2.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 7, s.mState, s.mHalted)) := by
          simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_ne0, clampPC_self]
        have hout2 : c2.output = s.output := by
          simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_ne0, hout1]
        have hinp2 : c2.inputPos = s.inputPos := by
          simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_ne0, Move.apply, hinp1]
        have hpos2 : c2.workPos = cfg.workPos := by
          funext idx
          by_cases hidx : idx = regTapeIdx r
          · subst hidx; simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_ne0, Move.apply, hpos_r]
          · simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_ne0, Function.update_of_ne hidx, Move.apply, hpos1]
        have hwt2 : c2.workTape = cfg.workTape := by
          funext idx q
          have : c2.workTape idx q = c1.workTape idx q := by
            by_cases hq : q = c1.workPos idx
            · subst hq; simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_ne0]
            · simp [c2, step, hh1, compile, hst1, hprog_pc, mkAct, hpos1_r, hsym1_ne0, hq]
          rw [this, hwt1]
        have hpos2_r : c2.workPos (regTapeIdx r) = 0 := by rw [hpos2]; exact hpos_r
        have hsym2_5 : (c2.workTape (regTapeIdx r) 0).val = 5 := by rw [hwt2]; exact hsym5
        have hwp3 : c3.workPos = cfg.workPos := by
          funext idx; have : c3.workPos idx = c2.workPos idx := by simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, Move.apply]
          rw [this, hpos2]
        refine ⟨?_, ?_, ?_, hpos_valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hreg_le_max'⟩ <;> try dsimp only
        · simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, hnh]
        · simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, hout2]
        · simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, Move.apply, hinp2]
        · intro _; simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5]
        · intro r'; rw [hwp3]; exact hinv.reg_pos r'
        · intro r' q
          by_cases hr' : r' = r
          · subst hr'; rw [Function.update_self]
            by_cases hq : q = 0
            · subst hq
              have hsub_ne : s.regs r' - 1 ≠ 0 := by omega
              have hsub_ev : (s.regs r' - 1) % 2 = 0 := by omega
              simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, mkRegSym, regTapeVal, hsub_ne, hsub_ev]
            · have hne : q ≠ c2.workPos (regTapeIdx r') := by rw [hpos2_r]; exact hq
              have heq := regTapeVal_sub_one_of_odd hodd q
              simp only [if_neg hq] at heq
              have hval := hinv.reg_tape r' q
              have hstep_q : c3.workTape (regTapeIdx r') q = c2.workTape (regTapeIdx r') q := by
                simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, hq]
              rw [hstep_q, hwt2]
              exact hval.trans heq
          · rw [Function.update_of_ne hr']
            have hidx_ne : regTapeIdx (W := M.workTapes) r' ≠ regTapeIdx r := fun h => hr' (regTapeIdx_inj h)
            by_cases hq : q = c2.workPos (regTapeIdx r')
            · subst hq
              have : c3.workTape (regTapeIdx r') (c2.workPos (regTapeIdx r')) = c2.workTape (regTapeIdx r') (c2.workPos (regTapeIdx r')) := by
                simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, Function.update_of_ne hidx_ne]
              rw [this, hwt2]; exact hinv.reg_tape r' _
            · have : c3.workTape (regTapeIdx r') q = c2.workTape (regTapeIdx r') q := by
                simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, hq]
              rw [this, hwt2]; exact hinv.reg_tape r' q
        · intro r' q hm
          rcases step_visited_cases hh2 hm with hm2 | rfl
          · rcases step_visited_cases hh1 hm2 with hm1 | rfl
            · rcases step_visited_cases hh0 hm1 with hm0 | rfl
              · exact hinv.reg_vis r' q hm0
              · change c1.workPos (regTapeIdx r') ≤ _
                rw [hpos1]
                by_cases hr' : r' = r
                · subst hr'; rw [upd_reg_self]; omega
                · rw [upd_reg_ne _ _ _ (fun h => hr' (regTapeIdx_inj h)), hinv.reg_pos r']; omega
            · change c2.workPos (regTapeIdx r') ≤ _; rw [hpos2, hinv.reg_pos r']; omega
          · change c3.workPos (regTapeIdx r') ≤ _; rw [hwp3, hinv.reg_pos r']; omega
        · intro i; rw [hwp3]; exact hinv.m_pos i
        · intro i
          obtain ⟨L, hL1, hL2, hEnc⟩ := hinv.m_tape i
          refine ⟨L, hL1, hL2, ?_⟩
          have hwt3_i : c3.workTape (mTapeIdx i) = cfg.workTape (mTapeIdx i) := by
            funext q
            have hne : mTapeIdx (K := K) i ≠ regTapeIdx r := (regTapeIdx_ne_mTapeIdx r i).symm
            by_cases hq : q = c2.workPos (mTapeIdx i)
            · subst hq
              have : c3.workTape (mTapeIdx i) (c2.workPos (mTapeIdx i)) = c2.workTape (mTapeIdx i) (c2.workPos (mTapeIdx i)) := by
                simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, Function.update_of_ne hne]
              rw [this, hwt2]
            · have : c3.workTape (mTapeIdx i) q = c2.workTape (mTapeIdx i) q := by
                simp [c3, step, hh2, compile, hst2, hprog_pc, mkAct, hpos2_r, hsym2_5, hq]
              rw [this, hwt2]
          rw [hwt3_i]; exact hEnc
        · intro i q hm
          rcases step_visited_cases hh2 hm with hm2 | rfl
          · rcases step_visited_cases hh1 hm2 with hm1 | rfl
            · rcases step_visited_cases hh0 hm1 with hm0 | rfl
              · exact hinv.m_vis i q hm0
              · change c1.workPos (mTapeIdx i) ≤ _
                rw [hpos1, upd_reg_ne _ _ _ (regTapeIdx_ne_mTapeIdx r i).symm, hinv.m_pos i]
                have := hinv.m_pos_le i; omega
            · change c2.workPos (mTapeIdx i) ≤ _; rw [hpos2, hinv.m_pos i]; have := hinv.m_pos_le i; omega
          · change c3.workPos (mTapeIdx i) ≤ _; rw [hwp3, hinv.m_pos i]; have := hinv.m_pos_le i; omega
    · have hev : s.regs r % 2 = 0 := by omega
      have hsym4 : (cfg.workTape (regTapeIdx r) 0).val = 4 := by
        rw [hsym0]; unfold regTapeVal; simp [hv0, hev]
      let c1 := step (compile M K prog) (List.replicate n true) cfg
      have hh1 : c1.halted = none := by
        simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym4]
      have hst1 : c1.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 3, s.mState, s.mHalted)) := by
        simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym4, clampPC_self]
      have hout1 : c1.output = s.output := by
        simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym4, hinv.output_eq]
      have hinp1 : c1.inputPos = s.inputPos := by
        simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym4, Move.apply, hinv.inputPos_eq]
      have hpos1 : c1.workPos = Function.update cfg.workPos (regTapeIdx r) 1 := by
        funext idx
        by_cases hidx : idx = regTapeIdx r
        · subst hidx; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym4, Move.apply]
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym4, Function.update_of_ne hidx, Move.apply]
      have hwt1_ne : ∀ idx, idx ≠ regTapeIdx r → c1.workTape idx = cfg.workTape idx := by
        intro idx hne; funext q
        by_cases hq : q = cfg.workPos idx
        · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym4, Function.update_of_ne hne]
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym4, hq]
      have hwt1_r : ∀ q, (c1.workTape (regTapeIdx r) q).val =
          if q < 1 then (if q = 0 then 5 else 2) else regTapeVal (s.regs r) q := by
        intro q
        by_cases hq : q = 0
        · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym4, mkRegSym]
        · have hnotlt : ¬ q < 1 := by omega
          simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hpos_r, hsym4, hq, hnotlt, hinv.reg_tape r q]
      have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh0
      have hdvd2 : 2 ^ 1 ∣ s.regs r := by rw [pow_one]; exact Nat.dvd_of_mod_eq_zero hev
      obtain ⟨k, hk⟩ := sim_dec_borrow hprog_pc hvpos c1 1 (by omega) hdvd2 hh1 hst1
        (by rw [hpos1]; exact upd_reg_self _ _ _) hwt1_r hvc1
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      dsimp only at hk ⊢
      refine ⟨?_, iter_visited_mem hvc1 k⟩
      rw [hreg_eq]
      refine ⟨?_, hk.2.2.1.trans hout1, hk.2.2.2.1.trans hinp1, hpos_valid, fun _ => hk.2.1, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hreg_le_max'⟩ <;> try dsimp only
      · rw [hk.1, hnh]; rfl
      · intro r'
        rw [hk.2.2.2.2.1, hpos1, upd_reg_idem]
        by_cases hr' : r' = r
        · subst hr'; exact upd_reg_self _ _ _
        · rw [upd_reg_ne _ _ _ (fun h => hr' (regTapeIdx_inj h))]; exact hinv.reg_pos r'
      · intro r' q
        by_cases hr' : r' = r
        · subst hr'; rw [Function.update_self]; exact hk.2.2.2.2.2.2.1 q
        · rw [Function.update_of_ne hr']
          have hne : regTapeIdx (W := M.workTapes) r' ≠ regTapeIdx r := fun h => hr' (regTapeIdx_inj h)
          rw [hk.2.2.2.2.2.1 _ hne, hwt1_ne _ hne]; exact hinv.reg_tape r' q
      · intro r' q hm
        rcases hk.2.2.2.2.2.2.2 (regTapeIdx r') q hm with hm1 | ⟨heq, hqle⟩
        · rcases step_visited_cases hh0 hm1 with hm0 | rfl
          · exact hinv.reg_vis r' q hm0
          · change c1.workPos (regTapeIdx r') ≤ _
            rw [hpos1]
            by_cases hr' : r' = r
            · subst hr'; rw [upd_reg_self]; omega
            · rw [upd_reg_ne _ _ _ (fun h => hr' (regTapeIdx_inj h)), hinv.reg_pos r']; omega
        · have hr' : r' = r := regTapeIdx_inj heq
          subst hr'
          have : Nat.log2 (s.regs r') ≤ Nat.log2 (s.maxReg r') := log2_mono (hinv.reg_le_max r')
          omega
      · intro i
        rw [hk.2.2.2.2.1, hpos1, upd_reg_idem, upd_reg_ne _ _ _ (regTapeIdx_ne_mTapeIdx r i).symm]
        exact hinv.m_pos i
      · intro i
        obtain ⟨L, hL1, hL2, hEnc⟩ := hinv.m_tape i
        refine ⟨L, hL1, hL2, ?_⟩
        rw [hk.2.2.2.2.2.1 _ (regTapeIdx_ne_mTapeIdx r i).symm, hwt1_ne _ (regTapeIdx_ne_mTapeIdx r i).symm]
        exact hEnc
      · intro i q hm
        rcases hk.2.2.2.2.2.2.2 (mTapeIdx i) q hm with hm1 | ⟨heq, _⟩
        · rcases step_visited_cases hh0 hm1 with hm0 | rfl
          · exact hinv.m_vis i q hm0
          · change c1.workPos (mTapeIdx i) ≤ _
            rw [hpos1, upd_reg_ne _ _ _ (regTapeIdx_ne_mTapeIdx r i).symm, hinv.m_pos i]
            have := hinv.m_pos_le i; omega
        · exact absurd heq.symm (regTapeIdx_ne_mTapeIdx r i)

set_option maxHeartbeats 1200000 in
private lemma sim_readInput {M : Machine} {K : ℕ} {prog : List (Instr K)} {n : ℕ}
    {r : Fin K} {next : ℕ} (hnext : next ≤ prog.length) :
    ∀ (rem : ℕ) (s : RegState M K) (cfg : Config (compile M K prog)),
      n - s.inputPos = rem →
      s.halted = false →
      SimInv M K prog s cfg →
      (∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited) →
      prog[s.pc]? = some (.readInput r next) →
      ∃ k, let cfg' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k cfg
        SimInv M K prog (regStep M K prog n s) cfg' ∧
        (∀ idx, (idx, cfg'.workPos idx) ∈ cfg'.visited) := by
  intro rem
  induction rem with
  | zero =>
    intro s cfg hrem hnh hinv hvc hprog
    have hpc_val : (clampPC prog.length s.pc).val = s.pc := by simp [clampPC, hinv.pc_le]
    have hprog_pc : prog[(clampPC prog.length s.pc).val]? = some (.readInput r next) := by
      rw [hpc_val]; exact hprog
    have hh0 : cfg.halted = none := by have := hinv.halted_eq; rw [hnh] at this; exact this
    have hst0 := hinv.state_eq hnh
    have hin_none : (List.replicate n true)[cfg.inputPos]? = none := by
      rw [hinv.inputPos_eq, List.getElem?_eq_none_iff, List.length_replicate]; omega
    have hreg_eq : regStep M K prog n s = { s with pc := next } := by
      have hsub : n - s.inputPos = 0 := hrem
      have hmax : max s.inputPos n = s.inputPos := Nat.max_eq_left (by omega)
      have hupd1 : Function.update s.regs r (s.regs r) = s.regs := Function.update_eq_self r s.regs
      have hupd2 : Function.update s.maxReg r (max (s.maxReg r) (s.regs r)) = s.maxReg := by
        rw [Nat.max_eq_left (hinv.reg_le_max r)]; exact Function.update_eq_self r s.maxReg
      simp [regStep, hnh, hprog, hsub, hmax, hupd1, hupd2]
    refine ⟨1, ?_⟩
    simp only [Function.iterate_one]
    let c1 := step (compile M K prog) (List.replicate n true) cfg
    have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh0
    have hwp1 : c1.workPos = cfg.workPos := by
      funext idx; simp [c1, step, hh0, compile, hst0, hprog_pc, hin_none, mkAct, Move.apply]
    have hwt1 : c1.workTape = cfg.workTape := by
      funext idx q
      by_cases hq : q = cfg.workPos idx
      · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, hin_none, mkAct]
      · simp [c1, step, hh0, compile, hst0, hprog_pc, hin_none, mkAct, hq]
    refine ⟨?_, hvc1⟩
    rw [hreg_eq]
    refine ⟨?_, ?_, ?_, hnext, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hinv.reg_le_max⟩ <;> try dsimp only
    · simp [c1, step, hh0, compile, hst0, hprog_pc, hin_none, mkAct, hnh]
    · simp [c1, step, hh0, compile, hst0, hprog_pc, hin_none, mkAct, hinv.output_eq]
    · have : c1.inputPos = cfg.inputPos := by simp [c1, step, hh0, compile, hst0, hprog_pc, hin_none, mkAct, Move.apply]
      rw [this, hinv.inputPos_eq]
    · intro _; simp [c1, step, hh0, compile, hst0, hprog_pc, hin_none, mkAct]
    · intro r'; rw [hwp1]; exact hinv.reg_pos r'
    · intro r' q; rw [hwt1]; exact hinv.reg_tape r' q
    · intro r' q hm
      rcases step_visited_cases hh0 hm with hm0 | rfl
      · exact hinv.reg_vis r' q hm0
      · change c1.workPos (regTapeIdx r') ≤ _; rw [hwp1, hinv.reg_pos r']; omega
    · intro i; rw [hwp1]; exact hinv.m_pos i
    · intro i; rw [hwt1]; exact hinv.m_tape i
    · intro i q hm
      rcases step_visited_cases hh0 hm with hm0 | rfl
      · exact hinv.m_vis i q hm0
      · change c1.workPos (mTapeIdx i) ≤ _; rw [hwp1, hinv.m_pos i]; have := hinv.m_pos_le i; omega
  | succ rem ih =>
    intro s cfg hrem hnh hinv hvc hprog
    have hpc_val : (clampPC prog.length s.pc).val = s.pc := by simp [clampPC, hinv.pc_le]
    have hprog_pc : prog[(clampPC prog.length s.pc).val]? = some (.readInput r next) := by
      rw [hpc_val]; exact hprog
    have hh0 : cfg.halted = none := by have := hinv.halted_eq; rw [hnh] at this; exact this
    have hst0 := hinv.state_eq hnh
    have hin_some : (List.replicate n true)[cfg.inputPos]? = some true := by
      rw [hinv.inputPos_eq, List.getElem?_eq_getElem (by rw [List.length_replicate]; omega)]
      simp
    have hpos_r : cfg.workPos (regTapeIdx r) = 0 := hinv.reg_pos r
    have hsym0 : (cfg.workTape (regTapeIdx r) 0).val = regTapeVal (s.regs r) 0 := hinv.reg_tape r 0
    let s1 : RegState M K :=
      { s with
        inputPos := s.inputPos + 1
        regs := Function.update s.regs r (s.regs r + 1)
        maxReg := Function.update s.maxReg r (max (s.maxReg r) (s.regs r + 1)) }
    have hs1_eq : regStep M K prog n s1 = regStep M K prog n s := by
      have hrem1 : n - (s.inputPos + 1) = rem := by omega
      have hmax : max (s.inputPos + 1) n = max s.inputPos n := by omega
      unfold regStep
      dsimp only [s1]
      rw [if_neg (by simp [hnh]), if_neg (by simp [hnh]), hprog]
      dsimp only
      rw [hrem, hrem1, hmax, Function.update_self, Function.update_self, Function.update_idem, Function.update_idem]
      congr 1
      · congr 1; omega
      · congr 1; omega
    have hreg_le_max1 : ∀ r' : Fin K, s1.regs r' ≤ s1.maxReg r' := by
      intro r'; dsimp only [s1]
      by_cases hr' : r' = r
      · subst hr'; simp
      · simp [Function.update_of_ne hr', hinv.reg_le_max r']
    have hstep1 : ∃ k1, let cfg1 := Nat.iterate (step (compile M K prog) (List.replicate n true)) k1 cfg
        SimInv M K prog s1 cfg1 ∧ (∀ idx, (idx, cfg1.workPos idx) ∈ cfg1.visited) := by
      by_cases hev : s.regs r % 2 = 0
      · have h34 : (cfg.workTape (regTapeIdx r) 0).val = 3 ∨ (cfg.workTape (regTapeIdx r) 0).val = 4 := by
          rw [hsym0]; unfold regTapeVal; split_ifs <;> omega
        refine ⟨1, ?_⟩
        simp only [Function.iterate_one]
        let c1 := step (compile M K prog) (List.replicate n true) cfg
        have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh0
        have hwp1 : c1.workPos = cfg.workPos := by
          funext idx; simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, h34, Move.apply]
        refine ⟨?_, hvc1⟩
        refine ⟨?_, ?_, ?_, hinv.pc_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hreg_le_max1⟩ <;> try dsimp only [s1]
        · simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, h34, hnh]
        · simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, h34, hinv.output_eq]
        · have : c1.inputPos = cfg.inputPos + 1 := by simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, h34, Move.apply]
          rw [this, hinv.inputPos_eq]
        · intro _; simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, h34, clampPC_self]
        · intro r'; rw [hwp1]; exact hinv.reg_pos r'
        · intro r' q
          by_cases hr' : r' = r
          · subst hr'; rw [Function.update_self]
            by_cases hq : q = 0
            · subst hq
              have h1 : (s.regs r' + 1) % 2 ≠ 0 := by omega
              simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, h34, mkRegSym, regTapeVal, h1]
            · have hne : q ≠ cfg.workPos (regTapeIdx r') := by rw [hpos_r]; exact hq
              have hval := hinv.reg_tape r' q
              have heq := regTapeVal_add_one_of_even hev q
              simp only [if_neg hq] at heq
              have hstep_q : c1.workTape (regTapeIdx r') q = cfg.workTape (regTapeIdx r') q := by
                simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, h34, hq]
              rw [hstep_q]
              exact hval.trans heq
          · rw [Function.update_of_ne hr']
            have hidx_ne : regTapeIdx (W := M.workTapes) r' ≠ regTapeIdx r := fun h => hr' (regTapeIdx_inj h)
            by_cases hq : q = cfg.workPos (regTapeIdx r')
            · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, h34, Function.update_of_ne hidx_ne, hinv.reg_tape r']
            · simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, h34, hq, hinv.reg_tape r']
        · intro r' q hm
          rcases step_visited_cases hh0 hm with hm0 | rfl
          · have hle := hinv.reg_vis r' q hm0
            by_cases hr' : r' = r
            · subst hr'; rw [Function.update_self]
              have := log2_mono (le_max_left (s.maxReg r') (s.regs r' + 1)); omega
            · rw [Function.update_of_ne hr']; exact hle
          · change c1.workPos (regTapeIdx r') ≤ _; rw [hwp1, hinv.reg_pos r']; omega
        · intro i; rw [hwp1]; exact hinv.m_pos i
        · intro i
          obtain ⟨L, hL1, hL2, hEnc⟩ := hinv.m_tape i
          refine ⟨L, hL1, hL2, ?_⟩
          have hwt_i : c1.workTape (mTapeIdx i) = cfg.workTape (mTapeIdx i) := by
            funext q
            have hne : mTapeIdx (K := K) i ≠ regTapeIdx r := (regTapeIdx_ne_mTapeIdx r i).symm
            by_cases hq : q = cfg.workPos (mTapeIdx i)
            · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, h34, Function.update_of_ne hne]
            · simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, h34, hq]
          rw [hwt_i]; exact hEnc
        · intro i q hm
          rcases step_visited_cases hh0 hm with hm0 | rfl
          · exact hinv.m_vis i q hm0
          · change c1.workPos (mTapeIdx i) ≤ _; rw [hwp1, hinv.m_pos i]; have := hinv.m_pos_le i; omega
      · have hodd : s.regs r % 2 = 1 := by omega
        have hnot34_0 : ¬ ((cfg.workTape (regTapeIdx r) 0).val = 3 ∨ (cfg.workTape (regTapeIdx r) 0).val = 4) := by
          rw [hsym0]; unfold regTapeVal; split_ifs <;> omega
        let c1 := step (compile M K prog) (List.replicate n true) cfg
        have hh1 : c1.halted = none := by
          simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, hnot34_0]
        have hst1 : c1.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 10, s.mState, s.mHalted)) := by
          simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, hnot34_0, clampPC_self]
        have hout1 : c1.output = s.output := by
          simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, hnot34_0, hinv.output_eq]
        have hinp1 : c1.inputPos = s.inputPos + 1 := by
          have : c1.inputPos = cfg.inputPos + 1 := by
            simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, hnot34_0, Move.apply]
          rw [this, hinv.inputPos_eq]
        have hpos1 : c1.workPos = Function.update cfg.workPos (regTapeIdx r) 1 := by
          funext idx
          by_cases hidx : idx = regTapeIdx r
          · subst hidx; simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, hnot34_0, Move.apply]
          · simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, hnot34_0, Function.update_of_ne hidx, Move.apply]
        have hwt1_ne : ∀ idx, idx ≠ regTapeIdx r → c1.workTape idx = cfg.workTape idx := by
          intro idx hne; funext q
          by_cases hq : q = cfg.workPos idx
          · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, hnot34_0, Function.update_of_ne hne]
          · simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, hnot34_0, hq]
        have hwt1_r : ∀ q, (c1.workTape (regTapeIdx r) q).val =
            if q < 1 then (if q = 0 then 4 else 1) else regTapeVal (s.regs r) q := by
          intro q
          by_cases hq : q = 0
          · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, hnot34_0, mkRegSym]
          · have hnotlt : ¬ q < 1 := by omega
            simp [c1, step, hh0, compile, hst0, hprog_pc, hin_some, mkAct, hpos_r, hnot34_0, hq, hnotlt, hinv.reg_tape r q]
        have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh0
        have htrans_carry : ∀ (c : Config (compile M K prog)) (p : ℕ),
            c.halted = none →
            c.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 10, s.mState, s.mHalted)) →
            c.workPos (regTapeIdx r) = p → 0 < p →
            step (compile M K prog) (List.replicate n true) c =
              if (c.workTape (regTapeIdx r) p).val = 0 ∨ (c.workTape (regTapeIdx r) p).val = 1 then
                { c with
                  state := stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 11, s.mState, s.mHalted))
                  workPos := Function.update c.workPos (regTapeIdx r) (p - 1)
                  workTape := Function.update c.workTape (regTapeIdx r)
                    (fun q => if q = p then mkRegSym M 2 (by decide) else c.workTape (regTapeIdx r) q)
                  visited := c.visited ∪ Finset.univ.image (fun idx =>
                    (idx, Function.update c.workPos (regTapeIdx r) (p - 1) idx)) }
              else
                { c with
                  workPos := Function.update c.workPos (regTapeIdx r) (p + 1)
                  workTape := Function.update c.workTape (regTapeIdx r)
                    (fun q => if q = p then mkRegSym M 1 (by decide) else c.workTape (regTapeIdx r) q)
                  visited := c.visited ∪ Finset.univ.image (fun idx =>
                    (idx, Function.update c.workPos (regTapeIdx r) (p + 1) idx)) } := by
          intro c p chc hst' hpos' _
          have hne0 : ¬ ((10 : Fin 15).val = 0) := by decide
          have heq10 : (10 : Fin 15).val = 10 := rfl
          by_cases h01 : (c.workTape (regTapeIdx r) p).val = 0 ∨ (c.workTape (regTapeIdx r) p).val = 1
          · rw [if_pos h01]
            have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
                (regTapeIdx r) Move.left i).apply (c.workPos i)) = Function.update c.workPos (regTapeIdx r) (p - 1) := by
              funext i; by_cases h : i = regTapeIdx r
              · subst h; simp [Move.apply, hpos']
              · simp [Function.update_of_ne h, Move.apply]
            have hwt : (fun i q => if q = c.workPos i then
                Function.update (fun j => c.workTape j (c.workPos j)) (regTapeIdx r) (mkRegSym M 2 (by decide)) i
                else c.workTape i q) =
              Function.update c.workTape (regTapeIdx r)
                (fun q => if q = p then mkRegSym M 2 (by decide) else c.workTape (regTapeIdx r) q) := by
              funext i q; by_cases h : i = regTapeIdx r
              · subst h; simp [hpos']
              · simp only [Function.update_of_ne h]; split_ifs with hq <;> [subst hq; skip] <;> rfl
            unfold step; rw [chc]
            simp only [compile, hst', Equiv.symm_apply_apply, hprog_pc, mkAct, clampPC_self,
              hne0, eq_true heq10, ite_true, ite_false, hpos', h01, Move.apply, Option.toList_none, List.append_nil]
            exact config_ext rfl rfl hwp hwt rfl (congrArg (fun wp => c.visited ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp) rfl
          · rw [if_neg h01]
            have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
                (regTapeIdx r) Move.right i).apply (c.workPos i)) = Function.update c.workPos (regTapeIdx r) (p + 1) := by
              funext i; by_cases h : i = regTapeIdx r
              · subst h; simp [Move.apply, hpos']
              · simp [Function.update_of_ne h, Move.apply]
            have hwt : (fun i q => if q = c.workPos i then
                Function.update (fun j => c.workTape j (c.workPos j)) (regTapeIdx r) (mkRegSym M 1 (by decide)) i
                else c.workTape i q) =
              Function.update c.workTape (regTapeIdx r)
                (fun q => if q = p then mkRegSym M 1 (by decide) else c.workTape (regTapeIdx r) q) := by
              funext i q; by_cases h : i = regTapeIdx r
              · subst h; simp [hpos']
              · simp only [Function.update_of_ne h]; split_ifs with hq <;> [subst hq; skip] <;> rfl
            unfold step; rw [chc]
            simp only [compile, hst', Equiv.symm_apply_apply, hprog_pc, mkAct, clampPC_self,
              hne0, eq_true heq10, ite_true, ite_false, hpos', h01, Option.toList_none, List.append_nil]
            apply config_ext
            · simp only [hst']
            · simp [Move.apply]
            · exact hwp
            · exact hwt
            · rfl
            · exact congrArg (fun wp => c.visited ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp
            · rfl
        have htrans_rew : ∀ (c : Config (compile M K prog)),
            c.halted = none →
            c.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 11, s.mState, s.mHalted)) →
            (∀ p, (c.workTape (regTapeIdx r) p).val = regTapeVal (s.regs r + 1) p) →
            step (compile M K prog) (List.replicate n true) c =
              if c.workPos (regTapeIdx r) = 0 then
                { c with
                  state := stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 0, s.mState, s.mHalted))
                  visited := c.visited ∪ Finset.univ.image (fun idx => (idx, c.workPos idx)) }
              else
                { c with
                  workPos := Function.update c.workPos (regTapeIdx r) (c.workPos (regTapeIdx r) - 1)
                  visited := c.visited ∪ Finset.univ.image (fun idx =>
                    (idx, Function.update c.workPos (regTapeIdx r) (c.workPos (regTapeIdx r) - 1) idx)) } := by
          intro c chc hst' htp
          have hne0 : ¬ ((11 : Fin 15).val = 0) := by decide
          have hne10 : ¬ ((11 : Fin 15).val = 10) := by decide
          have hwt : (fun i q => if q = c.workPos i then c.workTape i (c.workPos i) else c.workTape i q) = c.workTape := by
            funext i q; split_ifs with hq <;> [subst hq; skip] <;> rfl
          by_cases hp0 : c.workPos (regTapeIdx r) = 0
          · have h3 : 3 ≤ (c.workTape (regTapeIdx r) (c.workPos (regTapeIdx r))).val := by
              rw [htp, hp0]; exact (regTapeVal_ge_three_iff _ _).mpr rfl
            rw [if_pos hp0]
            unfold step; rw [chc]
            simp only [compile, hst', Equiv.symm_apply_apply, hprog_pc, mkAct, clampPC_self,
              hne0, hne10, ite_true, ite_false, h3, Move.apply, Option.toList_none, List.append_nil]
            exact config_ext rfl rfl rfl hwt rfl rfl rfl
          · have h3 : ¬ (3 ≤ (c.workTape (regTapeIdx r) (c.workPos (regTapeIdx r))).val) := by
              rw [htp]; exact (regTapeVal_ge_three_iff _ _).not.mpr hp0
            rw [if_neg hp0]
            have hwp : (fun i => (Function.update (fun _ : Fin (K + M.workTapes) => Move.stay)
                (regTapeIdx r) Move.left i).apply (c.workPos i)) =
                Function.update c.workPos (regTapeIdx r) (c.workPos (regTapeIdx r) - 1) := by
              funext i; by_cases h : i = regTapeIdx r
              · subst h; simp [Move.apply]
              · simp [Function.update_of_ne h, Move.apply]
            unfold step; rw [chc]
            simp only [compile, hst', Equiv.symm_apply_apply, hprog_pc, mkAct, clampPC_self,
              hne0, hne10, ite_true, ite_false, h3, Move.apply, Option.toList_none, List.append_nil]
            exact config_ext rfl rfl hwp hwt rfl (congrArg (fun wp => c.visited ∪ Finset.univ.image (fun idx => (idx, wp idx))) hwp) rfl
        obtain ⟨k, hk⟩ := sim_inc_carry_gen (v := s.regs r) htrans_carry htrans_rew c1 1
          (by omega) (by simpa using hodd) hh1 hst1 (by rw [hpos1]; exact upd_reg_self _ _ _) hwt1_r hvc1
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        dsimp only at hk ⊢
        refine ⟨?_, iter_visited_mem hvc1 k⟩
        refine ⟨?_, hk.2.2.1.trans hout1, hk.2.2.2.1.trans hinp1, hinv.pc_le, fun _ => hk.2.1, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hreg_le_max1⟩ <;> try dsimp only [s1]
        · rw [hk.1, hnh]; rfl
        · intro r'
          rw [hk.2.2.2.2.1, hpos1, upd_reg_idem]
          by_cases hr' : r' = r
          · subst hr'; exact upd_reg_self _ _ _
          · rw [upd_reg_ne _ _ _ (fun h => hr' (regTapeIdx_inj h))]; exact hinv.reg_pos r'
        · intro r' q
          by_cases hr' : r' = r
          · subst hr'; rw [Function.update_self]; exact hk.2.2.2.2.2.2.1 q
          · rw [Function.update_of_ne hr']
            have hne : regTapeIdx (W := M.workTapes) r' ≠ regTapeIdx r := fun h => hr' (regTapeIdx_inj h)
            rw [hk.2.2.2.2.2.1 _ hne, hwt1_ne _ hne]; exact hinv.reg_tape r' q
        · intro r' q hm
          rcases hk.2.2.2.2.2.2.2 (regTapeIdx r') q hm with hm1 | ⟨heq, hqle⟩
          · rcases step_visited_cases hh0 hm1 with hm0 | rfl
            · have hle := hinv.reg_vis r' q hm0
              by_cases hr' : r' = r
              · subst hr'; rw [Function.update_self]
                have := log2_mono (le_max_left (s.maxReg r') (s.regs r' + 1)); omega
              · rw [Function.update_of_ne hr']; exact hle
            · change c1.workPos (regTapeIdx r') ≤ _
              rw [hpos1]
              by_cases hr' : r' = r
              · subst hr'; rw [upd_reg_self, Function.update_self]; omega
              · rw [upd_reg_ne _ _ _ (fun h => hr' (regTapeIdx_inj h)), Function.update_of_ne hr', hinv.reg_pos r']; omega
          · have hr' : r' = r := regTapeIdx_inj heq
            subst hr'; rw [Function.update_self]
            have := log2_mono (le_max_right (s.maxReg r') (s.regs r' + 1)); omega
        · intro i
          rw [hk.2.2.2.2.1, hpos1, upd_reg_idem, upd_reg_ne _ _ _ (regTapeIdx_ne_mTapeIdx r i).symm]
          exact hinv.m_pos i
        · intro i
          obtain ⟨L, hL1, hL2, hEnc⟩ := hinv.m_tape i
          refine ⟨L, hL1, hL2, ?_⟩
          rw [hk.2.2.2.2.2.1 _ (regTapeIdx_ne_mTapeIdx r i).symm, hwt1_ne _ (regTapeIdx_ne_mTapeIdx r i).symm]
          exact hEnc
        · intro i q hm
          rcases hk.2.2.2.2.2.2.2 (mTapeIdx i) q hm with hm1 | ⟨heq, _⟩
          · rcases step_visited_cases hh0 hm1 with hm0 | rfl
            · exact hinv.m_vis i q hm0
            · change c1.workPos (mTapeIdx i) ≤ _
              rw [hpos1, upd_reg_ne _ _ _ (regTapeIdx_ne_mTapeIdx r i).symm, hinv.m_pos i]
              have := hinv.m_pos_le i; omega
          · exact absurd heq.symm (regTapeIdx_ne_mTapeIdx r i)
    obtain ⟨k1, hinv1, hvc1⟩ := hstep1
    obtain ⟨k2, hinv2, hvc2⟩ := ih s1 (Nat.iterate (step (compile M K prog) (List.replicate n true)) k1 cfg)
      (by dsimp only [s1]; omega) hnh hinv1 hvc1 hprog
    refine ⟨k1 + k2, ?_⟩
    rw [iter_add]
    rw [hs1_eq] at hinv2
    exact ⟨hinv2, hvc2⟩

set_option maxHeartbeats 800000 in
private lemma sim_mStep {M : Machine} {K : ℕ} {prog : List (Instr K)} {n : ℕ}
    {s : RegState M K} {cfg : Config (compile M K prog)}
    {rInbit : Fin K} {onHalted : ℕ} {onStep : Option Bool → Move → ℕ}
    (hnh : s.halted = false)
    (hinv : SimInv M K prog s cfg)
    (hvc : ∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited)
    (hprog : prog[s.pc]? = some (.mStep rInbit onHalted onStep))
    (hoh : onHalted ≤ prog.length) (hos : ∀ o m, onStep o m ≤ prog.length) :
    ∃ k, let cfg' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k cfg
      SimInv M K prog (regStep M K prog n s) cfg' ∧
      (∀ idx, (idx, cfg'.workPos idx) ∈ cfg'.visited) := by
  have hpc_val : (clampPC prog.length s.pc).val = s.pc := by simp [clampPC, hinv.pc_le]
  have hprog_pc : prog[(clampPC prog.length s.pc).val]? = some (.mStep rInbit onHalted onStep) := by
    rw [hpc_val]; exact hprog
  have hh0 : cfg.halted = none := by have := hinv.halted_eq; rw [hnh] at this; exact this
  have hst0 := hinv.state_eq hnh
  refine ⟨1, ?_⟩
  simp only [Function.iterate_one]
  let c1 := step (compile M K prog) (List.replicate n true) cfg
  have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh0
  refine ⟨?_, hvc1⟩
  cases hmh : s.mHalted with
  | some b =>
    have hreg_eq : regStep M K prog n s = { s with pc := onHalted } := by
      simp [regStep, hnh, hprog, hmh]
    have hst0' : cfg.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 0, s.mState, some b)) := by
      rw [← hmh]; exact hst0
    have hwp1 : c1.workPos = cfg.workPos := by
      funext idx; simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct, Move.apply]
    have hwt1 : c1.workTape = cfg.workTape := by
      funext idx q
      by_cases hq : q = cfg.workPos idx
      · subst hq; simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct]
      · simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct, hq]
    rw [hreg_eq]
    refine ⟨?_, ?_, ?_, hoh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hinv.reg_le_max⟩ <;> try dsimp only
    · simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct, hnh]
    · simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct, hinv.output_eq]
    · simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct, Move.apply, hinv.inputPos_eq]
    · intro _; simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct, hmh]
    · intro r'; rw [hwp1]; exact hinv.reg_pos r'
    · intro r' q; rw [hwt1]; exact hinv.reg_tape r' q
    · intro r' q hm
      rcases step_visited_cases hh0 hm with hm0 | rfl
      · exact hinv.reg_vis r' q hm0
      · change c1.workPos (regTapeIdx r') ≤ _; rw [hwp1, hinv.reg_pos r']; omega
    · intro i; rw [hwp1]; exact hinv.m_pos i
    · intro i; rw [hwt1]; exact hinv.m_tape i
    · intro i q hm
      rcases step_visited_cases hh0 hm with hm0 | rfl
      · exact hinv.m_vis i q hm0
      · change c1.workPos (mTapeIdx i) ≤ _; rw [hwp1, hinv.m_pos i]; have := hinv.m_pos_le i; omega
  | none =>
    have hst0' : cfg.state = stateEquiv M prog.length (Sum.inr (clampPC prog.length s.pc, 0, s.mState, none)) := by
      rw [← hmh]; exact hst0
    have hin_eq : (if (cfg.workTape (regTapeIdx rInbit) (cfg.workPos (regTapeIdx rInbit))).val = 3
        then none else some true) = (if s.regs rInbit = 0 then none else some true) := by
      simp only [hinv.reg_pos rInbit, hinv.reg_tape rInbit 0, regTapeVal_zero_iff]
    have hdec_eq : (fun i => decodeMSym M (cfg.workTape (mTapeIdx i) (cfg.workPos (mTapeIdx i)))) =
        (fun i => s.mTape i (s.mPos i)) := by
      funext i
      obtain ⟨L, _, _, hEnc⟩ := hinv.m_tape i
      rw [hinv.m_pos i]
      by_cases hp0 : s.mPos i = 0
      · rw [hp0, hEnc.1, decodeMSym_zeroPos]
      · by_cases hle : s.mPos i ≤ L
        · rw [hEnc.2.1 (s.mPos i) (by omega) hle, decodeMSym_pos]
        · have hgt := hEnc.2.2 (s.mPos i) (by omega)
          have hzero : cfg.workTape (mTapeIdx i) (s.mPos i) = ⟨0, by change 0 < symCount M; unfold symCount; omega⟩ := Fin.ext hgt.1
          rw [hzero, decodeMSym_zero, hgt.2]
    set a := M.transition s.mState (if s.regs rInbit = 0 then none else some true) (fun i => s.mTape i (s.mPos i))
    have hreg_eq : regStep M K prog n s =
        { s with
          pc := onStep a.output a.inputMove
          mState := a.nextState
          mPos := fun i => (a.workMove i).apply (s.mPos i)
          mTape := fun i p => if p = s.mPos i then a.write i else s.mTape i p
          mHalted := a.halt
          mMaxPos := fun i => max (s.mMaxPos i) ((a.workMove i).apply (s.mPos i)) } := by
      simp [regStep, hnh, hprog, hmh, a]
    have hwp_reg : ∀ r' : Fin K, c1.workPos (regTapeIdx r') = 0 := by
      intro r'
      have hlt : (regTapeIdx (W := M.workTapes) r').val < K := r'.isLt
      simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct, hlt, Move.apply, hinv.reg_pos r']
    have hwp_m : ∀ i : Fin M.workTapes, c1.workPos (mTapeIdx i) = (a.workMove i).apply (s.mPos i) := by
      intro i
      have hnot : ¬ (mTapeIdx (K := K) i).val < K := by simp [mTapeIdx]
      have hsub : (⟨(mTapeIdx (K := K) i).val - K, by simp [mTapeIdx]⟩ : Fin M.workTapes) = i := by
        ext; simp [mTapeIdx]
      dsimp only [c1]; unfold step; rw [hh0]
      simp only [compile, hst0', Equiv.symm_apply_apply, hprog_pc, hin_eq, hdec_eq,
        mkAct, hnot, ↓reduceDIte, hsub, hinv.m_pos i]
      rfl
    have hwt_reg : ∀ r' : Fin K, c1.workTape (regTapeIdx r') = cfg.workTape (regTapeIdx r') := by
      intro r'; funext q
      have hlt : (regTapeIdx (W := M.workTapes) r').val < K := r'.isLt
      by_cases hq : q = cfg.workPos (regTapeIdx r')
      · subst hq; simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct, hlt]
      · simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct, hq]
    have hwt_m : ∀ i : Fin M.workTapes, ∀ q,
        c1.workTape (mTapeIdx i) q =
          if q = s.mPos i then
            if M.symbolCount < (cfg.workTape (mTapeIdx i) (s.mPos i)).val then mkMSym0 M (a.write i)
            else mkMSymPos M (a.write i)
          else cfg.workTape (mTapeIdx i) q := by
      intro i q
      have hnot : ¬ (mTapeIdx (K := K) i).val < K := by simp [mTapeIdx]
      have hsub : (⟨(mTapeIdx (K := K) i).val - K, by simp [mTapeIdx]⟩ : Fin M.workTapes) = i := by
        ext; simp [mTapeIdx]
      dsimp only [c1]; unfold step; rw [hh0]
      simp only [compile, hst0', Equiv.symm_apply_apply, hprog_pc, hin_eq, hdec_eq,
        mkAct, hnot, ↓reduceDIte, hsub, hinv.m_pos i]
      rfl
    rw [hreg_eq]
    refine ⟨?_, ?_, ?_, hos a.output a.inputMove, ?_, hwp_reg, ?_, ?_, hwp_m, ?_, ?_, ?_, hinv.reg_le_max⟩ <;> try dsimp only
    · simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct, hnh]
    · simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct, hinv.output_eq]
    · simp [c1, step, hh0, compile, hst0', hprog_pc, mkAct, Move.apply, hinv.inputPos_eq]
    · intro _
      unfold step; rw [hh0]
      simp only [compile, hst0', Equiv.symm_apply_apply, hprog_pc, hin_eq, hdec_eq, mkAct]
      rfl
    · intro r' q; rw [hwt_reg r']; exact hinv.reg_tape r' q
    · intro r' q hm
      rcases step_visited_cases hh0 hm with hm0 | rfl
      · exact hinv.reg_vis r' q hm0
      · change c1.workPos (regTapeIdx r') ≤ _; rw [hwp_reg r']; omega
    · intro i
      obtain ⟨L, hL1, hL2, hEnc⟩ := hinv.m_tape i
      refine ⟨max L (s.mPos i), ?_, ?_, ?_, ?_, ?_⟩
      · have := hinv.m_pos_le i; omega
      · cases a.workMove i <;> simp [Move.apply] <;> omega
      · rw [hwt_m i 0]; dsimp only
        by_cases hp0 : s.mPos i = 0
        · rw [if_pos hp0.symm, if_pos hp0.symm, hp0, hEnc.1, if_pos (by simp [mkMSym0]; omega)]
        · rw [if_neg (Ne.symm hp0), if_neg (Ne.symm hp0), hEnc.1]
      · intro q hq0 hqle
        rw [hwt_m i q]; dsimp only
        by_cases hqp : q = s.mPos i
        · subst hqp
          have hgt : ¬ M.symbolCount < (cfg.workTape (mTapeIdx i) (s.mPos i)).val :=
            (mTapeEnc_gt_iff hEnc (s.mPos i)).not.mpr (by omega)
          rw [if_pos rfl, if_neg hgt, if_pos rfl]
        · rw [if_neg hqp, if_neg hqp]
          have hqleL : q ≤ L := by omega
          exact hEnc.2.1 q hq0 hqleL
      · intro q hqgt
        rw [hwt_m i q, if_neg (by omega)]
        dsimp only
        rw [if_neg (by omega)]
        exact hEnc.2.2 q (by omega)
    · intro i q hm
      rcases step_visited_cases hh0 hm with hm0 | rfl
      · have := hinv.m_vis i q hm0; omega
      · change c1.workPos (mTapeIdx i) ≤ _; rw [hwp_m i]; omega
    · intro i; exact le_max_right _ _

set_option maxHeartbeats 800000 in
private lemma sim_step {M : Machine} {K : ℕ} {prog : List (Instr K)} {n : ℕ}
    (hvalid : ProgValid prog)
    {s : RegState M K} {cfg : Config (compile M K prog)}
    (hinv : SimInv M K prog s cfg)
    (hvc : ∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited) :
    ∃ k, let cfg' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k cfg
      SimInv M K prog (regStep M K prog n s) cfg' ∧
      (∀ idx, (idx, cfg'.workPos idx) ∈ cfg'.visited) := by
  by_cases hh : s.halted = true
  · refine ⟨0, ?_⟩
    simp [regStep, hh, hinv, hvc]
  · have hnh : s.halted = false := by cases h : s.halted <;> simp_all
    have hpc_val : (clampPC prog.length s.pc).val = s.pc := by simp [clampPC, hinv.pc_le]
    have hh0 : cfg.halted = none := by have := hinv.halted_eq; rw [hnh] at this; exact this
    have hst0 := hinv.state_eq hnh
    cases hprog : prog[s.pc]? with
    | none =>
      have hprog_pc : prog[(clampPC prog.length s.pc).val]? = none := by rw [hpc_val]; exact hprog
      refine ⟨1, ?_⟩; simp only [Function.iterate_one]
      let c1 := step (compile M K prog) (List.replicate n true) cfg
      have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh0
      have hwp1 : c1.workPos = cfg.workPos := by
        funext idx; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, Move.apply]
      have hwt1 : c1.workTape = cfg.workTape := by
        funext idx q; by_cases hq : q = cfg.workPos idx
        · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct]
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hq]
      refine ⟨?_, hvc1⟩
      have hreg_eq : regStep M K prog n s = { s with halted := true } := by simp [regStep, hnh, hprog]
      rw [hreg_eq]
      refine ⟨?_, ?_, ?_, hinv.pc_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hinv.reg_le_max⟩ <;> try dsimp only
      · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct]
      · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hinv.output_eq]
      · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, Move.apply, hinv.inputPos_eq]
      · intro h; simp at h
      · intro r'; rw [hwp1]; exact hinv.reg_pos r'
      · intro r' q; rw [hwt1]; exact hinv.reg_tape r' q
      · intro r' q hm
        rcases step_visited_cases hh0 hm with hm0 | rfl
        · exact hinv.reg_vis r' q hm0
        · change c1.workPos (regTapeIdx r') ≤ _; rw [hwp1, hinv.reg_pos r']; omega
      · intro i; rw [hwp1]; exact hinv.m_pos i
      · intro i; rw [hwt1]; exact hinv.m_tape i
      · intro i q hm
        rcases step_visited_cases hh0 hm with hm0 | rfl
        · exact hinv.m_vis i q hm0
        · change c1.workPos (mTapeIdx i) ≤ _; rw [hwp1, hinv.m_pos i]; have := hinv.m_pos_le i; omega
    | some ins =>
      have hins_mem : ins ∈ prog := List.mem_of_getElem? hprog
      have hins_valid := hvalid ins hins_mem
      cases ins with
      | halt =>
        have hprog_pc : prog[(clampPC prog.length s.pc).val]? = some .halt := by rw [hpc_val]; exact hprog
        refine ⟨1, ?_⟩; simp only [Function.iterate_one]
        let c1 := step (compile M K prog) (List.replicate n true) cfg
        have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh0
        have hwp1 : c1.workPos = cfg.workPos := by
          funext idx; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, Move.apply]
        have hwt1 : c1.workTape = cfg.workTape := by
          funext idx q; by_cases hq : q = cfg.workPos idx
          · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct]
          · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hq]
        refine ⟨?_, hvc1⟩
        have hreg_eq : regStep M K prog n s = { s with halted := true } := by simp [regStep, hnh, hprog]
        rw [hreg_eq]
        refine ⟨?_, ?_, ?_, hinv.pc_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hinv.reg_le_max⟩ <;> try dsimp only
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct]
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hinv.output_eq]
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, Move.apply, hinv.inputPos_eq]
        · intro h; simp at h
        · intro r'; rw [hwp1]; exact hinv.reg_pos r'
        · intro r' q; rw [hwt1]; exact hinv.reg_tape r' q
        · intro r' q hm
          rcases step_visited_cases hh0 hm with hm0 | rfl
          · exact hinv.reg_vis r' q hm0
          · change c1.workPos (regTapeIdx r') ≤ _; rw [hwp1, hinv.reg_pos r']; omega
        · intro i; rw [hwp1]; exact hinv.m_pos i
        · intro i; rw [hwt1]; exact hinv.m_tape i
        · intro i q hm
          rcases step_visited_cases hh0 hm with hm0 | rfl
          · exact hinv.m_vis i q hm0
          · change c1.workPos (mTapeIdx i) ≤ _; rw [hwp1, hinv.m_pos i]; have := hinv.m_pos_le i; omega
      | emit b next =>
        have hprog_pc : prog[(clampPC prog.length s.pc).val]? = some (.emit b next) := by rw [hpc_val]; exact hprog
        refine ⟨1, ?_⟩; simp only [Function.iterate_one]
        let c1 := step (compile M K prog) (List.replicate n true) cfg
        have hvc1 : ∀ idx, (idx, c1.workPos idx) ∈ c1.visited := step_visited_mem hh0
        have hwp1 : c1.workPos = cfg.workPos := by
          funext idx; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, Move.apply]
        have hwt1 : c1.workTape = cfg.workTape := by
          funext idx q; by_cases hq : q = cfg.workPos idx
          · subst hq; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct]
          · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hq]
        refine ⟨?_, hvc1⟩
        have hreg_eq : regStep M K prog n s = { s with pc := next, output := s.output ++ [b] } := by
          simp [regStep, hnh, hprog]
        rw [hreg_eq]
        refine ⟨?_, ?_, ?_, hins_valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.m_pos_le, hinv.reg_le_max⟩ <;> try dsimp only
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hnh]
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, hinv.output_eq]
        · simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct, Move.apply, hinv.inputPos_eq]
        · intro _; simp [c1, step, hh0, compile, hst0, hprog_pc, mkAct]
        · intro r'; rw [hwp1]; exact hinv.reg_pos r'
        · intro r' q; rw [hwt1]; exact hinv.reg_tape r' q
        · intro r' q hm
          rcases step_visited_cases hh0 hm with hm0 | rfl
          · exact hinv.reg_vis r' q hm0
          · change c1.workPos (regTapeIdx r') ≤ _; rw [hwp1, hinv.reg_pos r']; omega
        · intro i; rw [hwp1]; exact hinv.m_pos i
        · intro i; rw [hwt1]; exact hinv.m_tape i
        · intro i q hm
          rcases step_visited_cases hh0 hm with hm0 | rfl
          · exact hinv.m_vis i q hm0
          · change c1.workPos (mTapeIdx i) ≤ _; rw [hwp1, hinv.m_pos i]; have := hinv.m_pos_le i; omega
      | inc r next =>
        exact sim_inc hins_valid hnh hprog hinv hvc
      | dec r z p =>
        exact sim_dec hnh hinv hvc hprog hins_valid.1 hins_valid.2
      | readInput r next =>
        exact sim_readInput hins_valid (n - s.inputPos) s cfg rfl hnh hinv hvc hprog
      | mReset next =>
        exact sim_mReset hins_valid hnh hprog hinv hvc
      | mStep rInbit oh os =>
        exact sim_mStep hnh hinv hvc hprog hins_valid.1 hins_valid.2

private lemma sim_run_from {M : Machine} {K : ℕ} {prog : List (Instr K)} {n : ℕ}
    (hvalid : ProgValid prog) :
    ∀ (t : ℕ) (s : RegState M K) (cfg : Config (compile M K prog)),
      SimInv M K prog s cfg →
      (∀ idx, (idx, cfg.workPos idx) ∈ cfg.visited) →
      ∃ k, let cfg' := Nat.iterate (step (compile M K prog) (List.replicate n true)) k cfg
        SimInv M K prog (regRun M K prog n t s) cfg' ∧
        (∀ idx, (idx, cfg'.workPos idx) ∈ cfg'.visited) := by
  intro t
  induction t with
  | zero =>
    intro s cfg hinv hvc
    exact ⟨0, hinv, hvc⟩
  | succ t ih =>
    intro s cfg hinv hvc
    obtain ⟨k1, hinv1, hvc1⟩ := sim_step hvalid hinv hvc
    obtain ⟨k2, hinv2, hvc2⟩ := ih (regStep M K prog n s)
      (Nat.iterate (step (compile M K prog) (List.replicate n true)) k1 cfg) hinv1 hvc1
    refine ⟨k1 + k2, ?_⟩
    rw [iter_add]
    exact ⟨hinv2, hvc2⟩

private lemma compile_correct {M : Machine} {K : ℕ} {prog : List (Instr K)} {n : ℕ}
    (hvalid : ProgValid prog) (t : ℕ)
    (hhalt : (regRun M K prog n t (initRegState M K)).halted = true) :
    ∃ k, let a := run (compile M K prog) (List.replicate n true) k
      a.halted = some true ∧
      a.output = (regRun M K prog n t (initRegState M K)).output ∧
      a.visited.card ≤
        (∑ r : Fin K, (Nat.log2 ((regRun M K prog n t (initRegState M K)).maxReg r) + 2)) +
        (∑ i : Fin M.workTapes, ((regRun M K prog n t (initRegState M K)).mMaxPos i + 2)) := by
  have hinv0 := sim_init M K prog n
  have hvc0 : ∀ idx, (idx, (run (compile M K prog) (List.replicate n true) 1).workPos idx) ∈
      (run (compile M K prog) (List.replicate n true) 1).visited :=
    workPos_mem_visited (compile M K prog) (List.replicate n true) 1
  obtain ⟨k1, hinv1, _⟩ := sim_run_from hvalid t (initRegState M K)
    (run (compile M K prog) (List.replicate n true) 1) hinv0 hvc0
  refine ⟨1 + k1, ?_⟩
  have hrun : run (compile M K prog) (List.replicate n true) (1 + k1) =
      Nat.iterate (step (compile M K prog) (List.replicate n true)) k1
        (run (compile M K prog) (List.replicate n true) 1) :=
    run_add (compile M K prog) (List.replicate n true) 1 k1
  rw [hrun]
  refine ⟨?_, hinv1.output_eq, visited_card_le_of_simInv hinv1⟩
  have := hinv1.halted_eq
  rw [hhalt] at this
  exact this


/-! ### Part C1: Relocatable Register-Machine Block Combinators & Pure Arithmetic Blocks -/

private lemma regRun_add (M : Machine) (K : ℕ) (prog : List (Instr K)) (n a b : ℕ)
    (s : RegState M K) :
    regRun M K prog n (a + b) s = regRun M K prog n b (regRun M K prog n a s) := by
  induction a generalizing s with
  | zero => simp [regRun]
  | succ a ih =>
    rw [Nat.succ_add, regRun, regRun]
    exact ih (regStep M K prog n s)

private def shiftInstr {K : ℕ} (off : ℕ) : Instr K → Instr K
  | .inc r next => .inc r (next + off)
  | .dec r z p => .dec r (z + off) (p + off)
  | .emit b next => .emit b (next + off)
  | .readInput r next => .readInput r (next + off)
  | .mReset next => .mReset (next + off)
  | .mStep r oh os => .mStep r (oh + off) (fun o m => os o m + off)
  | .halt => .halt

private lemma shiftInstr_zero {K : ℕ} (ins : Instr K) : shiftInstr 0 ins = ins := by
  cases ins <;> simp [shiftInstr]

private lemma shiftInstr_add {K : ℕ} (a b : ℕ) (ins : Instr K) :
    shiftInstr a (shiftInstr b ins) = shiftInstr (b + a) ins := by
  cases ins <;> simp [shiftInstr, Nat.add_assoc]

private def shiftProg {K : ℕ} (off : ℕ) (p : List (Instr K)) : List (Instr K) :=
  p.map (shiftInstr off)

private lemma shiftProg_length {K : ℕ} (off : ℕ) (p : List (Instr K)) :
    (shiftProg off p).length = p.length := List.length_map _

private def Embeds {K : ℕ} (sub prog : List (Instr K)) (off : ℕ) : Prop :=
  ∀ i, i < sub.length → prog[off + i]? = (sub[i]?).map (shiftInstr off)

private lemma Embeds_refl {K : ℕ} (p : List (Instr K)) : Embeds p p 0 := by
  intro i hi
  rw [Nat.zero_add]
  cases p[i]? <;> simp [shiftInstr_zero]

private lemma Embeds_append_left {K : ℕ} (p q : List (Instr K)) : Embeds p (p ++ q) 0 := by
  intro i hi
  rw [Nat.zero_add, List.getElem?_append_left hi]
  cases p[i]? <;> simp [shiftInstr_zero]

private lemma Embeds_append_shift_right {K : ℕ} (p q : List (Instr K)) :
    Embeds q (p ++ shiftProg p.length q) p.length := by
  intro i hi
  have hge : p.length ≤ p.length + i := Nat.le_add_right _ _
  rw [List.getElem?_append_right hge, Nat.add_sub_cancel_left]
  unfold shiftProg
  rw [List.getElem?_map]

private lemma Embeds_cons_shift {K : ℕ} (a : Instr K) (p q : List (Instr K)) :
    Embeds p (a :: (shiftProg 1 p ++ q)) 1 := by
  intro i hi
  have h1 : 1 + i = i + 1 := Nat.add_comm 1 i
  rw [h1, List.getElem?_cons_succ, List.getElem?_append_left (by rw [shiftProg_length]; exact hi)]
  unfold shiftProg
  rw [List.getElem?_map]

private lemma regStep_embed {M : Machine} {K : ℕ} {sub prog : List (Instr K)} {off n : ℕ}
    (hemb : Embeds sub prog off) {s : RegState M K}
    (hnh : s.halted = false) (hpc : s.pc < sub.length) :
    regStep M K prog n { s with pc := off + s.pc } =
      { regStep M K sub n s with pc := off + (regStep M K sub n s).pc } := by
  have hget : prog[off + s.pc]? = (sub[s.pc]?).map (shiftInstr off) := hemb s.pc hpc
  have hsome : ∃ ins, sub[s.pc]? = some ins := ⟨sub[s.pc]'hpc, List.getElem?_eq_getElem hpc⟩
  obtain ⟨ins, hins⟩ := hsome
  rw [hins] at hget
  unfold regStep
  simp only [hnh, Bool.false_eq_true, ↓reduceIte, hget, hins, Option.map_some]
  cases ins with
  | inc r next =>
    simp only [shiftInstr, Nat.add_comm]
  | dec r z p =>
    simp only [shiftInstr]
    split_ifs <;> simp [Nat.add_comm]
  | emit b next =>
    simp only [shiftInstr, Nat.add_comm]
  | readInput r next =>
    simp only [shiftInstr, Nat.add_comm]
  | mReset next =>
    simp only [shiftInstr, Nat.add_comm]
  | mStep r oh os =>
    simp only [shiftInstr]
    cases s.mHalted <;> simp [Nat.add_comm]
  | halt =>
    simp only [shiftInstr]

private lemma regRun_embed {M : Machine} {K : ℕ} {sub prog : List (Instr K)} {off n : ℕ}
    (hemb : Embeds sub prog off) :
    ∀ (t : ℕ) (s : RegState M K),
      (∀ k < t, (regRun M K sub n k s).pc < sub.length ∧ (regRun M K sub n k s).halted = false) →
      regRun M K prog n t { s with pc := off + s.pc } =
        { regRun M K sub n t s with pc := off + (regRun M K sub n t s).pc } := by
  intro t
  induction t with
  | zero =>
    intro s _
    rfl
  | succ t ih =>
    intro s hlt
    have h0 := hlt 0 (Nat.zero_lt_succ t)
    simp only [regRun] at h0 ⊢
    rw [regStep_embed hemb h0.2 h0.1]
    exact ih (regStep M K sub n s) (fun k hk => by
      have := hlt (k + 1) (Nat.succ_lt_succ hk)
      simpa [regRun] using this)

private def ProgExec (M : Machine) (K : ℕ) (sub : List (Instr K)) (n : ℕ)
    (s s' : RegState M K) : Prop :=
  s.pc = 0 ∧ s.halted = false ∧
  ∃ t, regRun M K sub n t s = s' ∧ s'.pc = sub.length ∧ s'.halted = false ∧
    ∀ k < t, (regRun M K sub n k s).pc < sub.length ∧ (regRun M K sub n k s).halted = false

private lemma ProgExec_embed_run {M : Machine} {K : ℕ} {sub prog : List (Instr K)} {off n : ℕ}
    {s s' : RegState M K} (hemb : Embeds sub prog off) (hex : ProgExec M K sub n s s') :
    ∃ t, regRun M K prog n t { s with pc := off } = { s' with pc := off + sub.length } ∧
      ∀ k < t, (regRun M K prog n k { s with pc := off }).pc < off + sub.length ∧
        (regRun M K prog n k { s with pc := off }).halted = false := by
  obtain ⟨hpc0, _, t, hrun, hpc', _, hlt⟩ := hex
  refine ⟨t, ?_, ?_⟩
  · have h1 := regRun_embed hemb t s hlt
    rw [hpc0, Nat.add_zero] at h1
    rw [h1, hrun, hpc']
  · intro k hk
    have hsub : ∀ j < k, (regRun M K sub n j s).pc < sub.length ∧
        (regRun M K sub n j s).halted = false := fun j hj => hlt j (lt_trans hj hk)
    have h1 := regRun_embed hemb k s hsub
    rw [hpc0, Nat.add_zero] at h1
    rw [h1]
    have hlt_k := hlt k hk
    exact ⟨Nat.add_lt_add_left hlt_k.1 off, hlt_k.2⟩

private lemma ProgExec_empty (M : Machine) (K n : ℕ) (s : RegState M K)
    (hpc : s.pc = 0) (hnh : s.halted = false) :
    ProgExec M K [] n s s :=
  ⟨hpc, hnh, 0, rfl, hpc, hnh, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

private def bSeq {K : ℕ} (p q : List (Instr K)) : List (Instr K) :=
  p ++ shiftProg p.length q

private lemma bSeq_length {K : ℕ} (p q : List (Instr K)) :
    (bSeq p q).length = p.length + q.length := by
  simp [bSeq, shiftProg_length]

private lemma ProgValid_bSeq {K : ℕ} {p q : List (Instr K)}
    (hp : ProgValid p) (hq : ProgValid q) : ProgValid (bSeq p q) := by
  intro ins hins
  rw [bSeq, List.mem_append] at hins
  rcases hins with h1 | h2
  · have hv := hp ins h1
    rw [bSeq_length]
    cases ins <;> dsimp only at hv ⊢ <;> try omega
    · exact ⟨by omega, fun o m => by have := hv.2 o m; omega⟩
  · unfold shiftProg at h2
    rw [List.mem_map] at h2
    obtain ⟨ins0, hins0, rfl⟩ := h2
    have hv := hq ins0 hins0
    rw [bSeq_length]
    cases ins0 <;> dsimp only [shiftInstr] at hv ⊢ <;> try omega
    · exact ⟨by omega, fun o m => by have := hv.2 o m; omega⟩

private lemma ProgExec_bSeq {M : Machine} {K n : ℕ} {p q : List (Instr K)}
    {s s1 s2 : RegState M K}
    (hp : ProgExec M K p n s s1)
    (hq : ProgExec M K q n { s1 with pc := 0 } s2) :
    ProgExec M K (bSeq p q) n s { s2 with pc := p.length + q.length } := by
  have hembP : Embeds p (bSeq p q) 0 := Embeds_append_left p _
  have hembQ : Embeds q (bSeq p q) p.length := Embeds_append_shift_right p q
  obtain ⟨t1, hrun1, hlt1⟩ := ProgExec_embed_run hembP hp
  obtain ⟨t2, hrun2, hlt2⟩ := ProgExec_embed_run hembQ hq
  have hs0 : { s with pc := 0 } = s := by cases s; cases hp.1; rfl
  rw [hs0] at hrun1 hlt1
  have hs1 : { s1 with pc := 0 + p.length } = { s1 with pc := p.length } := by simp
  rw [hs1] at hrun1
  have hs1' : { { s1 with pc := 0 } with pc := p.length } = { s1 with pc := p.length } := rfl
  rw [hs1'] at hrun2 hlt2
  refine ⟨hp.1, hp.2.1, t1 + t2, ?_, ?_, hq.2.2.choose_spec.2.2.1, ?_⟩
  · rw [regRun_add, hrun1, hrun2]
  · simp [bSeq_length]
  · intro k hk
    by_cases hlt : k < t1
    · have hk1 := hlt1 k hlt
      exact ⟨by rw [bSeq_length]; omega, hk1.2⟩
    · have hk2 : k - t1 < t2 := by omega
      have hk_eq : k = t1 + (k - t1) := by omega
      rw [hk_eq, regRun_add, hrun1]
      have hk2' := hlt2 (k - t1) hk2
      exact ⟨by rw [bSeq_length]; exact hk2'.1, hk2'.2⟩

-- Single-instruction blocks
private def bInc {K : ℕ} (r : Fin K) : List (Instr K) := [.inc r 1]
private def bEmit {K : ℕ} (b : Bool) : List (Instr K) := [.emit b 1]
private def bReadInput {K : ℕ} (r : Fin K) : List (Instr K) := [.readInput r 1]
private def bMReset {K : ℕ} : List (Instr K) := [.mReset 1]

private lemma ProgValid_bInc {K : ℕ} (r : Fin K) : ProgValid (bInc r) := by
  intro ins hins; simp [bInc] at hins; subst hins; simp [bInc]

private lemma ProgValid_bEmit {K : ℕ} (b : Bool) : ProgValid (bEmit (K := K) b) := by
  intro ins hins; simp [bEmit] at hins; subst hins; simp [bEmit]

private lemma ProgValid_bReadInput {K : ℕ} (r : Fin K) : ProgValid (bReadInput r) := by
  intro ins hins; simp [bReadInput] at hins; subst hins; simp [bReadInput]

private lemma ProgValid_bMReset {K : ℕ} : ProgValid (bMReset (K := K)) := by
  intro ins hins; simp [bMReset] at hins; subst hins; simp [bMReset]

private lemma ProgExec_bInc {M : Machine} {K n : ℕ} (r : Fin K) (s : RegState M K)
    (hpc : s.pc = 0) (hnh : s.halted = false) :
    ProgExec M K (bInc r) n s
      { s with
        pc := 1
        regs := Function.update s.regs r (s.regs r + 1)
        maxReg := Function.update s.maxReg r (max (s.maxReg r) (s.regs r + 1)) } := by
  refine ⟨hpc, hnh, 1, ?_, rfl, hnh, ?_⟩
  · simp [regRun, regStep, hnh, hpc, bInc]
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [regRun, hpc, hnh, bInc]

private lemma ProgExec_bEmit {M : Machine} {K n : ℕ} (b : Bool) (s : RegState M K)
    (hpc : s.pc = 0) (hnh : s.halted = false) :
    ProgExec M K (bEmit b) n s { s with pc := 1, output := s.output ++ [b] } := by
  refine ⟨hpc, hnh, 1, ?_, rfl, hnh, ?_⟩
  · simp [regRun, regStep, hnh, hpc, bEmit]
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [regRun, hpc, hnh, bEmit]

private lemma ProgExec_bReadInput {M : Machine} {K n : ℕ} (r : Fin K) (s : RegState M K)
    (hpc : s.pc = 0) (hnh : s.halted = false) :
    ProgExec M K (bReadInput r) n s
      { s with
        pc := 1
        inputPos := max s.inputPos n
        regs := Function.update s.regs r (s.regs r + (n - s.inputPos))
        maxReg := Function.update s.maxReg r (max (s.maxReg r) (s.regs r + (n - s.inputPos))) } := by
  refine ⟨hpc, hnh, 1, ?_, rfl, hnh, ?_⟩
  · simp [regRun, regStep, hnh, hpc, bReadInput]
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [regRun, hpc, hnh, bReadInput]

private lemma ProgExec_bMReset {M : Machine} {K n : ℕ} (s : RegState M K)
    (hpc : s.pc = 0) (hnh : s.halted = false) :
    ProgExec M K bMReset n s
      { s with
        pc := 1
        mState := M.startState
        mPos := fun _ => 0
        mTape := fun _ _ => M.blankSymbol
        mHalted := none } := by
  refine ⟨hpc, hnh, 1, ?_, rfl, hnh, ?_⟩
  · simp [regRun, regStep, hnh, hpc, bMReset]
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [regRun, hpc, hnh, bMReset]

-- bLoopDec: while r > 0 { r--; body }
private def bLoopDec {K : ℕ} (r : Fin K) (body : List (Instr K)) : List (Instr K) :=
  .dec r (body.length + 2) 1 :: (shiftProg 1 body ++ [.dec r (body.length + 2) 1])

private lemma bLoopDec_length {K : ℕ} (r : Fin K) (body : List (Instr K)) :
    (bLoopDec r body).length = body.length + 2 := by
  simp [bLoopDec, shiftProg_length]

private lemma ProgValid_bLoopDec {K : ℕ} (r : Fin K) {body : List (Instr K)}
    (hb : ProgValid body) : ProgValid (bLoopDec r body) := by
  intro ins hins
  rw [bLoopDec, List.mem_cons, List.mem_append, List.mem_singleton] at hins
  rw [bLoopDec_length]
  rcases hins with rfl | h1 | rfl
  · dsimp only; omega
  · unfold shiftProg at h1
    rw [List.mem_map] at h1
    obtain ⟨ins0, hins0, rfl⟩ := h1
    have hv := hb ins0 hins0
    cases ins0 <;> dsimp only [shiftInstr] at hv ⊢ <;> try omega
    · exact ⟨by omega, fun o m => by have := hv.2 o m; omega⟩
  · dsimp only; omega

private lemma ProgExec_bLoopDec_zero {M : Machine} {K n : ℕ} (r : Fin K) (body : List (Instr K))
    (s : RegState M K) (hpc : s.pc = 0) (hnh : s.halted = false) (hr : s.regs r = 0) :
    ProgExec M K (bLoopDec r body) n s { s with pc := body.length + 2 } := by
  refine ⟨hpc, hnh, 1, ?_, ?_, hnh, ?_⟩
  · simp [regRun, regStep, hnh, hpc, bLoopDec, hr]
  · simp [bLoopDec_length]
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [regRun, hpc, hnh, bLoopDec_length]

private lemma ProgExec_bLoopDec_pos {M : Machine} {K n : ℕ} (r : Fin K) (body : List (Instr K))
    {s s1 s2 : RegState M K} (hpc : s.pc = 0) (hnh : s.halted = false) (hr : 0 < s.regs r)
    (hbody : ProgExec M K body n
      { s with pc := 0, regs := Function.update s.regs r (s.regs r - 1) } s1)
    (hrest : ProgExec M K (bLoopDec r body) n { s1 with pc := 0 } s2) :
    ProgExec M K (bLoopDec r body) n s s2 := by
  let P := bLoopDec r body
  have hP0 : P[0]? = some (.dec r (body.length + 2) 1) := rfl
  have hPend : P[1 + body.length]? = some (.dec r (body.length + 2) 1) := by
    have h1 : 1 + body.length = body.length + 1 := Nat.add_comm 1 _
    rw [h1]
    simp [P, bLoopDec, shiftProg_length]
  have hemb : Embeds body P 1 := Embeds_cons_shift _ body _
  obtain ⟨tB, hrunB, hltB⟩ := ProgExec_embed_run hemb hbody
  obtain ⟨_, hnh1, tR, hrunR, hpc2, hnh2, hltR⟩ := hrest
  have hrne : s.regs r ≠ 0 := by omega
  have hstep0 : regStep M K P n s = { s with pc := 1, regs := Function.update s.regs r (s.regs r - 1) } := by
    simp [regStep, hnh, hpc, hP0, hrne]
  have hstep_end_eq : ∀ u : RegState M K, u.halted = false →
      regStep M K P n { u with pc := 1 + body.length } = regStep M K P n { u with pc := 0 } := by
    intro u huh
    simp [regStep, huh, hPend, hP0]
  have hrun_end : ∀ k, regRun M K P n k { s1 with pc := 1 + body.length } =
      if k = 0 then { s1 with pc := 1 + body.length }
      else regRun M K P n k { s1 with pc := 0 } := by
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, regRun]
      rw [hstep_end_eq s1 hnh1]
  have htR_pos : 0 < tR := by
    by_contra h0
    have ht0 : tR = 0 := by omega
    subst ht0
    simp only [regRun] at hrunR
    have : (s2).pc = 0 := by rw [← hrunR]
    rw [hpc2, bLoopDec_length] at this
    omega
  refine ⟨hpc, hnh, 1 + tB + tR, ?_, hpc2, hnh2, ?_⟩
  · rw [Nat.add_assoc, regRun_add, show regRun M K P n 1 s =
        { s with pc := 1, regs := Function.update s.regs r (s.regs r - 1) } from by
          simpa [regRun] using hstep0]
    rw [regRun_add]
    have hrunB' : regRun M K P n tB { s with pc := 1, regs := Function.update s.regs r (s.regs r - 1) } =
        { s1 with pc := 1 + body.length } := hrunB
    rw [hrunB', hrun_end tR]
    simp only [show tR ≠ 0 by omega, ↓reduceIte]
    exact hrunR
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [regRun, hpc, hnh, P, bLoopDec_length]
    · by_cases hkB : k - 1 < tB
      · have hkeq : k = 1 + (k - 1) := by omega
        rw [hkeq, regRun_add, show regRun M K P n 1 s =
            { s with pc := 1, regs := Function.update s.regs r (s.regs r - 1) } from by
              simpa [regRun] using hstep0]
        have h1 := hltB (k - 1) hkB
        dsimp only [P] at h1
        exact ⟨by rw [bLoopDec_length]; exact Nat.lt_trans h1.1 (by omega), h1.2⟩
      · have hkR : k - (1 + tB) < tR := by omega
        have hkeq : k = (1 + tB) + (k - (1 + tB)) := by omega
        rw [hkeq, regRun_add, regRun_add, show regRun M K P n 1 s =
            { s with pc := 1, regs := Function.update s.regs r (s.regs r - 1) } from by
              simpa [regRun] using hstep0]
        have hrunB' : regRun M K P n tB { s with pc := 1, regs := Function.update s.regs r (s.regs r - 1) } =
            { s1 with pc := 1 + body.length } := hrunB
        rw [hrunB', hrun_end]
        split_ifs with h0
        · exact ⟨by simp [P, bLoopDec_length]; omega, hnh1⟩
        · exact hltR (k - (1 + tB)) hkR

-- bWhilePos: while r > 0 { body } (without consuming r on entry)
private def bWhilePos {K : ℕ} (r : Fin K) (body : List (Instr K)) : List (Instr K) :=
  .dec r (body.length + 3) 1 :: .inc r 2 :: (shiftProg 2 body ++ [.dec r (body.length + 3) 1])

private lemma bWhilePos_length {K : ℕ} (r : Fin K) (body : List (Instr K)) :
    (bWhilePos r body).length = body.length + 3 := by
  simp [bWhilePos, shiftProg_length]

private lemma ProgValid_bWhilePos {K : ℕ} (r : Fin K) {body : List (Instr K)}
    (hb : ProgValid body) : ProgValid (bWhilePos r body) := by
  intro ins hins
  rw [bWhilePos, List.mem_cons, List.mem_cons, List.mem_append, List.mem_singleton] at hins
  rw [bWhilePos_length]
  rcases hins with rfl | rfl | h1 | rfl
  · dsimp only; omega
  · dsimp only; omega
  · unfold shiftProg at h1
    rw [List.mem_map] at h1
    obtain ⟨ins0, hins0, rfl⟩ := h1
    have hv := hb ins0 hins0
    cases ins0 <;> dsimp only [shiftInstr] at hv ⊢ <;> try omega
    · exact ⟨by omega, fun o m => by have := hv.2 o m; omega⟩
  · dsimp only; omega

private lemma ProgExec_bWhilePos_zero {M : Machine} {K n : ℕ} (r : Fin K) (body : List (Instr K))
    (s : RegState M K) (hpc : s.pc = 0) (hnh : s.halted = false) (hr : s.regs r = 0) :
    ProgExec M K (bWhilePos r body) n s { s with pc := body.length + 3 } := by
  refine ⟨hpc, hnh, 1, ?_, ?_, hnh, ?_⟩
  · simp [regRun, regStep, hnh, hpc, bWhilePos, hr]
  · simp [bWhilePos_length]
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [regRun, hpc, hnh, bWhilePos_length]

private lemma ProgExec_bWhilePos_pos {M : Machine} {K n : ℕ} (r : Fin K) (body : List (Instr K))
    {s s1 s2 : RegState M K} (hpc : s.pc = 0) (hnh : s.halted = false) (hr : 0 < s.regs r)
    (hmax : s.regs r ≤ s.maxReg r)
    (hbody : ProgExec M K body n s s1)
    (hrest : ProgExec M K (bWhilePos r body) n { s1 with pc := 0 } s2) :
    ProgExec M K (bWhilePos r body) n s s2 := by
  let P := bWhilePos r body
  have hP0 : P[0]? = some (.dec r (body.length + 3) 1) := rfl
  have hP1 : P[1]? = some (.inc r 2) := rfl
  have hPend : P[2 + body.length]? = some (.dec r (body.length + 3) 1) := by
    have h1 : 2 + body.length = body.length + 2 := Nat.add_comm 2 _
    rw [h1]
    simp [P, bWhilePos, shiftProg_length]
  have hemb : Embeds body P 2 := by
    intro i hi
    have h1 : 2 + i = i + 2 := Nat.add_comm 2 i
    rw [h1]
    simp only [P, bWhilePos, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by rw [shiftProg_length]; exact hi)]
    unfold shiftProg
    rw [List.getElem?_map]
  obtain ⟨tB, hrunB, hltB⟩ := ProgExec_embed_run hemb hbody
  obtain ⟨_, hnh1, tR, hrunR, hpc2, hnh2, hltR⟩ := hrest
  have hrne : s.regs r ≠ 0 := by omega
  have hstep0 : regStep M K P n s = { s with pc := 1, regs := Function.update s.regs r (s.regs r - 1) } := by
    simp [regStep, hnh, hpc, hP0, hrne]
  have hstep1 : regStep M K P n { s with pc := 1, regs := Function.update s.regs r (s.regs r - 1) } =
      { s with pc := 2 } := by
    have hupd_r : Function.update (Function.update s.regs r (s.regs r - 1)) r (s.regs r - 1 + 1) = s.regs := by
      ext r'
      by_cases h : r' = r
      · subst h; simp; omega
      · simp [h]
    have hupd_m : Function.update s.maxReg r (max (s.maxReg r) (s.regs r - 1 + 1)) = s.maxReg := by
      ext r'
      by_cases h : r' = r
      · subst h; simp; omega
      · simp [h]
    simp [regStep, hnh, hP1, hupd_r, hupd_m]
  have hrun2 : regRun M K P n 2 s = { s with pc := 2 } := by
    simp [regRun, hstep0, hstep1]
  have hstep_end_eq : ∀ u : RegState M K, u.halted = false →
      regStep M K P n { u with pc := 2 + body.length } = regStep M K P n { u with pc := 0 } := by
    intro u huh
    simp [regStep, huh, hPend, hP0]
  have hrun_end : ∀ k, regRun M K P n k { s1 with pc := 2 + body.length } =
      if k = 0 then { s1 with pc := 2 + body.length }
      else regRun M K P n k { s1 with pc := 0 } := by
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, regRun]
      rw [hstep_end_eq s1 hnh1]
  have htR_pos : 0 < tR := by
    by_contra h0
    have ht0 : tR = 0 := by omega
    subst ht0
    simp only [regRun] at hrunR
    have : s2.pc = 0 := by rw [← hrunR]
    rw [hpc2, bWhilePos_length] at this
    omega
  refine ⟨hpc, hnh, 2 + tB + tR, ?_, hpc2, hnh2, ?_⟩
  · rw [Nat.add_assoc, regRun_add, hrun2, regRun_add, hrunB, hrun_end tR]
    simp only [show tR ≠ 0 by omega, ↓reduceIte]
    exact hrunR
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [regRun, hpc, hnh, P, bWhilePos_length]
    · by_cases hk1 : k = 1
      · subst hk1; simp [regRun, hstep0, hnh, P, bWhilePos_length]
      · by_cases hkB : k - 2 < tB
        · have hkeq : k = 2 + (k - 2) := by omega
          rw [hkeq, regRun_add, hrun2]
          have h1 := hltB (k - 2) hkB
          dsimp only [P] at h1
          exact ⟨by rw [bWhilePos_length]; exact Nat.lt_trans h1.1 (by omega), h1.2⟩
        · have hkR : k - (2 + tB) < tR := by omega
          have hkeq : k = (2 + tB) + (k - (2 + tB)) := by omega
          rw [hkeq, regRun_add, regRun_add, hrun2, hrunB, hrun_end]
          split_ifs with h0
          · exact ⟨by simp [P, bWhilePos_length]; omega, hnh1⟩
          · exact hltR (k - (2 + tB)) hkR

-- bIfZero: if r == 0 then thenB else elseB (using rZ known to be 0 after thenB)
private def bIfZero {K : ℕ} (r rZ : Fin K) (thenB elseB : List (Instr K)) : List (Instr K) :=
  let exitPc := thenB.length + elseB.length + 3
  .dec r 1 (thenB.length + 2) ::
    (shiftProg 1 thenB ++
      [.dec rZ exitPc exitPc, .inc r (thenB.length + 3)] ++
      shiftProg (thenB.length + 3) elseB)

private lemma bIfZero_length {K : ℕ} (r rZ : Fin K) (thenB elseB : List (Instr K)) :
    (bIfZero r rZ thenB elseB).length = thenB.length + elseB.length + 3 := by
  simp [bIfZero, shiftProg_length]
  try omega

private lemma ProgValid_bIfZero {K : ℕ} (r rZ : Fin K) {thenB elseB : List (Instr K)}
    (ht : ProgValid thenB) (he : ProgValid elseB) : ProgValid (bIfZero r rZ thenB elseB) := by
  intro ins hins
  rw [bIfZero, List.mem_cons, List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at hins
  rw [bIfZero_length]
  rcases hins with rfl | ((h1 | rfl | rfl) | h2)
  · dsimp only; omega
  · unfold shiftProg at h1; rw [List.mem_map] at h1
    obtain ⟨ins0, hins0, rfl⟩ := h1
    have hv := ht ins0 hins0
    cases ins0 <;> dsimp only [shiftInstr] at hv ⊢ <;> try omega
    · exact ⟨by omega, fun o m => by have := hv.2 o m; omega⟩
  · dsimp only; omega
  · dsimp only; omega
  · unfold shiftProg at h2; rw [List.mem_map] at h2
    obtain ⟨ins0, hins0, rfl⟩ := h2
    have hv := he ins0 hins0
    cases ins0 <;> dsimp only [shiftInstr] at hv ⊢ <;> try omega
    · exact ⟨by omega, fun o m => by have := hv.2 o m; omega⟩

private lemma ProgExec_bIfZero_zero {M : Machine} {K n : ℕ} (r rZ : Fin K)
    (thenB elseB : List (Instr K)) {s s1 : RegState M K}
    (hpc : s.pc = 0) (hnh : s.halted = false) (hr : s.regs r = 0)
    (hthen : ProgExec M K thenB n s s1) (hrZ : s1.regs rZ = 0) :
    ProgExec M K (bIfZero r rZ thenB elseB) n s
      { s1 with pc := thenB.length + elseB.length + 3 } := by
  let P := bIfZero r rZ thenB elseB
  let exitPc := thenB.length + elseB.length + 3
  have hP0 : P[0]? = some (.dec r 1 (thenB.length + 2)) := rfl
  have hPjmp : P[1 + thenB.length]? = some (.dec rZ exitPc exitPc) := by
    have h1 : 1 + thenB.length = thenB.length + 1 := Nat.add_comm 1 _
    rw [h1]
    simp only [P, bIfZero, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp [shiftProg_length])]
    rw [List.getElem?_append_right (by simp [shiftProg_length])]
    simp [shiftProg_length, exitPc]
  have hemb : Embeds thenB P 1 := by
    intro i hi
    have h1 : 1 + i = i + 1 := Nat.add_comm 1 i
    rw [h1]
    simp only [P, bIfZero, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp [shiftProg_length]; omega)]
    rw [List.getElem?_append_left (by simp [shiftProg_length]; exact hi)]
    unfold shiftProg; rw [List.getElem?_map]
  obtain ⟨tT, hrunT, hltT⟩ := ProgExec_embed_run hemb hthen
  have hnh1 : s1.halted = false := hthen.2.2.choose_spec.2.2.1
  have hstep0 : regStep M K P n s = { s with pc := 1 } := by
    simp [regStep, hnh, hpc, hP0, hr]
  have hstepJmp : regStep M K P n { s1 with pc := 1 + thenB.length } = { s1 with pc := exitPc } := by
    simp [regStep, hnh1, hPjmp, hrZ]
  refine ⟨hpc, hnh, 1 + tT + 1, ?_, ?_, hnh1, ?_⟩
  · rw [regRun_add, regRun_add, show regRun M K P n 1 s = { s with pc := 1 } from by
      simpa [regRun] using hstep0, hrunT]
    simpa [regRun] using hstepJmp
  · simp [P, bIfZero_length, exitPc]
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [regRun, hpc, hnh, P, bIfZero_length]
    · by_cases hkT : k - 1 < tT
      · have hkeq : k = 1 + (k - 1) := by omega
        rw [hkeq, regRun_add, show regRun M K P n 1 s = { s with pc := 1 } from by
          simpa [regRun] using hstep0]
        have h1 := hltT (k - 1) hkT
        dsimp only [P] at h1
        exact ⟨by rw [bIfZero_length]; exact Nat.lt_of_lt_of_le h1.1 (by omega), h1.2⟩
      · have hkeq : k = 1 + tT := by omega
        rw [hkeq, regRun_add, show regRun M K P n 1 s = { s with pc := 1 } from by
          simpa [regRun] using hstep0, hrunT]
        exact ⟨by simp [P, bIfZero_length]; omega, hnh1⟩

private lemma ProgExec_bIfZero_pos {M : Machine} {K n : ℕ} (r rZ : Fin K)
    (thenB elseB : List (Instr K)) {s s1 : RegState M K}
    (hpc : s.pc = 0) (hnh : s.halted = false) (hr : 0 < s.regs r)
    (hmax : s.regs r ≤ s.maxReg r)
    (helse : ProgExec M K elseB n s s1) :
    ProgExec M K (bIfZero r rZ thenB elseB) n s
      { s1 with pc := thenB.length + elseB.length + 3 } := by
  let P := bIfZero r rZ thenB elseB
  have hP0 : P[0]? = some (.dec r 1 (thenB.length + 2)) := rfl
  have hPinc : P[thenB.length + 2]? = some (.inc r (thenB.length + 3)) := by
    simp only [P, bIfZero, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp [shiftProg_length])]
    rw [List.getElem?_append_right (by simp [shiftProg_length])]
    simp [shiftProg_length]
  have hemb : Embeds elseB P (thenB.length + 3) := by
    intro i hi
    have h1 : thenB.length + 3 + i = (thenB.length + 2 + i) + 1 := by omega
    rw [h1]
    simp only [P, bIfZero, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by simp [shiftProg_length])]
    have h2 : thenB.length + 2 + i - ((shiftProg 1 thenB).length + 2) = i := by
      rw [shiftProg_length]; omega
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    rw [h2]
    unfold shiftProg; rw [List.getElem?_map]
  obtain ⟨tE, hrunE, hltE⟩ := ProgExec_embed_run hemb helse
  have hnh1 : s1.halted = false := helse.2.2.choose_spec.2.2.1
  have hrne : s.regs r ≠ 0 := by omega
  have hstep0 : regStep M K P n s =
      { s with pc := thenB.length + 2, regs := Function.update s.regs r (s.regs r - 1) } := by
    simp [regStep, hnh, hpc, hP0, hrne]
  have hstep1 : regStep M K P n
      { s with pc := thenB.length + 2, regs := Function.update s.regs r (s.regs r - 1) } =
      { s with pc := thenB.length + 3 } := by
    have hupd_r : Function.update (Function.update s.regs r (s.regs r - 1)) r (s.regs r - 1 + 1) = s.regs := by
      ext r'
      by_cases h : r' = r
      · subst h; simp; omega
      · simp [h]
    have hupd_m : Function.update s.maxReg r (max (s.maxReg r) (s.regs r - 1 + 1)) = s.maxReg := by
      ext r'
      by_cases h : r' = r
      · subst h; simp; omega
      · simp [h]
    simp [regStep, hnh, hPinc, hupd_r, hupd_m]
  have hrun2 : regRun M K P n 2 s = { s with pc := thenB.length + 3 } := by
    simp [regRun, hstep0, hstep1]
  refine ⟨hpc, hnh, 2 + tE, ?_, ?_, hnh1, ?_⟩
  · rw [regRun_add, hrun2, hrunE]
    have hadd : thenB.length + 3 + elseB.length = thenB.length + elseB.length + 3 := by omega
    rw [hadd]
  · simp [P, bIfZero_length]
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [regRun, hpc, hnh, P, bIfZero_length]
    · by_cases hk1 : k = 1
      · subst hk1; dsimp only [P] at hstep0; refine ⟨?_, by simp [regRun, hstep0, hnh]⟩; simp [regRun, hstep0, bIfZero_length]
      · have hkE : k - 2 < tE := by omega
        have hkeq : k = 2 + (k - 2) := by omega
        rw [hkeq, regRun_add, hrun2]
        have h1 := hltE (k - 2) hkE
        dsimp only [P] at h1
        exact ⟨by rw [bIfZero_length]; exact Nat.lt_of_lt_of_le h1.1 (by omega), h1.2⟩

/-! ### Pure Register-State Preservation & Basic Arithmetic Blocks -/

private structure PureEq {M : Machine} {K : ℕ} (s s' : RegState M K) : Prop where
  inputPos_eq : s'.inputPos = s.inputPos
  mState_eq : s'.mState = s.mState
  mPos_eq : s'.mPos = s.mPos
  mTape_eq : s'.mTape = s.mTape
  mHalted_eq : s'.mHalted = s.mHalted
  output_eq : s'.output = s.output
  mMaxPos_eq : s'.mMaxPos = s.mMaxPos

private lemma PureEq.refl {M : Machine} {K : ℕ} (s : RegState M K) : PureEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma PureEq.trans {M : Machine} {K : ℕ} {s1 s2 s3 : RegState M K}
    (h1 : PureEq s1 s2) (h2 : PureEq s2 s3) : PureEq s1 s3 :=
  ⟨h2.inputPos_eq.trans h1.inputPos_eq,
   h2.mState_eq.trans h1.mState_eq,
   h2.mPos_eq.trans h1.mPos_eq,
   h2.mTape_eq.trans h1.mTape_eq,
   h2.mHalted_eq.trans h1.mHalted_eq,
   h2.output_eq.trans h1.output_eq,
   h2.mMaxPos_eq.trans h1.mMaxPos_eq⟩

private lemma maxReg_update_le {K : ℕ} {m : Fin K → ℕ} {r : Fin K} {v B : ℕ}
    (hm : ∀ r', m r' ≤ B) (hv : v ≤ B) :
    ∀ r', Function.update m r (max (m r) v) r' ≤ B := by
  intro r'
  by_cases h : r' = r
  · subst h; simp; exact ⟨hm r', hv⟩
  · simp [h, hm r']

-- bClear r: sets r := 0
private def bClear {K : ℕ} (r : Fin K) : List (Instr K) := bLoopDec r []

private lemma ProgValid_bClear {K : ℕ} (r : Fin K) : ProgValid (bClear r) :=
  ProgValid_bLoopDec r (fun _ h => absurd h (List.not_mem_nil))

private lemma ProgExec_bClear {M : Machine} {K n : ℕ} (r : Fin K) :
    ∀ (v : ℕ) (s : RegState M K), s.pc = 0 → s.halted = false → s.regs r = v →
      ∃ s', ProgExec M K (bClear r) n s s' ∧
        s'.regs = Function.update s.regs r 0 ∧
        s'.maxReg = s.maxReg ∧ PureEq s s' := by
  intro v
  induction v with
  | zero =>
    intro s hpc hnh hr
    refine ⟨{ s with pc := 2 }, ProgExec_bLoopDec_zero r [] s hpc hnh hr, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    ext r'; by_cases h : r' = r
    · subst h; simp [hr]
    · simp [h]
  | succ v ih =>
    intro s hpc hnh hr
    have hbody := ProgExec_empty M K n
      { s with pc := 0, regs := Function.update s.regs r (s.regs r - 1) } rfl hnh
    obtain ⟨s', hex, hregs, hmax, hpure⟩ := ih
      { s with pc := 0, regs := Function.update s.regs r (s.regs r - 1) } rfl hnh (by simp [hr])
    refine ⟨s', ProgExec_bLoopDec_pos r [] hpc hnh (by omega) hbody hex, ?_, hmax, ⟨hpure.1, hpure.2, hpure.3, hpure.4, hpure.5, hpure.6, hpure.7⟩⟩
    rw [hregs]
    ext r'; by_cases h : r' = r <;> simp [h]

-- bIncN r c: adds constant c to r
private def bIncN {K : ℕ} (r : Fin K) : ℕ → List (Instr K)
  | 0 => []
  | c + 1 => bSeq (bInc r) (bIncN r c)

private lemma ProgValid_bIncN {K : ℕ} (r : Fin K) (c : ℕ) : ProgValid (bIncN r c) := by
  induction c with
  | zero => intro _ h; exact absurd h (List.not_mem_nil)
  | succ c ih => exact ProgValid_bSeq (ProgValid_bInc r) ih

private lemma ProgExec_bIncN {M : Machine} {K n B : ℕ} (r : Fin K) :
    ∀ (c : ℕ) (s : RegState M K), s.pc = 0 → s.halted = false →
      (∀ r', s.maxReg r' ≤ B) → s.regs r + c ≤ B →
      ∃ s', ProgExec M K (bIncN r c) n s s' ∧
        s'.regs = Function.update s.regs r (s.regs r + c) ∧
        (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  intro c
  induction c with
  | zero =>
    intro s hpc hnh hmax _
    refine ⟨s, ProgExec_empty M K n s hpc hnh, ?_, hmax, PureEq.refl s⟩
    ext r'; by_cases h : r' = r <;> simp [h]
  | succ c ih =>
    intro s hpc hnh hmax hbd
    have h1 := ProgExec_bInc (n := n) r s hpc hnh
    let s1 : RegState M K :=
      { s with
        pc := 1
        regs := Function.update s.regs r (s.regs r + 1)
        maxReg := Function.update s.maxReg r (max (s.maxReg r) (s.regs r + 1)) }
    have hmax1 : ∀ r', s1.maxReg r' ≤ B := maxReg_update_le hmax (by omega)
    obtain ⟨s2, h2, hregs2, hmax2, hpure2⟩ := ih { s1 with pc := 0 } rfl hnh hmax1 (by simp [s1]; omega)
    refine ⟨{ s2 with pc := (bInc r).length + (bIncN r c).length },
      ProgExec_bSeq h1 h2, ?_, hmax2, ⟨hpure2.1, hpure2.2, hpure2.3, hpure2.4, hpure2.5, hpure2.6, hpure2.7⟩⟩
    rw [hregs2]
    ext r'; by_cases h : r' = r
    · subst h; simp [s1]; omega
    · simp [h, s1]

-- bMoveAdd src dst: dst += src; src := 0 (requires src ≠ dst)
private def bMoveAdd {K : ℕ} (src dst : Fin K) : List (Instr K) :=
  bLoopDec src (bInc dst)

private lemma ProgValid_bMoveAdd {K : ℕ} (src dst : Fin K) : ProgValid (bMoveAdd src dst) :=
  ProgValid_bLoopDec src (ProgValid_bInc dst)

private lemma ProgExec_bMoveAdd {M : Machine} {K n B : ℕ} {src dst : Fin K} (hne : src ≠ dst) :
    ∀ (v : ℕ) (s : RegState M K), s.pc = 0 → s.halted = false → s.regs src = v →
      (∀ r', s.maxReg r' ≤ B) → s.regs dst + v ≤ B →
      ∃ s', ProgExec M K (bMoveAdd src dst) n s s' ∧
        s'.regs src = 0 ∧ s'.regs dst = s.regs dst + v ∧
        (∀ r', r' ≠ src → r' ≠ dst → s'.regs r' = s.regs r') ∧
        (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  intro v
  induction v with
  | zero =>
    intro s hpc hnh hv hmax _
    exact ⟨{ s with pc := 3 }, ProgExec_bLoopDec_zero src (bInc dst) s hpc hnh hv,
      hv, by simp, fun _ _ _ => rfl, hmax, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | succ v ih =>
    intro s hpc hnh hv hmax hbd
    let s0 : RegState M K := { s with pc := 0, regs := Function.update s.regs src (s.regs src - 1) }
    have hbody := ProgExec_bInc (n := n) dst s0 rfl hnh
    let s1 : RegState M K :=
      { s0 with
        pc := 1
        regs := Function.update s0.regs dst (s0.regs dst + 1)
        maxReg := Function.update s0.maxReg dst (max (s0.maxReg dst) (s0.regs dst + 1)) }
    have hs1_src : s1.regs src = v := by simp [s1, s0, hne, hv]
    have hs1_dst : s1.regs dst = s.regs dst + 1 := by simp [s1, s0, hne.symm]
    have hmax1 : ∀ r', s1.maxReg r' ≤ B := maxReg_update_le hmax (by simp [s0, hne.symm]; omega)
    obtain ⟨s2, hex2, hsrc2, hdst2, hoth2, hmax2, hpure2⟩ :=
      ih { s1 with pc := 0 } rfl hnh hs1_src hmax1 (by rw [hs1_dst]; omega)
    refine ⟨s2, ProgExec_bLoopDec_pos src (bInc dst) hpc hnh (by omega) hbody hex2,
      hsrc2, ?_, ?_, hmax2, ⟨hpure2.1, hpure2.2, hpure2.3, hpure2.4, hpure2.5, hpure2.6, hpure2.7⟩⟩
    · rw [hdst2, hs1_dst]; omega
    · intro r' h1 h2; rw [hoth2 r' h1 h2]; simp [s1, s0, h1, h2]

-- bMoveAdd2 src dst1 dst2: dst1 += src; dst2 += src; src := 0 (src ≠ dst1, src ≠ dst2, dst1 ≠ dst2)
private def bMoveAdd2 {K : ℕ} (src dst1 dst2 : Fin K) : List (Instr K) :=
  bLoopDec src (bSeq (bInc dst1) (bInc dst2))

private lemma ProgValid_bMoveAdd2 {K : ℕ} (src dst1 dst2 : Fin K) :
    ProgValid (bMoveAdd2 src dst1 dst2) :=
  ProgValid_bLoopDec src (ProgValid_bSeq (ProgValid_bInc dst1) (ProgValid_bInc dst2))

private lemma ProgExec_bMoveAdd2 {M : Machine} {K n B : ℕ} {src dst1 dst2 : Fin K}
    (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2) :
    ∀ (v : ℕ) (s : RegState M K), s.pc = 0 → s.halted = false → s.regs src = v →
      (∀ r', s.maxReg r' ≤ B) → s.regs dst1 + v ≤ B → s.regs dst2 + v ≤ B →
      ∃ s', ProgExec M K (bMoveAdd2 src dst1 dst2) n s s' ∧
        s'.regs src = 0 ∧ s'.regs dst1 = s.regs dst1 + v ∧ s'.regs dst2 = s.regs dst2 + v ∧
        (∀ r', r' ≠ src → r' ≠ dst1 → r' ≠ dst2 → s'.regs r' = s.regs r') ∧
        (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  intro v
  induction v with
  | zero =>
    intro s hpc hnh hv hmax _ _
    exact ⟨{ s with pc := 4 }, ProgExec_bLoopDec_zero src _ s hpc hnh hv,
      hv, by simp, by simp, fun _ _ _ _ => rfl, hmax, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | succ v ih =>
    intro s hpc hnh hv hmax hbd1 hbd2
    let s0 : RegState M K := { s with pc := 0, regs := Function.update s.regs src (s.regs src - 1) }
    have hi1 := ProgExec_bInc (n := n) dst1 s0 rfl hnh
    let s1 : RegState M K :=
      { s0 with
        pc := 1
        regs := Function.update s0.regs dst1 (s0.regs dst1 + 1)
        maxReg := Function.update s0.maxReg dst1 (max (s0.maxReg dst1) (s0.regs dst1 + 1)) }
    have hi2 := ProgExec_bInc (n := n) dst2 { s1 with pc := 0 } rfl hnh
    have hbody := ProgExec_bSeq hi1 hi2
    let s2 : RegState M K :=
      { s1 with
        pc := 2
        regs := Function.update s1.regs dst2 (s1.regs dst2 + 1)
        maxReg := Function.update s1.maxReg dst2 (max (s1.maxReg dst2) (s1.regs dst2 + 1)) }
    have hs2_src : s2.regs src = v := by simp [s2, s1, s0, h1, h2, hv]
    have hs2_d1 : s2.regs dst1 = s.regs dst1 + 1 := by simp [s2, s1, s0, h1.symm, h12]
    have hs2_d2 : s2.regs dst2 = s.regs dst2 + 1 := by simp [s2, s1, s0, h2.symm, h12.symm]
    have hmax1 : ∀ r', s1.maxReg r' ≤ B := maxReg_update_le hmax (by simp [s0, h1.symm]; omega)
    have hmax2 : ∀ r', s2.maxReg r' ≤ B := maxReg_update_le hmax1 (by simp [s1, s0, h2.symm, h12.symm]; omega)
    obtain ⟨s3, hex3, hsrc3, hd1_3, hd2_3, hoth3, hmax3, hpure3⟩ :=
      ih { s2 with pc := 0 } rfl hnh hs2_src hmax2 (by rw [hs2_d1]; omega) (by rw [hs2_d2]; omega)
    refine ⟨s3, ProgExec_bLoopDec_pos src _ hpc hnh (by omega) hbody hex3,
      hsrc3, ?_, ?_, ?_, hmax3, ⟨hpure3.1, hpure3.2, hpure3.3, hpure3.4, hpure3.5, hpure3.6, hpure3.7⟩⟩
    · rw [hd1_3, hs2_d1]; omega
    · rw [hd2_3, hs2_d2]; omega
    · intro r' ha hb hc; rw [hoth3 r' ha hb hc]; simp [s2, s1, s0, ha, hb, hc]

-- bAddTo src dst tmp: dst += src (preserving src; clears tmp)
private def bAddTo {K : ℕ} (src dst tmp : Fin K) : List (Instr K) :=
  bSeq (bClear tmp) (bSeq (bMoveAdd2 src dst tmp) (bMoveAdd tmp src))

private lemma ProgValid_bAddTo {K : ℕ} (src dst tmp : Fin K) : ProgValid (bAddTo src dst tmp) :=
  ProgValid_bSeq (ProgValid_bClear tmp)
    (ProgValid_bSeq (ProgValid_bMoveAdd2 src dst tmp) (ProgValid_bMoveAdd tmp src))

private lemma ProgExec_bAddTo {M : Machine} {K n B : ℕ} {src dst tmp : Fin K}
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (s : RegState M K) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hmax : ∀ r', s.maxReg r' ≤ B) (hbd_d : s.regs dst + s.regs src ≤ B) (hbd_s : s.regs src ≤ B) :
    ∃ s', ProgExec M K (bAddTo src dst tmp) n s s' ∧
      s'.regs dst = s.regs dst + s.regs src ∧
      s'.regs tmp = 0 ∧
      (∀ r', r' ≠ dst → r' ≠ tmp → s'.regs r' = s.regs r') ∧
      (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) tmp (s.regs tmp) s hpc hnh rfl
  have hs1_max : ∀ r', s1.maxReg r' ≤ B := by rw [hmax1]; exact hmax
  have hs1_src : s1.regs src = s.regs src := by rw [hregs1]; simp [h2]
  have hs1_dst : s1.regs dst = s.regs dst := by rw [hregs1]; simp [h3]
  have hs1_tmp : s1.regs tmp = 0 := by rw [hregs1]; simp
  obtain ⟨s2, hex2, hsrc2, hdst2, htmp2, hoth2, hmax2, hp2⟩ :=
    ProgExec_bMoveAdd2 (n := n) h1 h2 h3 (s.regs src) { s1 with pc := 0 } rfl
      hex1.2.2.choose_spec.2.2.1 hs1_src hs1_max (by rw [hs1_dst]; exact hbd_d) (by rw [hs1_tmp]; omega)
  obtain ⟨s3, hex3, htmp3, hsrc3, hoth3, hmax3, hp3⟩ :=
    ProgExec_bMoveAdd (n := n) h2.symm (s.regs src) { s2 with pc := 0 } rfl
      hex2.2.2.choose_spec.2.2.1 (by rw [htmp2, hs1_tmp]; omega) hmax2 (by rw [hsrc2]; omega)
  have hex23 := ProgExec_bSeq hex2 hex3
  have hex123 := ProgExec_bSeq hex1 hex23
  refine ⟨_, hex123, ?_, htmp3, ?_, hmax3,
    ⟨hp3.1.trans (hp2.1.trans hp1.1), hp3.2.trans (hp2.2.trans hp1.2),
     hp3.3.trans (hp2.3.trans hp1.3), hp3.4.trans (hp2.4.trans hp1.4),
     hp3.5.trans (hp2.5.trans hp1.5), hp3.6.trans (hp2.6.trans hp1.6),
     hp3.7.trans (hp2.7.trans hp1.7)⟩⟩
  · change s3.regs dst = _; rw [hoth3 dst h3 h1.symm, hdst2, hs1_dst]
  · intro r' hrd hrt
    change s3.regs r' = _
    by_cases hrs : r' = src
    · subst hrs; rw [hsrc3, hsrc2]; omega
    · rw [hoth3 r' hrt hrs, hoth2 r' hrs hrd hrt, hregs1]; simp [hrt]

-- bCopy src dst tmp: dst := src (preserving src; clears tmp)
private def bCopy {K : ℕ} (src dst tmp : Fin K) : List (Instr K) :=
  bSeq (bClear dst) (bAddTo src dst tmp)

private lemma ProgValid_bCopy {K : ℕ} (src dst tmp : Fin K) : ProgValid (bCopy src dst tmp) :=
  ProgValid_bSeq (ProgValid_bClear dst) (ProgValid_bAddTo src dst tmp)

private lemma ProgExec_bCopy {M : Machine} {K n B : ℕ} {src dst tmp : Fin K}
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (s : RegState M K) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hmax : ∀ r', s.maxReg r' ≤ B) (hbd_s : s.regs src ≤ B) :
    ∃ s', ProgExec M K (bCopy src dst tmp) n s s' ∧
      s'.regs dst = s.regs src ∧
      s'.regs tmp = 0 ∧
      (∀ r', r' ≠ dst → r' ≠ tmp → s'.regs r' = s.regs r') ∧
      (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear dst (s.regs dst) s hpc hnh rfl
  have hs1_max : ∀ r', s1.maxReg r' ≤ B := by rw [hmax1]; exact hmax
  have hs1_src : s1.regs src = s.regs src := by rw [hregs1]; simp [h1]
  have hs1_dst : s1.regs dst = 0 := by rw [hregs1]; simp
  obtain ⟨s2, hex2, hdst2, htmp2, hoth2, hmax2, hp2⟩ :=
    ProgExec_bAddTo h1 h2 h3 { s1 with pc := 0 } rfl
      hex1.2.2.choose_spec.2.2.1 hs1_max (by rw [hs1_dst, hs1_src]; omega) (by rw [hs1_src]; exact hbd_s)
  refine ⟨{ s2 with pc := (bClear dst).length + (bAddTo src dst tmp).length },
    ProgExec_bSeq hex1 hex2, ?_, htmp2, ?_, hmax2, ⟨hp2.1.trans hp1.1, hp2.2.trans hp1.2, hp2.3.trans hp1.3, hp2.4.trans hp1.4, hp2.5.trans hp1.5, hp2.6.trans hp1.6, hp2.7.trans hp1.7⟩⟩
  · change s2.regs dst = _; rw [hdst2, hs1_dst, hs1_src]; omega
  · intro r' hrd hrt; change s2.regs r' = _; rw [hoth2 r' hrd hrt, hregs1]; simp [hrd]


private lemma regStep_regs_le_maxReg {M : Machine} {K n : ℕ} (p : List (Instr K))
    (u : RegState M K) (hu : ∀ q, u.regs q ≤ u.maxReg q) :
    ∀ q, (regStep M K p n u).regs q ≤ (regStep M K p n u).maxReg q := by
  intro q
  unfold regStep
  split_ifs
  · exact hu q
  · cases p[u.pc]? with
    | none => exact hu q
    | some ins =>
      cases ins with
      | halt => exact hu q
      | inc r'' _ => dsimp only; by_cases hq : q = r'' <;> simp [hq, hu q]
      | dec r'' _ _ =>
        dsimp only; split_ifs
        · exact hu q
        · dsimp only; by_cases hq : q = r''
          · subst hq; simp; have := hu q; omega
          · simp [hq, hu q]
      | emit _ _ => exact hu q
      | readInput r'' _ => dsimp only; by_cases hq : q = r'' <;> simp [hq, hu q]
      | mReset _ => exact hu q
      | mStep _ _ _ => cases u.mHalted <;> exact hu q

private lemma ProgExec_regs_le_maxReg {M : Machine} {K n : ℕ} {p : List (Instr K)}
    {u v : RegState M K} (hex : ProgExec M K p n u v)
    (hu : ∀ q, u.regs q ≤ u.maxReg q) : ∀ q, v.regs q ≤ v.maxReg q := by
  obtain ⟨_, _, t, hrun, _, _, _⟩ := hex
  rw [← hrun]
  have h : ∀ (k : ℕ) (w : RegState M K), (∀ q, w.regs q ≤ w.maxReg q) →
      ∀ q, (regRun M K p n k w).regs q ≤ (regRun M K p n k w).maxReg q := by
    intro k
    induction k with
    | zero => intro w hw; exact hw
    | succ k ih => intro w hw; simp only [regRun]; exact ih _ (regStep_regs_le_maxReg (n := n) p w hw)
  exact h t u hu

-- bDecSat r: r := r - 1 (saturating at 0)
private def bDecSat {K : ℕ} (r : Fin K) : List (Instr K) := [.dec r 1 1]

private lemma ProgValid_bDecSat {K : ℕ} (r : Fin K) : ProgValid (bDecSat r) := by
  intro ins hins; simp [bDecSat] at hins; subst hins; simp [bDecSat]

private lemma ProgExec_bDecSat {M : Machine} {K n : ℕ} (r : Fin K) (s : RegState M K)
    (hpc : s.pc = 0) (hnh : s.halted = false) :
    ProgExec M K (bDecSat r) n s
      { s with pc := 1, regs := Function.update s.regs r (s.regs r - 1) } := by
  refine ⟨hpc, hnh, 1, ?_, rfl, hnh, ?_⟩
  · by_cases hr : s.regs r = 0
    · have hupd : Function.update s.regs r (s.regs r - 1) = s.regs := by
        ext r'; by_cases h : r' = r
        · subst h; simp [hr]
        · simp [h]
      simp [regRun, regStep, hnh, hpc, bDecSat, hr, hupd]
    · simp [regRun, regStep, hnh, hpc, bDecSat, hr]
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [regRun, hpc, hnh, bDecSat]

-- bMul a b dst t1 t2: dst := a * b (all 5 distinct; preserves a, b)
private def bMul {K : ℕ} (a b dst t1 t2 : Fin K) : List (Instr K) :=
  bSeq (bClear dst) (bSeq (bCopy a t1 t2) (bLoopDec t1 (bAddTo b dst t2)))

private lemma ProgValid_bMul {K : ℕ} (a b dst t1 t2 : Fin K) : ProgValid (bMul a b dst t1 t2) :=
  ProgValid_bSeq (ProgValid_bClear dst)
    (ProgValid_bSeq (ProgValid_bCopy a t1 t2) (ProgValid_bLoopDec t1 (ProgValid_bAddTo b dst t2)))

private lemma ProgExec_bMul_loop {M : Machine} {K n B : ℕ} {b dst t1 t2 : Fin K}
    (hbd : b ≠ dst) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (hdt1 : dst ≠ t1) (hdt2 : dst ≠ t2)
    (ht12 : t1 ≠ t2) :
    ∀ (k : ℕ) (s : RegState M K), s.pc = 0 → s.halted = false → s.regs t1 = k →
      (∀ r', s.maxReg r' ≤ B) → s.regs dst + k * s.regs b ≤ B → s.regs b ≤ B →
      ∃ s', ProgExec M K (bLoopDec t1 (bAddTo b dst t2)) n s s' ∧
        s'.regs dst = s.regs dst + k * s.regs b ∧
        s'.regs t1 = 0 ∧
        (∀ r', r' ≠ dst → r' ≠ t1 → r' ≠ t2 → s'.regs r' = s.regs r') ∧
        (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  intro k
  induction k with
  | zero =>
    intro s hpc hnh hk hmax _ _
    exact ⟨{ s with pc := (bAddTo b dst t2).length + 2 },
      ProgExec_bLoopDec_zero t1 (bAddTo b dst t2) s hpc hnh hk,
      by simp, hk, fun _ _ _ _ => rfl, hmax, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | succ k ih =>
    intro s hpc hnh hk hmax hbd_d hbd_b
    let s0 : RegState M K := { s with pc := 0, regs := Function.update s.regs t1 (s.regs t1 - 1) }
    have hs0_b : s0.regs b = s.regs b := by simp [s0, hbt1]
    have hs0_d : s0.regs dst = s.regs dst := by simp [s0, hdt1]
    have hs0_t1 : s0.regs t1 = k := by simp [s0, hk]
    have hmul_step : s.regs dst + s.regs b + k * s.regs b = s.regs dst + (k + 1) * s.regs b := by ring
    obtain ⟨s1, hex1, hdst1, _, hoth1, hmax1, hp1⟩ :=
      ProgExec_bAddTo (n := n) hbd hbt2 hdt2 s0 rfl hnh hmax
        (by rw [hs0_d, hs0_b]; omega) (by rw [hs0_b]; exact hbd_b)
    have hs1_b : s1.regs b = s.regs b := by rw [hoth1 b hbd hbt2, hs0_b]
    have hs1_t1 : s1.regs t1 = k := by rw [hoth1 t1 hdt1.symm ht12, hs0_t1]
    have hs1_d : s1.regs dst = s.regs dst + s.regs b := by rw [hdst1, hs0_d, hs0_b]
    obtain ⟨s2, hex2, hdst2, ht1_2, hoth2, hmax2, hp2⟩ :=
      ih { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 hs1_t1 hmax1
        (by rw [hs1_d, hs1_b]; omega) (by rw [hs1_b]; exact hbd_b)
    refine ⟨s2, ProgExec_bLoopDec_pos t1 (bAddTo b dst t2) hpc hnh (by omega) hex1 hex2,
      ?_, ht1_2, ?_, hmax2,
      ⟨hp2.1.trans hp1.1, hp2.2.trans hp1.2, hp2.3.trans hp1.3, hp2.4.trans hp1.4,
       hp2.5.trans hp1.5, hp2.6.trans hp1.6, hp2.7.trans hp1.7⟩⟩
    · rw [hdst2, hs1_d, hs1_b]; ring
    · intro r' h1 h2 h3
      rw [hoth2 r' h1 h2 h3, hoth1 r' h1 h3]; simp [s0, h2]

private lemma ProgExec_bMul {M : Machine} {K n B : ℕ} {a b dst t1 t2 : Fin K}
    (hab : a ≠ b) (had : a ≠ dst) (hat1 : a ≠ t1) (hat2 : a ≠ t2)
    (hbd : b ≠ dst) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2)
    (hdt1 : dst ≠ t1) (hdt2 : dst ≠ t2) (ht12 : t1 ≠ t2)
    (s : RegState M K) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hmax : ∀ r', s.maxReg r' ≤ B)
    (hbd_a : s.regs a ≤ B) (hbd_b : s.regs b ≤ B) (hbd_ab : s.regs a * s.regs b ≤ B) :
    ∃ s', ProgExec M K (bMul a b dst t1 t2) n s s' ∧
      s'.regs dst = s.regs a * s.regs b ∧
      (∀ r', r' ≠ dst → r' ≠ t1 → r' ≠ t2 → s'.regs r' = s.regs r') ∧
      (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) dst (s.regs dst) s hpc hnh rfl
  have hs1_max : ∀ r', s1.maxReg r' ≤ B := by rw [hmax1]; exact hmax
  have hs1_a : s1.regs a = s.regs a := by rw [hregs1]; simp [had]
  have hs1_b : s1.regs b = s.regs b := by rw [hregs1]; simp [hbd]
  have hs1_d : s1.regs dst = 0 := by rw [hregs1]; simp
  obtain ⟨s2, hex2, ht1_2, _, hoth2, hmax2, hp2⟩ :=
    ProgExec_bCopy (n := n) hat1 hat2 ht12 { s1 with pc := 0 } rfl
      hex1.2.2.choose_spec.2.2.1 hs1_max (by rw [hs1_a]; exact hbd_a)
  have hs2_b : s2.regs b = s.regs b := by rw [hoth2 b hbt1 hbt2, hs1_b]
  have hs2_d : s2.regs dst = 0 := by rw [hoth2 dst hdt1 hdt2, hs1_d]
  have hs2_t1 : s2.regs t1 = s.regs a := by rw [ht1_2, hs1_a]
  obtain ⟨s3, hex3, hdst3, _, hoth3, hmax3, hp3⟩ :=
    ProgExec_bMul_loop (n := n) hbd hbt1 hbt2 hdt1 hdt2 ht12 (s.regs a)
      { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1 hs2_t1 hmax2
      (by rw [hs2_d, hs2_b]; omega) (by rw [hs2_b]; exact hbd_b)
  refine ⟨_, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3), ?_, ?_, hmax3,
    ⟨hp3.1.trans (hp2.1.trans hp1.1), hp3.2.trans (hp2.2.trans hp1.2),
     hp3.3.trans (hp2.3.trans hp1.3), hp3.4.trans (hp2.4.trans hp1.4),
     hp3.5.trans (hp2.5.trans hp1.5), hp3.6.trans (hp2.6.trans hp1.6),
     hp3.7.trans (hp2.7.trans hp1.7)⟩⟩
  · change s3.regs dst = _; rw [hdst3, hs2_d, hs2_b]; omega
  · intro r' h1 h2 h3
    change s3.regs r' = _
    rw [hoth3 r' h1 h2 h3, hoth2 r' h2 h3, hregs1]; simp [h1]

-- bPowConst base e dst t1 t2 t3: dst := base ^ e (all 5 distinct; preserves base)
private def bPowConst {K : ℕ} (base : Fin K) : ℕ → Fin K → Fin K → Fin K → Fin K → List (Instr K)
  | 0, dst, _, _, _ => bSeq (bClear dst) (bInc dst)
  | e + 1, dst, t1, t2, t3 =>
    bSeq (bPowConst base e dst t1 t2 t3)
      (bSeq (bCopy dst t3 t1) (bMul t3 base dst t1 t2))

private lemma ProgValid_bPowConst {K : ℕ} (base : Fin K) (e : ℕ) (dst t1 t2 t3 : Fin K) :
    ProgValid (bPowConst base e dst t1 t2 t3) := by
  induction e with
  | zero => exact ProgValid_bSeq (ProgValid_bClear dst) (ProgValid_bInc dst)
  | succ e ih =>
    exact ProgValid_bSeq ih
      (ProgValid_bSeq (ProgValid_bCopy dst t3 t1) (ProgValid_bMul t3 base dst t1 t2))

private lemma ProgExec_bPowConst {M : Machine} {K n B : ℕ} {base dst t1 t2 t3 : Fin K}
    (hbd : base ≠ dst) (hbt1 : base ≠ t1) (hbt2 : base ≠ t2) (hbt3 : base ≠ t3)
    (hdt1 : dst ≠ t1) (hdt2 : dst ≠ t2) (hdt3 : dst ≠ t3)
    (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht23 : t2 ≠ t3) :
    ∀ (e : ℕ) (s : RegState M K), s.pc = 0 → s.halted = false →
      (∀ r', s.maxReg r' ≤ B) → s.regs base ≤ B → (∀ k ≤ e, s.regs base ^ k ≤ B) →
      ∃ s', ProgExec M K (bPowConst base e dst t1 t2 t3) n s s' ∧
        s'.regs dst = s.regs base ^ e ∧
        (∀ r', r' ≠ dst → r' ≠ t1 → r' ≠ t2 → r' ≠ t3 → s'.regs r' = s.regs r') ∧
        (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  intro e
  induction e with
  | zero =>
    intro s hpc hnh hmax _ hpow
    obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) dst (s.regs dst) s hpc hnh rfl
    have hex2 := ProgExec_bInc (n := n) dst { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
    have h1B : 1 ≤ B := by simpa using hpow 0 (le_refl 0)
    refine ⟨_, ProgExec_bSeq hex1 hex2, ?_, ?_, ?_, ⟨hp1.1, hp1.2, hp1.3, hp1.4, hp1.5, hp1.6, hp1.7⟩⟩
    · simp [hregs1]
    · intro r' h1 _ _ _; simp [hregs1, h1]
    · exact maxReg_update_le (by rw [hmax1]; exact hmax) (by simp [hregs1]; exact h1B)
  | succ e ih =>
    intro s hpc hnh hmax hbase hpow
    obtain ⟨s1, hex1, hdst1, hoth1, hmax1, hp1⟩ :=
      ih s hpc hnh hmax hbase (fun k hk => hpow k (Nat.le_succ_of_le hk))
    have hs1_base : s1.regs base = s.regs base := hoth1 base hbd hbt1 hbt2 hbt3
    obtain ⟨s2, hex2, ht3_2, _, hoth2, hmax2, hp2⟩ :=
      ProgExec_bCopy (n := n) hdt3 hdt1 ht13.symm { s1 with pc := 0 } rfl
        hex1.2.2.choose_spec.2.2.1 hmax1 (by rw [hdst1]; exact hpow e (Nat.le_succ e))
    have hs2_t3 : s2.regs t3 = s.regs base ^ e := by rw [ht3_2, hdst1]
    have hs2_base : s2.regs base = s.regs base := by rw [hoth2 base hbt3 hbt1, hs1_base]
    obtain ⟨s3, hex3, hdst3, hoth3, hmax3, hp3⟩ :=
      ProgExec_bMul (n := n) hbt3.symm hdt3.symm ht13.symm ht23.symm
        hbd hbt1 hbt2 hdt1 hdt2 ht12 { s2 with pc := 0 } rfl
        hex2.2.2.choose_spec.2.2.1 hmax2
        (by rw [hs2_t3]; exact hpow e (Nat.le_succ e))
        (by rw [hs2_base]; exact hbase)
        (by rw [hs2_t3, hs2_base, ← pow_succ]; exact hpow (e + 1) (le_refl _))
    refine ⟨_, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3), ?_, ?_, hmax3,
      ⟨hp3.1.trans (hp2.1.trans hp1.1), hp3.2.trans (hp2.2.trans hp1.2),
       hp3.3.trans (hp2.3.trans hp1.3), hp3.4.trans (hp2.4.trans hp1.4),
       hp3.5.trans (hp2.5.trans hp1.5), hp3.6.trans (hp2.6.trans hp1.6),
       hp3.7.trans (hp2.7.trans hp1.7)⟩⟩
    · change s3.regs dst = _; rw [hdst3, hs2_t3, hs2_base, pow_succ]
    · intro r' h1 h2 h3 h4
      change s3.regs r' = _
      rw [hoth3 r' h1 h2 h3, hoth2 r' h4 h2, hoth1 r' h1 h2 h3 h4]

-- bSubIfGe a b flag rZ t1 t2:
--   if a >= b then a := a - b, flag := 1 else a unchanged, flag := 0 (preserves b; rZ stays 0)
private def bSubIfGeBody {K : ℕ} (a flag rZ t1 t2 : Fin K) : List (Instr K) :=
  bIfZero a rZ
    (bSeq (bClear flag) (bSeq (bMoveAdd t2 a) (bClear t1)))
    (bSeq (bDecSat a) (bSeq (bDecSat t1) (bInc t2)))

private def bSubIfGe {K : ℕ} (a b flag rZ t1 t2 : Fin K) : List (Instr K) :=
  bSeq (bClear flag)
    (bSeq (bInc flag)
      (bSeq (bCopy b t1 t2)
        (bWhilePos t1 (bSubIfGeBody a flag rZ t1 t2))))

private lemma ProgValid_bSubIfGe {K : ℕ} (a b flag rZ t1 t2 : Fin K) :
    ProgValid (bSubIfGe a b flag rZ t1 t2) :=
  ProgValid_bSeq (ProgValid_bClear flag)
    (ProgValid_bSeq (ProgValid_bInc flag)
      (ProgValid_bSeq (ProgValid_bCopy b t1 t2)
        (ProgValid_bWhilePos t1
          (ProgValid_bIfZero a rZ
            (ProgValid_bSeq (ProgValid_bClear flag)
              (ProgValid_bSeq (ProgValid_bMoveAdd t2 a) (ProgValid_bClear t1)))
            (ProgValid_bSeq (ProgValid_bDecSat a)
              (ProgValid_bSeq (ProgValid_bDecSat t1) (ProgValid_bInc t2)))))))

private lemma ProgExec_bSubIfGe_loop {M : Machine} {K n B : ℕ} {a flag rZ t1 t2 : Fin K}
    (haf : a ≠ flag) (harZ : a ≠ rZ) (hat1 : a ≠ t1) (hat2 : a ≠ t2)
    (hfrZ : flag ≠ rZ) (hft1 : flag ≠ t1) (hft2 : flag ≠ t2)
    (hrZt1 : rZ ≠ t1) (hrZt2 : rZ ≠ t2) (ht12 : t1 ≠ t2) :
    ∀ (rem : ℕ) (s : RegState M K), s.pc = 0 → s.halted = false →
      s.regs t1 = rem → s.regs flag = 1 → s.regs rZ = 0 →
      (∀ r', s.regs r' ≤ s.maxReg r') → (∀ r', s.maxReg r' ≤ B) →
      s.regs a + s.regs t2 ≤ B → s.regs t2 + rem ≤ B →
      ∃ s', ProgExec M K (bWhilePos t1 (bSubIfGeBody a flag rZ t1 t2)) n s s' ∧
        (if rem ≤ s.regs a then s'.regs a = s.regs a - rem ∧ s'.regs flag = 1
         else s'.regs a = s.regs a + s.regs t2 ∧ s'.regs flag = 0) ∧
        (∀ r', r' ≠ a → r' ≠ flag → r' ≠ t1 → r' ≠ t2 → s'.regs r' = s.regs r') ∧
        (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  intro rem
  induction rem with
  | zero =>
    intro s hpc hnh hrem hflag _ hle hmax _ _
    refine ⟨{ s with pc := (bSubIfGeBody a flag rZ t1 t2).length + 3 },
      ProgExec_bWhilePos_zero t1 _ s hpc hnh hrem, ?_, fun _ _ _ _ _ => rfl, hle, hmax,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp [hflag]
  | succ rem ih =>
    intro s hpc hnh hrem hflag hrZ hle hmax hbd_a hbd_t2
    by_cases ha0 : s.regs a = 0
    · obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) flag (s.regs flag) s hpc hnh rfl
      have hs1_max : ∀ r', s1.maxReg r' ≤ B := by rw [hmax1]; exact hmax
      have hs1_a : s1.regs a = 0 := by rw [hregs1]; simp [haf, ha0]
      have hs1_t2 : s1.regs t2 = s.regs t2 := by rw [hregs1]; simp [hft2.symm]
      have hs1_t1 : s1.regs t1 = rem + 1 := by rw [hregs1]; simp [hft1.symm, hrem]
      obtain ⟨s2, hex2, ht2_2, ha2, hoth2, hmax2, hp2⟩ :=
        ProgExec_bMoveAdd (n := n) hat2.symm (s.regs t2) { s1 with pc := 0 } rfl
          hex1.2.2.choose_spec.2.2.1 hs1_t2 hs1_max (by rw [hs1_a]; omega)
      have hs2_t1 : s2.regs t1 = rem + 1 := by rw [hoth2 t1 ht12 hat1.symm, hs1_t1]
      obtain ⟨s3, hex3, hregs3, hmax3, hp3⟩ :=
        ProgExec_bClear (n := n) t1 (s2.regs t1) { s2 with pc := 0 } rfl
          hex2.2.2.choose_spec.2.2.1 rfl
      have hthen := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3)
      have hs3_rZ : s3.regs rZ = 0 := by
        rw [hregs3]; simp [hrZt1]; rw [hoth2 rZ hrZt2 harZ.symm, hregs1]; simp [hfrZ.symm, hrZ]
      have hbody := ProgExec_bIfZero_zero a rZ _ (bSeq (bDecSat a) (bSeq (bDecSat t1) (bInc t2))) hpc hnh ha0 hthen hs3_rZ
      have hs3_t1 : s3.regs t1 = 0 := by rw [hregs3]; simp
      have hrest := ProgExec_bWhilePos_zero (n := n) t1 (bSubIfGeBody a flag rZ t1 t2)
        { s3 with pc := 0 } rfl hex3.2.2.choose_spec.2.2.1 hs3_t1
      have hloop := ProgExec_bWhilePos_pos t1 (bSubIfGeBody a flag rZ t1 t2) hpc hnh
        (by omega) (hle t1) hbody hrest
      have hle_s3 : ∀ r', s3.regs r' ≤ s3.maxReg r' :=
        ProgExec_regs_le_maxReg hex3 (fun q => ProgExec_regs_le_maxReg hex2 (fun q' => ProgExec_regs_le_maxReg hex1 hle q') q)
      refine ⟨_, hloop, ?_, ?_, hle_s3, by rw [hmax3]; exact hmax2,
        ⟨hp3.1.trans (hp2.1.trans hp1.1), hp3.2.trans (hp2.2.trans hp1.2),
         hp3.3.trans (hp2.3.trans hp1.3), hp3.4.trans (hp2.4.trans hp1.4),
         hp3.5.trans (hp2.5.trans hp1.5), hp3.6.trans (hp2.6.trans hp1.6),
         hp3.7.trans (hp2.7.trans hp1.7)⟩⟩
      · have hnotle : ¬(rem + 1 ≤ s.regs a) := by omega
        simp only [hnotle, ↓reduceIte]
        constructor
        · change s3.regs a = _; rw [hregs3]; simp [hat1, ha2, hs1_a, ha0]
        · change s3.regs flag = _; rw [hregs3]; simp [hft1]
          rw [hoth2 flag hft2 haf.symm, hregs1]; simp
      · intro r' h1 h2 h3 h4
        change s3.regs r' = _
        rw [hregs3]; simp [h3]; rw [hoth2 r' h4 h1, hregs1]; simp [h2]
    · have hex1 := ProgExec_bDecSat (n := n) a s hpc hnh
      let s1 : RegState M K := { s with pc := 1, regs := Function.update s.regs a (s.regs a - 1) }
      have hex2 := ProgExec_bDecSat (n := n) t1 { s1 with pc := 0 } rfl hnh
      let s2 : RegState M K := { s1 with pc := 1, regs := Function.update s1.regs t1 (s1.regs t1 - 1) }
      have hex3 := ProgExec_bInc (n := n) t2 { s2 with pc := 0 } rfl hnh
      let s3 : RegState M K :=
        { s2 with
          pc := 1
          regs := Function.update s2.regs t2 (s2.regs t2 + 1)
          maxReg := Function.update s2.maxReg t2 (max (s2.maxReg t2) (s2.regs t2 + 1)) }
      have helse := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3)
      have hbody := ProgExec_bIfZero_pos a rZ (bSeq (bClear flag) (bSeq (bMoveAdd t2 a) (bClear t1))) _ hpc hnh (by omega) (hle a) helse
      have hs3_a : s3.regs a = s.regs a - 1 := by simp [s3, s2, s1, hat2, hat1]
      have hs3_t1 : s3.regs t1 = rem := by simp [s3, s2, s1, ht12, hat1.symm, hrem]
      have hs3_t2 : s3.regs t2 = s.regs t2 + 1 := by simp [s3, s2, s1, ht12.symm, hat2.symm]
      have hs3_flag : s3.regs flag = 1 := by simp [s3, s2, s1, hft2, hft1, haf.symm, hflag]
      have hs3_rZ : s3.regs rZ = 0 := by simp [s3, s2, s1, hrZt2, hrZt1, harZ.symm, hrZ]
      have hs3_le : ∀ r', s3.regs r' ≤ s3.maxReg r' := by
        intro r'
        by_cases h1 : r' = t2
        · subst h1; simp [s3]
        · by_cases h2 : r' = t1
          · subst h2; simp [s3, s2, s1, h1, hat1.symm]; have := hle r'; omega
          · by_cases h3 : r' = a
            · subst h3; simp [s3, s2, s1, h1, h2]; have := hle r'; omega
            · simp [s3, s2, s1, h1, h2, h3, hle r']
      have hs3_max : ∀ r', s3.maxReg r' ≤ B :=
        maxReg_update_le hmax (by simp [s2, s1, ht12.symm, hat2.symm]; omega)
      obtain ⟨s4, hex4, hcond4, hoth4, hle4, hmax4, hp4⟩ :=
        ih { s3 with pc := 0 } rfl hnh hs3_t1 hs3_flag hs3_rZ hs3_le hs3_max
          (by rw [hs3_a, hs3_t2]; omega) (by rw [hs3_t2]; omega)
      have hloop := ProgExec_bWhilePos_pos t1 (bSubIfGeBody a flag rZ t1 t2) hpc hnh
        (by omega) (hle t1) hbody hex4
      refine ⟨s4, hloop, ?_, ?_, hle4, hmax4,
        ⟨hp4.1, hp4.2, hp4.3, hp4.4, hp4.5, hp4.6, hp4.7⟩⟩
      · rw [hs3_a, hs3_t2] at hcond4
        by_cases hge : rem + 1 ≤ s.regs a
        · have hge' : rem ≤ s.regs a - 1 := by omega
          simp only [hge, ↓reduceIte]
          simp only [hge', ↓reduceIte] at hcond4
          exact ⟨by omega, hcond4.2⟩
        · have hge' : ¬(rem ≤ s.regs a - 1) := by omega
          simp only [hge, ↓reduceIte]
          simp only [hge', ↓reduceIte] at hcond4
          exact ⟨by omega, hcond4.2⟩
      · intro r' h1 h2 h3 h4
        rw [hoth4 r' h1 h2 h3 h4]
        simp [s3, s2, s1, h1, h3, h4]

private lemma ProgExec_bSubIfGe {M : Machine} {K n B : ℕ} {a b flag rZ t1 t2 : Fin K}
    (hab : a ≠ b) (haf : a ≠ flag) (harZ : a ≠ rZ) (hat1 : a ≠ t1) (hat2 : a ≠ t2)
    (hbf : b ≠ flag) (hbrZ : b ≠ rZ) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2)
    (hfrZ : flag ≠ rZ) (hft1 : flag ≠ t1) (hft2 : flag ≠ t2)
    (hrZt1 : rZ ≠ t1) (hrZt2 : rZ ≠ t2) (ht12 : t1 ≠ t2)
    (s : RegState M K) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hrZ : s.regs rZ = 0) (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (h1B : 1 ≤ B) (hbd_a : s.regs a ≤ B) (hbd_b : s.regs b ≤ B) :
    ∃ s', ProgExec M K (bSubIfGe a b flag rZ t1 t2) n s s' ∧
      (if s.regs b ≤ s.regs a then s'.regs a = s.regs a - s.regs b ∧ s'.regs flag = 1
       else s'.regs a = s.regs a ∧ s'.regs flag = 0) ∧
      (∀ r', r' ≠ a → r' ≠ flag → r' ≠ t1 → r' ≠ t2 → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) flag (s.regs flag) s hpc hnh rfl
  have hex2 := ProgExec_bInc (n := n) flag { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
  let s2 : RegState M K :=
    { s1 with
      pc := 1
      regs := Function.update s1.regs flag (s1.regs flag + 1)
      maxReg := Function.update s1.maxReg flag (max (s1.maxReg flag) (s1.regs flag + 1)) }
  have hs2_flag : s2.regs flag = 1 := by simp [s2, hregs1]
  have hs2_b : s2.regs b = s.regs b := by simp [s2, hregs1, hbf]
  have hs2_a : s2.regs a = s.regs a := by simp [s2, hregs1, haf]
  have hs2_rZ : s2.regs rZ = 0 := by simp [s2, hregs1, hfrZ.symm, hrZ]
  have hs2_max : ∀ r', s2.maxReg r' ≤ B :=
    maxReg_update_le (by rw [hmax1]; exact hmax) (by simp [hregs1]; exact h1B)
  have hs2_le : ∀ r', s2.regs r' ≤ s2.maxReg r' := by
    intro r'; by_cases h : r' = flag
    · subst h; simp [s2]
    · simp [s2, h, hregs1, hmax1, hle r']
  obtain ⟨s3, hex3, ht1_3, ht2_3, hoth3, hmax3, hp3⟩ :=
    ProgExec_bCopy (n := n) hbt1 hbt2 ht12 { s2 with pc := 0 } rfl
      hex1.2.2.choose_spec.2.2.1 hs2_max (by rw [hs2_b]; exact hbd_b)
  have hs3_le : ∀ r', s3.regs r' ≤ s3.maxReg r' := ProgExec_regs_le_maxReg hex3 hs2_le
  have hs3_a : s3.regs a = s.regs a := by rw [hoth3 a hat1 hat2, hs2_a]
  have hs3_flag : s3.regs flag = 1 := by rw [hoth3 flag hft1 hft2, hs2_flag]
  have hs3_rZ : s3.regs rZ = 0 := by rw [hoth3 rZ hrZt1 hrZt2, hs2_rZ]
  have hs3_t1 : s3.regs t1 = s.regs b := by rw [ht1_3, hs2_b]
  obtain ⟨s4, hex4, hcond4, hoth4, hle4, hmax4, hp4⟩ :=
    ProgExec_bSubIfGe_loop (n := n) haf harZ hat1 hat2 hfrZ hft1 hft2 hrZt1 hrZt2 ht12
      (s.regs b) { s3 with pc := 0 } rfl hex3.2.2.choose_spec.2.2.1
      hs3_t1 hs3_flag hs3_rZ hs3_le hmax3 (by rw [hs3_a, ht2_3]; omega) (by rw [ht2_3]; omega)
  refine ⟨_, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3 hex4)),
    ?_, ?_, hle4, hmax4,
    ⟨hp4.1.trans (hp3.1.trans hp1.1), hp4.2.trans (hp3.2.trans hp1.2),
     hp4.3.trans (hp3.3.trans hp1.3), hp4.4.trans (hp3.4.trans hp1.4),
     hp4.5.trans (hp3.5.trans hp1.5), hp4.6.trans (hp3.6.trans hp1.6),
     hp4.7.trans (hp3.7.trans hp1.7)⟩⟩
  · rw [hs3_a, ht2_3] at hcond4; simpa using hcond4
  · intro r' h1 h2 h3 h4
    change s4.regs r' = _
    rw [hoth4 r' h1 h2 h3 h4, hoth3 r' h3 h4]; simp [s2, hregs1, h2]



-- bMod a b flag rZ t1 t2: a := a % b (requires b > 0, preserves b)
private def bMod {K : ℕ} (a b flag rZ t1 t2 : Fin K) : List (Instr K) :=
  bSeq (bClear flag)
    (bSeq (bInc flag)
      (bWhilePos flag (bSubIfGe a b flag rZ t1 t2)))

private lemma ProgValid_bMod {K : ℕ} (a b flag rZ t1 t2 : Fin K) :
    ProgValid (bMod a b flag rZ t1 t2) :=
  ProgValid_bSeq (ProgValid_bClear flag)
    (ProgValid_bSeq (ProgValid_bInc flag)
      (ProgValid_bWhilePos flag (ProgValid_bSubIfGe a b flag rZ t1 t2)))

private lemma ProgExec_bMod_loop {M : Machine} {K n B : ℕ} {a b flag rZ t1 t2 : Fin K}
    (hab : a ≠ b) (haf : a ≠ flag) (harZ : a ≠ rZ) (hat1 : a ≠ t1) (hat2 : a ≠ t2)
    (hbf : b ≠ flag) (hbrZ : b ≠ rZ) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2)
    (hfrZ : flag ≠ rZ) (hft1 : flag ≠ t1) (hft2 : flag ≠ t2)
    (hrZt1 : rZ ≠ t1) (hrZt2 : rZ ≠ t2) (ht12 : t1 ≠ t2) :
    ∀ (va : ℕ) (s : RegState M K), s.pc = 0 → s.halted = false →
      s.regs a = va → 0 < s.regs b → s.regs flag = 1 → s.regs rZ = 0 →
      (∀ r', s.regs r' ≤ s.maxReg r') → (∀ r', s.maxReg r' ≤ B) →
      1 ≤ B → va ≤ B → s.regs b ≤ B →
      ∃ s', ProgExec M K (bWhilePos flag (bSubIfGe a b flag rZ t1 t2)) n s s' ∧
        s'.regs a = va % s.regs b ∧
        (∀ r', r' ≠ a → r' ≠ flag → r' ≠ t1 → r' ≠ t2 → s'.regs r' = s.regs r') ∧
        (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  intro va
  induction va using Nat.strong_induction_on with
  | h va ih =>
    intro s hpc hnh hva hbpos hflag hrZ hle hmax h1B hvaB hbB
    obtain ⟨s1, hex1, hcond1, hoth1, hle1, hmax1, hp1⟩ :=
      ProgExec_bSubIfGe (n := n) hab haf harZ hat1 hat2 hbf hbrZ hbt1 hbt2 hfrZ hft1 hft2 hrZt1 hrZt2 ht12
        s hpc hnh hrZ hle hmax h1B (by omega) hbB
    by_cases hge : s.regs b ≤ va
    · have hge' : s.regs b ≤ s.regs a := by omega
      simp only [hge', ↓reduceIte] at hcond1
      have hs1_b : s1.regs b = s.regs b := hoth1 b hab.symm hbf hbt1 hbt2
      have hs1_rZ : s1.regs rZ = 0 := by rw [hoth1 rZ harZ.symm hfrZ.symm hrZt1 hrZt2, hrZ]
      have hlt : va - s.regs b < va := by omega
      obtain ⟨s2, hex2, ha2, hoth2, hle2, hmax2, hp2⟩ :=
        ih (va - s.regs b) hlt { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
          (by rw [hcond1.1, hva]) (by rw [hs1_b]; exact hbpos) hcond1.2 hs1_rZ hle1 hmax1 h1B
          (by omega) (by rw [hs1_b]; exact hbB)
      have hloop := ProgExec_bWhilePos_pos flag (bSubIfGe a b flag rZ t1 t2) hpc hnh
        (by omega) (hle flag) hex1 hex2
      refine ⟨s2, hloop, ?_, ?_, hle2, hmax2,
        ⟨hp2.1.trans hp1.1, hp2.2.trans hp1.2, hp2.3.trans hp1.3, hp2.4.trans hp1.4,
         hp2.5.trans hp1.5, hp2.6.trans hp1.6, hp2.7.trans hp1.7⟩⟩
      · rw [ha2, hs1_b, Nat.mod_eq_sub_mod hge]
      · intro r' h1 h2 h3 h4; rw [hoth2 r' h1 h2 h3 h4, hoth1 r' h1 h2 h3 h4]
    · have hge' : ¬(s.regs b ≤ s.regs a) := by omega
      simp only [hge', ↓reduceIte] at hcond1
      have hrest := ProgExec_bWhilePos_zero (n := n) flag (bSubIfGe a b flag rZ t1 t2)
        { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 hcond1.2
      have hloop := ProgExec_bWhilePos_pos flag (bSubIfGe a b flag rZ t1 t2) hpc hnh
        (by omega) (hle flag) hex1 hrest
      refine ⟨_, hloop, ?_, hoth1, hle1, hmax1,
        ⟨hp1.1, hp1.2, hp1.3, hp1.4, hp1.5, hp1.6, hp1.7⟩⟩
      change s1.regs a = va % s.regs b
      rw [hcond1.1, hva, Nat.mod_eq_of_lt (by omega)]

private lemma ProgExec_bMod {M : Machine} {K n B : ℕ} {a b flag rZ t1 t2 : Fin K}
    (hab : a ≠ b) (haf : a ≠ flag) (harZ : a ≠ rZ) (hat1 : a ≠ t1) (hat2 : a ≠ t2)
    (hbf : b ≠ flag) (hbrZ : b ≠ rZ) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2)
    (hfrZ : flag ≠ rZ) (hft1 : flag ≠ t1) (hft2 : flag ≠ t2)
    (hrZt1 : rZ ≠ t1) (hrZt2 : rZ ≠ t2) (ht12 : t1 ≠ t2)
    (s : RegState M K) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hbpos : 0 < s.regs b) (hrZ : s.regs rZ = 0)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (h1B : 1 ≤ B) (hbd_a : s.regs a ≤ B) (hbd_b : s.regs b ≤ B) :
    ∃ s', ProgExec M K (bMod a b flag rZ t1 t2) n s s' ∧
      s'.regs a = s.regs a % s.regs b ∧
      (∀ r', r' ≠ a → r' ≠ flag → r' ≠ t1 → r' ≠ t2 → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) flag (s.regs flag) s hpc hnh rfl
  have hex2 := ProgExec_bInc (n := n) flag { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
  let s2 : RegState M K :=
    { s1 with
      pc := 1
      regs := Function.update s1.regs flag (s1.regs flag + 1)
      maxReg := Function.update s1.maxReg flag (max (s1.maxReg flag) (s1.regs flag + 1)) }
  have hs2_a : s2.regs a = s.regs a := by simp [s2, hregs1, haf]
  have hs2_b : s2.regs b = s.regs b := by simp [s2, hregs1, hbf]
  have hs2_flag : s2.regs flag = 1 := by simp [s2, hregs1]
  have hs2_rZ : s2.regs rZ = 0 := by simp [s2, hregs1, hfrZ.symm, hrZ]
  have hs2_max : ∀ r', s2.maxReg r' ≤ B :=
    maxReg_update_le (by rw [hmax1]; exact hmax) (by simp [hregs1]; exact h1B)
  have hs2_le : ∀ r', s2.regs r' ≤ s2.maxReg r' := by
    intro r'; by_cases h : r' = flag
    · subst h; simp [s2]
    · simp [s2, h, hregs1, hmax1, hle r']
  obtain ⟨s3, hex3, ha3, hoth3, hle3, hmax3, hp3⟩ :=
    ProgExec_bMod_loop (n := n) hab haf harZ hat1 hat2 hbf hbrZ hbt1 hbt2 hfrZ hft1 hft2 hrZt1 hrZt2 ht12
      (s.regs a) { s2 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
      hs2_a (by rw [hs2_b]; exact hbpos) hs2_flag hs2_rZ hs2_le hs2_max h1B hbd_a (by rw [hs2_b]; exact hbd_b)
  refine ⟨_, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3), ?_, ?_, hle3, hmax3,
    ⟨hp3.1.trans hp1.1, hp3.2.trans hp1.2, hp3.3.trans hp1.3, hp3.4.trans hp1.4,
     hp3.5.trans hp1.5, hp3.6.trans hp1.6, hp3.7.trans hp1.7⟩⟩
  · change s3.regs a = _; rw [ha3, hs2_b]
  · intro r' h1 h2 h3 h4; change s3.regs r' = _; rw [hoth3 r' h1 h2 h3 h4]; simp [s2, hregs1, h2]

-- bLt a b flag rZ t1 t2 t3: flag := if a < b then 1 else 0 (preserves a, b)
private def bLt {K : ℕ} (a b flag rZ t1 t2 t3 : Fin K) : List (Instr K) :=
  bSeq (bCopy a t3 t1)
    (bSeq (bSubIfGe t3 b flag rZ t1 t2)
      (bIfZero flag rZ (bInc flag) (bClear flag)))

private lemma ProgValid_bLt {K : ℕ} (a b flag rZ t1 t2 t3 : Fin K) :
    ProgValid (bLt a b flag rZ t1 t2 t3) :=
  ProgValid_bSeq (ProgValid_bCopy a t3 t1)
    (ProgValid_bSeq (ProgValid_bSubIfGe t3 b flag rZ t1 t2)
      (ProgValid_bIfZero flag rZ (ProgValid_bInc flag) (ProgValid_bClear flag)))

private lemma ProgExec_bLt {M : Machine} {K n B : ℕ} {a b flag rZ t1 t2 t3 : Fin K}
    (hab : a ≠ b) (haf : a ≠ flag) (harZ : a ≠ rZ) (hat1 : a ≠ t1) (hat2 : a ≠ t2) (hat3 : a ≠ t3)
    (hbf : b ≠ flag) (hbrZ : b ≠ rZ) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (hbt3 : b ≠ t3)
    (hfrZ : flag ≠ rZ) (hft1 : flag ≠ t1) (hft2 : flag ≠ t2) (hft3 : flag ≠ t3)
    (hrZt1 : rZ ≠ t1) (hrZt2 : rZ ≠ t2) (hrZt3 : rZ ≠ t3)
    (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht23 : t2 ≠ t3)
    (s : RegState M K) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hrZ : s.regs rZ = 0) (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (h1B : 1 ≤ B) (hbd_a : s.regs a ≤ B) (hbd_b : s.regs b ≤ B) :
    ∃ s', ProgExec M K (bLt a b flag rZ t1 t2 t3) n s s' ∧
      s'.regs flag = (if s.regs a < s.regs b then 1 else 0) ∧
      (∀ r', r' ≠ flag → r' ≠ t1 → r' ≠ t2 → r' ≠ t3 → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  obtain ⟨s1, hex1, ht3_1, _, hoth1, hmax1, hp1⟩ :=
    ProgExec_bCopy (n := n) hat3 hat1 ht13.symm s hpc hnh hmax hbd_a
  have hs1_le := ProgExec_regs_le_maxReg hex1 hle
  have hs1_b : s1.regs b = s.regs b := hoth1 b hbt3 hbt1
  have hs1_rZ : s1.regs rZ = 0 := by rw [hoth1 rZ hrZt3 hrZt1, hrZ]
  obtain ⟨s2, hex2, hcond2, hoth2, hle2, hmax2, hp2⟩ :=
    ProgExec_bSubIfGe (n := n) hbt3.symm hft3.symm hrZt3.symm ht13.symm ht23.symm
      hbf hbrZ hbt1 hbt2 hfrZ hft1 hft2 hrZt1 hrZt2 ht12
      { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 hs1_rZ hs1_le hmax1 h1B
      (by rw [ht3_1]; exact hbd_a) (by rw [hs1_b]; exact hbd_b)
  have hs2_rZ : s2.regs rZ = 0 := by rw [hoth2 rZ hrZt3 hfrZ.symm hrZt1 hrZt2, hs1_rZ]
  rw [hs1_b, ht3_1] at hcond2
  by_cases hlt : s.regs a < s.regs b
  · have hnotge : ¬(s.regs b ≤ s.regs a) := by omega
    simp only [hnotge, ↓reduceIte] at hcond2
    have hthen := ProgExec_bInc (n := n) flag { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1
    have hif := ProgExec_bIfZero_zero (s := { s2 with pc := 0 }) flag rZ (bInc flag) (bClear flag) rfl
      hex2.2.2.choose_spec.2.2.1 hcond2.2 hthen (by simp [hfrZ.symm, hs2_rZ])
    have hex_all := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hif)
    refine ⟨_, hex_all, ?_, ?_, ProgExec_regs_le_maxReg hex_all hle,
      maxReg_update_le hmax2 (by rw [hcond2.2]; exact h1B),
      ⟨hp2.1.trans hp1.1, hp2.2.trans hp1.2, hp2.3.trans hp1.3, hp2.4.trans hp1.4,
       hp2.5.trans hp1.5, hp2.6.trans hp1.6, hp2.7.trans hp1.7⟩⟩
    · simp [hlt, hcond2.2]
    · intro r' h1 h2 h3 h4; simp [h1]; rw [hoth2 r' h4 h1 h2 h3, hoth1 r' h4 h2]
  · have hge : s.regs b ≤ s.regs a := by omega
    simp only [hge, ↓reduceIte] at hcond2
    obtain ⟨s3, hex3, hregs3, hmax3, hp3⟩ :=
      ProgExec_bClear (n := n) flag (s2.regs flag) { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1 rfl
    have hif := ProgExec_bIfZero_pos (s := { s2 with pc := 0 }) flag rZ (bInc flag) (bClear flag) rfl
      hex2.2.2.choose_spec.2.2.1 (by change 0 < s2.regs flag; omega) (hle2 flag) hex3
    have hex_all := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hif)
    refine ⟨_, hex_all, ?_, ?_, ProgExec_regs_le_maxReg hex_all hle,
      by rw [hmax3]; exact hmax2,
      ⟨hp3.1.trans (hp2.1.trans hp1.1), hp3.2.trans (hp2.2.trans hp1.2),
       hp3.3.trans (hp2.3.trans hp1.3), hp3.4.trans (hp2.4.trans hp1.4),
       hp3.5.trans (hp2.5.trans hp1.5), hp3.6.trans (hp2.6.trans hp1.6),
       hp3.7.trans (hp2.7.trans hp1.7)⟩⟩
    · change s3.regs flag = _; rw [hregs3]; simp [hlt]
    · intro r' h1 h2 h3 h4; change s3.regs r' = _; rw [hregs3]; simp [h1]; rw [hoth2 r' h4 h1 h2 h3, hoth1 r' h4 h2]

-- bEq a b flag rZ t1 t2 t3: flag := if a == b then 1 else 0 (preserves a, b)
private def bEq {K : ℕ} (a b flag rZ t1 t2 t3 : Fin K) : List (Instr K) :=
  bSeq (bCopy a t3 t1)
    (bSeq (bSubIfGe t3 b flag rZ t1 t2)
      (bIfZero flag rZ [] (bIfZero t3 rZ [] (bClear flag))))

private lemma ProgValid_bEq {K : ℕ} (a b flag rZ t1 t2 t3 : Fin K) :
    ProgValid (bEq a b flag rZ t1 t2 t3) :=
  ProgValid_bSeq (ProgValid_bCopy a t3 t1)
    (ProgValid_bSeq (ProgValid_bSubIfGe t3 b flag rZ t1 t2)
      (ProgValid_bIfZero flag rZ (fun _ h => absurd h List.not_mem_nil)
        (ProgValid_bIfZero t3 rZ (fun _ h => absurd h List.not_mem_nil) (ProgValid_bClear flag))))

private lemma ProgExec_bEq {M : Machine} {K n B : ℕ} {a b flag rZ t1 t2 t3 : Fin K}
    (hab : a ≠ b) (haf : a ≠ flag) (harZ : a ≠ rZ) (hat1 : a ≠ t1) (hat2 : a ≠ t2) (hat3 : a ≠ t3)
    (hbf : b ≠ flag) (hbrZ : b ≠ rZ) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (hbt3 : b ≠ t3)
    (hfrZ : flag ≠ rZ) (hft1 : flag ≠ t1) (hft2 : flag ≠ t2) (hft3 : flag ≠ t3)
    (hrZt1 : rZ ≠ t1) (hrZt2 : rZ ≠ t2) (hrZt3 : rZ ≠ t3)
    (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht23 : t2 ≠ t3)
    (s : RegState M K) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hrZ : s.regs rZ = 0) (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (h1B : 1 ≤ B) (hbd_a : s.regs a ≤ B) (hbd_b : s.regs b ≤ B) :
    ∃ s', ProgExec M K (bEq a b flag rZ t1 t2 t3) n s s' ∧
      s'.regs flag = (if s.regs a = s.regs b then 1 else 0) ∧
      (∀ r', r' ≠ flag → r' ≠ t1 → r' ≠ t2 → r' ≠ t3 → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  obtain ⟨s1, hex1, ht3_1, _, hoth1, hmax1, hp1⟩ :=
    ProgExec_bCopy (n := n) hat3 hat1 ht13.symm s hpc hnh hmax hbd_a
  have hs1_le := ProgExec_regs_le_maxReg hex1 hle
  have hs1_b : s1.regs b = s.regs b := hoth1 b hbt3 hbt1
  have hs1_rZ : s1.regs rZ = 0 := by rw [hoth1 rZ hrZt3 hrZt1, hrZ]
  obtain ⟨s2, hex2, hcond2, hoth2, hle2, hmax2, hp2⟩ :=
    ProgExec_bSubIfGe (n := n) hbt3.symm hft3.symm hrZt3.symm ht13.symm ht23.symm
      hbf hbrZ hbt1 hbt2 hfrZ hft1 hft2 hrZt1 hrZt2 ht12
      { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 hs1_rZ hs1_le hmax1 h1B
      (by rw [ht3_1]; exact hbd_a) (by rw [hs1_b]; exact hbd_b)
  have hs2_rZ : s2.regs rZ = 0 := by rw [hoth2 rZ hrZt3 hfrZ.symm hrZt1 hrZt2, hs1_rZ]
  have hnh2 := hex2.2.2.choose_spec.2.2.1
  rw [hs1_b, ht3_1] at hcond2
  by_cases hge : s.regs b ≤ s.regs a
  · simp only [hge, ↓reduceIte] at hcond2
    by_cases heq : s.regs a = s.regs b
    · have ht30 : s2.regs t3 = 0 := by omega
      have hinner := ProgExec_bIfZero_zero (s := { s2 with pc := 0 }) t3 rZ [] (bClear flag) rfl hnh2 ht30
        (ProgExec_empty M K n { s2 with pc := 0 } rfl hnh2) hs2_rZ
      have houter := ProgExec_bIfZero_pos (s := { s2 with pc := 0 }) flag rZ [] _ rfl hnh2 (by change 0 < s2.regs flag; omega) (hle2 flag) hinner
      have hex_all := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 houter)
      refine ⟨_, hex_all, ?_, ?_, ProgExec_regs_le_maxReg hex_all hle, hmax2,
        ⟨hp2.1.trans hp1.1, hp2.2.trans hp1.2, hp2.3.trans hp1.3, hp2.4.trans hp1.4,
         hp2.5.trans hp1.5, hp2.6.trans hp1.6, hp2.7.trans hp1.7⟩⟩
      · change s2.regs flag = _; simp [heq, hcond2.2]
      · intro r' h1 h2 h3 h4; change s2.regs r' = _; rw [hoth2 r' h4 h1 h2 h3, hoth1 r' h4 h2]
    · have ht3pos : 0 < s2.regs t3 := by omega
      obtain ⟨s3, hex3, hregs3, hmax3, hp3⟩ :=
        ProgExec_bClear (n := n) flag (s2.regs flag) { s2 with pc := 0 } rfl hnh2 rfl
      have hinner := ProgExec_bIfZero_pos (s := { s2 with pc := 0 }) t3 rZ [] (bClear flag) rfl hnh2 ht3pos (hle2 t3) hex3
      have houter := ProgExec_bIfZero_pos (s := { s2 with pc := 0 }) flag rZ [] _ rfl hnh2 (by change 0 < s2.regs flag; omega) (hle2 flag) hinner
      have hex_all := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 houter)
      refine ⟨_, hex_all, ?_, ?_, ProgExec_regs_le_maxReg hex_all hle, by rw [hmax3]; exact hmax2,
        ⟨hp3.1.trans (hp2.1.trans hp1.1), hp3.2.trans (hp2.2.trans hp1.2),
         hp3.3.trans (hp2.3.trans hp1.3), hp3.4.trans (hp2.4.trans hp1.4),
         hp3.5.trans (hp2.5.trans hp1.5), hp3.6.trans (hp2.6.trans hp1.6),
         hp3.7.trans (hp2.7.trans hp1.7)⟩⟩
      · change s3.regs flag = _; rw [hregs3]; simp [heq]
      · intro r' h1 h2 h3 h4; change s3.regs r' = _; rw [hregs3]; simp [h1]; rw [hoth2 r' h4 h1 h2 h3, hoth1 r' h4 h2]
  · simp only [hge, ↓reduceIte] at hcond2
    have hne : s.regs a ≠ s.regs b := by omega
    have houter := ProgExec_bIfZero_zero (s := { s2 with pc := 0 }) flag rZ [] (bIfZero t3 rZ [] (bClear flag)) rfl hnh2
      hcond2.2 (ProgExec_empty M K n { s2 with pc := 0 } rfl hnh2) hs2_rZ
    have hex_all := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 houter)
    refine ⟨_, hex_all, ?_, ?_, ProgExec_regs_le_maxReg hex_all hle, hmax2,
      ⟨hp2.1.trans hp1.1, hp2.2.trans hp1.2, hp2.3.trans hp1.3, hp2.4.trans hp1.4,
       hp2.5.trans hp1.5, hp2.6.trans hp1.6, hp2.7.trans hp1.7⟩⟩
    · change s2.regs flag = _; simp [hne, hcond2.2]
    · intro r' h1 h2 h3 h4; change s2.regs r' = _; rw [hoth2 r' h4 h1 h2 h3, hoth1 r' h4 h2]

-- bPowMod x e m dst rZ t1 t2 t3 t4: dst := x ^ e % m (requires m > 0, preserves x, e, m)
private def bPowMod {K : ℕ} (x e m dst rZ t1 t2 t3 t4 : Fin K) : List (Instr K) :=
  bSeq (bClear dst)
    (bSeq (bInc dst)
      (bSeq (bMod dst m t4 rZ t1 t2)
        (bSeq (bCopy e t3 t1)
          (bLoopDec t3
            (bSeq (bMul dst x t4 t1 t2)
              (bSeq (bCopy t4 dst t1)
                (bMod dst m t4 rZ t1 t2)))))))

private lemma ProgValid_bPowMod {K : ℕ} (x e m dst rZ t1 t2 t3 t4 : Fin K) :
    ProgValid (bPowMod x e m dst rZ t1 t2 t3 t4) :=
  ProgValid_bSeq (ProgValid_bClear dst)
    (ProgValid_bSeq (ProgValid_bInc dst)
      (ProgValid_bSeq (ProgValid_bMod dst m t4 rZ t1 t2)
        (ProgValid_bSeq (ProgValid_bCopy e t3 t1)
          (ProgValid_bLoopDec t3
            (ProgValid_bSeq (ProgValid_bMul dst x t4 t1 t2)
              (ProgValid_bSeq (ProgValid_bCopy t4 dst t1)
                (ProgValid_bMod dst m t4 rZ t1 t2)))))))

private lemma ProgExec_bPowMod_loop {M : Machine} {K n B : ℕ} {x m dst rZ t1 t2 t3 t4 : Fin K}
    (hxm : x ≠ m) (hxd : x ≠ dst) (hxrZ : x ≠ rZ) (hxt1 : x ≠ t1) (hxt2 : x ≠ t2) (hxt3 : x ≠ t3) (hxt4 : x ≠ t4)
    (hmd : m ≠ dst) (hmrZ : m ≠ rZ) (hmt1 : m ≠ t1) (hmt2 : m ≠ t2) (hmt3 : m ≠ t3) (hmt4 : m ≠ t4)
    (hdrZ : dst ≠ rZ) (hdt1 : dst ≠ t1) (hdt2 : dst ≠ t2) (hdt3 : dst ≠ t3) (hdt4 : dst ≠ t4)
    (hrZt1 : rZ ≠ t1) (hrZt2 : rZ ≠ t2) (hrZt3 : rZ ≠ t3) (hrZt4 : rZ ≠ t4)
    (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht14 : t1 ≠ t4) (ht23 : t2 ≠ t3) (ht24 : t2 ≠ t4) (ht34 : t3 ≠ t4) :
    ∀ (k : ℕ) (s : RegState M K), s.pc = 0 → s.halted = false →
      s.regs t3 = k → 0 < s.regs m → s.regs dst < s.regs m → s.regs rZ = 0 →
      (∀ r', s.regs r' ≤ s.maxReg r') → (∀ r', s.maxReg r' ≤ B) →
      1 ≤ B → s.regs x ≤ B → s.regs m ≤ B → s.regs m * s.regs x ≤ B →
      ∃ s', ProgExec M K
        (bLoopDec t3 (bSeq (bMul dst x t4 t1 t2) (bSeq (bCopy t4 dst t1) (bMod dst m t4 rZ t1 t2)))) n s s' ∧
        s'.regs dst = (s.regs dst * s.regs x ^ k) % s.regs m ∧
        (∀ r', r' ≠ dst → r' ≠ t1 → r' ≠ t2 → r' ≠ t3 → r' ≠ t4 → s'.regs r' = s.regs r') ∧
        (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  intro k
  induction k with
  | zero =>
    intro s hpc hnh hk hmpos hdlt _ hle hmax _ _ _ _
    refine ⟨_, ProgExec_bLoopDec_zero t3 _ s hpc hnh hk, ?_, fun _ _ _ _ _ _ => rfl, hle, hmax,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp [Nat.mod_eq_of_lt hdlt]
  | succ k ih =>
    intro s hpc hnh hk hmpos hdlt hrZ hle hmax h1B hxB hmB hmxB
    let s0 : RegState M K := { s with pc := 0, regs := Function.update s.regs t3 (s.regs t3 - 1) }
    have hs0_d : s0.regs dst = s.regs dst := by simp [s0, hdt3]
    have hs0_x : s0.regs x = s.regs x := by simp [s0, hxt3]
    have hs0_m : s0.regs m = s.regs m := by simp [s0, hmt3]
    have hs0_t3 : s0.regs t3 = k := by simp [s0, hk]
    have hs0_rZ : s0.regs rZ = 0 := by simp [s0, hrZt3, hrZ]
    have hs0_le : ∀ r', s0.regs r' ≤ s0.maxReg r' := by
      intro r'; by_cases h : r' = t3
      · subst h; simp [s0]; have := hle r'; omega
      · simp [s0, h, hle r']
    have hdx_le : s.regs dst * s.regs x ≤ B :=
      le_trans (Nat.mul_le_mul_right _ (le_of_lt hdlt)) hmxB
    obtain ⟨s1, hex1, ht4_1, hoth1, hmax1, hp1⟩ :=
      ProgExec_bMul (n := n) hxd.symm hdt4 hdt1 hdt2 hxt4 hxt1 hxt2 ht14.symm ht24.symm ht12
        s0 rfl hnh hmax (by rw [hs0_d]; omega) (by rw [hs0_x]; exact hxB) (by rw [hs0_d, hs0_x]; exact hdx_le)
    have hs1_t4 : s1.regs t4 = s.regs dst * s.regs x := by rw [ht4_1, hs0_d, hs0_x]
    obtain ⟨s2, hex2, hd2, _, hoth2, hmax2, hp2⟩ :=
      ProgExec_bCopy (n := n) hdt4.symm ht14.symm hdt1 { s1 with pc := 0 } rfl
        hex1.2.2.choose_spec.2.2.1 hmax1 (by rw [hs1_t4]; exact hdx_le)
    have hs2_le := ProgExec_regs_le_maxReg hex2 (fun q => ProgExec_regs_le_maxReg hex1 hs0_le q)
    have hs2_d : s2.regs dst = s.regs dst * s.regs x := by rw [hd2, hs1_t4]
    have hs2_m : s2.regs m = s.regs m := by rw [hoth2 m hmd hmt1, hoth1 m hmt4 hmt1 hmt2, hs0_m]
    have hs2_rZ : s2.regs rZ = 0 := by rw [hoth2 rZ hdrZ.symm hrZt1, hoth1 rZ hrZt4 hrZt1 hrZt2, hs0_rZ]
    have hs2_x : s2.regs x = s.regs x := by rw [hoth2 x hxd hxt1, hoth1 x hxt4 hxt1 hxt2, hs0_x]
    have hs2_t3 : s2.regs t3 = k := by rw [hoth2 t3 hdt3.symm ht13.symm, hoth1 t3 ht34 ht13.symm ht23.symm, hs0_t3]
    obtain ⟨s3, hex3, hd3, hoth3, hle3, hmax3, hp3⟩ :=
      ProgExec_bMod (n := n) hmd.symm hdt4 hdrZ hdt1 hdt2 hmt4 hmrZ hmt1 hmt2
        hrZt4.symm ht14.symm ht24.symm hrZt1 hrZt2 ht12
        { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1
        (by rw [hs2_m]; exact hmpos) hs2_rZ hs2_le hmax2 h1B
        (by rw [hs2_d]; exact hdx_le) (by rw [hs2_m]; exact hmB)
    have hbody := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3)
    have hs3_d : s3.regs dst = (s.regs dst * s.regs x) % s.regs m := by rw [hd3, hs2_d, hs2_m]
    have hs3_m : s3.regs m = s.regs m := by rw [hoth3 m hmd hmt4 hmt1 hmt2, hs2_m]
    have hs3_x : s3.regs x = s.regs x := by rw [hoth3 x hxd hxt4 hxt1 hxt2, hs2_x]
    have hs3_t3 : s3.regs t3 = k := by rw [hoth3 t3 hdt3.symm ht34 ht13.symm ht23.symm, hs2_t3]
    have hs3_rZ : s3.regs rZ = 0 := by rw [hoth3 rZ hdrZ.symm hrZt4 hrZt1 hrZt2, hs2_rZ]
    obtain ⟨s4, hex4, hd4, hoth4, hle4, hmax4, hp4⟩ :=
      ih { s3 with pc := 0 } rfl hex3.2.2.choose_spec.2.2.1 hs3_t3
        (by rw [hs3_m]; exact hmpos) (by rw [hs3_d, hs3_m]; exact Nat.mod_lt _ hmpos)
        hs3_rZ hle3 hmax3 h1B (by rw [hs3_x]; exact hxB) (by rw [hs3_m]; exact hmB)
        (by rw [hs3_m, hs3_x]; exact hmxB)
    refine ⟨s4, ProgExec_bLoopDec_pos t3 _ hpc hnh (by omega) hbody hex4, ?_, ?_, hle4, hmax4,
      ⟨hp4.1.trans (hp3.1.trans (hp2.1.trans hp1.1)),
       hp4.2.trans (hp3.2.trans (hp2.2.trans hp1.2)),
       hp4.3.trans (hp3.3.trans (hp2.3.trans hp1.3)),
       hp4.4.trans (hp3.4.trans (hp2.4.trans hp1.4)),
       hp4.5.trans (hp3.5.trans (hp2.5.trans hp1.5)),
       hp4.6.trans (hp3.6.trans (hp2.6.trans hp1.6)),
       hp4.7.trans (hp3.7.trans (hp2.7.trans hp1.7))⟩⟩
    · rw [hd4, hs3_d, hs3_x, hs3_m, Nat.mod_mul_mod]
      have : s.regs dst * s.regs x * s.regs x ^ k = s.regs dst * s.regs x ^ (k + 1) := by
        rw [pow_succ', mul_assoc]
      rw [this]
    · intro r' h1 h2 h3 h4 h5
      rw [hoth4 r' h1 h2 h3 h4 h5, hoth3 r' h1 h5 h2 h3, hoth2 r' h1 h2, hoth1 r' h5 h2 h3]
      simp [s0, h4]


private lemma ProgExec_bPowMod {M : Machine} {K n B : ℕ} {x e m dst rZ t1 t2 t3 t4 : Fin K}
    (hxe : x ≠ e) (hxm : x ≠ m) (hxd : x ≠ dst) (hxrZ : x ≠ rZ) (hxt1 : x ≠ t1) (hxt2 : x ≠ t2) (hxt3 : x ≠ t3) (hxt4 : x ≠ t4)
    (hem : e ≠ m) (hed : e ≠ dst) (herZ : e ≠ rZ) (het1 : e ≠ t1) (het2 : e ≠ t2) (het3 : e ≠ t3) (het4 : e ≠ t4)
    (hmd : m ≠ dst) (hmrZ : m ≠ rZ) (hmt1 : m ≠ t1) (hmt2 : m ≠ t2) (hmt3 : m ≠ t3) (hmt4 : m ≠ t4)
    (hdrZ : dst ≠ rZ) (hdt1 : dst ≠ t1) (hdt2 : dst ≠ t2) (hdt3 : dst ≠ t3) (hdt4 : dst ≠ t4)
    (hrZt1 : rZ ≠ t1) (hrZt2 : rZ ≠ t2) (hrZt3 : rZ ≠ t3) (hrZt4 : rZ ≠ t4)
    (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht14 : t1 ≠ t4) (ht23 : t2 ≠ t3) (ht24 : t2 ≠ t4) (ht34 : t3 ≠ t4)
    (s : RegState M K) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hmpos : 0 < s.regs m) (hrZ : s.regs rZ = 0)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (h1B : 1 ≤ B) (hxB : s.regs x ≤ B) (heB : s.regs e ≤ B) (hmB : s.regs m ≤ B) (hmxB : s.regs m * s.regs x ≤ B) :
    ∃ s', ProgExec M K (bPowMod x e m dst rZ t1 t2 t3 t4) n s s' ∧
      s'.regs dst = s.regs x ^ s.regs e % s.regs m ∧
      (∀ r', r' ≠ dst → r' ≠ t1 → r' ≠ t2 → r' ≠ t3 → r' ≠ t4 → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) dst (s.regs dst) s hpc hnh rfl
  have hex2 := ProgExec_bInc (n := n) dst { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
  let s2 : RegState M K :=
    { s1 with
      pc := 1
      regs := Function.update s1.regs dst (s1.regs dst + 1)
      maxReg := Function.update s1.maxReg dst (max (s1.maxReg dst) (s1.regs dst + 1)) }
  have hs2_d : s2.regs dst = 1 := by simp [s2, hregs1]
  have hs2_m : s2.regs m = s.regs m := by simp [s2, hregs1, hmd]
  have hs2_e : s2.regs e = s.regs e := by simp [s2, hregs1, hed]
  have hs2_x : s2.regs x = s.regs x := by simp [s2, hregs1, hxd]
  have hs2_rZ : s2.regs rZ = 0 := by simp [s2, hregs1, hdrZ.symm, hrZ]
  have hs2_le : ∀ r', s2.regs r' ≤ s2.maxReg r' := by
    intro r'; by_cases h : r' = dst
    · subst h; simp [s2]
    · simp [s2, h, hregs1, hmax1, hle r']
  have hs2_max : ∀ r', s2.maxReg r' ≤ B :=
    maxReg_update_le (by rw [hmax1]; exact hmax) (by simp [hregs1]; exact h1B)
  obtain ⟨s3, hex3, hd3, hoth3, hle3, hmax3, hp3⟩ :=
    ProgExec_bMod (n := n) hmd.symm hdt4 hdrZ hdt1 hdt2 hmt4 hmrZ hmt1 hmt2
      hrZt4.symm ht14.symm ht24.symm hrZt1 hrZt2 ht12
      { s2 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
      (by rw [hs2_m]; exact hmpos) hs2_rZ hs2_le hs2_max h1B
      (by rw [hs2_d]; exact h1B) (by rw [hs2_m]; exact hmB)
  have hs3_d : s3.regs dst = 1 % s.regs m := by rw [hd3, hs2_d, hs2_m]
  have hs3_e : s3.regs e = s.regs e := by rw [hoth3 e hed het4 het1 het2, hs2_e]
  have hs3_x : s3.regs x = s.regs x := by rw [hoth3 x hxd hxt4 hxt1 hxt2, hs2_x]
  have hs3_m : s3.regs m = s.regs m := by rw [hoth3 m hmd hmt4 hmt1 hmt2, hs2_m]
  have hs3_rZ : s3.regs rZ = 0 := by rw [hoth3 rZ hdrZ.symm hrZt4 hrZt1 hrZt2, hs2_rZ]
  obtain ⟨s4, hex4, ht3_4, _, hoth4, hmax4, hp4⟩ :=
    ProgExec_bCopy (n := n) het3 het1 ht13.symm { s3 with pc := 0 } rfl
      hex3.2.2.choose_spec.2.2.1 hmax3 (by rw [hs3_e]; exact heB)
  have hs4_le := ProgExec_regs_le_maxReg hex4 (fun q => hle3 q)
  have hs4_d : s4.regs dst = 1 % s.regs m := by rw [hoth4 dst hdt3 hdt1, hs3_d]
  have hs4_x : s4.regs x = s.regs x := by rw [hoth4 x hxt3 hxt1, hs3_x]
  have hs4_m : s4.regs m = s.regs m := by rw [hoth4 m hmt3 hmt1, hs3_m]
  have hs4_rZ : s4.regs rZ = 0 := by rw [hoth4 rZ hrZt3 hrZt1, hs3_rZ]
  have hs4_t3 : s4.regs t3 = s.regs e := by rw [ht3_4, hs3_e]
  obtain ⟨s5, hex5, hd5, hoth5, hle5, hmax5, hp5⟩ :=
    ProgExec_bPowMod_loop (n := n) hxm hxd hxrZ hxt1 hxt2 hxt3 hxt4 hmd hmrZ hmt1 hmt2 hmt3 hmt4
      hdrZ hdt1 hdt2 hdt3 hdt4 hrZt1 hrZt2 hrZt3 hrZt4 ht12 ht13 ht14 ht23 ht24 ht34
      (s.regs e) { s4 with pc := 0 } rfl hex4.2.2.choose_spec.2.2.1 hs4_t3
      (by rw [hs4_m]; exact hmpos) (by rw [hs4_d, hs4_m]; exact Nat.mod_lt _ hmpos)
      hs4_rZ hs4_le hmax4 h1B (by rw [hs4_x]; exact hxB) (by rw [hs4_m]; exact hmB)
      (by rw [hs4_m, hs4_x]; exact hmxB)
  refine ⟨_, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3 (ProgExec_bSeq hex4 hex5))),
    ?_, ?_, hle5, hmax5,
    ⟨hp5.1.trans (hp4.1.trans (hp3.1.trans hp1.1)),
     hp5.2.trans (hp4.2.trans (hp3.2.trans hp1.2)),
     hp5.3.trans (hp4.3.trans (hp3.3.trans hp1.3)),
     hp5.4.trans (hp4.4.trans (hp3.4.trans hp1.4)),
     hp5.5.trans (hp4.5.trans (hp3.5.trans hp1.5)),
     hp5.6.trans (hp4.6.trans (hp3.6.trans hp1.6)),
     hp5.7.trans (hp4.7.trans (hp3.7.trans hp1.7))⟩⟩
  · change s5.regs dst = _
    rw [hd5, hs4_d, hs4_x, hs4_m, Nat.mod_mul_mod, one_mul]
  · intro r' h1 h2 h3 h4 h5
    change s5.regs r' = _
    rw [hoth5 r' h1 h2 h3 h4 h5, hoth4 r' h4 h2, hoth3 r' h1 h5 h2 h3]
    simp [s2, hregs1, h1]

-- bEmitCodeNat r t1: emits codeNat (s.regs r), preserving r and setting t1 := 0
private def bEmitCodeNat {K : ℕ} (r t1 : Fin K) : List (Instr K) :=
  bSeq (bClear t1)
    (bSeq (bLoopDec r (bSeq (bEmit true) (bInc t1)))
      (bSeq (bMoveAdd t1 r) (bEmit false)))

private lemma ProgValid_bEmitCodeNat {K : ℕ} (r t1 : Fin K) : ProgValid (bEmitCodeNat r t1) :=
  ProgValid_bSeq (ProgValid_bClear t1)
    (ProgValid_bSeq (ProgValid_bLoopDec r (ProgValid_bSeq (ProgValid_bEmit true) (ProgValid_bInc t1)))
      (ProgValid_bSeq (ProgValid_bMoveAdd t1 r) (ProgValid_bEmit false)))

private lemma ProgExec_bEmitCodeNat_loop {M : Machine} {K n B : ℕ} {r t1 : Fin K} (hne : r ≠ t1) :
    ∀ (v : ℕ) (s : RegState M K), s.pc = 0 → s.halted = false → s.regs r = v →
      (∀ r', s.maxReg r' ≤ B) → s.regs t1 + v ≤ B →
      ∃ s', ProgExec M K (bLoopDec r (bSeq (bEmit true) (bInc t1))) n s s' ∧
        s'.regs r = 0 ∧ s'.regs t1 = s.regs t1 + v ∧
        (∀ r', r' ≠ r → r' ≠ t1 → s'.regs r' = s.regs r') ∧
        (∀ r', s'.maxReg r' ≤ B) ∧
        s'.output = s.output ++ List.replicate v true ∧
        s'.inputPos = s.inputPos ∧ s'.mState = s.mState ∧ s'.mPos = s.mPos ∧
        s'.mTape = s.mTape ∧ s'.mHalted = s.mHalted ∧ s'.mMaxPos = s.mMaxPos := by
  intro v
  induction v with
  | zero =>
    intro s hpc hnh hv hmax _
    exact ⟨_, ProgExec_bLoopDec_zero r _ s hpc hnh hv, hv, by simp, fun _ _ _ => rfl, hmax,
      by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ v ih =>
    intro s hpc hnh hv hmax hbd
    let s0 : RegState M K := { s with pc := 0, regs := Function.update s.regs r (s.regs r - 1) }
    have he1 := ProgExec_bEmit (n := n) true s0 rfl hnh
    let s1 : RegState M K := { s0 with pc := 1, output := s0.output ++ [true] }
    have he2 := ProgExec_bInc (n := n) t1 { s1 with pc := 0 } rfl hnh
    have hbody := ProgExec_bSeq he1 he2
    let s2 : RegState M K :=
      { s1 with
        pc := 2
        regs := Function.update s1.regs t1 (s1.regs t1 + 1)
        maxReg := Function.update s1.maxReg t1 (max (s1.maxReg t1) (s1.regs t1 + 1)) }
    have hs2_r : s2.regs r = v := by simp [s2, s1, s0, hne, hv]
    have hs2_t1 : s2.regs t1 = s.regs t1 + 1 := by simp [s2, s1, s0, hne.symm]
    have hs2_max : ∀ r', s2.maxReg r' ≤ B := maxReg_update_le hmax (by simp [s1, s0, hne.symm]; omega)
    obtain ⟨s3, hex3, hr3, ht1_3, hoth3, hmax3, hout3, hin3, hms3, hmp3, hmt3, hmh3, hmm3⟩ :=
      ih { s2 with pc := 0 } rfl hnh hs2_r hs2_max (by rw [hs2_t1]; omega)
    refine ⟨s3, ProgExec_bLoopDec_pos r _ hpc hnh (by omega) hbody hex3,
      hr3, by rw [ht1_3, hs2_t1]; omega,
      fun r' h1 h2 => by rw [hoth3 r' h1 h2]; simp [s2, s1, s0, h1, h2],
      hmax3, ?_, hin3, hms3, hmp3, hmt3, hmh3, hmm3⟩
    rw [hout3]
    change s.output ++ [true] ++ List.replicate v true = s.output ++ List.replicate (v + 1) true
    rw [List.append_assoc, List.replicate_succ]; rfl

private lemma ProgExec_bEmitCodeNat {M : Machine} {K n B : ℕ} {r t1 : Fin K} (hne : r ≠ t1)
    (s : RegState M K) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hmax : ∀ r', s.maxReg r' ≤ B) (hbd : s.regs r ≤ B) :
    ∃ s', ProgExec M K (bEmitCodeNat r t1) n s s' ∧
      s'.regs t1 = 0 ∧ (∀ r', r' ≠ t1 → s'.regs r' = s.regs r') ∧
      (∀ r', s'.maxReg r' ≤ B) ∧
      s'.output = s.output ++ codeNat (s.regs r) ∧
      s'.inputPos = s.inputPos ∧ s'.mState = s.mState ∧ s'.mPos = s.mPos ∧
      s'.mTape = s.mTape ∧ s'.mHalted = s.mHalted ∧ s'.mMaxPos = s.mMaxPos := by
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) t1 (s.regs t1) s hpc hnh rfl
  have hs1_r : s1.regs r = s.regs r := by rw [hregs1]; simp [hne]
  have hs1_t1 : s1.regs t1 = 0 := by rw [hregs1]; simp
  obtain ⟨s2, hex2, hr2, ht1_2, hoth2, hmax2, hout2, hin2, hms2, hmp2, hmt2, hmh2, hmm2⟩ :=
    ProgExec_bEmitCodeNat_loop (n := n) hne (s.regs r) { s1 with pc := 0 } rfl
      hex1.2.2.choose_spec.2.2.1 hs1_r (by rw [hmax1]; exact hmax) (by rw [hs1_t1]; omega)
  obtain ⟨s3, hex3, ht1_3, hr3, hoth3, hmax3, hp3⟩ :=
    ProgExec_bMoveAdd (n := n) hne.symm (s.regs r) { s2 with pc := 0 } rfl
      hex2.2.2.choose_spec.2.2.1 (by rw [ht1_2, hs1_t1]; omega) hmax2 (by rw [hr2]; omega)
  have hex4 := ProgExec_bEmit (n := n) false { s3 with pc := 0 } rfl hex3.2.2.choose_spec.2.2.1
  refine ⟨_, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3 hex4)),
    ht1_3, ?_, hmax3, ?_,
    hp3.1.trans (hin2.trans hp1.1), hp3.2.trans (hms2.trans hp1.2),
    hp3.3.trans (hmp2.trans hp1.3), hp3.4.trans (hmt2.trans hp1.4),
    hp3.5.trans (hmh2.trans hp1.5), hp3.7.trans (hmm2.trans hp1.7)⟩
  · intro r' hnt
    by_cases hrr : r' = r
    · subst hrr; change s3.regs r' = _; rw [hr3, hr2]; omega
    · change s3.regs r' = _; rw [hoth3 r' hnt hrr, hoth2 r' hrr hnt, hregs1]; simp [hnt]
  · change s3.output ++ [false] = _
    rw [hp3.6, hout2, hp1.6, List.append_assoc]; rfl

-- bForLoop idx lim flag rZ t1 t2 t3 body: for idx = 0 to lim - 1 { body }
private def bForLoop {K : ℕ} (idx lim flag rZ t1 t2 t3 : Fin K)
    (body : List (Instr K)) : List (Instr K) :=
  bSeq (bClear idx)
    (bSeq (bLt idx lim flag rZ t1 t2 t3)
      (bWhilePos flag
        (bSeq body
          (bSeq (bInc idx)
            (bLt idx lim flag rZ t1 t2 t3)))))

private lemma ProgValid_bForLoop {K : ℕ} (idx lim flag rZ t1 t2 t3 : Fin K)
    {body : List (Instr K)} (hb : ProgValid body) :
    ProgValid (bForLoop idx lim flag rZ t1 t2 t3 body) :=
  ProgValid_bSeq (ProgValid_bClear idx)
    (ProgValid_bSeq (ProgValid_bLt idx lim flag rZ t1 t2 t3)
      (ProgValid_bWhilePos flag
        (ProgValid_bSeq hb
          (ProgValid_bSeq (ProgValid_bInc idx)
            (ProgValid_bLt idx lim flag rZ t1 t2 t3)))))

private lemma ProgExec_bForLoop {M : Machine} {K n B : ℕ} {idx lim flag rZ t1 t2 t3 : Fin K}
    (hil : idx ≠ lim) (hif : idx ≠ flag) (hirZ : idx ≠ rZ) (hit1 : idx ≠ t1) (hit2 : idx ≠ t2) (hit3 : idx ≠ t3)
    (hlf : lim ≠ flag) (hlrZ : lim ≠ rZ) (hlt1 : lim ≠ t1) (hlt2 : lim ≠ t2) (hlt3 : lim ≠ t3)
    (hfrZ : flag ≠ rZ) (hft1 : flag ≠ t1) (hft2 : flag ≠ t2) (hft3 : flag ≠ t3)
    (hrZt1 : rZ ≠ t1) (hrZt2 : rZ ≠ t2) (hrZt3 : rZ ≠ t3)
    (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht23 : t2 ≠ t3)
    (body : List (Instr K)) (L : ℕ) (Inv : ℕ → RegState M K → Prop)
    (hInv_scratch : ∀ k u v, Inv k u →
      (∀ r', r' ≠ flag → r' ≠ t1 → r' ≠ t2 → r' ≠ t3 → v.regs r' = u.regs r') →
      v.output = u.output → v.inputPos = u.inputPos → v.mState = u.mState →
      v.mPos = u.mPos → v.mTape = u.mTape → v.mHalted = u.mHalted → v.mMaxPos = u.mMaxPos →
      (∀ r', v.regs r' ≤ v.maxReg r') → (∀ r', v.maxReg r' ≤ B) → Inv k v)
    (hstep : ∀ k < L, ∀ u : RegState M K, u.pc = 0 → u.halted = false →
      u.regs idx = k → u.regs lim = L → u.regs rZ = 0 →
      (∀ r', u.regs r' ≤ u.maxReg r') → (∀ r', u.maxReg r' ≤ B) → Inv k u →
      ∃ u', ProgExec M K body n u u' ∧
        u'.regs idx = k ∧ u'.regs lim = L ∧ u'.regs rZ = 0 ∧
        (∀ r', u'.regs r' ≤ u'.maxReg r') ∧ (∀ r', u'.maxReg r' ≤ B) ∧
        Inv (k + 1) { u' with regs := Function.update u'.regs idx (k + 1) })
    (s : RegState M K) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hlim : s.regs lim = L) (hrZ : s.regs rZ = 0)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (h1B : 1 ≤ B) (hLB : L ≤ B)
    (hInv0 : Inv 0 { s with regs := Function.update s.regs idx 0 }) :
    ∃ s', ProgExec M K (bForLoop idx lim flag rZ t1 t2 t3 body) n s s' ∧
      s'.regs idx = L ∧ s'.regs lim = L ∧ s'.regs rZ = 0 ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧ Inv L s' := by
  -- Inner loop induction on rem = L - k
  have hloop : ∀ (rem k : ℕ) (u : RegState M K), k + rem = L →
      u.pc = 0 → u.halted = false → u.regs idx = k → u.regs lim = L → u.regs rZ = 0 →
      u.regs flag = (if k < L then 1 else 0) →
      (∀ r', u.regs r' ≤ u.maxReg r') → (∀ r', u.maxReg r' ≤ B) → Inv k u →
      ∃ v, ProgExec M K (bWhilePos flag (bSeq body (bSeq (bInc idx) (bLt idx lim flag rZ t1 t2 t3)))) n u v ∧
        v.regs idx = L ∧ v.regs lim = L ∧ v.regs rZ = 0 ∧
        (∀ r', v.regs r' ≤ v.maxReg r') ∧ (∀ r', v.maxReg r' ≤ B) ∧ Inv L v := by
    intro rem
    induction rem with
    | zero =>
      intro k u hkL hpcu hnhu hidxu hlimu hrZu hflagu hleu hmaxu hInvu
      have hk_eq : k = L := by omega
      subst hk_eq
      have hf0 : u.regs flag = 0 := by simpa using hflagu
      refine ⟨_, ProgExec_bWhilePos_zero flag _ u hpcu hnhu hf0, hidxu, hlimu, hrZu, hleu, hmaxu, ?_⟩
      exact hInv_scratch k u _ hInvu (fun _ _ _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl hleu hmaxu
    | succ rem ih =>
      intro k u hkL hpcu hnhu hidxu hlimu hrZu hflagu hleu hmaxu hInvu
      have hklt : k < L := by omega
      have hf1 : u.regs flag = 1 := by simpa [hklt] using hflagu
      obtain ⟨u1, hex1, hidx1, hlim1, hrZ1, hle1, hmax1, hInv1⟩ :=
        hstep k hklt u hpcu hnhu hidxu hlimu hrZu hleu hmaxu hInvu
      have hex2 := ProgExec_bInc (n := n) idx { u1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
      let u2 : RegState M K :=
        { u1 with
          pc := 1
          regs := Function.update u1.regs idx (u1.regs idx + 1)
          maxReg := Function.update u1.maxReg idx (max (u1.maxReg idx) (u1.regs idx + 1)) }
      have hu2_idx : u2.regs idx = k + 1 := by simp [u2, hidx1]
      have hu2_lim : u2.regs lim = L := by simp [u2, hil.symm, hlim1]
      have hu2_rZ : u2.regs rZ = 0 := by simp [u2, hirZ.symm, hrZ1]
      have hu2_le : ∀ r', u2.regs r' ≤ u2.maxReg r' := by
        intro r'; by_cases h : r' = idx
        · subst h; simp [u2]
        · simp [u2, h, hle1 r']
      have hu2_max : ∀ r', u2.maxReg r' ≤ B := maxReg_update_le hmax1 (by omega)
      obtain ⟨u3, hex3, hflag3, hoth3, hle3, hmax3, hp3⟩ :=
        ProgExec_bLt (n := n) hil hif hirZ hit1 hit2 hit3 hlf hlrZ hlt1 hlt2 hlt3
          hfrZ hft1 hft2 hft3 hrZt1 hrZt2 hrZt3 ht12 ht13 ht23
          { u2 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 hu2_rZ hu2_le hu2_max h1B
          (by rw [hu2_idx]; omega) (by rw [hu2_lim]; exact hLB)
      have hu3_idx : u3.regs idx = k + 1 := by rw [hoth3 idx hif hit1 hit2 hit3, hu2_idx]
      have hu3_lim : u3.regs lim = L := by rw [hoth3 lim hlf hlt1 hlt2 hlt3, hu2_lim]
      have hu3_rZ : u3.regs rZ = 0 := by rw [hoth3 rZ hfrZ.symm hrZt1 hrZt2 hrZt3, hu2_rZ]
      have hInv3 : Inv (k + 1) { u3 with pc := 0 } :=
        hInv_scratch (k + 1) { u1 with regs := Function.update u1.regs idx (k + 1) } { u3 with pc := 0 }
          hInv1
          (fun r' h1 h2 h3 h4 => by change u3.regs r' = _; rw [hoth3 r' h1 h2 h3 h4]; simp [u2, hidx1])
          hp3.6 hp3.1 hp3.2 hp3.3 hp3.4 hp3.5 hp3.7 hle3 hmax3
      have hbody := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3)
      obtain ⟨v, hexv, hidxv, hlimv, hrZv, hlev, hmaxv, hInvv⟩ :=
        ih (k + 1) { u3 with pc := 0 } (by omega) rfl hex3.2.2.choose_spec.2.2.1
          hu3_idx hu3_lim hu3_rZ (by rw [hflag3, hu2_idx, hu2_lim]) hle3 hmax3 hInv3
      exact ⟨v, ProgExec_bWhilePos_pos flag _ hpcu hnhu (by omega) (hleu flag) hbody hexv,
        hidxv, hlimv, hrZv, hlev, hmaxv, hInvv⟩
  -- Run bClear idx, bLt, then hloop
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) idx (s.regs idx) s hpc hnh rfl
  have hs1_idx : s1.regs idx = 0 := by rw [hregs1]; simp
  have hs1_lim : s1.regs lim = L := by rw [hregs1]; simp [hil.symm, hlim]
  have hs1_rZ : s1.regs rZ = 0 := by rw [hregs1]; simp [hirZ.symm, hrZ]
  have hs1_le := ProgExec_regs_le_maxReg hex1 hle
  have hs1_max : ∀ r', s1.maxReg r' ≤ B := by rw [hmax1]; exact hmax
  obtain ⟨s2, hex2, hflag2, hoth2, hle2, hmax2, hp2⟩ :=
    ProgExec_bLt (n := n) hil hif hirZ hit1 hit2 hit3 hlf hlrZ hlt1 hlt2 hlt3
      hfrZ hft1 hft2 hft3 hrZt1 hrZt2 hrZt3 ht12 ht13 ht23
      { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 hs1_rZ hs1_le hs1_max h1B
      (by rw [hs1_idx]; omega) (by rw [hs1_lim]; exact hLB)
  have hs2_idx : s2.regs idx = 0 := by rw [hoth2 idx hif hit1 hit2 hit3, hs1_idx]
  have hs2_lim : s2.regs lim = L := by rw [hoth2 lim hlf hlt1 hlt2 hlt3, hs1_lim]
  have hs2_rZ : s2.regs rZ = 0 := by rw [hoth2 rZ hfrZ.symm hrZt1 hrZt2 hrZt3, hs1_rZ]
  have hInv2 : Inv 0 { s2 with pc := 0 } :=
    hInv_scratch 0 { s with regs := Function.update s.regs idx 0 } { s2 with pc := 0 } hInv0
      (fun r' h1 h2 h3 h4 => by change s2.regs r' = _; rw [hoth2 r' h1 h2 h3 h4, hregs1])
      (hp2.6.trans hp1.6) (hp2.1.trans hp1.1) (hp2.2.trans hp1.2)
      (hp2.3.trans hp1.3) (hp2.4.trans hp1.4) (hp2.5.trans hp1.5) (hp2.7.trans hp1.7)
      hle2 hmax2
  obtain ⟨s3, hex3, hidx3, hlim3, hrZ3, hle3, hmax3, hInv3⟩ :=
    hloop L 0 { s2 with pc := 0 } (Nat.zero_add L) rfl hex2.2.2.choose_spec.2.2.1
      hs2_idx hs2_lim hs2_rZ (by rw [hflag2, hs1_idx, hs1_lim]) hle2 hmax2 hInv2
  refine ⟨_, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3), hidx3, hlim3, hrZ3, hle3, hmax3, ?_⟩
  exact hInv_scratch L s3 _ hInv3 (fun _ _ _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl hle3 hmax3


/-! ### Part C2a: Sub-Machine Output Stream Reader (`K = 24`) -/

private abbrev Kreg : ℕ := 25
private abbrev rZero   : Fin Kreg := ⟨0, by decide⟩
private abbrev rN      : Fin Kreg := ⟨1, by decide⟩
private abbrev rR      : Fin Kreg := ⟨2, by decide⟩
private abbrev rR2     : Fin Kreg := ⟨3, by decide⟩
private abbrev rR3     : Fin Kreg := ⟨4, by decide⟩
private abbrev rWlen   : Fin Kreg := ⟨5, by decide⟩
private abbrev rWidx   : Fin Kreg := ⟨6, by decide⟩
private abbrev rS      : Fin Kreg := ⟨7, by decide⟩
private abbrev rX      : Fin Kreg := ⟨8, by decide⟩
private abbrev rK      : Fin Kreg := ⟨9, by decide⟩
private abbrev rU      : Fin Kreg := ⟨10, by decide⟩
private abbrev rV      : Fin Kreg := ⟨11, by decide⟩
private abbrev rI      : Fin Kreg := ⟨12, by decide⟩
private abbrev rJ      : Fin Kreg := ⟨13, by decide⟩
private abbrev rA      : Fin Kreg := ⟨14, by decide⟩
private abbrev rB      : Fin Kreg := ⟨15, by decide⟩
private abbrev rC      : Fin Kreg := ⟨16, by decide⟩
private abbrev rD      : Fin Kreg := ⟨17, by decide⟩
private abbrev rE      : Fin Kreg := ⟨18, by decide⟩
private abbrev rF      : Fin Kreg := ⟨19, by decide⟩
private abbrev rMInPos : Fin Kreg := ⟨20, by decide⟩
private abbrev rMInBit : Fin Kreg := ⟨21, by decide⟩
private abbrev rSkip   : Fin Kreg := ⟨22, by decide⟩
private abbrev rVal    : Fin Kreg := ⟨23, by decide⟩
private abbrev rMatSkip : Fin Kreg := ⟨24, by decide⟩

private lemma workPos_mem_range_visited (M : Machine) (x : List Bool) (u : ℕ) (i : Fin M.workTapes) :
    ∀ p ≤ (run M x u).workPos i, (i, p) ∈ (run M x u).visited := by
  induction u with
  | zero =>
    intro p hp
    have hp0 : p = 0 := by simpa [run, initialConfig] using hp
    subst hp0
    simpa [run, initialConfig] using workPos_mem_visited M x 0 i
  | succ u ih =>
    intro p hp
    change (i, p) ∈ (step M x (run M x u)).visited
    change p ≤ (step M x (run M x u)).workPos i at hp
    unfold step at hp ⊢
    cases hh : (run M x u).halted with
    | some _ =>
      simp only [hh] at hp ⊢
      exact ih p hp
    | none =>
      simp only [hh] at hp ⊢
      have hmove : ((M.transition (run M x u).state (x[(run M x u).inputPos]?)
          (fun j => (run M x u).workTape j ((run M x u).workPos j))).workMove i).apply
          ((run M x u).workPos i) ≤ (run M x u).workPos i + 1 := by
        cases (M.transition (run M x u).state (x[(run M x u).inputPos]?)
          (fun j => (run M x u).workTape j ((run M x u).workPos j))).workMove i <;>
          simp [Move.apply] <;> omega
      by_cases hle : p ≤ (run M x u).workPos i
      · exact Finset.mem_union_left _ (ih p hle)
      · have hpeq : p = ((M.transition (run M x u).state (x[(run M x u).inputPos]?)
            (fun j => (run M x u).workTape j ((run M x u).workPos j))).workMove i).apply
            ((run M x u).workPos i) := by omega
        subst hpeq
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

private lemma workPos_le_visited_card (M : Machine) (x : List Bool) (u : ℕ) (i : Fin M.workTapes) :
    (run M x u).workPos i + 1 ≤ (run M x u).visited.card := by
  let S : Finset (Fin M.workTapes × ℕ) :=
    (Finset.range ((run M x u).workPos i + 1)).image (fun p => (i, p))
  have hsub : S ⊆ (run M x u).visited := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [Finset.mem_range] at hp
    exact workPos_mem_range_visited M x u i p (by omega)
  have hcard : S.card = (run M x u).workPos i + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]
  rw [← hcard]
  exact Finset.card_le_card hsub

private structure MRunInv (M : Machine) (n u : ℕ) (s : RegState M Kreg) : Prop where
  mState_eq : s.mState = (run M (List.replicate n true) u).state
  mPos_eq : s.mPos = (run M (List.replicate n true) u).workPos
  mTape_eq : s.mTape = (run M (List.replicate n true) u).workTape
  mHalted_eq : s.mHalted = (run M (List.replicate n true) u).halted
  inPos_eq : s.regs rMInPos = (run M (List.replicate n true) u).inputPos

private def mStepTarget (o : Option Bool) (m : Move) : ℕ :=
  match m, o with
  | .left,  .some true  => 1
  | .left,  .some false => 2
  | .left,  .none       => 3
  | .right, .some true  => 4
  | .right, .some false => 5
  | .right, .none       => 6
  | .stay,  .some true  => 7
  | .stay,  .some false => 8
  | .stay,  .none       => 9

private def oTarget : Option Bool → ℕ
  | .some true  => 7
  | .some false => 8
  | .none       => 9

private def bMStepDispatch : List (Instr Kreg) :=
  [ .mStep rMInBit 10 mStepTarget,
    .dec rMInPos 7 7,
    .dec rMInPos 8 8,
    .dec rMInPos 9 9,
    .inc rMInPos 7,
    .inc rMInPos 8,
    .inc rMInPos 9,
    .inc rA 8,
    .inc rA 9,
    .inc rA 10 ]

private lemma ProgValid_bMStepDispatch : ProgValid bMStepDispatch := by
  intro ins hins
  simp only [bMStepDispatch, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by simp [bMStepDispatch], fun o m => ?_⟩
    cases m <;> cases o <;> simp [mStepTarget, bMStepDispatch]
    all_goals (rename_i b; cases b <;> simp [mStepTarget, bMStepDispatch])
  all_goals simp [bMStepDispatch]

private def bMStepOnce : List (Instr Kreg) :=
  bSeq (bClear rA)
    (bSeq (bLt rMInPos rN rMInBit rZero rB rC rD)
      bMStepDispatch)

private lemma ProgValid_bMStepOnce : ProgValid bMStepOnce :=
  ProgValid_bSeq (ProgValid_bClear rA)
    (ProgValid_bSeq (ProgValid_bLt rMInPos rN rMInBit rZero rB rC rD) ProgValid_bMStepDispatch)

private lemma regRun_one (M : Machine) (K : ℕ) (prog : List (Instr K)) (n : ℕ) (s : RegState M K) :
    regRun M K prog n 1 s = regStep M K prog n s := rfl

private lemma regRun_two (M : Machine) (K : ℕ) (prog : List (Instr K)) (n : ℕ) (s : RegState M K) :
    regRun M K prog n 2 s = regStep M K prog n (regStep M K prog n s) := rfl

private lemma ProgExec_bMStepDispatch_tail {M : Machine} {n : ℕ}
    (s : RegState M Kreg) (hnh : s.halted = false) (hrA : s.regs rA = 0)
    (o : Option Bool) :
    let add := 10 - oTarget o
    let s' : RegState M Kreg :=
      { s with
        pc := 10
        regs := Function.update s.regs rA add
        maxReg := Function.update s.maxReg rA (max (s.maxReg rA) add) }
    regRun M Kreg bMStepDispatch n add { s with pc := oTarget o } = s' ∧
    (∀ j < add, (regRun M Kreg bMStepDispatch n j { s with pc := oTarget o }).pc < 10 ∧
      (regRun M Kreg bMStepDispatch n j { s with pc := oTarget o }).halted = false) := by
  rcases o with _ | b
  · -- none: oTarget = 9, add = 1
    have hstep9 : regStep M Kreg bMStepDispatch n { s with pc := 9 } =
        { s with
          pc := 10, regs := Function.update s.regs rA 1,
          maxReg := Function.update s.maxReg rA (max (s.maxReg rA) 1) } := by
      simp [regStep, hnh, bMStepDispatch, hrA]
    refine ⟨by simp [oTarget, regRun, hstep9], fun j hj => ?_⟩
    simp only [oTarget] at hj ⊢
    interval_cases j; exact ⟨by simp [regRun], by simp [regRun, hnh]⟩
  · cases b with
    | false =>
      have hstep8 : regStep M Kreg bMStepDispatch n { s with pc := 8 } =
          { s with
          pc := 9, regs := Function.update s.regs rA 1,
            maxReg := Function.update s.maxReg rA (max (s.maxReg rA) 1) } := by
        simp [regStep, hnh, bMStepDispatch, hrA]
      have hstep9 : regStep M Kreg bMStepDispatch n
          { s with
          pc := 9, regs := Function.update s.regs rA 1,
            maxReg := Function.update s.maxReg rA (max (s.maxReg rA) 1) } =
          { s with
          pc := 10, regs := Function.update s.regs rA 2,
            maxReg := Function.update s.maxReg rA (max (s.maxReg rA) 2) } := by
        have hm : max (max (s.maxReg rA) 1) 2 = max (s.maxReg rA) 2 := by omega
        simp [regStep, hnh, bMStepDispatch, hm]
      refine ⟨by simp [oTarget, regRun, hstep8, hstep9], fun j hj => ?_⟩
      simp only [oTarget] at hj ⊢
      interval_cases j <;> exact ⟨by simp only [regRun, regRun_one, hstep8]; omega, by simp only [regRun, regRun_one, hstep8]; exact hnh⟩
    | true =>
      have hstep7 : regStep M Kreg bMStepDispatch n { s with pc := 7 } =
          { s with
          pc := 8, regs := Function.update s.regs rA 1,
            maxReg := Function.update s.maxReg rA (max (s.maxReg rA) 1) } := by
        simp [regStep, hnh, bMStepDispatch, hrA]
      have hstep8 : regStep M Kreg bMStepDispatch n
          { s with
          pc := 8, regs := Function.update s.regs rA 1,
            maxReg := Function.update s.maxReg rA (max (s.maxReg rA) 1) } =
          { s with
          pc := 9, regs := Function.update s.regs rA 2,
            maxReg := Function.update s.maxReg rA (max (s.maxReg rA) 2) } := by
        have hm : max (max (s.maxReg rA) 1) 2 = max (s.maxReg rA) 2 := by omega
        simp [regStep, hnh, bMStepDispatch, hm]
      have hstep9 : regStep M Kreg bMStepDispatch n
          { s with
          pc := 9, regs := Function.update s.regs rA 2,
            maxReg := Function.update s.maxReg rA (max (s.maxReg rA) 2) } =
          { s with
          pc := 10, regs := Function.update s.regs rA 3,
            maxReg := Function.update s.maxReg rA (max (s.maxReg rA) 3) } := by
        have hm : max (max (s.maxReg rA) 2) 3 = max (s.maxReg rA) 3 := by omega
        simp [regStep, hnh, bMStepDispatch, hm]
      refine ⟨by simp [oTarget, regRun, hstep7, hstep8, hstep9], fun j hj => ?_⟩
      simp only [oTarget] at hj ⊢
      interval_cases j <;> exact ⟨by simp only [regRun, regRun_one, regRun_two, hstep7, hstep8]; omega, by simp only [regRun, regRun_one, regRun_two, hstep7, hstep8]; exact hnh⟩

private lemma ProgExec_bMStepOnce {M : Machine} {n u tHalt B : ℕ}
    (hu : u ≤ tHalt) (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hinv : MRunInv M n u s)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ i, s.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card)
    (h3B : 3 ≤ B) (hnB : n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B) :
    ∃ s', ProgExec M Kreg bMStepOnce n s s' ∧
      (match (run M (List.replicate n true) u).halted with
       | some _ => s'.regs rA = 0 ∧ MRunInv M n u s'
       | none =>
         let a := M.transition (run M (List.replicate n true) u).state
           ((List.replicate n true)[(run M (List.replicate n true) u).inputPos]?)
           (fun i => (run M (List.replicate n true) u).workTape i ((run M (List.replicate n true) u).workPos i))
         s'.regs rA = (match a.output with | none => 1 | some false => 2 | some true => 3) ∧
         MRunInv M n (u + 1) s') ∧
      (∀ r', r' ≠ rA → r' ≠ rMInBit → r' ≠ rMInPos → r' ≠ rB → r' ≠ rC → r' ≠ rD → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ i, s'.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.output = s.output ∧ s'.inputPos = s.inputPos := by
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) rA (s.regs rA) s hpc hnh rfl
  have hs1_le := ProgExec_regs_le_maxReg hex1 hle
  have hs1_max : ∀ r', s1.maxReg r' ≤ B := by rw [hmax1]; exact hmax
  have hs1_inPos : s1.regs rMInPos = (run M (List.replicate n true) u).inputPos := by
    rw [hregs1, Function.update_of_ne (by decide), hinv.inPos_eq]
  have hs1_N : s1.regs rN = n := by rw [hregs1, Function.update_of_ne (by decide), hN]
  have hs1_rZ : s1.regs rZero = 0 := by rw [hregs1, Function.update_of_ne (by decide), hrZ]
  obtain ⟨s2, hex2, hbit2, hoth2, hle2, hmax2, hp2⟩ :=
    ProgExec_bLt (n := n) (a := rMInPos) (b := rN) (flag := rMInBit) (rZ := rZero) (t1 := rB) (t2 := rC) (t3 := rD) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 hs1_rZ hs1_le hs1_max (by omega)
      (by rw [hs1_inPos]; exact hinB u hu) (by rw [hs1_N]; exact hnB)
  have hnh2 : s2.halted = false := hex2.2.2.choose_spec.2.2.1
  have hs2_rA : s2.regs rA = 0 := by
    rw [hoth2 rA (by decide) (by decide) (by decide) (by decide), hregs1]; simp
  have hs2_inPos : s2.regs rMInPos = (run M (List.replicate n true) u).inputPos := by
    rw [hoth2 rMInPos (by decide) (by decide) (by decide) (by decide), hs1_inPos]
  have hs2_bit : s2.regs rMInBit = (if (run M (List.replicate n true) u).inputPos < n then 1 else 0) := by
    rw [hbit2, hs1_inPos, hs1_N]
  have hs2_inv : MRunInv M n u s2 :=
    ⟨hp2.2.trans (hp1.2.trans hinv.mState_eq),
     hp2.3.trans (hp1.3.trans hinv.mPos_eq),
     hp2.4.trans (hp1.4.trans hinv.mTape_eq),
     hp2.5.trans (hp1.5.trans hinv.mHalted_eq),
     hs2_inPos⟩
  have hs2_mmax : ∀ i, s2.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card := by
    intro i; rw [hp2.7, hp1.7]; exact hmmax i
  cases hhalt : (run M (List.replicate n true) u).halted with
  | some hb =>
    have hstep0 : regStep M Kreg bMStepDispatch n { s2 with pc := 0 } = { s2 with pc := 10 } := by
      simp [regStep, hnh2, bMStepDispatch, hs2_inv.mHalted_eq, hhalt]
    have hex3 : ProgExec M Kreg bMStepDispatch n { s2 with pc := 0 } { s2 with pc := 10 } := by
      refine ⟨rfl, hnh2, 1, by simp [regRun, hstep0], rfl, hnh2, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0; exact ⟨by simp [regRun, bMStepDispatch], by simp [regRun, hnh2]⟩
    have hex_all := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3)
    refine ⟨_, hex_all, ⟨hs2_rA, ⟨hs2_inv.1, hs2_inv.2, hs2_inv.3, hs2_inv.4, hs2_inv.5⟩⟩, ?_, ProgExec_regs_le_maxReg hex_all hle, hmax2,
      hs2_mmax, hp2.6.trans hp1.6, hp2.1.trans hp1.1⟩
    intro r' h1 h2 _ h4 h5 h6
    change s2.regs r' = _
    rw [hoth2 r' h2 h4 h5 h6, hregs1]; simp [h1]
  | none =>
    have hu_lt : u < tHalt := by
      by_contra hge
      have heq : u = tHalt := by omega
      rw [heq, htHalt] at hhalt; cases hhalt
    have hinSym : (if s2.regs rMInBit = 0 then (none : Option Bool) else some true) =
        (List.replicate n true)[(run M (List.replicate n true) u).inputPos]? := by
      rw [hs2_bit]
      by_cases hlt : (run M (List.replicate n true) u).inputPos < n
      · simp [hlt]
      · simp [hlt, List.getElem?_eq_none (show (List.replicate n true).length ≤ _ by simp; omega)]
    let a := M.transition (run M (List.replicate n true) u).state
      ((List.replicate n true)[(run M (List.replicate n true) u).inputPos]?)
      (fun i => (run M (List.replicate n true) u).workTape i ((run M (List.replicate n true) u).workPos i))
    let s3 : RegState M Kreg :=
      { s2 with
        pc := mStepTarget a.output a.inputMove
        mState := a.nextState
        mPos := fun i => (a.workMove i).apply ((run M (List.replicate n true) u).workPos i)
        mTape := fun i p => if p = (run M (List.replicate n true) u).workPos i then a.write i
          else (run M (List.replicate n true) u).workTape i p
        mHalted := a.halt
        mMaxPos := fun i => max (s2.mMaxPos i) ((a.workMove i).apply ((run M (List.replicate n true) u).workPos i)) }
    have hstep0 : regStep M Kreg bMStepDispatch n { s2 with pc := 0 } = s3 := by
      unfold regStep
      have hmh2 : s2.mHalted = none := hs2_inv.mHalted_eq.trans hhalt
      simp only [hnh2, Bool.false_eq_true, ↓reduceIte, bMStepDispatch, List.getElem?_cons_zero,
        hmh2, hs2_inv.mState_eq, hs2_inv.mPos_eq, hs2_inv.mTape_eq, hinSym, s3, a]
    have hu1_eq : run M (List.replicate n true) (u + 1) =
        { state := a.nextState
          inputPos := a.inputMove.apply (run M (List.replicate n true) u).inputPos
          workPos := fun i => (a.workMove i).apply ((run M (List.replicate n true) u).workPos i)
          workTape := fun i p => if p = (run M (List.replicate n true) u).workPos i then a.write i
            else (run M (List.replicate n true) u).workTape i p
          output := (run M (List.replicate n true) u).output ++ a.output.toList
          halted := a.halt
          visited := (run M (List.replicate n true) u).visited ∪
            Finset.univ.image (fun i => (i, (a.workMove i).apply ((run M (List.replicate n true) u).workPos i))) } := by
      simp [run, step, hhalt, a]
    have hs3_mmax : ∀ i, s3.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card := by
      intro i; dsimp only [s3]; rw [max_le_iff]
      refine ⟨hs2_mmax i, ?_⟩
      have h1w : (run M (List.replicate n true) (u + 1)).workPos i =
          (a.workMove i).apply ((run M (List.replicate n true) u).workPos i) := by rw [hu1_eq]
      have h1 := workPos_le_visited_card M (List.replicate n true) (u + 1) i
      rw [h1w] at h1
      have h2 := Finset.card_le_card (visited_mono (M := M) (x := List.replicate n true) (show u + 1 ≤ tHalt by omega))
      omega
    have hadd_eq : 10 - oTarget a.output = match a.output with | none => 1 | some false => 2 | some true => 3 := by
      rcases a.output with _ | b
      · rfl
      · cases b <;> rfl
    have hadd_le : 10 - oTarget a.output ≤ B := by
      rw [hadd_eq]; rcases a.output with _ | b
      · dsimp only; omega
      · cases b <;> (dsimp only; omega)
    have hdisp : ∃ s4 : RegState M Kreg, ProgExec M Kreg bMStepDispatch n { s2 with pc := 0 } s4 ∧
        s4.regs rA = (10 - oTarget a.output) ∧
        s4.regs rMInPos = a.inputMove.apply (run M (List.replicate n true) u).inputPos ∧
        (∀ r', r' ≠ rA → r' ≠ rMInPos → s4.regs r' = s2.regs r') ∧
        (∀ r', s4.maxReg r' ≤ B) ∧
        s4.mState = s3.mState ∧ s4.mPos = s3.mPos ∧ s4.mTape = s3.mTape ∧
        s4.mHalted = s3.mHalted ∧ s4.mMaxPos = s3.mMaxPos ∧
        s4.output = s2.output ∧ s4.inputPos = s2.inputPos := by
      cases hm : a.inputMove with
      | stay =>
        have htgt : s3.pc = oTarget a.output := by
          dsimp only [s3]; rw [hm]; rcases a.output with _ | (_ | _) <;> rfl
        have htail := ProgExec_bMStepDispatch_tail (n := n) s3 hnh2 hs2_rA a.output
        have hs3_eq : { s3 with pc := oTarget a.output } = s3 := by rw [← htgt]
        rw [hs3_eq] at htail
        let s4 : RegState M Kreg :=
          { s3 with
            pc := 10
            regs := Function.update s3.regs rA (10 - oTarget a.output)
            maxReg := Function.update s3.maxReg rA (max (s3.maxReg rA) (10 - oTarget a.output)) }
        refine ⟨s4, ⟨rfl, hnh2, 1 + (10 - oTarget a.output), ?_, rfl, hnh2, ?_⟩,
          by simp [s4], by change Function.update s3.regs rA (10 - oTarget a.output) rMInPos = _; rw [Function.update_of_ne (by decide), hs2_inPos]; rfl,
          fun r' h1 _ => by simp [s4, h1, s3], maxReg_update_le hmax2 hadd_le,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [regRun_add, show regRun M Kreg bMStepDispatch n 1 { s2 with pc := 0 } = s3 from by
            simpa [regRun] using hstep0]
          exact htail.1
        · intro k hk
          by_cases hk0 : k = 0
          · subst hk0; exact ⟨by simp [regRun, bMStepDispatch], by simp [regRun, hnh2]⟩
          · have hkeq : k = 1 + (k - 1) := by omega
            rw [hkeq, regRun_add, show regRun M Kreg bMStepDispatch n 1 { s2 with pc := 0 } = s3 from by
              simpa [regRun] using hstep0]
            exact htail.2 (k - 1) (by omega)
      | left =>
        let s3' : RegState M Kreg :=
          { s3 with
            pc := oTarget a.output
            regs := Function.update s3.regs rMInPos (s3.regs rMInPos - 1) }
        have hstep1 : regStep M Kreg bMStepDispatch n s3 = s3' := by
          dsimp only [s3, s3']
          rw [hm]
          rcases a.output with _ | b
          · simp only [regStep, mStepTarget, oTarget, hnh2, Bool.false_eq_true, ↓reduceIte, bMStepDispatch,
              List.getElem?_cons_succ, List.getElem?_cons_zero]
            split_ifs with hz
            · congr 1; ext r'; by_cases h : r' = rMInPos
              · subst h; simp [hz]
              · simp [h]
            · rfl
          · cases b <;> (
              simp only [regStep, mStepTarget, oTarget, hnh2, Bool.false_eq_true, ↓reduceIte, bMStepDispatch,
                List.getElem?_cons_succ, List.getElem?_cons_zero]
              split_ifs with hz
              · congr 1; ext r'; by_cases h : r' = rMInPos
                · subst h; simp [hz]
                · simp [h]
              · rfl)
        have htail := ProgExec_bMStepDispatch_tail (n := n) s3' hnh2
          (by change s3'.regs rA = 0; dsimp only [s3']; rw [Function.update_of_ne (by decide)]; exact hs2_rA) a.output
        have hs3'_eq : { s3' with pc := oTarget a.output } = s3' := rfl
        rw [hs3'_eq] at htail
        have hpc3_lt : s3.pc < 10 := by
          dsimp only [s3]; rw [hm]; rcases a.output with _ | b
          · decide
          · cases b <;> decide
        let s4 : RegState M Kreg :=
          { s3' with
            pc := 10
            regs := Function.update s3'.regs rA (10 - oTarget a.output)
            maxReg := Function.update s3'.maxReg rA (max (s3'.maxReg rA) (10 - oTarget a.output)) }
        refine ⟨s4, ⟨rfl, hnh2, 2 + (10 - oTarget a.output), ?_, rfl, hnh2, ?_⟩,
          by simp [s4],
          by change Function.update s3'.regs rA (10 - oTarget a.output) rMInPos = _; rw [Function.update_of_ne (by decide)]; simp [s3', s3, hs2_inPos, Move.apply],
          fun r' h1 h2 => by simp [s4, s3', s3, h1, h2], maxReg_update_le hmax2 hadd_le,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [regRun_add, show regRun M Kreg bMStepDispatch n 2 { s2 with pc := 0 } = s3' from by
            simp [regRun, hstep0, hstep1]]
          exact htail.1
        · intro k hk
          by_cases hk0 : k = 0
          · subst hk0; exact ⟨by simp [regRun, bMStepDispatch], by simp [regRun, hnh2]⟩
          · by_cases hk1 : k = 1
            · subst hk1; exact ⟨by simp only [regRun, regRun_one, hstep0]; exact hpc3_lt, by simp only [regRun, regRun_one, hstep0, s3]; exact hnh2⟩
            · have hkeq : k = 2 + (k - 2) := by omega
              rw [hkeq, regRun_add, show regRun M Kreg bMStepDispatch n 2 { s2 with pc := 0 } = s3' from by
                simp [regRun, hstep0, hstep1]]
              exact htail.2 (k - 2) (by omega)
      | right =>
        let s3' : RegState M Kreg :=
          { s3 with
            pc := oTarget a.output
            regs := Function.update s3.regs rMInPos (s3.regs rMInPos + 1)
            maxReg := Function.update s3.maxReg rMInPos (max (s3.maxReg rMInPos) (s3.regs rMInPos + 1)) }
        have hstep1 : regStep M Kreg bMStepDispatch n s3 = s3' := by
          dsimp only [s3, s3']
          rw [hm]
          rcases a.output with _ | b
          · simp [regStep, mStepTarget, oTarget, hnh2, bMStepDispatch]
          · cases b <;> simp [regStep, mStepTarget, oTarget, hnh2, bMStepDispatch]
        have htail := ProgExec_bMStepDispatch_tail (n := n) s3' hnh2
          (by change s3'.regs rA = 0; dsimp only [s3']; rw [Function.update_of_ne (by decide)]; exact hs2_rA) a.output
        have hs3'_eq : { s3' with pc := oTarget a.output } = s3' := rfl
        rw [hs3'_eq] at htail
        have hpc3_lt : s3.pc < 10 := by
          dsimp only [s3]; rw [hm]; rcases a.output with _ | b
          · decide
          · cases b <;> decide
        have hin1_le : s3.regs rMInPos + 1 ≤ B := by
          have h1 := hinB (u + 1) (by omega)
          rw [hu1_eq, hm] at h1; dsimp only [Move.apply] at h1
          simpa [s3, hs2_inPos] using h1
        have hmax3' : ∀ r', s3'.maxReg r' ≤ B := maxReg_update_le hmax2 hin1_le
        let s4 : RegState M Kreg :=
          { s3' with
            pc := 10
            regs := Function.update s3'.regs rA (10 - oTarget a.output)
            maxReg := Function.update s3'.maxReg rA (max (s3'.maxReg rA) (10 - oTarget a.output)) }
        refine ⟨s4, ⟨rfl, hnh2, 2 + (10 - oTarget a.output), ?_, rfl, hnh2, ?_⟩,
          by simp [s4],
          by change Function.update s3'.regs rA (10 - oTarget a.output) rMInPos = _; rw [Function.update_of_ne (by decide)]; simp [s3', s3, hs2_inPos, Move.apply],
          fun r' h1 h2 => by simp [s4, s3', s3, h1, h2], maxReg_update_le hmax3' hadd_le,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [regRun_add, show regRun M Kreg bMStepDispatch n 2 { s2 with pc := 0 } = s3' from by
            simp [regRun, hstep0, hstep1]]
          exact htail.1
        · intro k hk
          by_cases hk0 : k = 0
          · subst hk0; exact ⟨by simp [regRun, bMStepDispatch], by simp [regRun, hnh2]⟩
          · by_cases hk1 : k = 1
            · subst hk1; exact ⟨by simp only [regRun, regRun_one, hstep0]; exact hpc3_lt, by simp only [regRun, regRun_one, hstep0, s3]; exact hnh2⟩
            · have hkeq : k = 2 + (k - 2) := by omega
              rw [hkeq, regRun_add, show regRun M Kreg bMStepDispatch n 2 { s2 with pc := 0 } = s3' from by
                simp [regRun, hstep0, hstep1]]
              exact htail.2 (k - 2) (by omega)
    obtain ⟨s4, hex4, hrA4, hinPos4, hoth4, hmax4, hms4, hmp4, hmt4, hmh4, hmm4, hout4, hin4⟩ := hdisp
    have hex_all := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex4)
    refine ⟨_, hex_all, ⟨by change s4.regs rA = _; rw [hrA4, hadd_eq], ?_⟩, ?_,
      ProgExec_regs_le_maxReg hex_all hle, hmax4,
      fun i => by change s4.mMaxPos i ≤ _; rw [hmm4]; exact hs3_mmax i,
      by change s4.output = _; rw [hout4, hp2.6, hp1.6],
      by change s4.inputPos = _; rw [hin4, hp2.1, hp1.1]⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change s4.mState = _; rw [hms4, hu1_eq]
      · change s4.mPos = _; rw [hmp4, hu1_eq]
      · change s4.mTape = _; rw [hmt4, hu1_eq]
      · change s4.mHalted = _; rw [hmh4, hu1_eq]
      · change s4.regs rMInPos = _; rw [hinPos4, hu1_eq]
    · intro r' h1 h2 h3 h4 h5 h6
      change s4.regs r' = _
      rw [hoth4 r' h1 h3, hoth2 r' h2 h4 h5 h6, hregs1]; simp [h1]

-- bMNextBit: advances M until it emits a bit (rA = 2 for false, 3 for true) or halts (rA = 0)
private def bMNextBit : List (Instr Kreg) :=
  bSeq (bClear rF)
    (bSeq (bInc rF)
      (bWhilePos rF
        (bSeq bMStepOnce
          (bSeq (bClear rE)
            (bSeq (bInc rE)
              (bEq rA rE rF rZero rB rC rD))))))

private lemma ProgValid_bMNextBit : ProgValid bMNextBit :=
  ProgValid_bSeq (ProgValid_bClear rF)
    (ProgValid_bSeq (ProgValid_bInc rF)
      (ProgValid_bWhilePos rF
        (ProgValid_bSeq ProgValid_bMStepOnce
          (ProgValid_bSeq (ProgValid_bClear rE)
            (ProgValid_bSeq (ProgValid_bInc rE)
              (ProgValid_bEq rA rE rF rZero rB rC rD))))))

private lemma run_output_prefix {M : Machine} {x : List Bool} {u v : ℕ} (h : u ≤ v) :
    ∃ suf, (run M x v).output = (run M x u).output ++ suf := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨suf, hsuf⟩ := ih
    rw [← Nat.add_assoc, run]
    unfold step
    cases (run M x (u + k)).halted with
    | some _ => exact ⟨suf, hsuf⟩
    | none =>
      refine ⟨suf ++ (M.transition (run M x (u + k)).state (x[(run M x (u + k)).inputPos]?)
        (fun i => (run M x (u + k)).workTape i ((run M x (u + k)).workPos i))).output.toList, ?_⟩
      simp [hsuf, List.append_assoc]

private lemma ProgExec_bMNextBit_loop {M : Machine} {n tHalt B : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B) :
    ∀ (rem u : ℕ) (s : RegState M Kreg), u + rem = tHalt →
      s.pc = 0 → s.halted = false → MRunInv M n u s →
      s.regs rF = 1 → s.regs rN = n → s.regs rZero = 0 →
      (∀ r', s.regs r' ≤ s.maxReg r') → (∀ r', s.maxReg r' ≤ B) →
      (∀ i, s.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) →
      ∃ (u' : ℕ) (s' : RegState M Kreg), u ≤ u' ∧ u' ≤ tHalt ∧
        ProgExec M Kreg (bWhilePos rF (bSeq bMStepOnce (bSeq (bClear rE) (bSeq (bInc rE) (bEq rA rE rF rZero rB rC rD))))) n s s' ∧
        MRunInv M n u' s' ∧
        (match (run M (List.replicate n true) tHalt).output.drop (run M (List.replicate n true) u).output.length with
         | [] => s'.regs rA = 0 ∧ (run M (List.replicate n true) u').output = (run M (List.replicate n true) tHalt).output
         | b :: _ => s'.regs rA = (if b then 3 else 2) ∧
             (run M (List.replicate n true) u').output = (run M (List.replicate n true) u).output ++ [b]) ∧
        (∀ r', r' ≠ rA → r' ≠ rB → r' ≠ rC → r' ≠ rD → r' ≠ rE → r' ≠ rF → r' ≠ rMInBit → r' ≠ rMInPos → s'.regs r' = s.regs r') ∧
        (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
        (∀ i, s'.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
        s'.output = s.output ∧ s'.inputPos = s.inputPos := by
  intro rem
  induction rem with
  | zero =>
    intro u s hrem hpc hnh hinv hrF hN hrZ hle hmax hmmax
    have hu_eq : u = tHalt := by omega
    subst hu_eq
    obtain ⟨s1, hex1, hres1, hoth1, hle1, hmax1, hmm1, hout1, hin1⟩ :=
      ProgExec_bMStepOnce (le_refl u) htHalt s hpc hnh hinv hN hrZ hle hmax hmmax h3B hnB hinB
    simp only [htHalt] at hres1
    obtain ⟨s2, hex2, hregs2, hmax2, hp2⟩ := ProgExec_bClear (n := n) rE (s1.regs rE) { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 rfl
    have hex3 := ProgExec_bInc (n := n) rE { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1
    let s3 : RegState M Kreg :=
      { s2 with
        pc := 1, regs := Function.update s2.regs rE (s2.regs rE + 1),
        maxReg := Function.update s2.maxReg rE (max (s2.maxReg rE) (s2.regs rE + 1)) }
    have hs3_le : ∀ r', s3.regs r' ≤ s3.maxReg r' := by
      intro r'; by_cases h : r' = rE
      · subst h; simp [s3]
      · simp [s3, h, hregs2, hmax2, hle1 r']
    have hs3_max : ∀ r', s3.maxReg r' ≤ B := maxReg_update_le (by rw [hmax2]; exact hmax1) (by simp [hregs2]; omega)
    have hs3_rA : s3.regs rA = 0 := by simp [s3, show rA ≠ rE by decide, hregs2, hres1.1]
    have hs3_rE : s3.regs rE = 1 := by simp [s3, hregs2]
    have hs3_rZ : s3.regs rZero = 0 := by
      change Function.update s2.regs rE (s2.regs rE + 1) rZero = 0
      rw [Function.update_of_ne (by decide), hregs2, Function.update_of_ne (by decide),
          hoth1 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrZ]
    obtain ⟨s4, hex4, hf4, hoth4, hle4, hmax4, hp4⟩ :=
      ProgExec_bEq (n := n) (a := rA) (b := rE) (flag := rF) (rZ := rZero) (t1 := rB) (t2 := rC) (t3 := rD) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        { s3 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1 hs3_rZ hs3_le hs3_max (by omega)
        (by rw [hs3_rA]; omega) (by rw [hs3_rE]; omega)
    have hf4_0 : s4.regs rF = 0 := by rw [hf4, hs3_rA, hs3_rE]; simp
    have hbody := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3 hex4))
    have hrest := ProgExec_bWhilePos_zero (n := n) rF (bSeq bMStepOnce (bSeq (bClear rE) (bSeq (bInc rE) (bEq rA rE rF rZero rB rC rD)))) { s4 with pc := 0 } rfl hex4.2.2.choose_spec.2.2.1 hf4_0
    have hloop := ProgExec_bWhilePos_pos rF _ hpc hnh (by omega) (hle rF) hbody hrest
    refine ⟨u, _, le_refl u, le_refl u, hloop, ?_, ?_, ?_, hle4, hmax4, ?_, ?_, ?_⟩
    · refine ⟨hp4.2.trans (hp2.2.trans hres1.2.mState_eq),
              hp4.3.trans (hp2.3.trans hres1.2.mPos_eq),
              hp4.4.trans (hp2.4.trans hres1.2.mTape_eq),
              hp4.5.trans (hp2.5.trans hres1.2.mHalted_eq), ?_⟩
      change s4.regs rMInPos = _
      rw [hoth4 rMInPos (by decide) (by decide) (by decide) (by decide)]
      simp [s3, show rMInPos ≠ rE by decide, hregs2, hres1.2.inPos_eq]
    · simp only [List.drop_length]
      exact ⟨by change s4.regs rA = _; rw [hoth4 rA (by decide) (by decide) (by decide) (by decide), hs3_rA], trivial⟩
    · intro r' h1 h2 h3 h4 h5 h6 h7 h8
      change s4.regs r' = _
      rw [hoth4 r' h6 h2 h3 h4]; simp [s3, h5, hregs2]
      exact hoth1 r' h1 h7 h8 h2 h3 h4
    · intro i; change s4.mMaxPos i ≤ _; rw [hp4.7, hp2.7]; exact hmm1 i
    · change s4.output = _; rw [hp4.6, hp2.6, hout1]
    · change s4.inputPos = _; rw [hp4.1, hp2.1, hin1]
  | succ rem ih =>
    intro u s hrem hpc hnh hinv hrF hN hrZ hle hmax hmmax
    obtain ⟨s1, hex1, hres1, hoth1, hle1, hmax1, hmm1, hout1, hin1⟩ :=
      ProgExec_bMStepOnce (by omega) htHalt s hpc hnh hinv hN hrZ hle hmax hmmax h3B hnB hinB
    obtain ⟨s2, hex2, hregs2, hmax2, hp2⟩ := ProgExec_bClear (n := n) rE (s1.regs rE) { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 rfl
    have hex3 := ProgExec_bInc (n := n) rE { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1
    let s3 : RegState M Kreg :=
      { s2 with
        pc := 1, regs := Function.update s2.regs rE (s2.regs rE + 1),
        maxReg := Function.update s2.maxReg rE (max (s2.maxReg rE) (s2.regs rE + 1)) }
    have hs3_le : ∀ r', s3.regs r' ≤ s3.maxReg r' := by
      intro r'; by_cases h : r' = rE
      · subst h; simp [s3]
      · simp [s3, h, hregs2, hmax2, hle1 r']
    have hs3_max : ∀ r', s3.maxReg r' ≤ B := maxReg_update_le (by rw [hmax2]; exact hmax1) (by simp [hregs2]; omega)
    have hs3_rE : s3.regs rE = 1 := by simp [s3, hregs2]
    have hs3_rA : s3.regs rA = s1.regs rA := by simp [s3, show rA ≠ rE by decide, hregs2]
    have hs3_rZ : s3.regs rZero = 0 := by
      change Function.update s2.regs rE (s2.regs rE + 1) rZero = 0
      rw [Function.update_of_ne (by decide), hregs2, Function.update_of_ne (by decide),
          hoth1 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrZ]
    have hs3_rN : s3.regs rN = n := by
      change Function.update s2.regs rE (s2.regs rE + 1) rN = n
      rw [Function.update_of_ne (by decide), hregs2, Function.update_of_ne (by decide),
          hoth1 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hN]
    have hs1_rA_le : s1.regs rA ≤ B := le_trans (hle1 rA) (hmax1 rA)
    obtain ⟨s4, hex4, hf4, hoth4, hle4, hmax4, hp4⟩ :=
      ProgExec_bEq (n := n) (a := rA) (b := rE) (flag := rF) (rZ := rZero) (t1 := rB) (t2 := rC) (t3 := rD) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        { s3 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1 hs3_rZ hs3_le hs3_max (by omega)
        (by rw [hs3_rA]; exact hs1_rA_le) (by rw [hs3_rE]; omega)
    have hbody := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3 hex4))
    have hs4_rA : s4.regs rA = s1.regs rA := by rw [hoth4 rA (by decide) (by decide) (by decide) (by decide), hs3_rA]
    have hs4_rZ : s4.regs rZero = 0 := by rw [hoth4 rZero (by decide) (by decide) (by decide) (by decide), hs3_rZ]
    have hs4_rN : s4.regs rN = n := by rw [hoth4 rN (by decide) (by decide) (by decide) (by decide), hs3_rN]
    have hs4_hmm : ∀ i, s4.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card := by
      intro i; rw [hp4.7, hp2.7]; exact hmm1 i
    have hs4_oth : ∀ r', r' ≠ rA → r' ≠ rB → r' ≠ rC → r' ≠ rD → r' ≠ rE → r' ≠ rF → r' ≠ rMInBit → r' ≠ rMInPos → s4.regs r' = s.regs r' := by
      intro r' h1 h2 h3 h4 h5 h6 h7 h8
      rw [hoth4 r' h6 h2 h3 h4]; simp [s3, h5, hregs2]; exact hoth1 r' h1 h7 h8 h2 h3 h4
    cases hhalt : (run M (List.replicate n true) u).halted with
    | some hb =>
      simp only [hhalt] at hres1
      have hrun_eq : run M (List.replicate n true) tHalt = run M (List.replicate n true) u := by
        rw [← hrem]; exact run_of_halted hhalt (rem + 1)
      have hf4_0 : s4.regs rF = 0 := by rw [hf4, hs3_rA, hres1.1, hs3_rE]; simp
      have hrest := ProgExec_bWhilePos_zero (n := n) rF (bSeq bMStepOnce (bSeq (bClear rE) (bSeq (bInc rE) (bEq rA rE rF rZero rB rC rD)))) { s4 with pc := 0 } rfl hex4.2.2.choose_spec.2.2.1 hf4_0
      have hloop := ProgExec_bWhilePos_pos rF _ hpc hnh (by omega) (hle rF) hbody hrest
      refine ⟨u, _, le_refl u, by omega, hloop, ?_, ?_, hs4_oth, hle4, hmax4, hs4_hmm,
        by change s4.output = _; rw [hp4.6, hp2.6, hout1],
        by change s4.inputPos = _; rw [hp4.1, hp2.1, hin1]⟩
      · refine ⟨hp4.2.trans (hp2.2.trans hres1.2.mState_eq),
                hp4.3.trans (hp2.3.trans hres1.2.mPos_eq),
                hp4.4.trans (hp2.4.trans hres1.2.mTape_eq),
                hp4.5.trans (hp2.5.trans hres1.2.mHalted_eq), ?_⟩
        change s4.regs rMInPos = _
        rw [hoth4 rMInPos (by decide) (by decide) (by decide) (by decide)]
        simp [s3, show rMInPos ≠ rE by decide, hregs2, hres1.2.inPos_eq]
      · rw [hrun_eq, List.drop_length]
        exact ⟨by change s4.regs rA = _; rw [hs4_rA, hres1.1], rfl⟩
    | none =>
      simp only [hhalt] at hres1
      have hs4_inv1 : MRunInv M n (u + 1) { s4 with pc := 0 } :=
        ⟨hp4.2.trans (hp2.2.trans hres1.2.mState_eq),
         hp4.3.trans (hp2.3.trans hres1.2.mPos_eq),
         hp4.4.trans (hp2.4.trans hres1.2.mTape_eq),
         hp4.5.trans (hp2.5.trans hres1.2.mHalted_eq),
         by change s4.regs rMInPos = _
            rw [hoth4 rMInPos (by decide) (by decide) (by decide) (by decide)]
            simp [s3, show rMInPos ≠ rE by decide, hregs2, hres1.2.inPos_eq]⟩
      have hout_u1 : (run M (List.replicate n true) (u + 1)).output =
          (run M (List.replicate n true) u).output ++
          (M.transition (run M (List.replicate n true) u).state
            ((List.replicate n true)[(run M (List.replicate n true) u).inputPos]?)
            (fun i => (run M (List.replicate n true) u).workTape i ((run M (List.replicate n true) u).workPos i))).output.toList := by
        simp [run, step, hhalt]
      cases ho : (M.transition (run M (List.replicate n true) u).state
          ((List.replicate n true)[(run M (List.replicate n true) u).inputPos]?)
          (fun i => (run M (List.replicate n true) u).workTape i ((run M (List.replicate n true) u).workPos i))).output with
      | none =>
        have hrA1 : s1.regs rA = 1 := by simpa [ho] using hres1.1
        have hf4_1 : s4.regs rF = 1 := by rw [hf4, hs3_rA, hrA1, hs3_rE]; simp
        obtain ⟨u', s5, hu1_le, hu'_le, hex5, hinv5, hdrop5, hoth5, hle5, hmax5, hmm5, hout5, hin5⟩ :=
          ih (u + 1) { s4 with pc := 0 } (by omega) rfl hex4.2.2.choose_spec.2.2.1 hs4_inv1
            hf4_1 hs4_rN hs4_rZ hle4 hmax4 hs4_hmm
        have hout_eq : (run M (List.replicate n true) (u + 1)).output = (run M (List.replicate n true) u).output := by
          simp [hout_u1, ho]
        rw [hout_eq] at hdrop5
        exact ⟨u', s5, by omega, hu'_le,
          ProgExec_bWhilePos_pos rF _ hpc hnh (by omega) (hle rF) hbody hex5,
          hinv5, hdrop5,
          fun r' h1 h2 h3 h4 h5 h6 h7 h8 => (hoth5 r' h1 h2 h3 h4 h5 h6 h7 h8).trans (hs4_oth r' h1 h2 h3 h4 h5 h6 h7 h8),
          hle5, hmax5, hmm5,
          hout5.trans (hp4.6.trans (hp2.6.trans hout1)),
          hin5.trans (hp4.1.trans (hp2.1.trans hin1))⟩
      | some b =>
        have hrAb : s1.regs rA = (if b then 3 else 2) := by cases b <;> simpa [ho] using hres1.1
        have hf4_0 : s4.regs rF = 0 := by rw [hf4, hs3_rA, hrAb, hs3_rE]; cases b <;> simp
        have hrest := ProgExec_bWhilePos_zero (n := n) rF (bSeq bMStepOnce (bSeq (bClear rE) (bSeq (bInc rE) (bEq rA rE rF rZero rB rC rD)))) { s4 with pc := 0 } rfl hex4.2.2.choose_spec.2.2.1 hf4_0
        have hloop := ProgExec_bWhilePos_pos rF _ hpc hnh (by omega) (hle rF) hbody hrest
        obtain ⟨suf, hsuf⟩ := run_output_prefix (M := M) (x := List.replicate n true) (show u + 1 ≤ tHalt by omega)
        have hout_eq : (run M (List.replicate n true) (u + 1)).output = (run M (List.replicate n true) u).output ++ [b] := by
          simp [hout_u1, ho]
        have hdrop_eq : (run M (List.replicate n true) tHalt).output.drop (run M (List.replicate n true) u).output.length = b :: suf := by
          rw [hsuf, hout_eq, List.append_assoc, List.drop_left]; rfl
        refine ⟨u + 1, _, by omega, by omega, hloop, ⟨hs4_inv1.1, hs4_inv1.2, hs4_inv1.3, hs4_inv1.4, hs4_inv1.5⟩, ?_, hs4_oth, hle4, hmax4, hs4_hmm,
          by change s4.output = _; rw [hp4.6, hp2.6, hout1],
          by change s4.inputPos = _; rw [hp4.1, hp2.1, hin1]⟩
        rw [hdrop_eq]
        exact ⟨by change s4.regs rA = _; rw [hs4_rA, hrAb], hout_eq⟩


/-! ### Part C2b: `bMNextBit`, `bReadCodeNat`, `bSkipMatrix`, `bCountMatrices`, `bFetchEntry` -/

private lemma ProgExec_bMNextBit {M : Machine} {n tHalt B : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    {u : ℕ} (hu : u ≤ tHalt) (s : RegState M Kreg)
    (hpc : s.pc = 0) (hnh : s.halted = false) (hinv : MRunInv M n u s)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ i, s.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ (u' : ℕ) (s' : RegState M Kreg), u ≤ u' ∧ u' ≤ tHalt ∧
      ProgExec M Kreg bMNextBit n s s' ∧
      MRunInv M n u' s' ∧
      (match (run M (List.replicate n true) tHalt).output.drop (run M (List.replicate n true) u).output.length with
       | [] => s'.regs rA = 0 ∧ (run M (List.replicate n true) u').output = (run M (List.replicate n true) tHalt).output
       | b :: _ => s'.regs rA = (if b then 3 else 2) ∧
           (run M (List.replicate n true) u').output = (run M (List.replicate n true) u).output ++ [b]) ∧
      (∀ r', r' ≠ rA → r' ≠ rB → r' ≠ rC → r' ≠ rD → r' ≠ rE → r' ≠ rF → r' ≠ rMInBit → r' ≠ rMInPos → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ i, s'.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.output = s.output ∧ s'.inputPos = s.inputPos := by
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) rF (s.regs rF) s hpc hnh rfl
  have hex2 := ProgExec_bInc (n := n) rF { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
  let s2 : RegState M Kreg :=
    { s1 with
      pc := 1
      regs := Function.update s1.regs rF (s1.regs rF + 1)
      maxReg := Function.update s1.maxReg rF (max (s1.maxReg rF) (s1.regs rF + 1)) }
  have hs2_rF : s2.regs rF = 1 := by simp [s2, hregs1]
  have hs2_rN : s2.regs rN = n := by
    dsimp only [s2]
    rw [Function.update_of_ne (by decide), hregs1, Function.update_of_ne (by decide), hN]
  have hs2_rZ : s2.regs rZero = 0 := by
    dsimp only [s2]
    rw [Function.update_of_ne (by decide), hregs1, Function.update_of_ne (by decide), hrZ]
  have hs2_inPos : s2.regs rMInPos = (run M (List.replicate n true) u).inputPos := by
    dsimp only [s2]
    rw [Function.update_of_ne (by decide), hregs1, Function.update_of_ne (by decide), hinv.inPos_eq]
  have hs2_inv : MRunInv M n u { s2 with pc := 0 } :=
    ⟨hp1.2.trans hinv.mState_eq, hp1.3.trans hinv.mPos_eq, hp1.4.trans hinv.mTape_eq,
     hp1.5.trans hinv.mHalted_eq, hs2_inPos⟩
  have hs2_le : ∀ r', s2.regs r' ≤ s2.maxReg r' := by
    intro r'; by_cases h : r' = rF
    · subst h; simp [s2]
    · simp [s2, h, hregs1, hmax1, hle r']
  have hs2_max : ∀ r', s2.maxReg r' ≤ B :=
    maxReg_update_le (by rw [hmax1]; exact hmax) (by simp [hregs1]; omega)
  have hs2_hmm : ∀ i, s2.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card := by
    intro i; change s1.mMaxPos i ≤ _; rw [hp1.7]; exact hmmax i
  obtain ⟨u', s3, hu_le, hu'_le, hex3, hinv3, hdrop3, hoth3, hle3, hmax3, hmm3, hout3, hin3⟩ :=
    ProgExec_bMNextBit_loop htHalt h3B hnB hinB (tHalt - u) u { s2 with pc := 0 } (by omega)
      rfl hex1.2.2.choose_spec.2.2.1 hs2_inv hs2_rF hs2_rN hs2_rZ hs2_le hs2_max hs2_hmm
  refine ⟨u', _, hu_le, hu'_le, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3),
    ⟨hinv3.1, hinv3.2, hinv3.3, hinv3.4, hinv3.5⟩, hdrop3, ?_, hle3, hmax3, hmm3,
    hout3.trans hp1.6, hin3.trans hp1.1⟩
  intro r' h1 h2 h3 h4 h5 h6 h7 h8
  change s3.regs r' = _
  rw [hoth3 r' h1 h2 h3 h4 h5 h6 h7 h8]
  change Function.update s1.regs rF _ r' = _
  rw [Function.update_of_ne h6, hregs1, Function.update_of_ne h6]

-- Helper: test rA == 3 into rF
private def bTestEq3 : List (Instr Kreg) :=
  bSeq (bClear rE) (bSeq (bIncN rE 3) (bEq rA rE rF rZero rB rC rD))

private lemma ProgValid_bTestEq3 : ProgValid bTestEq3 :=
  ProgValid_bSeq (ProgValid_bClear rE)
    (ProgValid_bSeq (ProgValid_bIncN rE 3) (ProgValid_bEq rA rE rF rZero rB rC rD))

private lemma ProgExec_bTestEq3 {M : Machine} {n B : ℕ} (s : RegState M Kreg)
    (hpc : s.pc = 0) (hnh : s.halted = false) (hrZ : s.regs rZero = 0)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B) (h3B : 3 ≤ B) :
    ∃ s', ProgExec M Kreg bTestEq3 n s s' ∧
      s'.regs rF = (if s.regs rA = 3 then 1 else 0) ∧
      (∀ r', r' ≠ rB → r' ≠ rC → r' ≠ rD → r' ≠ rE → r' ≠ rF → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) rE (s.regs rE) s hpc hnh rfl
  have hs1_max : ∀ r', s1.maxReg r' ≤ B := by rw [hmax1]; exact hmax
  obtain ⟨s2, hex2, hregs2, hmax2, hp2⟩ :=
    ProgExec_bIncN (n := n) rE 3 { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
      hs1_max (by rw [hregs1]; simp; omega)
  have hs2_le : ∀ r', s2.regs r' ≤ s2.maxReg r' := ProgExec_regs_le_maxReg hex2 (fun r' => ProgExec_regs_le_maxReg hex1 hle r')
  have hs2_rA : s2.regs rA = s.regs rA := by
    rw [hregs2, Function.update_of_ne (by decide), hregs1, Function.update_of_ne (by decide)]
  have hs2_rE : s2.regs rE = 3 := by rw [hregs2, Function.update_self, hregs1, Function.update_self]
  have hs2_rZ : s2.regs rZero = 0 := by
    rw [hregs2, Function.update_of_ne (by decide), hregs1, Function.update_of_ne (by decide), hrZ]
  obtain ⟨s3, hex3, hf3, hoth3, hle3, hmax3, hp3⟩ :=
    ProgExec_bEq (n := n) (a := rA) (b := rE) (flag := rF) (rZ := rZero) (t1 := rB) (t2 := rC) (t3 := rD)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1 hs2_rZ hs2_le hmax2 (by omega)
      (by rw [hs2_rA]; exact le_trans (hle rA) (hmax rA)) (by rw [hs2_rE]; exact h3B)
  refine ⟨_, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3),
    by change s3.regs rF = _; rw [hf3, hs2_rA, hs2_rE], ?_, hle3, hmax3,
    ⟨hp3.1.trans (hp2.1.trans hp1.1), hp3.2.trans (hp2.2.trans hp1.2),
     hp3.3.trans (hp2.3.trans hp1.3), hp3.4.trans (hp2.4.trans hp1.4),
     hp3.5.trans (hp2.5.trans hp1.5), hp3.6.trans (hp2.6.trans hp1.6),
     hp3.7.trans (hp2.7.trans hp1.7)⟩⟩
  intro r' hB hC hD hE hF
  change s3.regs r' = _
  rw [hoth3 r' hF hB hC hD, hregs2, Function.update_of_ne hE, hregs1, Function.update_of_ne hE]

-- bReadCodeNat: reads codeNat q from M's output stream into rVal
private def bReadCodeNat : List (Instr Kreg) :=
  bSeq (bClear rVal)
    (bSeq bMNextBit
      (bSeq bTestEq3
        (bWhilePos rF
          (bSeq (bInc rVal) (bSeq bMNextBit bTestEq3)))))

private lemma ProgValid_bReadCodeNat : ProgValid bReadCodeNat :=
  ProgValid_bSeq (ProgValid_bClear rVal)
    (ProgValid_bSeq ProgValid_bMNextBit
      (ProgValid_bSeq ProgValid_bTestEq3
        (ProgValid_bWhilePos rF
          (ProgValid_bSeq (ProgValid_bInc rVal) (ProgValid_bSeq ProgValid_bMNextBit ProgValid_bTestEq3)))))

private lemma ProgExec_bReadCodeNat_loop {M : Machine} {n tHalt B : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B) :
    ∀ (q : ℕ) (suf : List Bool) (u : ℕ) (s : RegState M Kreg),
      u ≤ tHalt → s.pc = 0 → s.halted = false → MRunInv M n u s →
      (match q with
       | 0 => s.regs rF = 0 ∧ (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u).output ++ suf
       | q' + 1 => s.regs rF = 1 ∧ (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u).output ++ codeNat q' ++ suf) →
      s.regs rN = n → s.regs rZero = 0 →
      (∀ r', s.regs r' ≤ s.maxReg r') → (∀ r', s.maxReg r' ≤ B) →
      s.regs rVal + q ≤ B →
      (∀ i, s.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) →
      ∃ (u' : ℕ) (s' : RegState M Kreg), u ≤ u' ∧ u' ≤ tHalt ∧
        ProgExec M Kreg (bWhilePos rF (bSeq (bInc rVal) (bSeq bMNextBit bTestEq3))) n s s' ∧
        MRunInv M n u' s' ∧
        (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u').output ++ suf ∧
        s'.regs rVal = s.regs rVal + q ∧
        (∀ r', r' ≠ rVal → r' ≠ rA → r' ≠ rB → r' ≠ rC → r' ≠ rD → r' ≠ rE → r' ≠ rF → r' ≠ rMInBit → r' ≠ rMInPos → s'.regs r' = s.regs r') ∧
        (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
        (∀ i, s'.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
        s'.output = s.output ∧ s'.inputPos = s.inputPos := by
  intro q
  induction q with
  | zero =>
    intro suf u s hu hpc hnh hinv hcase _ _ hle hmax _ hmmax
    refine ⟨u, _, le_refl u, hu, ProgExec_bWhilePos_zero rF _ s hpc hnh hcase.1,
      ⟨hinv.1, hinv.2, hinv.3, hinv.4, hinv.5⟩, hcase.2, by simp,
      fun _ _ _ _ _ _ _ _ _ _ => rfl, hle, hmax, hmmax, rfl, rfl⟩
  | succ q ih =>
    intro suf u s hu hpc hnh hinv hcase hN hrZ hle hmax hbd hmmax
    have hex1 := ProgExec_bInc (n := n) rVal s hpc hnh
    let s1 : RegState M Kreg :=
      { s with
        pc := 1
        regs := Function.update s.regs rVal (s.regs rVal + 1)
        maxReg := Function.update s.maxReg rVal (max (s.maxReg rVal) (s.regs rVal + 1)) }
    have hs1_val : s1.regs rVal = s.regs rVal + 1 := by simp [s1]
    have hs1_N : s1.regs rN = n := by
      dsimp only [s1]; rw [Function.update_of_ne (by decide), hN]
    have hs1_rZ : s1.regs rZero = 0 := by
      dsimp only [s1]; rw [Function.update_of_ne (by decide), hrZ]
    have hs1_inPos : s1.regs rMInPos = (run M (List.replicate n true) u).inputPos := by
      dsimp only [s1]; rw [Function.update_of_ne (by decide), hinv.inPos_eq]
    have hs1_inv : MRunInv M n u { s1 with pc := 0 } := ⟨hinv.1, hinv.2, hinv.3, hinv.4, hs1_inPos⟩
    have hs1_le : ∀ r', s1.regs r' ≤ s1.maxReg r' := ProgExec_regs_le_maxReg hex1 hle
    have hs1_max : ∀ r', s1.maxReg r' ≤ B := maxReg_update_le hmax (by omega)
    obtain ⟨u1, s2, hu_u1, hu1_le, hex2, hinv2, hdrop2, hoth2, hle2, hmax2, hmm2, hout2, hin2⟩ :=
      ProgExec_bMNextBit htHalt h3B hnB hinB hu { s1 with pc := 0 } rfl hnh hs1_inv hs1_N hs1_rZ hs1_le hs1_max hmmax
    have hs2_rZ : s2.regs rZero = 0 := by
      rw [hoth2 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_rZ]
    obtain ⟨s3, hex3, hf3, hoth3, hle3, hmax3, hp3⟩ :=
      ProgExec_bTestEq3 { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1 hs2_rZ hle2 hmax2 h3B
    have hbody := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3)
    have hs3_val : s3.regs rVal = s.regs rVal + 1 := by
      rw [hoth3 rVal (by decide) (by decide) (by decide) (by decide) (by decide),
          hoth2 rVal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_val]
    have hs3_N : s3.regs rN = n := by
      rw [hoth3 rN (by decide) (by decide) (by decide) (by decide) (by decide),
          hoth2 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_N]
    have hs3_rZ : s3.regs rZero = 0 := by
      rw [hoth3 rZero (by decide) (by decide) (by decide) (by decide) (by decide), hs2_rZ]
    have hs3_inv : MRunInv M n u1 { s3 with pc := 0 } :=
      ⟨hp3.2.trans hinv2.1, hp3.3.trans hinv2.2, hp3.4.trans hinv2.3, hp3.5.trans hinv2.4,
       by change s3.regs rMInPos = _; rw [hoth3 rMInPos (by decide) (by decide) (by decide) (by decide) (by decide), hinv2.5]⟩
    have hs3_hmm : ∀ i, s3.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card := by
      intro i; rw [hp3.7]; exact hmm2 i
    have hcase3 : match (motive := ℕ → Prop) q with
        | 0 => ({ s3 with pc := 0 } : RegState M Kreg).regs rF = 0 ∧
            (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u1).output ++ suf
        | q' + 1 => ({ s3 with pc := 0 } : RegState M Kreg).regs rF = 1 ∧
            (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u1).output ++ codeNat q' ++ suf := by
      cases q with
      | zero =>
        have hdrop_eq : (run M (List.replicate n true) tHalt).output.drop (run M (List.replicate n true) u).output.length =
            false :: suf := by
          rw [hcase.2, List.append_assoc, List.drop_left]; rfl
        rw [hdrop_eq] at hdrop2
        dsimp only at hdrop2 ⊢
        refine ⟨by change s3.regs rF = 0; rw [hf3, hdrop2.1]; decide, ?_⟩
        rw [hcase.2, hdrop2.2]; simp [codeNat]
      | succ q' =>
        have hdrop_eq : (run M (List.replicate n true) tHalt).output.drop (run M (List.replicate n true) u).output.length =
            true :: (codeNat q' ++ suf) := by
          rw [hcase.2, List.append_assoc, List.drop_left]; simp [codeNat, List.replicate_succ]
        rw [hdrop_eq] at hdrop2
        dsimp only at hdrop2 ⊢
        refine ⟨by change s3.regs rF = 1; rw [hf3, hdrop2.1]; decide, ?_⟩
        rw [hcase.2, hdrop2.2]; simp [codeNat, List.replicate_succ, List.append_assoc]
    obtain ⟨u', s4, hu1_u', hu'_le, hex4, hinv4, hout_m4, hval4, hoth4, hle4, hmax4, hmm4, hout4, hin4⟩ :=
      ih suf u1 { s3 with pc := 0 } hu1_le rfl hex3.2.2.choose_spec.2.2.1 hs3_inv hcase3 hs3_N hs3_rZ
        hle3 hmax3 (by rw [hs3_val]; omega) hs3_hmm
    refine ⟨u', s4, le_trans hu_u1 hu1_u', hu'_le,
      ProgExec_bWhilePos_pos rF _ hpc hnh (by omega) (hle rF) hbody hex4,
      hinv4, hout_m4, by rw [hval4, hs3_val]; omega, ?_, hle4, hmax4, hmm4,
      hout4.trans (hp3.6.trans hout2), hin4.trans (hp3.1.trans hin2)⟩
    intro r' hV hA hB hC hD hE hF hMB hMP
    rw [hoth4 r' hV hA hB hC hD hE hF hMB hMP, hoth3 r' hB hC hD hE hF,
        hoth2 r' hA hB hC hD hE hF hMB hMP]
    change Function.update s.regs rVal _ r' = _; rw [Function.update_of_ne hV]

private lemma ProgExec_bReadCodeNat {M : Machine} {n tHalt B : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    {q : ℕ} {suf : List Bool} {u : ℕ} (hu : u ≤ tHalt) (hqB : q ≤ B)
    (hout_m : (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u).output ++ codeNat q ++ suf)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false) (hinv : MRunInv M n u s)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ i, s.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ (u' : ℕ) (s' : RegState M Kreg), u ≤ u' ∧ u' ≤ tHalt ∧
      ProgExec M Kreg bReadCodeNat n s s' ∧
      MRunInv M n u' s' ∧
      (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u').output ++ suf ∧
      s'.regs rVal = q ∧
      (∀ r', r' ≠ rVal → r' ≠ rA → r' ≠ rB → r' ≠ rC → r' ≠ rD → r' ≠ rE → r' ≠ rF → r' ≠ rMInBit → r' ≠ rMInPos → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ i, s'.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.output = s.output ∧ s'.inputPos = s.inputPos := by
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) rVal (s.regs rVal) s hpc hnh rfl
  have hs1_le := ProgExec_regs_le_maxReg hex1 hle
  have hs1_max : ∀ r', s1.maxReg r' ≤ B := by rw [hmax1]; exact hmax
  have hs1_N : s1.regs rN = n := by rw [hregs1, Function.update_of_ne (by decide), hN]
  have hs1_rZ : s1.regs rZero = 0 := by rw [hregs1, Function.update_of_ne (by decide), hrZ]
  have hs1_inv : MRunInv M n u { s1 with pc := 0 } :=
    ⟨hp1.2.trans hinv.1, hp1.3.trans hinv.2, hp1.4.trans hinv.3, hp1.5.trans hinv.4,
     by change s1.regs rMInPos = _; rw [hregs1, Function.update_of_ne (by decide), hinv.5]⟩
  have hs1_hmm : ∀ i, s1.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card := by
    intro i; rw [hp1.7]; exact hmmax i
  obtain ⟨u1, s2, hu_u1, hu1_le, hex2, hinv2, hdrop2, hoth2, hle2, hmax2, hmm2, hout2, hin2⟩ :=
    ProgExec_bMNextBit htHalt h3B hnB hinB hu { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
      hs1_inv hs1_N hs1_rZ hs1_le hs1_max hs1_hmm
  have hs2_rZ : s2.regs rZero = 0 := by
    rw [hoth2 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_rZ]
  obtain ⟨s3, hex3, hf3, hoth3, hle3, hmax3, hp3⟩ :=
    ProgExec_bTestEq3 { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1 hs2_rZ hle2 hmax2 h3B
  have hs3_val : s3.regs rVal = 0 := by
    rw [hoth3 rVal (by decide) (by decide) (by decide) (by decide) (by decide),
        hoth2 rVal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hregs1, Function.update_self]
  have hs3_N : s3.regs rN = n := by
    rw [hoth3 rN (by decide) (by decide) (by decide) (by decide) (by decide),
        hoth2 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_N]
  have hs3_rZ : s3.regs rZero = 0 := by
    rw [hoth3 rZero (by decide) (by decide) (by decide) (by decide) (by decide), hs2_rZ]
  have hs3_inv : MRunInv M n u1 { s3 with pc := 0 } :=
    ⟨hp3.2.trans hinv2.1, hp3.3.trans hinv2.2, hp3.4.trans hinv2.3, hp3.5.trans hinv2.4,
     by change s3.regs rMInPos = _; rw [hoth3 rMInPos (by decide) (by decide) (by decide) (by decide) (by decide), hinv2.5]⟩
  have hs3_hmm : ∀ i, s3.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card := by
    intro i; rw [hp3.7]; exact hmm2 i
  have hcase3 : match (motive := ℕ → Prop) q with
      | 0 => ({ s3 with pc := 0 } : RegState M Kreg).regs rF = 0 ∧
          (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u1).output ++ suf
      | q' + 1 => ({ s3 with pc := 0 } : RegState M Kreg).regs rF = 1 ∧
          (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u1).output ++ codeNat q' ++ suf := by
    cases q with
    | zero =>
      have hdrop_eq : (run M (List.replicate n true) tHalt).output.drop (run M (List.replicate n true) u).output.length =
          false :: suf := by
        rw [hout_m, List.append_assoc, List.drop_left]; rfl
      rw [hdrop_eq] at hdrop2
      dsimp only at hdrop2 ⊢
      refine ⟨by change s3.regs rF = 0; rw [hf3, hdrop2.1]; decide, ?_⟩
      rw [hout_m, hdrop2.2]; simp [codeNat]
    | succ q' =>
      have hdrop_eq : (run M (List.replicate n true) tHalt).output.drop (run M (List.replicate n true) u).output.length =
          true :: (codeNat q' ++ suf) := by
        rw [hout_m, List.append_assoc, List.drop_left]; simp [codeNat, List.replicate_succ]
      rw [hdrop_eq] at hdrop2
      dsimp only at hdrop2 ⊢
      refine ⟨by change s3.regs rF = 1; rw [hf3, hdrop2.1]; decide, ?_⟩
      rw [hout_m, hdrop2.2]; simp [codeNat, List.replicate_succ, List.append_assoc]
  obtain ⟨u', s4, hu1_u', hu'_le, hex4, hinv4, hout_m4, hval4, hoth4, hle4, hmax4, hmm4, hout4, hin4⟩ :=
    ProgExec_bReadCodeNat_loop htHalt h3B hnB hinB q suf u1 { s3 with pc := 0 } hu1_le rfl
      hex3.2.2.choose_spec.2.2.1 hs3_inv hcase3 hs3_N hs3_rZ hle3 hmax3 (by rw [hs3_val]; omega) hs3_hmm
  refine ⟨u', _, le_trans hu_u1 hu1_u', hu'_le,
    ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3 hex4)),
    ⟨hinv4.1, hinv4.2, hinv4.3, hinv4.4, hinv4.5⟩, hout_m4,
    by change s4.regs rVal = q; rw [hval4, hs3_val]; omega, ?_, hle4, hmax4, hmm4,
    hout4.trans (hp3.6.trans (hout2.trans hp1.6)), hin4.trans (hp3.1.trans (hin2.trans hp1.1))⟩
  intro r' hV hA hB hC hD hE hF hMB hMP
  change s4.regs r' = _
  rw [hoth4 r' hV hA hB hC hD hE hF hMB hMP, hoth3 r' hB hC hD hE hF,
      hoth2 r' hA hB hC hD hE hF hMB hMP, hregs1, Function.update_of_ne hV]

-- Skip a list of codeNats (count in rSkip)
private lemma ProgExec_bSkipCodeNats {M : Machine} {n tHalt B : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B) :
    ∀ (qs : List ℕ) (suf : List Bool) (u : ℕ) (s : RegState M Kreg),
      u ≤ tHalt → (∀ q ∈ qs, q ≤ B) →
      (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u).output ++ qs.flatMap codeNat ++ suf →
      s.pc = 0 → s.halted = false → MRunInv M n u s →
      s.regs rSkip = qs.length → s.regs rN = n → s.regs rZero = 0 →
      (∀ r', s.regs r' ≤ s.maxReg r') → (∀ r', s.maxReg r' ≤ B) →
      (∀ i, s.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) →
      ∃ (u' : ℕ) (s' : RegState M Kreg), u ≤ u' ∧ u' ≤ tHalt ∧
        ProgExec M Kreg (bLoopDec rSkip bReadCodeNat) n s s' ∧
        MRunInv M n u' s' ∧
        (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u').output ++ suf ∧
        s'.regs rSkip = 0 ∧
        (∀ r', r' ≠ rSkip → r' ≠ rVal → r' ≠ rA → r' ≠ rB → r' ≠ rC → r' ≠ rD → r' ≠ rE → r' ≠ rF → r' ≠ rMInBit → r' ≠ rMInPos → s'.regs r' = s.regs r') ∧
        (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
        (∀ i, s'.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
        s'.output = s.output ∧ s'.inputPos = s.inputPos := by
  intro qs
  induction qs with
  | nil =>
    intro suf u s hu _ hout_m hpc hnh hinv hskip _ _ hle hmax hmmax
    refine ⟨u, _, le_refl u, hu, ProgExec_bLoopDec_zero rSkip bReadCodeNat s hpc hnh (by simpa using hskip),
      ⟨hinv.1, hinv.2, hinv.3, hinv.4, hinv.5⟩, by simpa using hout_m, by simpa using hskip,
      fun _ _ _ _ _ _ _ _ _ _ _ => rfl, hle, hmax, hmmax, rfl, rfl⟩
  | cons q qs ih =>
    intro suf u s hu hqB hout_m hpc hnh hinv hskip hN hrZ hle hmax hmmax
    let s0 : RegState M Kreg := { s with pc := 0, regs := Function.update s.regs rSkip (s.regs rSkip - 1) }
    have hs0_skip : s0.regs rSkip = qs.length := by simp [s0, hskip]
    have hs0_N : s0.regs rN = n := by
      dsimp only [s0]; rw [Function.update_of_ne (by decide), hN]
    have hs0_rZ : s0.regs rZero = 0 := by
      dsimp only [s0]; rw [Function.update_of_ne (by decide), hrZ]
    have hs0_inPos : s0.regs rMInPos = (run M (List.replicate n true) u).inputPos := by
      dsimp only [s0]; rw [Function.update_of_ne (by decide), hinv.5]
    have hs0_inv : MRunInv M n u s0 := ⟨hinv.1, hinv.2, hinv.3, hinv.4, hs0_inPos⟩
    have hs0_le : ∀ r', s0.regs r' ≤ s0.maxReg r' := by
      intro r'; by_cases h : r' = rSkip
      · subst h; simp [s0]; have := hle rSkip; omega
      · simp [s0, h, hle r']
    have hout_m' : (run M (List.replicate n true) tHalt).output =
        (run M (List.replicate n true) u).output ++ codeNat q ++ (qs.flatMap codeNat ++ suf) := by
      rw [hout_m]; simp [List.append_assoc]
    obtain ⟨u1, s1, hu_u1, hu1_le, hex1, hinv1, hout_m1, _, hoth1, hle1, hmax1, hmm1, hout1, hin1⟩ :=
      ProgExec_bReadCodeNat htHalt h3B hnB hinB hu (hqB q List.mem_cons_self) hout_m' s0 rfl hnh
        hs0_inv hs0_N hs0_rZ hs0_le hmax hmmax
    have hs1_skip : s1.regs rSkip = qs.length := by
      rw [hoth1 rSkip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0_skip]
    have hs1_N : s1.regs rN = n := by
      rw [hoth1 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0_N]
    have hs1_rZ : s1.regs rZero = 0 := by
      rw [hoth1 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0_rZ]
    have hout_m1' : (run M (List.replicate n true) tHalt).output =
        (run M (List.replicate n true) u1).output ++ qs.flatMap codeNat ++ suf := by
      rw [hout_m1, List.append_assoc]
    obtain ⟨u', s2, hu1_u', hu'_le, hex2, hinv2, hout_m2, hskip2, hoth2, hle2, hmax2, hmm2, hout2, hin2⟩ :=
      ih suf u1 { s1 with pc := 0 } hu1_le (fun q' hq' => hqB q' (List.mem_cons_of_mem _ hq'))
        hout_m1' rfl hex1.2.2.choose_spec.2.2.1 ⟨hinv1.1, hinv1.2, hinv1.3, hinv1.4, hinv1.5⟩
        hs1_skip hs1_N hs1_rZ hle1 hmax1 hmm1
    refine ⟨u', s2, le_trans hu_u1 hu1_u', hu'_le,
      ProgExec_bLoopDec_pos rSkip bReadCodeNat hpc hnh (by simp [hskip]) hex1 hex2,
      hinv2, hout_m2, hskip2, ?_, hle2, hmax2, hmm2, hout2.trans hout1, hin2.trans hin1⟩
    intro r' hS hV hA hB hC hD hE hF hMB hMP
    rw [hoth2 r' hS hV hA hB hC hD hE hF hMB hMP, hoth1 r' hV hA hB hC hD hE hF hMB hMP]
    change Function.update s.regs rSkip _ r' = _; rw [Function.update_of_ne hS]

-- Helper: matrix encoding as flatMap of codeNat over a length n*n list
private def matEntries {n : ℕ} (w : Fin n → Fin n → ℕ) : List ℕ :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => w i j

private lemma matEntries_length {n : ℕ} (w : Fin n → Fin n → ℕ) :
    (matEntries w).length = n * n := by
  simp [matEntries, List.length_flatMap]

private lemma matEntries_flatMap_codeNat {n : ℕ} (w : Fin n → Fin n → ℕ) :
    (matEntries w).flatMap codeNat =
      (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => codeNat (w i j) := by
  simp [matEntries, List.flatMap_assoc, List.flatMap_map]

private lemma matEntries_mem {n : ℕ} {w : Fin n → Fin n → ℕ} {q : ℕ} (hq : q ∈ matEntries w) :
    ∃ i j, w i j = q := by
  simp only [matEntries, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨i, _, j, _, h⟩ := hq
  exact ⟨i, j, h⟩

private lemma matEntries_getElem {n : ℕ} (w : Fin n → Fin n → ℕ) (i j : Fin n) :
    ∃ pre post : List ℕ, matEntries w = pre ++ [w i j] ++ post ∧ pre.length = i.val * n + j.val := by
  have hfin : ∀ (m : ℕ) (k : Fin m), ∃ l1 l2 : List (Fin m),
      List.finRange m = l1 ++ [k] ++ l2 ∧ l1.length = k.val := by
    intro m k
    refine ⟨(List.finRange m).take k.val, (List.finRange m).drop (k.val + 1), ?_, ?_⟩
    · have hlen : k.val < (List.finRange m).length := by simp
      have hget : (List.finRange m)[k.val]'hlen = k := by simp
      have h1 := List.take_append_drop k.val (List.finRange m)
      have h2 : (List.finRange m).drop k.val = k :: (List.finRange m).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hlen, hget]
      nth_rw 1 [← h1]; rw [h2]; simp
    · simp [Nat.min_eq_left (le_of_lt k.isLt)]
  obtain ⟨li1, li2, hli, hli_len⟩ := hfin n i
  obtain ⟨lj1, lj2, hlj, hlj_len⟩ := hfin n j
  refine ⟨(li1.flatMap fun i' => (List.finRange n).map fun j' => w i' j') ++ lj1.map (fun j' => w i j'),
          lj2.map (fun j' => w i j') ++ (li2.flatMap fun i' => (List.finRange n).map fun j' => w i' j'),
          ?_, ?_⟩
  · unfold matEntries
    rw [show (List.finRange n).flatMap (fun i' => (List.finRange n).map (fun j' => w i' j')) =
      (li1 ++ [i] ++ li2).flatMap (fun i' => (List.finRange n).map (fun j' => w i' j')) by rw [hli]]
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    rw [show (List.finRange n).map (fun j' => w i j') = (lj1 ++ [j] ++ lj2).map (fun j' => w i j') by rw [hlj]]
    simp [List.append_assoc]
  · simp [List.length_flatMap, hli_len, hlj_len]



-- bSkipMatrix: skips n*n codeNats
private def bSkipMatrix : List (Instr Kreg) :=
  bSeq (bCopy rN rD rB) (bSeq (bMul rN rD rSkip rB rC) (bLoopDec rSkip bReadCodeNat))

private lemma ProgValid_bSkipMatrix : ProgValid bSkipMatrix :=
  ProgValid_bSeq (ProgValid_bCopy rN rD rB)
    (ProgValid_bSeq (ProgValid_bMul rN rD rSkip rB rC) (ProgValid_bLoopDec rSkip ProgValid_bReadCodeNat))

private lemma ProgExec_bSkipMatrix {M : Machine} {n tHalt B : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    {w : Fin n → Fin n → ℕ} (hwB : ∀ i j, w i j ≤ B) {suf : List Bool} {u : ℕ} (hu : u ≤ tHalt)
    (hout_m : (run M (List.replicate n true) tHalt).output =
      (run M (List.replicate n true) u).output ++
      ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => codeNat (w i j)) ++ suf)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false) (hinv : MRunInv M n u s)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ i, s.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ (u' : ℕ) (s' : RegState M Kreg), u ≤ u' ∧ u' ≤ tHalt ∧
      ProgExec M Kreg bSkipMatrix n s s' ∧
      MRunInv M n u' s' ∧
      (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u').output ++ suf ∧
      (∀ r', r' ≠ rSkip → r' ≠ rVal → r' ≠ rA → r' ≠ rB → r' ≠ rC → r' ≠ rD → r' ≠ rE → r' ≠ rF → r' ≠ rMInBit → r' ≠ rMInPos → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ i, s'.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.output = s.output ∧ s'.inputPos = s.inputPos := by
  obtain ⟨s1, hex1, hD1, _, hoth1, hmax1, hp1⟩ :=
    ProgExec_bCopy (n := n) (src := rN) (dst := rD) (tmp := rB) (by decide) (by decide) (by decide)
      s hpc hnh hmax (by rw [hN]; exact hnB)
  have hs1_N : s1.regs rN = n := by rw [hoth1 rN (by decide) (by decide), hN]
  have hs1_D : s1.regs rD = n := by rw [hD1, hN]
  obtain ⟨s2, hex2, hskip2, hoth2, hmax2, hp2⟩ :=
    ProgExec_bMul (n := n) (a := rN) (b := rD) (dst := rSkip) (t1 := rB) (t2 := rC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 hmax1
      (by rw [hs1_N]; exact hnB) (by rw [hs1_D]; exact hnB) (by rw [hs1_N, hs1_D]; exact hn2B)
  have hs2_le : ∀ r', s2.regs r' ≤ s2.maxReg r' := ProgExec_regs_le_maxReg hex2 (fun r' => ProgExec_regs_le_maxReg hex1 hle r')
  have hs2_skip : s2.regs rSkip = (matEntries w).length := by rw [hskip2, hs1_N, hs1_D, matEntries_length]
  have hs2_N : s2.regs rN = n := by rw [hoth2 rN (by decide) (by decide) (by decide), hs1_N]
  have hs2_rZ : s2.regs rZero = 0 := by
    rw [hoth2 rZero (by decide) (by decide) (by decide), hoth1 rZero (by decide) (by decide), hrZ]
  have hs2_inv : MRunInv M n u { s2 with pc := 0 } :=
    ⟨hp2.2.trans (hp1.2.trans hinv.1), hp2.3.trans (hp1.3.trans hinv.2),
     hp2.4.trans (hp1.4.trans hinv.3), hp2.5.trans (hp1.5.trans hinv.4),
     by change s2.regs rMInPos = _
        rw [hoth2 rMInPos (by decide) (by decide) (by decide), hoth1 rMInPos (by decide) (by decide), hinv.5]⟩
  have hs2_hmm : ∀ i, s2.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card := by
    intro i; rw [hp2.7, hp1.7]; exact hmmax i
  have hout_m' : (run M (List.replicate n true) tHalt).output =
      (run M (List.replicate n true) u).output ++ (matEntries w).flatMap codeNat ++ suf := by
    rw [matEntries_flatMap_codeNat]; exact hout_m
  have hqB : ∀ q ∈ matEntries w, q ≤ B := by
    intro q hq; obtain ⟨i, j, rfl⟩ := matEntries_mem hq; exact hwB i j
  obtain ⟨u', s3, hu_u', hu'_le, hex3, hinv3, hout_m3, _, hoth3, hle3, hmax3, hmm3, hout3, hin3⟩ :=
    ProgExec_bSkipCodeNats htHalt h3B hnB hinB (matEntries w) suf u { s2 with pc := 0 } hu hqB hout_m'
      rfl hex2.2.2.choose_spec.2.2.1 hs2_inv hs2_skip hs2_N hs2_rZ hs2_le hmax2 hs2_hmm
  refine ⟨u', _, hu_u', hu'_le, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3),
    ⟨hinv3.1, hinv3.2, hinv3.3, hinv3.4, hinv3.5⟩, hout_m3, ?_, hle3, hmax3, hmm3,
    hout3.trans (hp2.6.trans hp1.6), hin3.trans (hp2.1.trans hp1.1)⟩
  intro r' hS hV hA hB hC hD hE hF hMB hMP
  change s3.regs r' = _
  rw [hoth3 r' hS hV hA hB hC hD hE hF hMB hMP, hoth2 r' hS hB hC, hoth1 r' hD hB]

-- Helper: reset M and rMInPos
private def bMResetFull : List (Instr Kreg) := bSeq bMReset (bClear rMInPos)

private lemma ProgValid_bMResetFull : ProgValid bMResetFull :=
  ProgValid_bSeq ProgValid_bMReset (ProgValid_bClear rMInPos)

private lemma ProgExec_bMResetFull {M : Machine} {n B : ℕ} (s : RegState M Kreg)
    (hpc : s.pc = 0) (hnh : s.halted = false)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B) :
    ∃ s', ProgExec M Kreg bMResetFull n s s' ∧
      MRunInv M n 0 s' ∧
      (∀ r', r' ≠ rMInPos → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      s'.mMaxPos = s.mMaxPos ∧ s'.output = s.output ∧ s'.inputPos = s.inputPos := by
  have hex1 := ProgExec_bMReset (n := n) s hpc hnh
  let s1 : RegState M Kreg :=
    { s with
      pc := 1
      mState := M.startState
      mPos := fun _ => 0
      mTape := fun _ _ => M.blankSymbol
      mHalted := none }
  obtain ⟨s2, hex2, hregs2, hmax2, hp2⟩ := ProgExec_bClear (n := n) rMInPos (s1.regs rMInPos) { s1 with pc := 0 } rfl hnh rfl
  have hex_all := ProgExec_bSeq hex1 hex2
  refine ⟨_, hex_all, ?_, ?_, ProgExec_regs_le_maxReg hex_all hle,
    by change ∀ r', s2.maxReg r' ≤ B; rw [hmax2]; exact hmax,
    hp2.7, hp2.6, hp2.1⟩
  · refine ⟨hp2.2, hp2.3, hp2.4, hp2.5, ?_⟩
    change s2.regs rMInPos = 0; rw [hregs2, Function.update_self]
  · intro r' hne; change s2.regs r' = _; rw [hregs2, Function.update_of_ne hne]

-- bCountMatrices: sets rWlen := W.length
private def bCountMatrices : List (Instr Kreg) :=
  bSeq bMResetFull
    (bSeq (bClear rWlen)
      (bSeq bMNextBit
        (bWhilePos rA (bSeq bSkipMatrix (bSeq (bInc rWlen) bMNextBit)))))

private lemma ProgValid_bCountMatrices : ProgValid bCountMatrices :=
  ProgValid_bSeq ProgValid_bMResetFull
    (ProgValid_bSeq (ProgValid_bClear rWlen)
      (ProgValid_bSeq ProgValid_bMNextBit
        (ProgValid_bWhilePos rA (ProgValid_bSeq ProgValid_bSkipMatrix (ProgValid_bSeq (ProgValid_bInc rWlen) ProgValid_bMNextBit)))))

private def encodeMat {n : ℕ} (w : Fin n → Fin n → ℕ) : List Bool :=
  true :: (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => codeNat (w i j)

private lemma ProgExec_bCountMatrices_loop {M : Machine} {n tHalt B : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B) :
    ∀ (ws : List (Fin n → Fin n → ℕ)) (u : ℕ) (s : RegState M Kreg),
      u ≤ tHalt → (∀ w ∈ ws, ∀ i j, w i j ≤ B) →
      s.pc = 0 → s.halted = false → MRunInv M n u s →
      (match ws with
       | [] => s.regs rA = 0 ∧ (run M (List.replicate n true) u).output = (run M (List.replicate n true) tHalt).output
       | w :: ws' => s.regs rA = 3 ∧ (run M (List.replicate n true) tHalt).output =
           (run M (List.replicate n true) u).output ++
           ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => codeNat (w i j)) ++
           ws'.flatMap encodeMat) →
      s.regs rN = n → s.regs rZero = 0 →
      (∀ r', s.regs r' ≤ s.maxReg r') → (∀ r', s.maxReg r' ≤ B) →
      s.regs rWlen + ws.length ≤ B →
      (∀ i, s.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) →
      ∃ (u' : ℕ) (s' : RegState M Kreg), u ≤ u' ∧ u' ≤ tHalt ∧
        ProgExec M Kreg (bWhilePos rA (bSeq bSkipMatrix (bSeq (bInc rWlen) bMNextBit))) n s s' ∧
        s'.regs rWlen = s.regs rWlen + ws.length ∧
        (∀ r', r' ≠ rWlen → r' ≠ rSkip → r' ≠ rVal → r' ≠ rA → r' ≠ rB → r' ≠ rC → r' ≠ rD → r' ≠ rE → r' ≠ rF → r' ≠ rMInBit → r' ≠ rMInPos → s'.regs r' = s.regs r') ∧
        (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
        (∀ i, s'.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
        s'.output = s.output ∧ s'.inputPos = s.inputPos := by
  intro ws
  induction ws with
  | nil =>
    intro u s hu _ hpc hnh _ hcase _ _ hle hmax _ hmmax
    refine ⟨u, _, le_refl u, hu, ProgExec_bWhilePos_zero rA _ s hpc hnh hcase.1, by simp,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, hle, hmax, hmmax, rfl, rfl⟩
  | cons w ws' ih =>
    intro u s hu hwB hpc hnh hinv hcase hN hrZ hle hmax hlenB hmmax
    obtain ⟨u1, s1, hu_u1, hu1_le, hex1, hinv1, hout_m1, hoth1, hle1, hmax1, hmm1, hout1, hin1⟩ :=
      ProgExec_bSkipMatrix htHalt h3B hnB hn2B hinB (hwB w List.mem_cons_self) hu hcase.2 s hpc hnh hinv hN hrZ hle hmax hmmax
    have hex2 := ProgExec_bInc (n := n) rWlen { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
    let s2 : RegState M Kreg :=
      { s1 with
        pc := 1
        regs := Function.update s1.regs rWlen (s1.regs rWlen + 1)
        maxReg := Function.update s1.maxReg rWlen (max (s1.maxReg rWlen) (s1.regs rWlen + 1)) }
    have hs1_wlen : s1.regs rWlen = s.regs rWlen :=
      hoth1 rWlen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hs2_wlen : s2.regs rWlen = s.regs rWlen + 1 := by simp [s2, hs1_wlen]
    have hs2_N : s2.regs rN = n := by
      dsimp only [s2]
      rw [Function.update_of_ne (by decide),
          hoth1 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hN]
    have hs2_rZ : s2.regs rZero = 0 := by
      dsimp only [s2]
      rw [Function.update_of_ne (by decide),
          hoth1 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrZ]
    have hs2_inv : MRunInv M n u1 { s2 with pc := 0 } :=
      ⟨hinv1.1, hinv1.2, hinv1.3, hinv1.4,
       by dsimp only [s2]; rw [Function.update_of_ne (by decide), hinv1.5]⟩
    have hs2_le : ∀ r', s2.regs r' ≤ s2.maxReg r' := ProgExec_regs_le_maxReg hex2 hle1
    have hs2_max : ∀ r', s2.maxReg r' ≤ B := maxReg_update_le hmax1 (by rw [hs1_wlen]; simp at hlenB; omega)
    obtain ⟨u2, s3, hu1_u2, hu2_le, hex3, hinv3, hdrop3, hoth3, hle3, hmax3, hmm3, hout3, hin3⟩ :=
      ProgExec_bMNextBit htHalt h3B hnB hinB hu1_le { s2 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
        hs2_inv hs2_N hs2_rZ hs2_le hs2_max hmm1
    have hbody := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3)
    have hs3_wlen : s3.regs rWlen = s.regs rWlen + 1 := by
      rw [hoth3 rWlen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_wlen]
    have hs3_N : s3.regs rN = n := by
      rw [hoth3 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_N]
    have hs3_rZ : s3.regs rZero = 0 := by
      rw [hoth3 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_rZ]
    have hcase3 : match (motive := List (Fin n → Fin n → ℕ) → Prop) ws' with
        | [] => ({ s3 with pc := 0 } : RegState M Kreg).regs rA = 0 ∧
            (run M (List.replicate n true) u2).output = (run M (List.replicate n true) tHalt).output
        | w' :: ws'' => ({ s3 with pc := 0 } : RegState M Kreg).regs rA = 3 ∧
            (run M (List.replicate n true) tHalt).output =
              (run M (List.replicate n true) u2).output ++
              ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => codeNat (w' i j)) ++
              ws''.flatMap encodeMat := by
      cases ws' with
      | nil =>
        have hdrop_eq : (run M (List.replicate n true) tHalt).output.drop (run M (List.replicate n true) u1).output.length = [] := by
          rw [hout_m1]; simp
        rw [hdrop_eq] at hdrop3; exact hdrop3
      | cons w' ws'' =>
        have hdrop_eq : (run M (List.replicate n true) tHalt).output.drop (run M (List.replicate n true) u1).output.length =
            true :: (((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => codeNat (w' i j)) ++ ws''.flatMap encodeMat) := by
          rw [hout_m1, List.drop_left]; rfl
        rw [hdrop_eq] at hdrop3
        dsimp only at hdrop3 ⊢
        refine ⟨hdrop3.1, ?_⟩
        rw [hout_m1, hdrop3.2]; simp [encodeMat, List.append_assoc]
    obtain ⟨u', s4, hu2_u', hu'_le, hex4, hwlen4, hoth4, hle4, hmax4, hmm4, hout4, hin4⟩ :=
      ih u2 { s3 with pc := 0 } hu2_le (fun w' hw' => hwB w' (List.mem_cons_of_mem _ hw'))
        rfl hex3.2.2.choose_spec.2.2.1 ⟨hinv3.1, hinv3.2, hinv3.3, hinv3.4, hinv3.5⟩
        hcase3 hs3_N hs3_rZ hle3 hmax3 (by rw [hs3_wlen]; simp at hlenB; omega) hmm3
    refine ⟨u', s4, le_trans hu_u1 (le_trans hu1_u2 hu2_u'), hu'_le,
      ProgExec_bWhilePos_pos rA _ hpc hnh (by rw [hcase.1]; omega) (hle rA) hbody hex4,
      by rw [hwlen4, hs3_wlen]; simp; omega, ?_, hle4, hmax4, hmm4,
      hout4.trans (hout3.trans hout1), hin4.trans (hin3.trans hin1)⟩
    intro r' hW hS hV hA hB hC hD hE hF hMB hMP
    rw [hoth4 r' hW hS hV hA hB hC hD hE hF hMB hMP, hoth3 r' hA hB hC hD hE hF hMB hMP]
    change Function.update s1.regs rWlen _ r' = _
    rw [Function.update_of_ne hW, hoth1 r' hS hV hA hB hC hD hE hF hMB hMP]

private lemma ProgExec_bCountMatrices {M : Machine} {n tHalt B : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    (W : List (Fin n → Fin n → ℕ)) (hWlenB : W.length ≤ B) (hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ i, s.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ s', ProgExec M Kreg bCountMatrices n s s' ∧
      s'.regs rWlen = W.length ∧
      (∀ r', r' ≠ rWlen → r' ≠ rSkip → r' ≠ rVal → r' ≠ rA → r' ≠ rB → r' ≠ rC → r' ≠ rD → r' ≠ rE → r' ≠ rF → r' ≠ rMInBit → r' ≠ rMInPos → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ i, s'.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.output = s.output ∧ s'.inputPos = s.inputPos := by
  obtain ⟨s1, hex1, hinv1, hoth1, hle1, hmax1, hmm1, hout1, hin1⟩ :=
    ProgExec_bMResetFull s hpc hnh hle hmax
  obtain ⟨s2, hex2, hregs2, hmax2, hp2⟩ :=
    ProgExec_bClear (n := n) rWlen (s1.regs rWlen) { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 rfl
  have hs2_le := ProgExec_regs_le_maxReg hex2 hle1
  have hs2_max : ∀ r', s2.maxReg r' ≤ B := by rw [hmax2]; exact hmax1
  have hs2_N : s2.regs rN = n := by rw [hregs2, Function.update_of_ne (by decide), hoth1 rN (by decide), hN]
  have hs2_rZ : s2.regs rZero = 0 := by rw [hregs2, Function.update_of_ne (by decide), hoth1 rZero (by decide), hrZ]
  have hs2_inv : MRunInv M n 0 { s2 with pc := 0 } :=
    ⟨hp2.2.trans hinv1.1, hp2.3.trans hinv1.2, hp2.4.trans hinv1.3, hp2.5.trans hinv1.4,
     by change s2.regs rMInPos = _; rw [hregs2, Function.update_of_ne (by decide), hinv1.5]⟩
  have hs2_hmm : ∀ i, s2.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card := by
    intro i; rw [hp2.7, hmm1]; exact hmmax i
  obtain ⟨u1, s3, _, hu1_le, hex3, hinv3, hdrop3, hoth3, hle3, hmax3, hmm3, hout3, hin3⟩ :=
    ProgExec_bMNextBit htHalt h3B hnB hinB (Nat.zero_le tHalt) { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1
      hs2_inv hs2_N hs2_rZ hs2_le hs2_max hs2_hmm
  have hs3_wlen : s3.regs rWlen = 0 := by
    rw [hoth3 rWlen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hregs2, Function.update_self]
  have hs3_N : s3.regs rN = n := by
    rw [hoth3 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_N]
  have hs3_rZ : s3.regs rZero = 0 := by
    rw [hoth3 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_rZ]
  have hcase3 : match (motive := List (Fin n → Fin n → ℕ) → Prop) W with
      | [] => ({ s3 with pc := 0 } : RegState M Kreg).regs rA = 0 ∧
          (run M (List.replicate n true) u1).output = (run M (List.replicate n true) tHalt).output
      | w :: ws' => ({ s3 with pc := 0 } : RegState M Kreg).regs rA = 3 ∧
          (run M (List.replicate n true) tHalt).output =
            (run M (List.replicate n true) u1).output ++
            ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => codeNat (w i j)) ++
            ws'.flatMap encodeMat := by
    have hrun0_out : (run M (List.replicate n true) 0).output = [] := rfl
    rw [hrun0_out] at hdrop3
    cases W with
    | nil =>
      rw [hout_W] at hdrop3 ⊢; simpa using hdrop3
    | cons w ws' =>
      rw [hout_W] at hdrop3
      dsimp only [List.flatMap_cons, encodeMat, List.length_nil, List.drop_zero, List.cons_append] at hdrop3 ⊢
      refine ⟨hdrop3.1, ?_⟩
      rw [hout_W, hdrop3.2]; simp [encodeMat, List.append_assoc]
  obtain ⟨_, s4, _, _, hex4, hwlen4, hoth4, hle4, hmax4, hmm4, hout4, hin4⟩ :=
    ProgExec_bCountMatrices_loop htHalt h3B hnB hn2B hinB W u1 { s3 with pc := 0 } hu1_le hWB
      rfl hex3.2.2.choose_spec.2.2.1 ⟨hinv3.1, hinv3.2, hinv3.3, hinv3.4, hinv3.5⟩
      hcase3 hs3_N hs3_rZ hle3 hmax3 (by rw [hs3_wlen]; omega) hmm3
  refine ⟨_, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3 hex4)),
    by change s4.regs rWlen = _; rw [hwlen4, hs3_wlen]; omega, ?_, hle4, hmax4, hmm4,
    hout4.trans (hout3.trans (hp2.6.trans hout1)), hin4.trans (hin3.trans (hp2.1.trans hin1))⟩
  intro r' hW hS hV hA hB hC hD hE hF hMB hMP
  change s4.regs r' = _
  rw [hoth4 r' hW hS hV hA hB hC hD hE hF hMB hMP, hoth3 r' hA hB hC hD hE hF hMB hMP,
      hregs2, Function.update_of_ne hW, hoth1 r' hMP]

-- bFetchEntry: given rWidx < W.length, rI < n, rJ < n, sets rVal := W[rWidx] rI rJ
private def bFetchEntry : List (Instr Kreg) :=
  bSeq bMResetFull
    (bSeq (bCopy rWidx rMatSkip rB)
      (bSeq (bLoopDec rMatSkip (bSeq bMNextBit bSkipMatrix))
        (bSeq bMNextBit
          (bSeq (bMul rI rN rSkip rB rC)
            (bSeq (bAddTo rJ rSkip rB)
              (bSeq (bLoopDec rSkip bReadCodeNat) bReadCodeNat))))))

private lemma ProgValid_bFetchEntry : ProgValid bFetchEntry :=
  ProgValid_bSeq ProgValid_bMResetFull
    (ProgValid_bSeq (ProgValid_bCopy rWidx rMatSkip rB)
      (ProgValid_bSeq (ProgValid_bLoopDec rMatSkip (ProgValid_bSeq ProgValid_bMNextBit ProgValid_bSkipMatrix))
        (ProgValid_bSeq ProgValid_bMNextBit
          (ProgValid_bSeq (ProgValid_bMul rI rN rSkip rB rC)
            (ProgValid_bSeq (ProgValid_bAddTo rJ rSkip rB)
              (ProgValid_bSeq (ProgValid_bLoopDec rSkip ProgValid_bReadCodeNat) ProgValid_bReadCodeNat))))))

private lemma ProgExec_bSkipMatrices {M : Machine} {n tHalt B : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B) :
    ∀ (ws : List (Fin n → Fin n → ℕ)) (suf : List Bool) (u : ℕ) (s : RegState M Kreg),
      u ≤ tHalt → (∀ w ∈ ws, ∀ i j, w i j ≤ B) →
      (run M (List.replicate n true) tHalt).output =
        (run M (List.replicate n true) u).output ++ ws.flatMap encodeMat ++ suf →
      s.pc = 0 → s.halted = false → MRunInv M n u s →
      s.regs rMatSkip = ws.length → s.regs rN = n → s.regs rZero = 0 →
      (∀ r', s.regs r' ≤ s.maxReg r') → (∀ r', s.maxReg r' ≤ B) →
      (∀ i, s.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) →
      ∃ (u' : ℕ) (s' : RegState M Kreg), u ≤ u' ∧ u' ≤ tHalt ∧
        ProgExec M Kreg (bLoopDec rMatSkip (bSeq bMNextBit bSkipMatrix)) n s s' ∧
        MRunInv M n u' s' ∧
        (run M (List.replicate n true) tHalt).output = (run M (List.replicate n true) u').output ++ suf ∧
        (∀ r', r' ≠ rMatSkip → r' ≠ rSkip → r' ≠ rVal → r' ≠ rA → r' ≠ rB → r' ≠ rC → r' ≠ rD → r' ≠ rE → r' ≠ rF → r' ≠ rMInBit → r' ≠ rMInPos → s'.regs r' = s.regs r') ∧
        (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
        (∀ i, s'.mMaxPos i ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
        s'.output = s.output ∧ s'.inputPos = s.inputPos := by
  intro ws
  induction ws with
  | nil =>
    intro suf u s hu _ hout_m hpc hnh hinv hms _ _ hle hmax hmmax
    refine ⟨u, _, le_refl u, hu, ProgExec_bLoopDec_zero rMatSkip _ s hpc hnh (by simpa using hms),
      ⟨hinv.1, hinv.2, hinv.3, hinv.4, hinv.5⟩, by simpa using hout_m,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, hle, hmax, hmmax, rfl, rfl⟩
  | cons w ws' ih =>
    intro suf u s hu hwB hout_m hpc hnh hinv hms hN hrZ hle hmax hmmax
    let s0 : RegState M Kreg := { s with pc := 0, regs := Function.update s.regs rMatSkip (s.regs rMatSkip - 1) }
    have hs0_ms : s0.regs rMatSkip = ws'.length := by simp [s0, hms]
    have hs0_N : s0.regs rN = n := by dsimp only [s0]; rw [Function.update_of_ne (by decide), hN]
    have hs0_rZ : s0.regs rZero = 0 := by dsimp only [s0]; rw [Function.update_of_ne (by decide), hrZ]
    have hs0_inv : MRunInv M n u s0 :=
      ⟨hinv.1, hinv.2, hinv.3, hinv.4, by dsimp only [s0]; rw [Function.update_of_ne (by decide), hinv.5]⟩
    have hs0_le : ∀ r', s0.regs r' ≤ s0.maxReg r' := by
      intro r'; by_cases h : r' = rMatSkip
      · subst h; simp [s0]; have := hle rMatSkip; omega
      · simp [s0, h, hle r']
    obtain ⟨u1, s1, hu_u1, hu1_le, hex1, hinv1, hdrop1, hoth1, hle1, hmax1, hmm1, hout1, hin1⟩ :=
      ProgExec_bMNextBit htHalt h3B hnB hinB hu s0 rfl hnh hs0_inv hs0_N hs0_rZ hs0_le hmax hmmax
    have hout_m1 : (run M (List.replicate n true) tHalt).output =
        (run M (List.replicate n true) u1).output ++
        ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => codeNat (w i j)) ++
        (ws'.flatMap encodeMat ++ suf) := by
      have hdrop_eq : (run M (List.replicate n true) tHalt).output.drop (run M (List.replicate n true) u).output.length =
          true :: (((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => codeNat (w i j)) ++ ws'.flatMap encodeMat ++ suf) := by
        rw [hout_m, List.append_assoc, List.drop_left]; simp [encodeMat, List.append_assoc]
      rw [hdrop_eq] at hdrop1
      rw [hout_m, hdrop1.2]; simp [encodeMat, List.append_assoc]
    have hs1_N : s1.regs rN = n := by rw [hoth1 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0_N]
    have hs1_rZ : s1.regs rZero = 0 := by rw [hoth1 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0_rZ]
    have hs1_ms : s1.regs rMatSkip = ws'.length := by rw [hoth1 rMatSkip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0_ms]
    obtain ⟨u2, s2, hu1_u2, hu2_le, hex2, hinv2, hout_m2, hoth2, hle2, hmax2, hmm2, hout2, hin2⟩ :=
      ProgExec_bSkipMatrix htHalt h3B hnB hn2B hinB (hwB w List.mem_cons_self) hu1_le hout_m1
        { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 ⟨hinv1.1, hinv1.2, hinv1.3, hinv1.4, hinv1.5⟩
        hs1_N hs1_rZ hle1 hmax1 hmm1
    have hbody := ProgExec_bSeq hex1 hex2
    have hs2_N : s2.regs rN = n := by rw [hoth2 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_N]
    have hs2_rZ : s2.regs rZero = 0 := by rw [hoth2 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_rZ]
    have hs2_ms : s2.regs rMatSkip = ws'.length := by rw [hoth2 rMatSkip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_ms]
    have hout_m2' : (run M (List.replicate n true) tHalt).output =
        (run M (List.replicate n true) u2).output ++ ws'.flatMap encodeMat ++ suf := by
      rw [hout_m2, List.append_assoc]
    obtain ⟨u', s3, hu2_u', hu'_le, hex3, hinv3, hout_m3, hoth3, hle3, hmax3, hmm3, hout3, hin3⟩ :=
      ih suf u2 { s2 with pc := 0 } hu2_le (fun w' hw' => hwB w' (List.mem_cons_of_mem _ hw'))
        hout_m2' rfl hex2.2.2.choose_spec.2.2.1 ⟨hinv2.1, hinv2.2, hinv2.3, hinv2.4, hinv2.5⟩
        hs2_ms hs2_N hs2_rZ hle2 hmax2 hmm2
    refine ⟨u', s3, le_trans hu_u1 (le_trans hu1_u2 hu2_u'), hu'_le,
      ProgExec_bLoopDec_pos rMatSkip _ hpc hnh (by simp [hms]) hbody hex3,
      hinv3, hout_m3, ?_, hle3, hmax3, hmm3, hout3.trans (hout2.trans hout1), hin3.trans (hin2.trans hin1)⟩
    intro r' hMS hS hV hA hB hC hD hE hF hMB hMP
    rw [hoth3 r' hMS hS hV hA hB hC hD hE hF hMB hMP, hoth2 r' hS hV hA hB hC hD hE hF hMB hMP,
        hoth1 r' hA hB hC hD hE hF hMB hMP]
    change Function.update s.regs rMatSkip _ r' = _; rw [Function.update_of_ne hMS]

private lemma ProgExec_bFetchEntry {M : Machine} {n tHalt B : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    (W : List (Fin n → Fin n → ℕ)) (hWlenB : W.length ≤ B) (hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    {wIdx : ℕ} (hwIdx : wIdx < W.length) (i j : Fin n)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hWidx_eq : s.regs rWidx = wIdx) (hI_eq : s.regs rI = i.val) (hJ_eq : s.regs rJ = j.val)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ k, s.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ s', ProgExec M Kreg bFetchEntry n s s' ∧
      s'.regs rVal = (W[wIdx]'hwIdx) i j ∧
      (∀ r', r' ≠ rMatSkip → r' ≠ rSkip → r' ≠ rVal → r' ≠ rA → r' ≠ rB → r' ≠ rC → r' ≠ rD → r' ≠ rE → r' ≠ rF → r' ≠ rMInBit → r' ≠ rMInPos → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ k, s'.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.output = s.output ∧ s'.inputPos = s.inputPos := by
  let w := W[wIdx]'hwIdx
  have hW_split : W = W.take wIdx ++ [w] ++ W.drop (wIdx + 1) := by
    have h1 := List.take_append_drop wIdx W
    have h2 : W.drop wIdx = w :: W.drop (wIdx + 1) := List.drop_eq_getElem_cons hwIdx
    nth_rw 1 [← h1]; rw [h2]; simp
  have htake_len : (W.take wIdx).length = wIdx := by simp [Nat.min_eq_left (le_of_lt hwIdx)]
  have htake_mem : ∀ w' ∈ W.take wIdx, ∀ a b, w' a b ≤ B := fun w' hw' => hWB w' (List.mem_of_mem_take hw')
  have hw_mem : ∀ a b, w a b ≤ B := hWB w (List.getElem_mem hwIdx)
  obtain ⟨s1, hex1, hinv1, hoth1, hle1, hmax1, hmm1, hout1, hin1⟩ := ProgExec_bMResetFull s hpc hnh hle hmax
  have hs1_Widx : s1.regs rWidx = wIdx := by rw [hoth1 rWidx (by decide), hWidx_eq]
  obtain ⟨s2, hex2, hms2, _, hoth2, hmax2, hp2⟩ :=
    ProgExec_bCopy (n := n) (src := rWidx) (dst := rMatSkip) (tmp := rB) (by decide) (by decide) (by decide)
      { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 hmax1 (by rw [hs1_Widx]; omega)
  have hs2_le := ProgExec_regs_le_maxReg hex2 hle1
  have hs2_ms : s2.regs rMatSkip = (W.take wIdx).length := by rw [hms2, hs1_Widx, htake_len]
  have hs2_N : s2.regs rN = n := by rw [hoth2 rN (by decide) (by decide), hoth1 rN (by decide), hN]
  have hs2_rZ : s2.regs rZero = 0 := by rw [hoth2 rZero (by decide) (by decide), hoth1 rZero (by decide), hrZ]
  have hs2_inv : MRunInv M n 0 { s2 with pc := 0 } :=
    ⟨hp2.2.trans hinv1.1, hp2.3.trans hinv1.2, hp2.4.trans hinv1.3, hp2.5.trans hinv1.4,
     by change s2.regs rMInPos = _; rw [hoth2 rMInPos (by decide) (by decide), hinv1.5]⟩
  have hs2_hmm : ∀ k, s2.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card := by
    intro k; rw [hp2.7, hmm1]; exact hmmax k
  have hout_m2 : (run M (List.replicate n true) tHalt).output =
      (run M (List.replicate n true) 0).output ++ (W.take wIdx).flatMap encodeMat ++
      (encodeMat w ++ (W.drop (wIdx + 1)).flatMap encodeMat) := by
    have hrun0 : (run M (List.replicate n true) 0).output = [] := rfl
    rw [hrun0, hout_W, congrArg (List.flatMap encodeMat) hW_split]
    simp [List.flatMap_append, List.append_assoc]
  obtain ⟨u1, s3, _, hu1_le, hex3, hinv3, hout_m3, hoth3, hle3, hmax3, hmm3, hout3, hin3⟩ :=
    ProgExec_bSkipMatrices htHalt h3B hnB hn2B hinB (W.take wIdx)
      (encodeMat w ++ (W.drop (wIdx + 1)).flatMap encodeMat) 0 { s2 with pc := 0 } (Nat.zero_le tHalt)
      htake_mem hout_m2 rfl hex2.2.2.choose_spec.2.2.1 hs2_inv hs2_ms hs2_N hs2_rZ hs2_le hmax2 hs2_hmm
  have hs3_N : s3.regs rN = n := by rw [hoth3 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_N]
  have hs3_rZ : s3.regs rZero = 0 := by rw [hoth3 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_rZ]
  obtain ⟨u2, s4, _, hu2_le, hex4, hinv4, hdrop4, hoth4, hle4, hmax4, hmm4, hout4, hin4⟩ :=
    ProgExec_bMNextBit htHalt h3B hnB hinB hu1_le { s3 with pc := 0 } rfl hex3.2.2.choose_spec.2.2.1
      ⟨hinv3.1, hinv3.2, hinv3.3, hinv3.4, hinv3.5⟩ hs3_N hs3_rZ hle3 hmax3 hmm3
  have hs4_I : s4.regs rI = i.val := by
    rw [hoth4 rI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hoth3 rI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hoth2 rI (by decide) (by decide), hoth1 rI (by decide), hI_eq]
  have hs4_J : s4.regs rJ = j.val := by
    rw [hoth4 rJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hoth3 rJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hoth2 rJ (by decide) (by decide), hoth1 rJ (by decide), hJ_eq]
  have hs4_N : s4.regs rN = n := by rw [hoth4 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_N]
  have hs4_rZ : s4.regs rZero = 0 := by rw [hoth4 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_rZ]
  have hin_le : i.val * n + j.val ≤ n * n := by
    have hi : i.val + 1 ≤ n := i.isLt
    have hj : j.val ≤ n := le_of_lt j.isLt
    have : i.val * n + n = (i.val + 1) * n := by ring
    have : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    omega
  obtain ⟨s5, hex5, hskip5, hoth5, hmax5, hp5⟩ :=
    ProgExec_bMul (n := n) (a := rI) (b := rN) (dst := rSkip) (t1 := rB) (t2 := rC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) { s4 with pc := 0 } rfl hex4.2.2.choose_spec.2.2.1 hmax4
      (by rw [hs4_I]; omega) (by rw [hs4_N]; exact hnB) (by rw [hs4_I, hs4_N]; omega)
  have hs5_skip : s5.regs rSkip = i.val * n := by rw [hskip5, hs4_I, hs4_N]
  have hs5_J : s5.regs rJ = j.val := by rw [hoth5 rJ (by decide) (by decide) (by decide), hs4_J]
  obtain ⟨s6, hex6, hskip6, _, hoth6, hmax6, hp6⟩ :=
    ProgExec_bAddTo (n := n) (src := rJ) (dst := rSkip) (tmp := rB) (by decide) (by decide) (by decide)
      { s5 with pc := 0 } rfl hex5.2.2.choose_spec.2.2.1 hmax5
      (by rw [hs5_skip, hs5_J]; omega) (by rw [hs5_J]; omega)
  have hs6_le : ∀ r', s6.regs r' ≤ s6.maxReg r' := ProgExec_regs_le_maxReg hex6 (fun r' => ProgExec_regs_le_maxReg hex5 hle4 r')
  have hs6_N : s6.regs rN = n := by rw [hoth6 rN (by decide) (by decide), hoth5 rN (by decide) (by decide) (by decide), hs4_N]
  have hs6_rZ : s6.regs rZero = 0 := by rw [hoth6 rZero (by decide) (by decide), hoth5 rZero (by decide) (by decide) (by decide), hs4_rZ]
  have hs6_inv : MRunInv M n u2 { s6 with pc := 0 } :=
    ⟨hp6.2.trans (hp5.2.trans hinv4.1), hp6.3.trans (hp5.3.trans hinv4.2),
     hp6.4.trans (hp5.4.trans hinv4.3), hp6.5.trans (hp5.5.trans hinv4.4),
     by change s6.regs rMInPos = _
        rw [hoth6 rMInPos (by decide) (by decide), hoth5 rMInPos (by decide) (by decide) (by decide), hinv4.5]⟩
  have hs6_hmm : ∀ k, s6.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card := by
    intro k; rw [hp6.7, hp5.7]; exact hmm4 k
  obtain ⟨pre, post, hmat_eq, hpre_len⟩ := matEntries_getElem w i j
  have hpre_mem : ∀ q ∈ pre, q ≤ B := fun q hq => by
    have : q ∈ matEntries w := by rw [hmat_eq]; simp [hq]
    obtain ⟨a, b, rfl⟩ := matEntries_mem this; exact hw_mem a b
  have hout_m6 : (run M (List.replicate n true) tHalt).output =
      (run M (List.replicate n true) u2).output ++ pre.flatMap codeNat ++
      (codeNat (w i j) ++ post.flatMap codeNat ++ (W.drop (wIdx + 1)).flatMap encodeMat) := by
    have hdrop_eq : (run M (List.replicate n true) tHalt).output.drop (run M (List.replicate n true) u1).output.length =
        true :: ((matEntries w).flatMap codeNat ++ (W.drop (wIdx + 1)).flatMap encodeMat) := by
      rw [hout_m3, List.drop_left, encodeMat, matEntries_flatMap_codeNat]; rfl
    rw [hdrop_eq] at hdrop4
    rw [hout_m3, hdrop4.2, encodeMat, ← matEntries_flatMap_codeNat, hmat_eq]
    simp [List.append_assoc]
  obtain ⟨u3, s7, _, hu3_le, hex7, hinv7, hout_m7, _, hoth7, hle7, hmax7, hmm7, hout7, hin7⟩ :=
    ProgExec_bSkipCodeNats htHalt h3B hnB hinB pre
      (codeNat (w i j) ++ post.flatMap codeNat ++ (W.drop (wIdx + 1)).flatMap encodeMat) u2
      { s6 with pc := 0 } hu2_le hpre_mem hout_m6 rfl hex6.2.2.choose_spec.2.2.1 hs6_inv
      (by rw [hskip6, hs5_skip, hs5_J, hpre_len]) hs6_N hs6_rZ hs6_le hmax6 hs6_hmm
  have hs7_N : s7.regs rN = n := by rw [hoth7 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs6_N]
  have hs7_rZ : s7.regs rZero = 0 := by rw [hoth7 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs6_rZ]
  have hout_m7' : (run M (List.replicate n true) tHalt).output =
      (run M (List.replicate n true) u3).output ++ codeNat (w i j) ++
      (post.flatMap codeNat ++ (W.drop (wIdx + 1)).flatMap encodeMat) := by
    rw [hout_m7]; simp [List.append_assoc]
  obtain ⟨_, s8, _, _, hex8, _, _, hval8, hoth8, hle8, hmax8, hmm8, hout8, hin8⟩ :=
    ProgExec_bReadCodeNat htHalt h3B hnB hinB hu3_le (hw_mem i j) hout_m7'
      { s7 with pc := 0 } rfl hex7.2.2.choose_spec.2.2.1 ⟨hinv7.1, hinv7.2, hinv7.3, hinv7.4, hinv7.5⟩
      hs7_N hs7_rZ hle7 hmax7 hmm7
  refine ⟨_, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3 (ProgExec_bSeq hex4 (ProgExec_bSeq hex5 (ProgExec_bSeq hex6 (ProgExec_bSeq hex7 hex8)))))),
    hval8, ?_, hle8, hmax8, hmm8,
    hout8.trans (hout7.trans (hp6.6.trans (hp5.6.trans (hout4.trans (hout3.trans (hp2.6.trans hout1)))))),
    hin8.trans (hin7.trans (hp6.1.trans (hp5.1.trans (hin4.trans (hin3.trans (hp2.1.trans hin1))))))⟩
  intro r' hMS hS hV hA hB hC hD hE hF hMB hMP
  change s8.regs r' = _
  rw [hoth8 r' hV hA hB hC hD hE hF hMB hMP, hoth7 r' hS hV hA hB hC hD hE hF hMB hMP,
      hoth6 r' hS hB, hoth5 r' hS hB hC, hoth4 r' hA hB hC hD hE hF hMB hMP,
      hoth3 r' hMS hS hV hA hB hC hD hE hF hMB hMP, hoth2 r' hMS hB, hoth1 r' hMP]


private lemma ProgExec.cast_end {M : Machine} {K n : ℕ} {p : List (Instr K)} {s s1 s2 : RegState M K}
    (h : ProgExec M K p n s s1) (heq : s1 = s2) : ProgExec M K p n s s2 := heq ▸ h

private lemma PureEq.step {M : Machine} {K : ℕ} {s1 s2 s3 : RegState M K} {p : ℕ}
    (h12 : PureEq s1 s2) (h23 : PureEq { s2 with pc := p } s3) : PureEq s1 s3 :=
  ⟨h23.1.trans h12.1, h23.2.trans h12.2, h23.3.trans h12.3, h23.4.trans h12.4,
   h23.5.trans h12.5, h23.6.trans h12.6, h23.7.trans h12.7⟩

/-! ### Part C3a: Entry Computation and Parameter Setup Blocks -/

private lemma mod_add_mul_pow (i j x m : ℕ) :
    (i * (x ^ j % m) + j * (x ^ i % m)) % m = (i * x ^ j + j * x ^ i) % m := by
  rw [Nat.add_mod, Nat.mul_mod i (x ^ j % m), Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_mod j (x ^ i % m), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

private def bComputePosEntry : List (Instr Kreg) :=
  bSeq bFetchEntry
  (bSeq (bMul rR2 rVal rMatSkip rB rC)
  (bSeq (bCopy rS rF rB)
  (bSeq (bInc rF)
  (bSeq (bPowMod rX rJ rF rSkip rZero rA rB rC rD)
  (bSeq (bMul rI rSkip rVal rB rC)
  (bSeq (bPowMod rX rI rF rSkip rZero rA rB rC rD)
  (bSeq (bMul rJ rSkip rE rB rC)
  (bSeq (bAddTo rE rVal rB)
  (bSeq (bMod rVal rF rA rZero rB rC)
  (bSeq (bAddTo rMatSkip rVal rB)
  (bSeq (bInc rVal)
        (bEmitCodeNat rVal rB))))))))))))

private lemma ProgValid_bComputePosEntry : ProgValid bComputePosEntry :=
  ProgValid_bSeq ProgValid_bFetchEntry
  (ProgValid_bSeq (ProgValid_bMul _ _ _ _ _)
  (ProgValid_bSeq (ProgValid_bCopy _ _ _)
  (ProgValid_bSeq (ProgValid_bInc _)
  (ProgValid_bSeq (ProgValid_bPowMod _ _ _ _ _ _ _ _ _)
  (ProgValid_bSeq (ProgValid_bMul _ _ _ _ _)
  (ProgValid_bSeq (ProgValid_bPowMod _ _ _ _ _ _ _ _ _)
  (ProgValid_bSeq (ProgValid_bMul _ _ _ _ _)
  (ProgValid_bSeq (ProgValid_bAddTo _ _ _)
  (ProgValid_bSeq (ProgValid_bMod _ _ _ _ _ _)
  (ProgValid_bSeq (ProgValid_bAddTo _ _ _)
  (ProgValid_bSeq (ProgValid_bInc _)
                  (ProgValid_bEmitCodeNat _ _))))))))))))

set_option maxHeartbeats 800000 in
private lemma ProgExec_bComputePosEntry {M : Machine} {n tHalt B R : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    (W : List (Fin n → Fin n → ℕ)) (hWlenB : W.length ≤ B) (hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    {wIdx sVal xVal : ℕ} (hwIdx : wIdx < W.length)
    (hsR : sVal < R) (hxR : xVal < R) (i j : Fin n)
    (hRB : R ≤ B) (hR2B : R ^ 2 ≤ B)
    (hnRB : 2 * n * R ≤ B)
    (hEntryB : R ^ 2 * (W[wIdx]'hwIdx) i j + R + 1 ≤ B)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hR2 : s.regs rR2 = R ^ 2) (hWidx : s.regs rWidx = wIdx)
    (hS : s.regs rS = sVal) (hX : s.regs rX = xVal)
    (hI : s.regs rI = i.val) (hJ : s.regs rJ = j.val)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ k, s.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ s', ProgExec M Kreg bComputePosEntry n s s' ∧
      s'.output = s.output ++ codeNat (R ^ 2 * (W[wIdx]'hwIdx) i j +
        (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1) ∧
      (∀ r', r'.val ≤ 13 → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ k, s'.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.inputPos = s.inputPos := by
  have h1B : 1 ≤ B := by omega
  have hR2wB : R ^ 2 * (W[wIdx]'hwIdx) i j ≤ B := by omega
  have hsp1_le : sVal + 1 ≤ R := by omega
  have hsp1_x : (sVal + 1) * xVal ≤ B := by
    calc (sVal + 1) * xVal ≤ R * R := Nat.mul_le_mul hsp1_le (le_of_lt hxR)
      _ = R ^ 2 := by ring
      _ ≤ B := hR2B
  -- Step 1: bFetchEntry
  obtain ⟨s1, hex1, hval1, hoth1, hle1, hmax1, hmm1, hout1, hin1⟩ :=
    ProgExec_bFetchEntry htHalt h3B hnB hn2B hinB W hWlenB hWB hout_W hwIdx i j
      s hpc hnh hN hrZ hWidx hI hJ hle hmax hmmax
  have hpres1 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s1.regs r' = s.regs r' := fun r' hr' =>
    hoth1 r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide))
      (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide))
      (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide))
      (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide))
  -- Step 2: bMul rR2 rVal rMatSkip rB rC
  obtain ⟨s2, hex2, hms2, hoth2, hmax2, hp2⟩ :=
    ProgExec_bMul (n := n) (a := rR2) (b := rVal) (dst := rMatSkip) (t1 := rB) (t2 := rC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 hmax1
      (by change s1.regs rR2 ≤ B; rw [hpres1 rR2 (by decide), hR2]; exact hR2B)
      (by change s1.regs rVal ≤ B; rw [hval1]; exact hWB _ (List.getElem_mem hwIdx) i j)
      (by change s1.regs rR2 * s1.regs rVal ≤ B; rw [hpres1 rR2 (by decide), hR2, hval1]; exact hR2wB)
  have hle2 : ∀ r', s2.regs r' ≤ s2.maxReg r' := ProgExec_regs_le_maxReg hex2 (fun r' => hle1 r')
  have hpres2 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s2.regs r' = s.regs r' := fun r' hr' => by
    rw [hoth2 r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres1 r' hr']
  have hms2_eq : s2.regs rMatSkip = R ^ 2 * (W[wIdx]'hwIdx) i j := by
    rw [hms2]; change s1.regs rR2 * s1.regs rVal = _; rw [hpres1 rR2 (by decide), hR2, hval1]
  -- Step 3: bCopy rS rF rB
  obtain ⟨s3, hex3, hf3, _, hoth3, hmax3, hp3⟩ :=
    ProgExec_bCopy (n := n) (src := rS) (dst := rF) (tmp := rB) (by decide) (by decide) (by decide)
      { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1 hmax2
      (by change s2.regs rS ≤ B; rw [hpres2 rS (by decide), hS]; omega)
  have hle3 : ∀ r', s3.regs r' ≤ s3.maxReg r' := ProgExec_regs_le_maxReg hex3 (fun r' => hle2 r')
  have hpres3 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s3.regs r' = s.regs r' := fun r' hr' => by
    rw [hoth3 r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres2 r' hr']
  have hf3_eq : s3.regs rF = sVal := by rw [hf3]; change s2.regs rS = _; rw [hpres2 rS (by decide), hS]
  have hms3_eq : s3.regs rMatSkip = R ^ 2 * (W[wIdx]'hwIdx) i j := by
    rw [hoth3 rMatSkip (by decide) (by decide), hms2_eq]
  -- Step 4: bInc rF
  have hex4 := ProgExec_bInc (n := n) rF { s3 with pc := 0 } rfl hex3.2.2.choose_spec.2.2.1
  let s4 : RegState M Kreg :=
    { s3 with
      pc := 1
      regs := Function.update s3.regs rF (s3.regs rF + 1)
      maxReg := Function.update s3.maxReg rF (max (s3.maxReg rF) (s3.regs rF + 1)) }
  have hle4 : ∀ r', s4.regs r' ≤ s4.maxReg r' := ProgExec_regs_le_maxReg hex4 (fun r' => hle3 r')
  have hmax4 : ∀ r', s4.maxReg r' ≤ B := maxReg_update_le hmax3 (by rw [hf3_eq]; omega)
  have hpres4 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s4.regs r' = s.regs r' := fun r' hr' => by
    dsimp only [s4]; rw [Function.update_of_ne (by intro h; subst h; exact absurd hr' (by decide)), hpres3 r' hr']
  have hf4_eq : s4.regs rF = sVal + 1 := by simp [s4, hf3_eq]
  have hms4_eq : s4.regs rMatSkip = R ^ 2 * (W[wIdx]'hwIdx) i j := by
    dsimp only [s4]; rw [Function.update_of_ne (by decide), hms3_eq]
  -- Step 5: bPowMod rX rJ rF rSkip rZero rA rB rC rD
  obtain ⟨s5, hex5, hsk5, hoth5, hle5, hmax5, hp5⟩ :=
    ProgExec_bPowMod (n := n) (x := rX) (e := rJ) (m := rF) (dst := rSkip) (rZ := rZero)
      (t1 := rA) (t2 := rB) (t3 := rC) (t4 := rD)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      { s4 with pc := 0 } rfl hex4.2.2.choose_spec.2.2.1
      (by change 0 < s4.regs rF; rw [hf4_eq]; omega)
      (by change s4.regs rZero = 0; rw [hpres4 rZero (by decide), hrZ])
      (fun r' => hle4 r') hmax4 h1B
      (by change s4.regs rX ≤ B; rw [hpres4 rX (by decide), hX]; omega)
      (by change s4.regs rJ ≤ B; rw [hpres4 rJ (by decide), hJ]; omega)
      (by change s4.regs rF ≤ B; rw [hf4_eq]; omega)
      (by change s4.regs rF * s4.regs rX ≤ B; rw [hf4_eq, hpres4 rX (by decide), hX]; exact hsp1_x)
  have hpres5 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s5.regs r' = s.regs r' := fun r' hr' => by
    rw [hoth5 r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide))
      (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres4 r' hr']
  have hsk5_eq : s5.regs rSkip = xVal ^ j.val % (sVal + 1) := by
    rw [hsk5]; change s4.regs rX ^ s4.regs rJ % s4.regs rF = _
    rw [hpres4 rX (by decide), hX, hpres4 rJ (by decide), hJ, hf4_eq]
  have hf5_eq : s5.regs rF = sVal + 1 := by
    rw [hoth5 rF (by decide) (by decide) (by decide) (by decide) (by decide), hf4_eq]
  have hms5_eq : s5.regs rMatSkip = R ^ 2 * (W[wIdx]'hwIdx) i j := by
    rw [hoth5 rMatSkip (by decide) (by decide) (by decide) (by decide) (by decide), hms4_eq]
  have hp1_lt : xVal ^ j.val % (sVal + 1) < sVal + 1 := Nat.mod_lt _ (by omega)
  have hnRB1 : n * R ≤ B := le_trans (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)) hnRB
  have hip1_le : i.val * (xVal ^ j.val % (sVal + 1)) ≤ n * R :=
    Nat.mul_le_mul (le_of_lt i.isLt) (by omega)
  -- Step 6: bMul rI rSkip rVal rB rC
  obtain ⟨s6, hex6, hval6, hoth6, hmax6, hp6⟩ :=
    ProgExec_bMul (n := n) (a := rI) (b := rSkip) (dst := rVal) (t1 := rB) (t2 := rC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) { s5 with pc := 0 } rfl hex5.2.2.choose_spec.2.2.1 hmax5
      (by change s5.regs rI ≤ B; rw [hpres5 rI (by decide), hI]; omega)
      (by change s5.regs rSkip ≤ B; rw [hsk5_eq]; omega)
      (by change s5.regs rI * s5.regs rSkip ≤ B; rw [hpres5 rI (by decide), hI, hsk5_eq]; omega)
  have hle6 : ∀ r', s6.regs r' ≤ s6.maxReg r' := ProgExec_regs_le_maxReg hex6 (fun r' => hle5 r')
  have hpres6 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s6.regs r' = s.regs r' := fun r' hr' => by
    rw [hoth6 r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres5 r' hr']
  have hval6_eq : s6.regs rVal = i.val * (xVal ^ j.val % (sVal + 1)) := by
    rw [hval6]; change s5.regs rI * s5.regs rSkip = _; rw [hpres5 rI (by decide), hI, hsk5_eq]
  have hf6_eq : s6.regs rF = sVal + 1 := by rw [hoth6 rF (by decide) (by decide) (by decide), hf5_eq]
  have hms6_eq : s6.regs rMatSkip = R ^ 2 * (W[wIdx]'hwIdx) i j := by
    rw [hoth6 rMatSkip (by decide) (by decide) (by decide), hms5_eq]
  -- Step 7: bPowMod rX rI rF rSkip rZero rA rB rC rD
  obtain ⟨s7, hex7, hsk7, hoth7, hle7, hmax7, hp7⟩ :=
    ProgExec_bPowMod (n := n) (x := rX) (e := rI) (m := rF) (dst := rSkip) (rZ := rZero)
      (t1 := rA) (t2 := rB) (t3 := rC) (t4 := rD)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      { s6 with pc := 0 } rfl hex6.2.2.choose_spec.2.2.1
      (by change 0 < s6.regs rF; rw [hf6_eq]; omega)
      (by change s6.regs rZero = 0; rw [hpres6 rZero (by decide), hrZ])
      (fun r' => hle6 r') hmax6 h1B
      (by change s6.regs rX ≤ B; rw [hpres6 rX (by decide), hX]; omega)
      (by change s6.regs rI ≤ B; rw [hpres6 rI (by decide), hI]; omega)
      (by change s6.regs rF ≤ B; rw [hf6_eq]; omega)
      (by change s6.regs rF * s6.regs rX ≤ B; rw [hf6_eq, hpres6 rX (by decide), hX]; exact hsp1_x)
  have hpres7 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s7.regs r' = s.regs r' := fun r' hr' => by
    rw [hoth7 r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide))
      (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres6 r' hr']
  have hsk7_eq : s7.regs rSkip = xVal ^ i.val % (sVal + 1) := by
    rw [hsk7]; change s6.regs rX ^ s6.regs rI % s6.regs rF = _
    rw [hpres6 rX (by decide), hX, hpres6 rI (by decide), hI, hf6_eq]
  have hf7_eq : s7.regs rF = sVal + 1 := by
    rw [hoth7 rF (by decide) (by decide) (by decide) (by decide) (by decide), hf6_eq]
  have hval7_eq : s7.regs rVal = i.val * (xVal ^ j.val % (sVal + 1)) := by
    rw [hoth7 rVal (by decide) (by decide) (by decide) (by decide) (by decide), hval6_eq]
  have hms7_eq : s7.regs rMatSkip = R ^ 2 * (W[wIdx]'hwIdx) i j := by
    rw [hoth7 rMatSkip (by decide) (by decide) (by decide) (by decide) (by decide), hms6_eq]
  have hp2_lt : xVal ^ i.val % (sVal + 1) < sVal + 1 := Nat.mod_lt _ (by omega)
  have hjp2_le : j.val * (xVal ^ i.val % (sVal + 1)) ≤ n * R :=
    Nat.mul_le_mul (le_of_lt j.isLt) (by omega)
  -- Step 8: bMul rJ rSkip rE rB rC
  obtain ⟨s8, hex8, he8, hoth8, hmax8, hp8⟩ :=
    ProgExec_bMul (n := n) (a := rJ) (b := rSkip) (dst := rE) (t1 := rB) (t2 := rC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) { s7 with pc := 0 } rfl hex7.2.2.choose_spec.2.2.1 hmax7
      (by change s7.regs rJ ≤ B; rw [hpres7 rJ (by decide), hJ]; omega)
      (by change s7.regs rSkip ≤ B; rw [hsk7_eq]; omega)
      (by change s7.regs rJ * s7.regs rSkip ≤ B; rw [hpres7 rJ (by decide), hJ, hsk7_eq]; omega)
  have hle8 : ∀ r', s8.regs r' ≤ s8.maxReg r' := ProgExec_regs_le_maxReg hex8 (fun r' => hle7 r')
  have hpres8 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s8.regs r' = s.regs r' := fun r' hr' => by
    rw [hoth8 r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres7 r' hr']
  have he8_eq : s8.regs rE = j.val * (xVal ^ i.val % (sVal + 1)) := by
    rw [he8]; change s7.regs rJ * s7.regs rSkip = _; rw [hpres7 rJ (by decide), hJ, hsk7_eq]
  have hf8_eq : s8.regs rF = sVal + 1 := by rw [hoth8 rF (by decide) (by decide) (by decide), hf7_eq]
  have hval8_eq : s8.regs rVal = i.val * (xVal ^ j.val % (sVal + 1)) := by
    rw [hoth8 rVal (by decide) (by decide) (by decide), hval7_eq]
  have hms8_eq : s8.regs rMatSkip = R ^ 2 * (W[wIdx]'hwIdx) i j := by
    rw [hoth8 rMatSkip (by decide) (by decide) (by decide), hms7_eq]
  -- Step 9: bAddTo rE rVal rB
  obtain ⟨s9, hex9, hval9, _, hoth9, hmax9, hp9⟩ :=
    ProgExec_bAddTo (n := n) (src := rE) (dst := rVal) (tmp := rB) (by decide) (by decide) (by decide)
      { s8 with pc := 0 } rfl hex8.2.2.choose_spec.2.2.1 hmax8
      (by change s8.regs rVal + s8.regs rE ≤ B; rw [hval8_eq, he8_eq]; linarith [hip1_le, hjp2_le, hnRB])
      (by change s8.regs rE ≤ B; rw [he8_eq]; omega)
  have hle9 : ∀ r', s9.regs r' ≤ s9.maxReg r' := ProgExec_regs_le_maxReg hex9 (fun r' => hle8 r')
  have hpres9 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s9.regs r' = s.regs r' := fun r' hr' => by
    rw [hoth9 r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres8 r' hr']
  have hval9_eq : s9.regs rVal = i.val * (xVal ^ j.val % (sVal + 1)) + j.val * (xVal ^ i.val % (sVal + 1)) := by
    rw [hval9]; change s8.regs rVal + s8.regs rE = _; rw [hval8_eq, he8_eq]
  have hf9_eq : s9.regs rF = sVal + 1 := by rw [hoth9 rF (by decide) (by decide), hf8_eq]
  have hms9_eq : s9.regs rMatSkip = R ^ 2 * (W[wIdx]'hwIdx) i j := by
    rw [hoth9 rMatSkip (by decide) (by decide), hms8_eq]
  -- Step 10: bMod rVal rF rA rZero rB rC
  obtain ⟨s10, hex10, hval10, hoth10, hle10, hmax10, hp10⟩ :=
    ProgExec_bMod (n := n) (a := rVal) (b := rF) (flag := rA) (rZ := rZero) (t1 := rB) (t2 := rC)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      { s9 with pc := 0 } rfl hex9.2.2.choose_spec.2.2.1
      (by change 0 < s9.regs rF; rw [hf9_eq]; omega)
      (by change s9.regs rZero = 0; rw [hpres9 rZero (by decide), hrZ])
      (fun r' => hle9 r') hmax9 h1B
      (by change s9.regs rVal ≤ B; rw [hval9_eq]; linarith [hip1_le, hjp2_le, hnRB])
      (by change s9.regs rF ≤ B; rw [hf9_eq]; omega)
  have hpres10 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s10.regs r' = s.regs r' := fun r' hr' => by
    rw [hoth10 r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide))
      (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres9 r' hr']
  have hval10_eq : s10.regs rVal = (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) := by
    rw [hval10]; change s9.regs rVal % s9.regs rF = _; rw [hval9_eq, hf9_eq, mod_add_mul_pow]
  have hms10_eq : s10.regs rMatSkip = R ^ 2 * (W[wIdx]'hwIdx) i j := by
    rw [hoth10 rMatSkip (by decide) (by decide) (by decide) (by decide), hms9_eq]
  have hrem_lt : (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) < sVal + 1 :=
    Nat.mod_lt _ (by omega)
  -- Step 11: bAddTo rMatSkip rVal rB
  obtain ⟨s11, hex11, hval11, _, hoth11, hmax11, hp11⟩ :=
    ProgExec_bAddTo (n := n) (src := rMatSkip) (dst := rVal) (tmp := rB) (by decide) (by decide) (by decide)
      { s10 with pc := 0 } rfl hex10.2.2.choose_spec.2.2.1 hmax10
      (by change s10.regs rVal + s10.regs rMatSkip ≤ B; rw [hval10_eq, hms10_eq]; omega)
      (by change s10.regs rMatSkip ≤ B; rw [hms10_eq]; omega)
  have hle11 : ∀ r', s11.regs r' ≤ s11.maxReg r' := ProgExec_regs_le_maxReg hex11 (fun r' => hle10 r')
  have hpres11 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s11.regs r' = s.regs r' := fun r' hr' => by
    rw [hoth11 r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres10 r' hr']
  have hval11_eq : s11.regs rVal = R ^ 2 * (W[wIdx]'hwIdx) i j +
      (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) := by
    rw [hval11]; change s10.regs rVal + s10.regs rMatSkip = _; rw [hval10_eq, hms10_eq]; omega
  -- Step 12: bInc rVal
  have hex12 := ProgExec_bInc (n := n) rVal { s11 with pc := 0 } rfl hex11.2.2.choose_spec.2.2.1
  let s12 : RegState M Kreg :=
    { s11 with
      pc := 1
      regs := Function.update s11.regs rVal (s11.regs rVal + 1)
      maxReg := Function.update s11.maxReg rVal (max (s11.maxReg rVal) (s11.regs rVal + 1)) }
  have hle12 : ∀ r', s12.regs r' ≤ s12.maxReg r' := ProgExec_regs_le_maxReg hex12 (fun r' => hle11 r')
  have hmax12 : ∀ r', s12.maxReg r' ≤ B := maxReg_update_le hmax11 (by rw [hval11_eq]; omega)
  have hpres12 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s12.regs r' = s.regs r' := fun r' hr' => by
    dsimp only [s12]; rw [Function.update_of_ne (by intro h; subst h; exact absurd hr' (by decide)), hpres11 r' hr']
  have hval12_eq : s12.regs rVal = R ^ 2 * (W[wIdx]'hwIdx) i j +
      (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 := by
    simp [s12, hval11_eq]
  -- Step 13: bEmitCodeNat rVal rB
  obtain ⟨s13, hex13, _, hoth13, hmax13, hout13, h13_in, h13_ms, h13_mp, h13_mt, h13_mh, h13_mm⟩ :=
    ProgExec_bEmitCodeNat (n := n) (r := rVal) (t1 := rB) (by decide)
      { s12 with pc := 0 } rfl hex12.2.2.choose_spec.2.2.1 hmax12 (by change s12.regs rVal ≤ B; rw [hval12_eq]; omega)
  have hle13 : ∀ r', s13.regs r' ≤ s13.maxReg r' := ProgExec_regs_le_maxReg hex13 (fun r' => hle12 r')
  have hex_all : ProgExec M Kreg bComputePosEntry n s { s13 with pc := bComputePosEntry.length } := by
    have h := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3 (ProgExec_bSeq hex4
      (ProgExec_bSeq hex5 (ProgExec_bSeq hex6 (ProgExec_bSeq hex7 (ProgExec_bSeq hex8
      (ProgExec_bSeq hex9 (ProgExec_bSeq hex10 (ProgExec_bSeq hex11 (ProgExec_bSeq hex12 hex13)))))))))))
    refine h.cast_end ?_
    cases s13; simp [bComputePosEntry, bSeq_length, Nat.add_assoc]
  refine ⟨{ s13 with pc := bComputePosEntry.length }, hex_all, ?_, ?_, fun r' => hle13 r', hmax13, ?_, ?_⟩
  · change s13.output = _
    rw [hout13]; change s12.output ++ codeNat (s12.regs rVal) = _
    rw [hval12_eq]
    have h12out : s12.output = s.output := by
      change s11.output = s.output
      rw [hp11.6, hp10.6, hp9.6, hp8.6, hp7.6, hp6.6, hp5.6, hp3.6, hp2.6, hout1]
    rw [h12out]
  · intro r' hr'
    change s13.regs r' = s.regs r'
    rw [hoth13 r' (by intro h; subst h; exact absurd hr' (by decide)), hpres12 r' hr']
  · intro k
    change s13.mMaxPos k ≤ _
    rw [h13_mm]; change s11.mMaxPos k ≤ _
    rw [hp11.7, hp10.7, hp9.7, hp8.7, hp7.7, hp6.7, hp5.7, hp3.7, hp2.7]; exact hmm1 k
  · change s13.inputPos = s.inputPos
    rw [h13_in]; change s11.inputPos = s.inputPos
    rw [hp11.1, hp10.1, hp9.1, hp8.1, hp7.1, hp6.1, hp5.1, hp3.1, hp2.1, hin1]

private def bComputeEntry : List (Instr Kreg) :=
  bSeq (bClear rMatSkip)
  (bSeq (bInc rMatSkip)
  (bSeq (bEq rJ rU rA rZero rB rC rD)
  (bSeq (bIfZero rA rZero []
          (bSeq (bEq rI rV rA rZero rB rC rD)
                (bIfZero rA rZero (bClear rMatSkip) [])))
  (bSeq (bEq rI rU rA rZero rB rC rD)
  (bSeq (bIfZero rA rZero []
          (bSeq (bEq rJ rV rA rZero rB rC rD)
                (bIfZero rA rZero (bClear rMatSkip) [])))
        (bIfZero rMatSkip rZero (bEmit false) bComputePosEntry))))))

private lemma ProgValid_bComputeEntry : ProgValid bComputeEntry :=
  ProgValid_bSeq (ProgValid_bClear _)
  (ProgValid_bSeq (ProgValid_bInc _)
  (ProgValid_bSeq (ProgValid_bEq _ _ _ _ _ _ _)
  (ProgValid_bSeq (ProgValid_bIfZero _ _ (by simp [ProgValid])
          (ProgValid_bSeq (ProgValid_bEq _ _ _ _ _ _ _)
                          (ProgValid_bIfZero _ _ (ProgValid_bClear _) (by simp [ProgValid]))))
  (ProgValid_bSeq (ProgValid_bEq _ _ _ _ _ _ _)
  (ProgValid_bSeq (ProgValid_bIfZero _ _ (by simp [ProgValid])
          (ProgValid_bSeq (ProgValid_bEq _ _ _ _ _ _ _)
                          (ProgValid_bIfZero _ _ (ProgValid_bClear _) (by simp [ProgValid]))))
                  (ProgValid_bIfZero _ _ (ProgValid_bEmit _) ProgValid_bComputePosEntry))))))

private lemma ProgExec_bComputeEntry {M : Machine} {n tHalt B R : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    (W : List (Fin n → Fin n → ℕ)) (hWlenB : W.length ≤ B) (hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    {wIdx sVal xVal : ℕ} (hwIdx : wIdx < W.length)
    (hsR : sVal < R) (hxR : xVal < R) (u v i j : Fin n)
    (hRB : R ≤ B) (hR2B : R ^ 2 ≤ B)
    (hnRB : 2 * n * R ≤ B)
    (hEntryB : R ^ 2 * (W[wIdx]'hwIdx) i j + R + 1 ≤ B)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hR2 : s.regs rR2 = R ^ 2) (hWidx : s.regs rWidx = wIdx)
    (hS : s.regs rS = sVal) (hX : s.regs rX = xVal)
    (hU : s.regs rU = u.val) (hV : s.regs rV = v.val)
    (hI : s.regs rI = i.val) (hJ : s.regs rJ = j.val)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ k, s.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ s', ProgExec M Kreg bComputeEntry n s s' ∧
      s'.output = s.output ++ codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
        R ^ 2 * (W[wIdx]'hwIdx) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0) ∧
      (∀ r', r'.val ≤ 13 → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ k, s'.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.inputPos = s.inputPos := by
  have h1B : 1 ≤ B := by omega
  -- Step 1: bClear rMatSkip
  obtain ⟨s1, hex1, hregs1, hmax1, hp1⟩ := ProgExec_bClear (n := n) rMatSkip (s.regs rMatSkip) s hpc hnh rfl
  have hle1 : ∀ r', s1.regs r' ≤ s1.maxReg r' := ProgExec_regs_le_maxReg hex1 hle
  have hmax1B : ∀ r', s1.maxReg r' ≤ B := by rw [hmax1]; exact hmax
  -- Step 2: bInc rMatSkip
  have hex2 := ProgExec_bInc (n := n) rMatSkip { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1
  let s2 : RegState M Kreg :=
    { s1 with
      pc := 1
      regs := Function.update s1.regs rMatSkip (s1.regs rMatSkip + 1)
      maxReg := Function.update s1.maxReg rMatSkip (max (s1.maxReg rMatSkip) (s1.regs rMatSkip + 1)) }
  have hle2 : ∀ r', s2.regs r' ≤ s2.maxReg r' := ProgExec_regs_le_maxReg hex2 (fun r' => hle1 r')
  have hms2 : s2.regs rMatSkip = 1 := by simp [s2, hregs1]
  have hmax2B : ∀ r', s2.maxReg r' ≤ B := maxReg_update_le hmax1B (by rw [hregs1]; simp; omega)
  have hpres2 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s2.regs r' = s.regs r' := fun r' hr' => by
    dsimp only [s2]; rw [Function.update_of_ne (by intro h; subst h; exact absurd hr' (by decide)), hregs1,
      Function.update_of_ne (by intro h; subst h; exact absurd hr' (by decide))]
  -- Step 3: bEq rJ rU rA rZero rB rC rD
  obtain ⟨s3, hex3, ha3, hoth3, hle3, hmax3, hp3⟩ :=
    ProgExec_bEq (n := n) (a := rJ) (b := rU) (flag := rA) (rZ := rZero) (t1 := rB) (t2 := rC) (t3 := rD)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1
      (by change s2.regs rZero = 0; rw [hpres2 rZero (by decide), hrZ])
      (fun r' => hle2 r') hmax2B h1B
      (by change s2.regs rJ ≤ B; rw [hpres2 rJ (by decide), hJ]; omega)
      (by change s2.regs rU ≤ B; rw [hpres2 rU (by decide), hU]; omega)
  have hpres3 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s3.regs r' = s.regs r' := fun r' hr' => by
    rw [hoth3 r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide))
      (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres2 r' hr']
  have hms3 : s3.regs rMatSkip = 1 := by
    rw [hoth3 rMatSkip (by decide) (by decide) (by decide) (by decide), hms2]
  have ha3_eq : s3.regs rA = if j = u then 1 else 0 := by
    rw [ha3]; change (if s2.regs rJ = s2.regs rU then 1 else 0) = _
    rw [hpres2 rJ (by decide), hJ, hpres2 rU (by decide), hU]
    by_cases hju : j = u
    · subst hju; simp
    · have : j.val ≠ u.val := fun h => hju (Fin.ext h)
      simp [hju, this]
  -- Step 4: first bIfZero (checking j = u → i = v)
  have hstep4 : ∃ s4, ProgExec M Kreg
      (bIfZero rA rZero [] (bSeq (bEq rI rV rA rZero rB rC rD) (bIfZero rA rZero (bClear rMatSkip) [])))
      n { s3 with pc := 0 } s4 ∧
      s4.regs rMatSkip = (if j = u → i = v then 1 else 0) ∧
      (∀ r' : Fin Kreg, r'.val ≤ 13 → s4.regs r' = s.regs r') ∧
      (∀ r', s4.regs r' ≤ s4.maxReg r') ∧ (∀ r', s4.maxReg r' ≤ B) ∧ PureEq s3 s4 := by
    by_cases hju : j = u
    · have ha3_1 : s3.regs rA = 1 := by rw [ha3_eq, if_pos hju]
      obtain ⟨s3a, hex3a, ha3a, hoth3a, hle3a, hmax3a, hp3a⟩ :=
        ProgExec_bEq (n := n) (a := rI) (b := rV) (flag := rA) (rZ := rZero) (t1 := rB) (t2 := rC) (t3 := rD)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          { s3 with pc := 0 } rfl hex3.2.2.choose_spec.2.2.1
          (by change s3.regs rZero = 0; rw [hpres3 rZero (by decide), hrZ])
          (fun r' => hle3 r') hmax3 h1B
          (by change s3.regs rI ≤ B; rw [hpres3 rI (by decide), hI]; omega)
          (by change s3.regs rV ≤ B; rw [hpres3 rV (by decide), hV]; omega)
      have ha3a_eq : s3a.regs rA = if i = v then 1 else 0 := by
        rw [ha3a]; change (if s3.regs rI = s3.regs rV then 1 else 0) = _
        rw [hpres3 rI (by decide), hI, hpres3 rV (by decide), hV]
        by_cases hiv : i = v
        · subst hiv; simp
        · have : i.val ≠ v.val := fun h => hiv (Fin.ext h)
          simp [hiv, this]
      have hpres3a : ∀ r' : Fin Kreg, r'.val ≤ 13 → s3a.regs r' = s.regs r' := fun r' hr' => by
        rw [hoth3a r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide))
          (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres3 r' hr']
      have hms3a : s3a.regs rMatSkip = 1 := by
        rw [hoth3a rMatSkip (by decide) (by decide) (by decide) (by decide), hms3]
      by_cases hiv : i = v
      · have hex3b := ProgExec_bIfZero_pos rA rZero (bClear rMatSkip) []
          (s := { s3a with pc := 0 }) rfl hex3a.2.2.choose_spec.2.2.1
          (by change 0 < s3a.regs rA; rw [ha3a_eq, if_pos hiv]; omega) (hle3a rA)
          (ProgExec_empty M Kreg n { s3a with pc := 0 } rfl hex3a.2.2.choose_spec.2.2.1)
        have hex_else := ProgExec_bSeq hex3a hex3b
        have hex4 := ProgExec_bIfZero_pos rA rZero [] _
          (s := { s3 with pc := 0 }) rfl hex3.2.2.choose_spec.2.2.1
          (by change 0 < s3.regs rA; rw [ha3_1]; omega) (hle3 rA) hex_else
        refine ⟨_, hex4, by change s3a.regs rMatSkip = _; rw [hms3a, if_pos (fun _ => hiv)],
          hpres3a, hle3a, hmax3a, ⟨hp3a.1, hp3a.2, hp3a.3, hp3a.4, hp3a.5, hp3a.6, hp3a.7⟩⟩
      · obtain ⟨s3b, hex3b_c, hregs3b, hmax3b, hp3b⟩ :=
          ProgExec_bClear (n := n) rMatSkip (s3a.regs rMatSkip) { s3a with pc := 0 } rfl hex3a.2.2.choose_spec.2.2.1 rfl
        have hex3b := ProgExec_bIfZero_zero rA rZero (bClear rMatSkip) []
          (s := { s3a with pc := 0 }) rfl hex3a.2.2.choose_spec.2.2.1
          (by change s3a.regs rA = 0; rw [ha3a_eq, if_neg hiv]) hex3b_c
          (by change s3b.regs rZero = 0; rw [hregs3b, Function.update_of_ne (by decide), hpres3a rZero (by decide), hrZ])
        have hex_else := ProgExec_bSeq hex3a hex3b
        have hex4 := ProgExec_bIfZero_pos rA rZero [] _
          (s := { s3 with pc := 0 }) rfl hex3.2.2.choose_spec.2.2.1
          (by change 0 < s3.regs rA; rw [ha3_1]; omega) (hle3 rA) hex_else
        refine ⟨_, hex4,
          by change s3b.regs rMatSkip = _; rw [hregs3b, Function.update_self, if_neg (fun h => hiv (h hju))],
          fun r' hr' => by change s3b.regs r' = _; rw [hregs3b, Function.update_of_ne (by intro h; subst h; exact absurd hr' (by decide)), hpres3a r' hr'],
          fun r' => ProgExec_regs_le_maxReg hex3b_c (fun q => hle3a q) r',
          by intro r'; change s3b.maxReg r' ≤ B; rw [hmax3b]; exact hmax3a r',
          ⟨hp3b.1.trans hp3a.1, hp3b.2.trans hp3a.2, hp3b.3.trans hp3a.3, hp3b.4.trans hp3a.4, hp3b.5.trans hp3a.5, hp3b.6.trans hp3a.6, hp3b.7.trans hp3a.7⟩⟩
    · have ha3_0 : s3.regs rA = 0 := by rw [ha3_eq, if_neg hju]
      have hex4 := ProgExec_bIfZero_zero rA rZero [] (bSeq (bEq rI rV rA rZero rB rC rD) (bIfZero rA rZero (bClear rMatSkip) []))
        (s := { s3 with pc := 0 }) rfl hex3.2.2.choose_spec.2.2.1 ha3_0
        (ProgExec_empty M Kreg n { s3 with pc := 0 } rfl hex3.2.2.choose_spec.2.2.1)
        (by change s3.regs rZero = 0; rw [hpres3 rZero (by decide), hrZ])
      refine ⟨_, hex4, by change s3.regs rMatSkip = _; rw [hms3, if_pos (fun h => absurd h hju)],
        hpres3, hle3, hmax3, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨s4, hex4, hms4, hpres4, hle4, hmax4, hp4⟩ := hstep4
  -- Step 5: bEq rI rU rA rZero rB rC rD
  obtain ⟨s5, hex5, ha5, hoth5, hle5, hmax5, hp5⟩ :=
    ProgExec_bEq (n := n) (a := rI) (b := rU) (flag := rA) (rZ := rZero) (t1 := rB) (t2 := rC) (t3 := rD)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      { s4 with pc := 0 } rfl hex4.2.2.choose_spec.2.2.1
      (by change s4.regs rZero = 0; rw [hpres4 rZero (by decide), hrZ])
      (fun r' => hle4 r') hmax4 h1B
      (by change s4.regs rI ≤ B; rw [hpres4 rI (by decide), hI]; omega)
      (by change s4.regs rU ≤ B; rw [hpres4 rU (by decide), hU]; omega)
  have hpres5 : ∀ r' : Fin Kreg, r'.val ≤ 13 → s5.regs r' = s.regs r' := fun r' hr' => by
    rw [hoth5 r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide))
      (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres4 r' hr']
  have hms5 : s5.regs rMatSkip = if j = u → i = v then 1 else 0 := by
    rw [hoth5 rMatSkip (by decide) (by decide) (by decide) (by decide), hms4]
  have ha5_eq : s5.regs rA = if i = u then 1 else 0 := by
    rw [ha5]; change (if s4.regs rI = s4.regs rU then 1 else 0) = _
    rw [hpres4 rI (by decide), hI, hpres4 rU (by decide), hU]
    by_cases hiu : i = u
    · subst hiu; simp
    · have : i.val ≠ u.val := fun h => hiu (Fin.ext h)
      simp [hiu, this]
  -- Step 6: second bIfZero (checking i = u → j = v)
  have hstep6 : ∃ s6, ProgExec M Kreg
      (bIfZero rA rZero [] (bSeq (bEq rJ rV rA rZero rB rC rD) (bIfZero rA rZero (bClear rMatSkip) [])))
      n { s5 with pc := 0 } s6 ∧
      s6.regs rMatSkip = (if (j = u → i = v) ∧ (i = u → j = v) then 1 else 0) ∧
      (∀ r' : Fin Kreg, r'.val ≤ 13 → s6.regs r' = s.regs r') ∧
      (∀ r', s6.regs r' ≤ s6.maxReg r') ∧ (∀ r', s6.maxReg r' ≤ B) ∧ PureEq s5 s6 := by
    by_cases hiu : i = u
    · have ha5_1 : s5.regs rA = 1 := by rw [ha5_eq, if_pos hiu]
      obtain ⟨s5a, hex5a, ha5a, hoth5a, hle5a, hmax5a, hp5a⟩ :=
        ProgExec_bEq (n := n) (a := rJ) (b := rV) (flag := rA) (rZ := rZero) (t1 := rB) (t2 := rC) (t3 := rD)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          { s5 with pc := 0 } rfl hex5.2.2.choose_spec.2.2.1
          (by change s5.regs rZero = 0; rw [hpres5 rZero (by decide), hrZ])
          (fun r' => hle5 r') hmax5 h1B
          (by change s5.regs rJ ≤ B; rw [hpres5 rJ (by decide), hJ]; omega)
          (by change s5.regs rV ≤ B; rw [hpres5 rV (by decide), hV]; omega)
      have ha5a_eq : s5a.regs rA = if j = v then 1 else 0 := by
        rw [ha5a]; change (if s5.regs rJ = s5.regs rV then 1 else 0) = _
        rw [hpres5 rJ (by decide), hJ, hpres5 rV (by decide), hV]
        by_cases hjv : j = v
        · subst hjv; simp
        · have : j.val ≠ v.val := fun h => hjv (Fin.ext h)
          simp [hjv, this]
      have hpres5a : ∀ r' : Fin Kreg, r'.val ≤ 13 → s5a.regs r' = s.regs r' := fun r' hr' => by
        rw [hoth5a r' (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide))
          (by intro h; subst h; exact absurd hr' (by decide)) (by intro h; subst h; exact absurd hr' (by decide)), hpres5 r' hr']
      have hms5a : s5a.regs rMatSkip = if j = u → i = v then 1 else 0 := by
        rw [hoth5a rMatSkip (by decide) (by decide) (by decide) (by decide), hms5]
      by_cases hjv : j = v
      · have hex5b := ProgExec_bIfZero_pos rA rZero (bClear rMatSkip) []
          (s := { s5a with pc := 0 }) rfl hex5a.2.2.choose_spec.2.2.1
          (by change 0 < s5a.regs rA; rw [ha5a_eq, if_pos hjv]; omega) (hle5a rA)
          (ProgExec_empty M Kreg n { s5a with pc := 0 } rfl hex5a.2.2.choose_spec.2.2.1)
        have hex_else := ProgExec_bSeq hex5a hex5b
        have hex6 := ProgExec_bIfZero_pos rA rZero [] _
          (s := { s5 with pc := 0 }) rfl hex5.2.2.choose_spec.2.2.1
          (by change 0 < s5.regs rA; rw [ha5_1]; omega) (hle5 rA) hex_else
        refine ⟨_, hex6, ?_, hpres5a, hle5a, hmax5a, ⟨hp5a.1, hp5a.2, hp5a.3, hp5a.4, hp5a.5, hp5a.6, hp5a.7⟩⟩
        change s5a.regs rMatSkip = _
        rw [hms5a]; by_cases h1 : j = u → i = v <;> simp [h1, hjv]
      · obtain ⟨s5b, hex5b_c, hregs5b, hmax5b, hp5b⟩ :=
          ProgExec_bClear (n := n) rMatSkip (s5a.regs rMatSkip) { s5a with pc := 0 } rfl hex5a.2.2.choose_spec.2.2.1 rfl
        have hex5b := ProgExec_bIfZero_zero rA rZero (bClear rMatSkip) []
          (s := { s5a with pc := 0 }) rfl hex5a.2.2.choose_spec.2.2.1
          (by change s5a.regs rA = 0; rw [ha5a_eq, if_neg hjv]) hex5b_c
          (by change s5b.regs rZero = 0; rw [hregs5b, Function.update_of_ne (by decide), hpres5a rZero (by decide), hrZ])
        have hex_else := ProgExec_bSeq hex5a hex5b
        have hex6 := ProgExec_bIfZero_pos rA rZero [] _
          (s := { s5 with pc := 0 }) rfl hex5.2.2.choose_spec.2.2.1
          (by change 0 < s5.regs rA; rw [ha5_1]; omega) (hle5 rA) hex_else
        refine ⟨_, hex6,
          by change s5b.regs rMatSkip = _; rw [hregs5b, Function.update_self, if_neg (fun h => hjv (h.2 hiu))],
          fun r' hr' => by change s5b.regs r' = _; rw [hregs5b, Function.update_of_ne (by intro h; subst h; exact absurd hr' (by decide)), hpres5a r' hr'],
          fun r' => ProgExec_regs_le_maxReg hex5b_c (fun q => hle5a q) r',
          by intro r'; change s5b.maxReg r' ≤ B; rw [hmax5b]; exact hmax5a r',
          ⟨hp5b.1.trans hp5a.1, hp5b.2.trans hp5a.2, hp5b.3.trans hp5a.3, hp5b.4.trans hp5a.4, hp5b.5.trans hp5a.5, hp5b.6.trans hp5a.6, hp5b.7.trans hp5a.7⟩⟩
    · have ha5_0 : s5.regs rA = 0 := by rw [ha5_eq, if_neg hiu]
      have hex6 := ProgExec_bIfZero_zero rA rZero [] (bSeq (bEq rJ rV rA rZero rB rC rD) (bIfZero rA rZero (bClear rMatSkip) []))
        (s := { s5 with pc := 0 }) rfl hex5.2.2.choose_spec.2.2.1 ha5_0
        (ProgExec_empty M Kreg n { s5 with pc := 0 } rfl hex5.2.2.choose_spec.2.2.1)
        (by change s5.regs rZero = 0; rw [hpres5 rZero (by decide), hrZ])
      refine ⟨_, hex6, ?_, hpres5, hle5, hmax5, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      change s5.regs rMatSkip = _
      rw [hms5]; by_cases h1 : j = u → i = v <;> simp [h1, hiu]
  obtain ⟨s6, hex6, hms6, hpres6, hle6, hmax6, hp6⟩ := hstep6
  have hs6_out : s6.output = s.output := by
    rw [hp6.6, hp5.6, hp4.6, hp3.6]; change s1.output = s.output; exact hp1.6
  have hs6_in : s6.inputPos = s.inputPos := by
    rw [hp6.1, hp5.1, hp4.1, hp3.1]; change s1.inputPos = s.inputPos; exact hp1.1
  have hs6_mm : ∀ k, s6.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card := by
    intro k; rw [hp6.7, hp5.7, hp4.7, hp3.7]; change s1.mMaxPos k ≤ _; rw [hp1.7]; exact hmmax k
  -- Step 7: bIfZero rMatSkip rZero (bEmit false) bComputePosEntry
  by_cases hP : (j = u → i = v) ∧ (i = u → j = v)
  · have hms6_1 : s6.regs rMatSkip = 1 := by rw [hms6, if_pos hP]
    obtain ⟨s7, hex7_p, hout7, hpres7, hle7, hmax7, hmm7, hin7⟩ :=
      ProgExec_bComputePosEntry htHalt h3B hnB hn2B hinB W hWlenB hWB hout_W hwIdx hsR hxR i j
        hRB hR2B hnRB hEntryB { s6 with pc := 0 } rfl hex6.2.2.choose_spec.2.2.1
        (by change s6.regs rN = n; rw [hpres6 rN (by decide), hN])
        (by change s6.regs rZero = 0; rw [hpres6 rZero (by decide), hrZ])
        (by change s6.regs rR2 = R ^ 2; rw [hpres6 rR2 (by decide), hR2])
        (by change s6.regs rWidx = wIdx; rw [hpres6 rWidx (by decide), hWidx])
        (by change s6.regs rS = sVal; rw [hpres6 rS (by decide), hS])
        (by change s6.regs rX = xVal; rw [hpres6 rX (by decide), hX])
        (by change s6.regs rI = i.val; rw [hpres6 rI (by decide), hI])
        (by change s6.regs rJ = j.val; rw [hpres6 rJ (by decide), hJ])
        (fun r' => hle6 r') hmax6 hs6_mm
    have hex7 := ProgExec_bIfZero_pos rMatSkip rZero (bEmit false) bComputePosEntry
      (s := { s6 with pc := 0 }) rfl hex6.2.2.choose_spec.2.2.1
      (by change 0 < s6.regs rMatSkip; rw [hms6_1]; omega) (hle6 rMatSkip) hex7_p
    have hex_all := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3
      (ProgExec_bSeq hex4 (ProgExec_bSeq hex5 (ProgExec_bSeq hex6 hex7)))))
    refine ⟨_, hex_all, ?_, ?_, hle7, hmax7, hmm7, ?_⟩
    · change s7.output = _; rw [hout7, if_pos hP]; change s6.output ++ _ = _; rw [hs6_out]
    · intro r' hr'; change s7.regs r' = _; rw [hpres7 r' hr']; exact hpres6 r' hr'
    · change s7.inputPos = _; rw [hin7]; exact hs6_in
  · have hms6_0 : s6.regs rMatSkip = 0 := by rw [hms6, if_neg hP]
    have hex7_e := ProgExec_bEmit (n := n) false { s6 with pc := 0 } rfl hex6.2.2.choose_spec.2.2.1
    have hex7 := ProgExec_bIfZero_zero rMatSkip rZero (bEmit false) bComputePosEntry
      (s := { s6 with pc := 0 }) rfl hex6.2.2.choose_spec.2.2.1 hms6_0 hex7_e
      (by change s6.regs rZero = 0; rw [hpres6 rZero (by decide), hrZ])
    have hex_all := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3
      (ProgExec_bSeq hex4 (ProgExec_bSeq hex5 (ProgExec_bSeq hex6 hex7)))))
    refine ⟨_, hex_all, ?_, hpres6, hle6, hmax6, hs6_mm, hs6_in⟩
    change s6.output ++ [false] = _
    rw [hs6_out, if_neg hP]; rfl

private def bSetupR (d : ℕ) : List (Instr Kreg) :=
  bSeq (bCopy rN rA rB)
  (bSeq (bIncN rA 2)
  (bSeq (bPowConst rA d rB rC rD rE)
  (bSeq (bInc rB)
  (bSeq (bMul rA rB rC rD rE)
  (bSeq (bClear rD)
  (bSeq (bIncN rD 2)
  (bSeq (bMul rD rC rR rE rF)
  (bSeq (bCopy rR rA rB)
  (bSeq (bMul rR rA rR2 rB rC)
        (bMul rR2 rR rR3 rB rC))))))))))

private lemma ProgValid_bSetupR (d : ℕ) : ProgValid (bSetupR d) :=
  ProgValid_bSeq (ProgValid_bCopy _ _ _)
  (ProgValid_bSeq (ProgValid_bIncN _ _)
  (ProgValid_bSeq (ProgValid_bPowConst _ _ _ _ _ _)
  (ProgValid_bSeq (ProgValid_bInc _)
  (ProgValid_bSeq (ProgValid_bMul _ _ _ _ _)
  (ProgValid_bSeq (ProgValid_bClear _)
  (ProgValid_bSeq (ProgValid_bIncN _ _)
  (ProgValid_bSeq (ProgValid_bMul _ _ _ _ _)
  (ProgValid_bSeq (ProgValid_bCopy _ _ _)
  (ProgValid_bSeq (ProgValid_bMul _ _ _ _ _)
                  (ProgValid_bMul _ _ _ _ _))))))))))

private lemma ProgExec_bSetupR {M : Machine} {n d B : ℕ}
    (hR3B : (2 * (n + 2) * ((n + 2) ^ d + 1)) ^ 3 ≤ B)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B) :
    let R := 2 * (n + 2) * ((n + 2) ^ d + 1)
    ∃ s', ProgExec M Kreg (bSetupR d) n s s' ∧
      s'.regs rN = n ∧ s'.regs rZero = 0 ∧
      s'.regs rR = R ∧ s'.regs rR2 = R ^ 2 ∧ s'.regs rR3 = R ^ 3 ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧ PureEq s s' := by
  intro R
  have hpow_ge : 1 ≤ (n + 2) ^ d := Nat.one_le_pow d (n + 2) (by omega)
  have hR_ge2 : 2 ≤ R := by dsimp only [R]; nlinarith
  have hR_le_R2 : R ≤ R ^ 2 := by nlinarith
  have hR2_le_R3 : R ^ 2 ≤ R ^ 3 := by
    have : R ^ 3 = R ^ 2 * R := by ring
    rw [this]; nlinarith
  have hRB : R ≤ B := le_trans hR_le_R2 (le_trans hR2_le_R3 hR3B)
  have hR2B : R ^ 2 ≤ B := le_trans hR2_le_R3 hR3B
  have hpowd_le_R : (n + 2) ^ d + 1 ≤ R := by dsimp only [R]; nlinarith
  have hn2_le_R : n + 2 ≤ R := by dsimp only [R]; nlinarith
  have hmid_le_R : (n + 2) * ((n + 2) ^ d + 1) ≤ R := by dsimp only [R]; nlinarith
  -- Step 1: bCopy rN rA rB
  obtain ⟨s1, hex1, ha1, _, hoth1, hmax1, hp1⟩ :=
    ProgExec_bCopy (n := n) (src := rN) (dst := rA) (tmp := rB) (by decide) (by decide) (by decide)
      s hpc hnh hmax (by rw [hN]; omega)
  have hle1 := ProgExec_regs_le_maxReg hex1 hle
  have ha1_eq : s1.regs rA = n := by rw [ha1, hN]
  have hN1 : s1.regs rN = n := by rw [hoth1 rN (by decide) (by decide), hN]
  have hrZ1 : s1.regs rZero = 0 := by rw [hoth1 rZero (by decide) (by decide), hrZ]
  -- Step 2: bIncN rA 2
  obtain ⟨s2, hex2, hregs2, hmax2, hp2⟩ :=
    ProgExec_bIncN (n := n) rA 2 { s1 with pc := 0 } rfl hex1.2.2.choose_spec.2.2.1 hmax1
      (by change s1.regs rA + 2 ≤ B; rw [ha1_eq]; omega)
  have hle2 : ∀ r', s2.regs r' ≤ s2.maxReg r' := ProgExec_regs_le_maxReg hex2 (fun r' => hle1 r')
  have ha2_eq : s2.regs rA = n + 2 := by rw [hregs2, Function.update_self]; change s1.regs rA + 2 = _; rw [ha1_eq]
  have hN2 : s2.regs rN = n := by rw [hregs2, Function.update_of_ne (by decide)]; exact hN1
  have hrZ2 : s2.regs rZero = 0 := by rw [hregs2, Function.update_of_ne (by decide)]; exact hrZ1
  -- Step 3: bPowConst rA d rB rC rD rE
  obtain ⟨s3, hex3, hb3, hoth3, hmax3, hp3⟩ :=
    ProgExec_bPowConst (n := n) (base := rA) (dst := rB) (t1 := rC) (t2 := rD) (t3 := rE)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) d { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1 hmax2
      (by change s2.regs rA ≤ B; rw [ha2_eq]; omega)
      (by intro k hk; change s2.regs rA ^ k ≤ B; rw [ha2_eq]
          exact le_trans (Nat.pow_le_pow_right (by omega) hk) (by omega))
  have hle3 : ∀ r', s3.regs r' ≤ s3.maxReg r' := ProgExec_regs_le_maxReg hex3 (fun r' => hle2 r')
  have ha3_eq : s3.regs rA = n + 2 := by rw [hoth3 rA (by decide) (by decide) (by decide) (by decide), ha2_eq]
  have hb3_eq : s3.regs rB = (n + 2) ^ d := by rw [hb3]; change s2.regs rA ^ d = _; rw [ha2_eq]
  have hN3 : s3.regs rN = n := by rw [hoth3 rN (by decide) (by decide) (by decide) (by decide), hN2]
  have hrZ3 : s3.regs rZero = 0 := by rw [hoth3 rZero (by decide) (by decide) (by decide) (by decide), hrZ2]
  -- Step 4: bInc rB
  have hex4 := ProgExec_bInc (n := n) rB { s3 with pc := 0 } rfl hex3.2.2.choose_spec.2.2.1
  let s4 : RegState M Kreg :=
    { s3 with
      pc := 1
      regs := Function.update s3.regs rB (s3.regs rB + 1)
      maxReg := Function.update s3.maxReg rB (max (s3.maxReg rB) (s3.regs rB + 1)) }
  have hle4 : ∀ r', s4.regs r' ≤ s4.maxReg r' := ProgExec_regs_le_maxReg hex4 (fun r' => hle3 r')
  have hmax4 : ∀ r', s4.maxReg r' ≤ B := maxReg_update_le hmax3 (by rw [hb3_eq]; omega)
  have ha4_eq : s4.regs rA = n + 2 := by dsimp only [s4]; rw [Function.update_of_ne (by decide), ha3_eq]
  have hb4_eq : s4.regs rB = (n + 2) ^ d + 1 := by simp [s4, hb3_eq]
  have hN4 : s4.regs rN = n := by dsimp only [s4]; rw [Function.update_of_ne (by decide), hN3]
  have hrZ4 : s4.regs rZero = 0 := by dsimp only [s4]; rw [Function.update_of_ne (by decide), hrZ3]
  -- Step 5: bMul rA rB rC rD rE
  obtain ⟨s5, hex5, hc5, hoth5, hmax5, hp5⟩ :=
    ProgExec_bMul (n := n) (a := rA) (b := rB) (dst := rC) (t1 := rD) (t2 := rE)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) { s4 with pc := 0 } rfl hex4.2.2.choose_spec.2.2.1 hmax4
      (by change s4.regs rA ≤ B; rw [ha4_eq]; omega)
      (by change s4.regs rB ≤ B; rw [hb4_eq]; omega)
      (by change s4.regs rA * s4.regs rB ≤ B; rw [ha4_eq, hb4_eq]; omega)
  have hle5 : ∀ r', s5.regs r' ≤ s5.maxReg r' := ProgExec_regs_le_maxReg hex5 (fun r' => hle4 r')
  have hc5_eq : s5.regs rC = (n + 2) * ((n + 2) ^ d + 1) := by
    rw [hc5]; change s4.regs rA * s4.regs rB = _; rw [ha4_eq, hb4_eq]
  have hN5 : s5.regs rN = n := by rw [hoth5 rN (by decide) (by decide) (by decide), hN4]
  have hrZ5 : s5.regs rZero = 0 := by rw [hoth5 rZero (by decide) (by decide) (by decide), hrZ4]
  -- Step 6: bClear rD
  obtain ⟨s6, hex6, hregs6, hmax6, hp6⟩ := ProgExec_bClear (n := n) rD (s5.regs rD) { s5 with pc := 0 } rfl hex5.2.2.choose_spec.2.2.1 rfl
  have hle6 : ∀ r', s6.regs r' ≤ s6.maxReg r' := ProgExec_regs_le_maxReg hex6 (fun r' => hle5 r')
  have hmax6B : ∀ r', s6.maxReg r' ≤ B := by rw [hmax6]; exact hmax5
  -- Step 7: bIncN rD 2
  obtain ⟨s7, hex7, hregs7, hmax7, hp7⟩ :=
    ProgExec_bIncN (n := n) rD 2 { s6 with pc := 0 } rfl hex6.2.2.choose_spec.2.2.1 hmax6B
      (by change s6.regs rD + 2 ≤ B; rw [hregs6, Function.update_self]; omega)
  have hle7 : ∀ r', s7.regs r' ≤ s7.maxReg r' := ProgExec_regs_le_maxReg hex7 (fun r' => hle6 r')
  have hd7_eq : s7.regs rD = 2 := by rw [hregs7, Function.update_self]; change s6.regs rD + 2 = 2; rw [hregs6, Function.update_self]
  have hc7_eq : s7.regs rC = (n + 2) * ((n + 2) ^ d + 1) := by
    rw [hregs7, Function.update_of_ne (by decide)]; change s6.regs rC = _; rw [hregs6, Function.update_of_ne (by decide), hc5_eq]
  have hN7 : s7.regs rN = n := by
    rw [hregs7, Function.update_of_ne (by decide)]; change s6.regs rN = _; rw [hregs6, Function.update_of_ne (by decide), hN5]
  have hrZ7 : s7.regs rZero = 0 := by
    rw [hregs7, Function.update_of_ne (by decide)]; change s6.regs rZero = _; rw [hregs6, Function.update_of_ne (by decide), hrZ5]
  -- Step 8: bMul rD rC rR rE rF
  obtain ⟨s8, hex8, hr8, hoth8, hmax8, hp8⟩ :=
    ProgExec_bMul (n := n) (a := rD) (b := rC) (dst := rR) (t1 := rE) (t2 := rF)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) { s7 with pc := 0 } rfl hex7.2.2.choose_spec.2.2.1 hmax7
      (by change s7.regs rD ≤ B; rw [hd7_eq]; omega)
      (by change s7.regs rC ≤ B; rw [hc7_eq]; omega)
      (by change s7.regs rD * s7.regs rC ≤ B; rw [hd7_eq, hc7_eq]; dsimp only [R] at hRB; linarith)
  have hle8 : ∀ r', s8.regs r' ≤ s8.maxReg r' := ProgExec_regs_le_maxReg hex8 (fun r' => hle7 r')
  have hr8_eq : s8.regs rR = R := by
    rw [hr8]; change s7.regs rD * s7.regs rC = _; rw [hd7_eq, hc7_eq]; dsimp only [R]; ring
  have hN8 : s8.regs rN = n := by rw [hoth8 rN (by decide) (by decide) (by decide), hN7]
  have hrZ8 : s8.regs rZero = 0 := by rw [hoth8 rZero (by decide) (by decide) (by decide), hrZ7]
  -- Step 9: bCopy rR rA rB
  obtain ⟨s9, hex9, ha9, _, hoth9, hmax9, hp9⟩ :=
    ProgExec_bCopy (n := n) (src := rR) (dst := rA) (tmp := rB) (by decide) (by decide) (by decide)
      { s8 with pc := 0 } rfl hex8.2.2.choose_spec.2.2.1 hmax8 (by change s8.regs rR ≤ B; rw [hr8_eq]; exact hRB)
  have hle9 : ∀ r', s9.regs r' ≤ s9.maxReg r' := ProgExec_regs_le_maxReg hex9 (fun r' => hle8 r')
  have ha9_eq : s9.regs rA = R := by rw [ha9]; exact hr8_eq
  have hr9_eq : s9.regs rR = R := by rw [hoth9 rR (by decide) (by decide), hr8_eq]
  have hN9 : s9.regs rN = n := by rw [hoth9 rN (by decide) (by decide), hN8]
  have hrZ9 : s9.regs rZero = 0 := by rw [hoth9 rZero (by decide) (by decide), hrZ8]
  -- Step 10: bMul rR rA rR2 rB rC
  obtain ⟨s10, hex10, hr2_10, hoth10, hmax10, hp10⟩ :=
    ProgExec_bMul (n := n) (a := rR) (b := rA) (dst := rR2) (t1 := rB) (t2 := rC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) { s9 with pc := 0 } rfl hex9.2.2.choose_spec.2.2.1 hmax9
      (by change s9.regs rR ≤ B; rw [hr9_eq]; exact hRB)
      (by change s9.regs rA ≤ B; rw [ha9_eq]; exact hRB)
      (by change s9.regs rR * s9.regs rA ≤ B; rw [hr9_eq, ha9_eq, ← sq]; exact hR2B)
  have hle10 : ∀ r', s10.regs r' ≤ s10.maxReg r' := ProgExec_regs_le_maxReg hex10 (fun r' => hle9 r')
  have hr2_10_eq : s10.regs rR2 = R ^ 2 := by rw [hr2_10]; change s9.regs rR * s9.regs rA = _; rw [hr9_eq, ha9_eq]; ring
  have hr10_eq : s10.regs rR = R := by rw [hoth10 rR (by decide) (by decide) (by decide), hr9_eq]
  have hN10 : s10.regs rN = n := by rw [hoth10 rN (by decide) (by decide) (by decide), hN9]
  have hrZ10 : s10.regs rZero = 0 := by rw [hoth10 rZero (by decide) (by decide) (by decide), hrZ9]
  -- Step 11: bMul rR2 rR rR3 rB rC
  obtain ⟨s11, hex11, hr3_11, hoth11, hmax11, hp11⟩ :=
    ProgExec_bMul (n := n) (a := rR2) (b := rR) (dst := rR3) (t1 := rB) (t2 := rC)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) { s10 with pc := 0 } rfl hex10.2.2.choose_spec.2.2.1 hmax10
      (by change s10.regs rR2 ≤ B; rw [hr2_10_eq]; exact hR2B)
      (by change s10.regs rR ≤ B; rw [hr10_eq]; exact hRB)
      (by change s10.regs rR2 * s10.regs rR ≤ B; rw [hr2_10_eq, hr10_eq]; rw [show R ^ 2 * R = R ^ 3 by ring]; exact hR3B)
  have hle11 : ∀ r', s11.regs r' ≤ s11.maxReg r' := ProgExec_regs_le_maxReg hex11 (fun r' => hle10 r')
  have hex_all : ProgExec M Kreg (bSetupR d) n s { s11 with pc := (bSetupR d).length } := by
    have h := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3 (ProgExec_bSeq hex4
      (ProgExec_bSeq hex5 (ProgExec_bSeq hex6 (ProgExec_bSeq hex7 (ProgExec_bSeq hex8
      (ProgExec_bSeq hex9 (ProgExec_bSeq hex10 hex11)))))))))
    refine h.cast_end ?_
    cases s11; simp [bSetupR, bSeq_length, Nat.add_assoc]
  refine ⟨{ s11 with pc := (bSetupR d).length }, hex_all,
    by change s11.regs rN = n; rw [hoth11 rN (by decide) (by decide) (by decide), hN10],
    by change s11.regs rZero = 0; rw [hoth11 rZero (by decide) (by decide) (by decide), hrZ10],
    by change s11.regs rR = R; rw [hoth11 rR (by decide) (by decide) (by decide), hr10_eq],
    by change s11.regs rR2 = R ^ 2; rw [hoth11 rR2 (by decide) (by decide) (by decide), hr2_10_eq],
    by change s11.regs rR3 = R ^ 3; rw [hr3_11]; change s10.regs rR2 * s10.regs rR = _; rw [hr2_10_eq, hr10_eq]; ring,
    fun r' => hle11 r', hmax11, ?_⟩
  have h34 : PureEq { s3 with pc := 0 } s4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h14 : PureEq s s4 := PureEq.step (PureEq.step (PureEq.step hp1 hp2) hp3) h34
  have h11 : PureEq s s11 :=
    PureEq.step (PureEq.step (PureEq.step (PureEq.step (PureEq.step (PureEq.step (PureEq.step h14 hp5) hp6) hp7) hp8) hp9) hp10) hp11
  exact ⟨h11.1, h11.2, h11.3, h11.4, h11.5, h11.6, h11.7⟩


private lemma regStep_halt {M : Machine} {K n : ℕ} {prog : List (Instr K)} {s : RegState M K}
    (hnh : s.halted = false) (hget : prog[s.pc]? = some .halt) :
    regStep M K prog n s = { s with halted := true } := by
  simp [regStep, hnh, hget]

/-! ### Part C3b: Nested Loop Stream Generator, Main Program, and Space Bound -/

private lemma flatMap_range_eq_finRange {α : Type*} (n : ℕ) (f : Fin n → List α) (g : ℕ → List α)
    (h : ∀ i : Fin n, g i.val = f i) :
    (List.range n).flatMap g = (List.finRange n).flatMap f := by
  have hr : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hr, List.flatMap_map]
  exact List.flatMap_congr (fun i _ => h i)

private lemma flatMap_range_length_eq {α β : Type*} (l : List α) (f : α → List β) (g : ℕ → List β)
    (h : ∀ (k : ℕ) (hk : k < l.length), g k = f (l[k]'hk)) :
    (List.range l.length).flatMap g = l.flatMap f := by
  have hl : l = (List.finRange l.length).map (fun i => l[i.val]'i.isLt) := by
    apply List.ext_getElem <;> simp
  conv_rhs => rw [hl]
  rw [List.flatMap_map]
  exact flatMap_range_eq_finRange l.length _ g (fun i => h i.val i.isLt)

private lemma ProgExec_bForLoop_stream {M : Machine} {n B Vcard : ℕ}
    {idx lim : Fin Kreg} (hlim_lt : lim.val < idx.val) (hidx_le : idx.val ≤ 13)
    (hlim_pos : 0 < lim.val)
    (body : List (Instr Kreg)) (L : ℕ) (f : ℕ → List Bool)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hlim : s.regs lim = L) (hrZ : s.regs rZero = 0)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ k, s.mMaxPos k ≤ Vcard)
    (h1B : 1 ≤ B) (hLB : L ≤ B)
    (hbody : ∀ k < L, ∀ u : RegState M Kreg,
      u.pc = 0 → u.halted = false →
      u.regs idx = k → u.regs lim = L → u.regs rZero = 0 →
      (∀ r' : Fin Kreg, r'.val < idx.val → u.regs r' = s.regs r') →
      (∀ r', u.regs r' ≤ u.maxReg r') → (∀ r', u.maxReg r' ≤ B) →
      (∀ m, u.mMaxPos m ≤ Vcard) → u.inputPos = s.inputPos →
      ∃ u', ProgExec M Kreg body n u u' ∧
        u'.output = u.output ++ f k ∧
        (∀ r' : Fin Kreg, r'.val ≤ idx.val → u'.regs r' = u.regs r') ∧
        (∀ r', u'.regs r' ≤ u'.maxReg r') ∧ (∀ r', u'.maxReg r' ≤ B) ∧
        (∀ m, u'.mMaxPos m ≤ Vcard) ∧ u'.inputPos = u.inputPos) :
    ∃ s', ProgExec M Kreg (bForLoop idx lim rA rZero rB rC rD body) n s s' ∧
      s'.output = s.output ++ (List.range L).flatMap f ∧
      (∀ r' : Fin Kreg, r'.val < idx.val → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ m, s'.mMaxPos m ≤ Vcard) ∧ s'.inputPos = s.inputPos := by
  let Inv : ℕ → RegState M Kreg → Prop := fun k u =>
    u.output = s.output ++ (List.range k).flatMap f ∧
    (∀ r' : Fin Kreg, r'.val < idx.val → u.regs r' = s.regs r') ∧
    (∀ m, u.mMaxPos m ≤ Vcard) ∧ u.inputPos = s.inputPos
  have hrZ_val : rZero.val = 0 := rfl
  have hrA_val : rA.val = 14 := rfl
  have hrB_val : rB.val = 15 := rfl
  have hrC_val : rC.val = 16 := rfl
  have hrD_val : rD.val = 17 := rfl
  have hne_idx : ∀ r' : Fin Kreg, 14 ≤ r'.val → idx ≠ r' := fun r' hr' h => by subst h; omega
  have hne_lim : ∀ r' : Fin Kreg, 14 ≤ r'.val → lim ≠ r' := fun r' hr' h => by subst h; omega
  have hil : idx ≠ lim := fun h => by subst h; omega
  have hirZ : idx ≠ rZero := fun h => by subst h; omega
  have hlrZ : lim ≠ rZero := fun h => by subst h; omega
  obtain ⟨s', hex, _, _, _, hle', hmax', hInv'⟩ :=
    ProgExec_bForLoop (n := n) (B := B) (idx := idx) (lim := lim)
      (flag := rA) (rZ := rZero) (t1 := rB) (t2 := rC) (t3 := rD)
      hil (hne_idx rA (by decide)) hirZ (hne_idx rB (by decide)) (hne_idx rC (by decide)) (hne_idx rD (by decide))
      (hne_lim rA (by decide)) hlrZ (hne_lim rB (by decide)) (hne_lim rC (by decide)) (hne_lim rD (by decide))
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      body L Inv
      (by
        intro k u v hIu hregs hout hin _ _ _ _ hmm _ _
        refine ⟨hout.trans hIu.1, ?_, by intro m; rw [hmm]; exact hIu.2.2.1 m, hin.trans hIu.2.2.2⟩
        intro r' hr'
        rw [hregs r' (by intro h; subst h; omega) (by intro h; subst h; omega)
          (by intro h; subst h; omega) (by intro h; subst h; omega), hIu.2.1 r' hr'])
      (by
        intro k hk u hupc hunh huidx hulim hurZ hule humax hIu
        obtain ⟨u', hexu, houtu, hpresu, hleu', hmaxu', hmmu', hinu'⟩ :=
          hbody k hk u hupc hunh huidx hulim hurZ hIu.2.1 hule humax hIu.2.2.1 hIu.2.2.2
        refine ⟨u', hexu,
          by rw [hpresu idx (le_refl _), huidx],
          by rw [hpresu lim (le_of_lt hlim_lt), hulim],
          by rw [hpresu rZero (by omega), hurZ],
          hleu', hmaxu', ?_, ?_, hmmu', hinu'.trans hIu.2.2.2⟩
        · change u'.output = _
          rw [houtu, hIu.1, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
        · intro r' hr'
          change Function.update u'.regs idx (k + 1) r' = s.regs r'
          rw [Function.update_of_ne (by intro h; subst h; omega), hpresu r' (le_of_lt hr'), hIu.2.1 r' hr'])
      s hpc hnh hlim hrZ hle hmax h1B hLB
      (by
        refine ⟨by simp, ?_, hmmax, rfl⟩
        intro r' hr'
        change Function.update s.regs idx 0 r' = s.regs r'
        rw [Function.update_of_ne (by intro h; subst h; omega)])
  exact ⟨s', hex, hInv'.1, hInv'.2.1, hle', hmax', hInv'.2.2.1, hInv'.2.2.2⟩

private def bLoopJ : List (Instr Kreg) := bForLoop rJ rN rA rZero rB rC rD bComputeEntry
private def bLoopI : List (Instr Kreg) := bForLoop rI rN rA rZero rB rC rD bLoopJ
private def bBodyV : List (Instr Kreg) := bSeq (bEmit true) (bSeq (bEmitCodeNat rK rB) bLoopI)
private def bLoopV : List (Instr Kreg) := bForLoop rV rN rA rZero rB rC rD bBodyV
private def bLoopU : List (Instr Kreg) := bForLoop rU rN rA rZero rB rC rD bLoopV
private def bBodyK : List (Instr Kreg) := bSeq (bEmit false) bLoopU
private def bLoopK : List (Instr Kreg) := bForLoop rK rR3 rA rZero rB rC rD bBodyK
private def bLoopX : List (Instr Kreg) := bForLoop rX rR rA rZero rB rC rD bLoopK
private def bLoopS : List (Instr Kreg) := bForLoop rS rR rA rZero rB rC rD bLoopX
private def bLoopW : List (Instr Kreg) := bForLoop rWidx rWlen rA rZero rB rC rD bLoopS

private def mainBody (d : ℕ) : List (Instr Kreg) :=
  bSeq (bReadInput rN) (bSeq (bSetupR d) (bSeq bCountMatrices bLoopW))

private def mainProg (d : ℕ) : List (Instr Kreg) := mainBody d ++ [.halt]

private lemma ProgValid_mainBody (d : ℕ) : ProgValid (mainBody d) :=
  ProgValid_bSeq (ProgValid_bReadInput _)
  (ProgValid_bSeq (ProgValid_bSetupR d)
  (ProgValid_bSeq ProgValid_bCountMatrices
    (ProgValid_bForLoop _ _ _ _ _ _ _
    (ProgValid_bForLoop _ _ _ _ _ _ _
    (ProgValid_bForLoop _ _ _ _ _ _ _
    (ProgValid_bForLoop _ _ _ _ _ _ _
      (ProgValid_bSeq (ProgValid_bEmit _)
      (ProgValid_bForLoop _ _ _ _ _ _ _
      (ProgValid_bForLoop _ _ _ _ _ _ _
        (ProgValid_bSeq (ProgValid_bEmit _)
        (ProgValid_bSeq (ProgValid_bEmitCodeNat _ _)
        (ProgValid_bForLoop _ _ _ _ _ _ _
        (ProgValid_bForLoop _ _ _ _ _ _ _ ProgValid_bComputeEntry)))))))))))))

private lemma ProgValid_mainProg (d : ℕ) : ProgValid (mainProg d) := by
  intro ins hins
  rw [mainProg, List.mem_append] at hins
  rcases hins with h | h
  · have hv := ProgValid_mainBody d ins h
    cases ins <;> simp only [mainProg, List.length_append, List.length_singleton] at hv ⊢ <;> first | trivial | omega | exact ⟨by omega, by omega⟩ | exact ⟨by omega, fun o m => by have := hv.2 o m; omega⟩
  · simp at h; subst h; trivial

private lemma ProgExec_bLoopJ {M : Machine} {n tHalt B R : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    (W : List (Fin n → Fin n → ℕ)) (hWlenB : W.length ≤ B) (hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    {wIdx sVal xVal : ℕ} (hwIdx : wIdx < W.length)
    (hsR : sVal < R) (hxR : xVal < R) (u v i : Fin n)
    (hRB : R ≤ B) (hR2B : R ^ 2 ≤ B) (hnRB : 2 * n * R ≤ B)
    (hEntryB : ∀ j : Fin n, R ^ 2 * (W[wIdx]'hwIdx) i j + R + 1 ≤ B)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hR2 : s.regs rR2 = R ^ 2) (hWidx : s.regs rWidx = wIdx)
    (hS : s.regs rS = sVal) (hX : s.regs rX = xVal)
    (hU : s.regs rU = u.val) (hV : s.regs rV = v.val) (hI : s.regs rI = i.val)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ k, s.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ s', ProgExec M Kreg bLoopJ n s s' ∧
      s'.output = s.output ++ (List.finRange n).flatMap (fun j =>
        codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
          R ^ 2 * (W[wIdx]'hwIdx) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0)) ∧
      (∀ r' : Fin Kreg, r'.val < rJ.val → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ k, s'.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.inputPos = s.inputPos := by
  let f : ℕ → List Bool := fun jv =>
    if hj : jv < n then
      let j : Fin n := ⟨jv, hj⟩
      codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
        R ^ 2 * (W[wIdx]'hwIdx) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0)
    else []
  obtain ⟨s', hex, hout, hpres, hle', hmax', hmm', hin'⟩ :=
    ProgExec_bForLoop_stream (idx := rJ) (lim := rN) (by decide) (by decide) (by decide)
      bComputeEntry n f s hpc hnh hN hrZ hle hmax hmmax (by omega) hnB
      (by
        intro jv hjv u0 hupc hunh huj huN hurZ hupres hule humax humm huin
        let j : Fin n := ⟨jv, hjv⟩
        obtain ⟨u', hexu, houtu, hpresu, hleu', hmaxu', hmmu', hinu'⟩ :=
          ProgExec_bComputeEntry htHalt h3B hnB hn2B hinB W hWlenB hWB hout_W hwIdx hsR hxR u v i j
            hRB hR2B hnRB (hEntryB j) u0 hupc hunh huN hurZ
            (by rw [hupres rR2 (by decide), hR2]) (by rw [hupres rWidx (by decide), hWidx])
            (by rw [hupres rS (by decide), hS]) (by rw [hupres rX (by decide), hX])
            (by rw [hupres rU (by decide), hU]) (by rw [hupres rV (by decide), hV])
            (by rw [hupres rI (by decide), hI]) huj hule humax humm
        exact ⟨u', hexu, by rw [houtu]; simp [f, hjv, j], hpresu, hleu', hmaxu', hmmu', hinu'⟩)
  refine ⟨s', hex, ?_, hpres, hle', hmax', hmm', hin'⟩
  exact hout.trans (congrArg (s.output ++ ·) (flatMap_range_eq_finRange n _ f (fun j => by dsimp only [f]; rw [dif_pos j.isLt])))

private lemma ProgExec_bLoopI {M : Machine} {n tHalt B R : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    (W : List (Fin n → Fin n → ℕ)) (hWlenB : W.length ≤ B) (hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    {wIdx sVal xVal : ℕ} (hwIdx : wIdx < W.length)
    (hsR : sVal < R) (hxR : xVal < R) (u v : Fin n)
    (hRB : R ≤ B) (hR2B : R ^ 2 ≤ B) (hnRB : 2 * n * R ≤ B)
    (hEntryB : ∀ i j : Fin n, R ^ 2 * (W[wIdx]'hwIdx) i j + R + 1 ≤ B)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hR2 : s.regs rR2 = R ^ 2) (hWidx : s.regs rWidx = wIdx)
    (hS : s.regs rS = sVal) (hX : s.regs rX = xVal)
    (hU : s.regs rU = u.val) (hV : s.regs rV = v.val)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ k, s.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ s', ProgExec M Kreg bLoopI n s s' ∧
      s'.output = s.output ++ (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
        codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
          R ^ 2 * (W[wIdx]'hwIdx) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0))) ∧
      (∀ r' : Fin Kreg, r'.val < rI.val → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ k, s'.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.inputPos = s.inputPos := by
  let f : ℕ → List Bool := fun iv =>
    if hi : iv < n then
      let i : Fin n := ⟨iv, hi⟩
      (List.finRange n).flatMap (fun j =>
        codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
          R ^ 2 * (W[wIdx]'hwIdx) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0))
    else []
  obtain ⟨s', hex, hout, hpres, hle', hmax', hmm', hin'⟩ :=
    ProgExec_bForLoop_stream (idx := rI) (lim := rN) (by decide) (by decide) (by decide)
      bLoopJ n f s hpc hnh hN hrZ hle hmax hmmax (by omega) hnB
      (by
        intro iv hiv u0 hupc hunh hui huN hurZ hupres hule humax humm huin
        let i : Fin n := ⟨iv, hiv⟩
        obtain ⟨u', hexu, houtu, hpresu, hleu', hmaxu', hmmu', hinu'⟩ :=
          ProgExec_bLoopJ htHalt h3B hnB hn2B hinB W hWlenB hWB hout_W hwIdx hsR hxR u v i
            hRB hR2B hnRB (hEntryB i) u0 hupc hunh huN hurZ
            (by rw [hupres rR2 (by decide), hR2]) (by rw [hupres rWidx (by decide), hWidx])
            (by rw [hupres rS (by decide), hS]) (by rw [hupres rX (by decide), hX])
            (by rw [hupres rU (by decide), hU]) (by rw [hupres rV (by decide), hV]) hui hule humax humm
        exact ⟨u', hexu, by rw [houtu]; simp [f, hiv, i],
          fun r' hr' => hpresu r' (by change r'.val < 13; change r'.val ≤ 12 at hr'; omega),
          hleu', hmaxu', hmmu', hinu'⟩)
  refine ⟨s', hex, ?_, hpres, hle', hmax', hmm', hin'⟩
  exact hout.trans (congrArg (s.output ++ ·) (flatMap_range_eq_finRange n _ f (fun i => by dsimp only [f]; rw [dif_pos i.isLt])))

private lemma ProgExec_bLoopV {M : Machine} {n tHalt B R : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    (W : List (Fin n → Fin n → ℕ)) (hWlenB : W.length ≤ B) (hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    {wIdx sVal xVal kVal : ℕ} (hwIdx : wIdx < W.length)
    (hsR : sVal < R) (hxR : xVal < R) (hkB : kVal ≤ B) (u : Fin n)
    (hRB : R ≤ B) (hR2B : R ^ 2 ≤ B) (hnRB : 2 * n * R ≤ B)
    (hEntryB : ∀ i j : Fin n, R ^ 2 * (W[wIdx]'hwIdx) i j + R + 1 ≤ B)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hR2 : s.regs rR2 = R ^ 2) (hWidx : s.regs rWidx = wIdx)
    (hS : s.regs rS = sVal) (hX : s.regs rX = xVal) (hK : s.regs rK = kVal)
    (hU : s.regs rU = u.val)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ k, s.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ s', ProgExec M Kreg bLoopV n s s' ∧
      s'.output = s.output ++ (List.finRange n).flatMap (fun v =>
        true :: (codeNat kVal ++ (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
          codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
            R ^ 2 * (W[wIdx]'hwIdx) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0))))) ∧
      (∀ r' : Fin Kreg, r'.val < rV.val → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ k, s'.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.inputPos = s.inputPos := by
  let f : ℕ → List Bool := fun vv =>
    if hv : vv < n then
      let v : Fin n := ⟨vv, hv⟩
      true :: (codeNat kVal ++ (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
        codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
          R ^ 2 * (W[wIdx]'hwIdx) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0))))
    else []
  obtain ⟨s', hex, hout, hpres, hle', hmax', hmm', hin'⟩ :=
    ProgExec_bForLoop_stream (idx := rV) (lim := rN) (by decide) (by decide) (by decide)
      bBodyV n f s hpc hnh hN hrZ hle hmax hmmax (by omega) hnB
      (by
        intro vv hvv u0 hupc hunh huv huN hurZ hupres hule humax humm huin
        let v : Fin n := ⟨vv, hvv⟩
        have hex1 := ProgExec_bEmit (n := n) true u0 hupc hunh
        let u1 : RegState M Kreg := { u0 with pc := 1, output := u0.output ++ [true] }
        obtain ⟨u2, hex2, _, hoth2, hmax2, hout2, hin2, _, _, _, _, hmm2⟩ :=
          ProgExec_bEmitCodeNat (n := n) (r := rK) (t1 := rB) (by decide)
            { u1 with pc := 0 } rfl hunh humax (by change u0.regs rK ≤ B; rw [hupres rK (by decide), hK]; exact hkB)
        have hle2 : ∀ r', u2.regs r' ≤ u2.maxReg r' := ProgExec_regs_le_maxReg hex2 (fun r' => hule r')
        have hpres2 : ∀ r' : Fin Kreg, r'.val ≤ rV.val → u2.regs r' = u0.regs r' := fun r' hr' =>
          hoth2 r' (by intro h; subst h; exact absurd hr' (by decide))
        obtain ⟨u3, hex3, hout3, hpres3, hle3, hmax3, hmm3, hin3⟩ :=
          ProgExec_bLoopI htHalt h3B hnB hn2B hinB W hWlenB hWB hout_W hwIdx hsR hxR u v
            hRB hR2B hnRB hEntryB { u2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1
            (by change u2.regs rN = n; rw [hpres2 rN (by decide), huN])
            (by change u2.regs rZero = 0; rw [hpres2 rZero (by decide), hurZ])
            (by change u2.regs rR2 = R ^ 2; rw [hpres2 rR2 (by decide), hupres rR2 (by decide), hR2])
            (by change u2.regs rWidx = wIdx; rw [hpres2 rWidx (by decide), hupres rWidx (by decide), hWidx])
            (by change u2.regs rS = sVal; rw [hpres2 rS (by decide), hupres rS (by decide), hS])
            (by change u2.regs rX = xVal; rw [hpres2 rX (by decide), hupres rX (by decide), hX])
            (by change u2.regs rU = u.val; rw [hpres2 rU (by decide), hupres rU (by decide), hU])
            (by change u2.regs rV = v.val; rw [hpres2 rV (by decide), huv])
            (fun r' => hle2 r') hmax2 (by intro m; change u2.mMaxPos m ≤ _; rw [hmm2]; exact humm m)
        refine ⟨_, ProgExec_bSeq hex1 (ProgExec_bSeq hex2 hex3), ?_, ?_, hle3, hmax3, hmm3, ?_⟩
        · change u3.output = _
          rw [hout3]; change u2.output ++ _ = _
          rw [hout2]; change (u0.output ++ [true]) ++ codeNat (u0.regs rK) ++ _ = _
          rw [hupres rK (by decide), hK]; simp [f, hvv, v, List.append_assoc]
        · intro r' hr'
          change u3.regs r' = u0.regs r'
          rw [hpres3 r' (by change r'.val < 12; change r'.val ≤ 11 at hr'; omega)]; exact hpres2 r' hr'
        · change u3.inputPos = u0.inputPos; rw [hin3]; exact hin2)
  refine ⟨s', hex, ?_, hpres, hle', hmax', hmm', hin'⟩
  exact hout.trans (congrArg (s.output ++ ·) (flatMap_range_eq_finRange n _ f (fun v => by dsimp only [f]; rw [dif_pos v.isLt])))

private lemma ProgExec_bLoopU {M : Machine} {n tHalt B R : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    (W : List (Fin n → Fin n → ℕ)) (hWlenB : W.length ≤ B) (hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    {wIdx sVal xVal kVal : ℕ} (hwIdx : wIdx < W.length)
    (hsR : sVal < R) (hxR : xVal < R) (hkB : kVal ≤ B)
    (hRB : R ≤ B) (hR2B : R ^ 2 ≤ B) (hnRB : 2 * n * R ≤ B)
    (hEntryB : ∀ i j : Fin n, R ^ 2 * (W[wIdx]'hwIdx) i j + R + 1 ≤ B)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hR2 : s.regs rR2 = R ^ 2) (hWidx : s.regs rWidx = wIdx)
    (hS : s.regs rS = sVal) (hX : s.regs rX = xVal) (hK : s.regs rK = kVal)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ k, s.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ s', ProgExec M Kreg bLoopU n s s' ∧
      s'.output = s.output ++ (List.finRange n).flatMap (fun u => (List.finRange n).flatMap (fun v =>
        true :: (codeNat kVal ++ (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
          codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
            R ^ 2 * (W[wIdx]'hwIdx) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0)))))) ∧
      (∀ r' : Fin Kreg, r'.val < rU.val → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ k, s'.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.inputPos = s.inputPos := by
  let f : ℕ → List Bool := fun uv =>
    if hu : uv < n then
      let u : Fin n := ⟨uv, hu⟩
      (List.finRange n).flatMap (fun v =>
        true :: (codeNat kVal ++ (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
          codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
            R ^ 2 * (W[wIdx]'hwIdx) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0)))))
    else []
  obtain ⟨s', hex, hout, hpres, hle', hmax', hmm', hin'⟩ :=
    ProgExec_bForLoop_stream (idx := rU) (lim := rN) (by decide) (by decide) (by decide)
      bLoopV n f s hpc hnh hN hrZ hle hmax hmmax (by omega) hnB
      (by
        intro uv huv u0 hupc hunh huu huN hurZ hupres hule humax humm huin
        let u : Fin n := ⟨uv, huv⟩
        obtain ⟨u', hexu, houtu, hpresu, hleu', hmaxu', hmmu', hinu'⟩ :=
          ProgExec_bLoopV htHalt h3B hnB hn2B hinB W hWlenB hWB hout_W hwIdx hsR hxR hkB u
            hRB hR2B hnRB hEntryB u0 hupc hunh huN hurZ
            (by rw [hupres rR2 (by decide), hR2]) (by rw [hupres rWidx (by decide), hWidx])
            (by rw [hupres rS (by decide), hS]) (by rw [hupres rX (by decide), hX])
            (by rw [hupres rK (by decide), hK]) huu hule humax humm
        exact ⟨u', hexu, by rw [houtu]; simp [f, huv, u],
          fun r' hr' => hpresu r' (by change r'.val < 11; change r'.val ≤ 10 at hr'; omega),
          hleu', hmaxu', hmmu', hinu'⟩)
  refine ⟨s', hex, ?_, hpres, hle', hmax', hmm', hin'⟩
  exact hout.trans (congrArg (s.output ++ ·) (flatMap_range_eq_finRange n _ f (fun u => by dsimp only [f]; rw [dif_pos u.isLt])))

private lemma ProgExec_bLoopK {M : Machine} {n tHalt B R : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    (W : List (Fin n → Fin n → ℕ)) (hWlenB : W.length ≤ B) (hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    {wIdx sVal xVal : ℕ} (hwIdx : wIdx < W.length)
    (hsR : sVal < R) (hxR : xVal < R)
    (hRB : R ≤ B) (hR2B : R ^ 2 ≤ B) (hR3B : R ^ 3 ≤ B) (hnRB : 2 * n * R ≤ B)
    (hEntryB : ∀ i j : Fin n, R ^ 2 * (W[wIdx]'hwIdx) i j + R + 1 ≤ B)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hR2 : s.regs rR2 = R ^ 2) (hR3 : s.regs rR3 = R ^ 3)
    (hWidx : s.regs rWidx = wIdx) (hS : s.regs rS = sVal) (hX : s.regs rX = xVal)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ k, s.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ s', ProgExec M Kreg bLoopK n s s' ∧
      s'.output = s.output ++ (List.range (R ^ 3)).flatMap (fun kVal =>
        false :: (List.finRange n).flatMap (fun u => (List.finRange n).flatMap (fun v =>
          true :: (codeNat kVal ++ (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
            codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
              R ^ 2 * (W[wIdx]'hwIdx) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0))))))) ∧
      (∀ r' : Fin Kreg, r'.val < rK.val → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ k, s'.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.inputPos = s.inputPos := by
  exact ProgExec_bForLoop_stream (idx := rK) (lim := rR3) (by decide) (by decide) (by decide)
    bBodyK (R ^ 3) _ s hpc hnh hR3 hrZ hle hmax hmmax (by omega) hR3B
    (by
      intro kVal hkVal u0 hupc hunh huk huR3 hurZ hupres hule humax humm huin
      have hex1 := ProgExec_bEmit (n := n) false u0 hupc hunh
      let u1 : RegState M Kreg := { u0 with pc := 1, output := u0.output ++ [false] }
      obtain ⟨u2, hex2, hout2, hpres2, hle2, hmax2, hmm2, hin2⟩ :=
        ProgExec_bLoopU htHalt h3B hnB hn2B hinB W hWlenB hWB hout_W hwIdx hsR hxR (by omega)
          hRB hR2B hnRB hEntryB { u1 with pc := 0 } rfl hunh
          (by change u0.regs rN = n; rw [hupres rN (by decide), hN]) hurZ
          (by change u0.regs rR2 = R ^ 2; rw [hupres rR2 (by decide), hR2])
          (by change u0.regs rWidx = wIdx; rw [hupres rWidx (by decide), hWidx])
          (by change u0.regs rS = sVal; rw [hupres rS (by decide), hS])
          (by change u0.regs rX = xVal; rw [hupres rX (by decide), hX])
          huk hule humax humm
      refine ⟨_, ProgExec_bSeq hex1 hex2, ?_, ?_, hle2, hmax2, hmm2, hin2⟩
      · change u2.output = _; rw [hout2]; change (u0.output ++ [false]) ++ _ = _; simp [List.append_assoc]
      · intro r' hr'; exact hpres2 r' (by change r'.val < 10; change r'.val ≤ 9 at hr'; omega))

private lemma ProgExec_bLoopX {M : Machine} {n tHalt B R : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    (W : List (Fin n → Fin n → ℕ)) (hWlenB : W.length ≤ B) (hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    {wIdx sVal : ℕ} (hwIdx : wIdx < W.length) (hsR : sVal < R)
    (hRB : R ≤ B) (hR2B : R ^ 2 ≤ B) (hR3B : R ^ 3 ≤ B) (hnRB : 2 * n * R ≤ B)
    (hEntryB : ∀ i j : Fin n, R ^ 2 * (W[wIdx]'hwIdx) i j + R + 1 ≤ B)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hR : s.regs rR = R) (hR2 : s.regs rR2 = R ^ 2) (hR3 : s.regs rR3 = R ^ 3)
    (hWidx : s.regs rWidx = wIdx) (hS : s.regs rS = sVal)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ k, s.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ s', ProgExec M Kreg bLoopX n s s' ∧
      s'.output = s.output ++ (List.range R).flatMap (fun xVal => (List.range (R ^ 3)).flatMap (fun kVal =>
        false :: (List.finRange n).flatMap (fun u => (List.finRange n).flatMap (fun v =>
          true :: (codeNat kVal ++ (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
            codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
              R ^ 2 * (W[wIdx]'hwIdx) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0)))))))) ∧
      (∀ r' : Fin Kreg, r'.val < rX.val → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ k, s'.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.inputPos = s.inputPos := by
  exact ProgExec_bForLoop_stream (idx := rX) (lim := rR) (by decide) (by decide) (by decide)
    bLoopK R _ s hpc hnh hR hrZ hle hmax hmmax (by omega) hRB
    (by
      intro xVal hxR u0 hupc hunh hux huR hurZ hupres hule humax humm huin
      obtain ⟨u', hexu, houtu, hpresu, hleu', hmaxu', hmmu', hinu'⟩ :=
        ProgExec_bLoopK htHalt h3B hnB hn2B hinB W hWlenB hWB hout_W hwIdx hsR hxR
          hRB hR2B hR3B hnRB hEntryB u0 hupc hunh
          (by rw [hupres rN (by decide), hN]) hurZ
          (by rw [hupres rR2 (by decide), hR2]) (by rw [hupres rR3 (by decide), hR3])
          (by rw [hupres rWidx (by decide), hWidx]) (by rw [hupres rS (by decide), hS]) hux hule humax humm
      exact ⟨u', hexu, houtu,
        fun r' hr' => hpresu r' (by change r'.val < 9; change r'.val ≤ 8 at hr'; omega),
        hleu', hmaxu', hmmu', hinu'⟩)

private lemma ProgExec_bLoopS {M : Machine} {n tHalt B R : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    (W : List (Fin n → Fin n → ℕ)) (hWlenB : W.length ≤ B) (hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    {wIdx : ℕ} (hwIdx : wIdx < W.length)
    (hRB : R ≤ B) (hR2B : R ^ 2 ≤ B) (hR3B : R ^ 3 ≤ B) (hnRB : 2 * n * R ≤ B)
    (hEntryB : ∀ i j : Fin n, R ^ 2 * (W[wIdx]'hwIdx) i j + R + 1 ≤ B)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hR : s.regs rR = R) (hR2 : s.regs rR2 = R ^ 2) (hR3 : s.regs rR3 = R ^ 3)
    (hWidx : s.regs rWidx = wIdx)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ k, s.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) :
    ∃ s', ProgExec M Kreg bLoopS n s s' ∧
      s'.output = s.output ++ (List.range R).flatMap (fun sVal => (List.range R).flatMap (fun xVal =>
        (List.range (R ^ 3)).flatMap (fun kVal =>
          false :: (List.finRange n).flatMap (fun u => (List.finRange n).flatMap (fun v =>
            true :: (codeNat kVal ++ (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
              codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
                R ^ 2 * (W[wIdx]'hwIdx) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0))))))))) ∧
      (∀ r' : Fin Kreg, r'.val < rS.val → s'.regs r' = s.regs r') ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ k, s'.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) ∧
      s'.inputPos = s.inputPos := by
  exact ProgExec_bForLoop_stream (idx := rS) (lim := rR) (by decide) (by decide) (by decide)
    bLoopX R _ s hpc hnh hR hrZ hle hmax hmmax (by omega) hRB
    (by
      intro sVal hsR u0 hupc hunh hus huR hurZ hupres hule humax humm huin
      obtain ⟨u', hexu, houtu, hpresu, hleu', hmaxu', hmmu', hinu'⟩ :=
        ProgExec_bLoopX htHalt h3B hnB hn2B hinB W hWlenB hWB hout_W hwIdx hsR
          hRB hR2B hR3B hnRB hEntryB u0 hupc hunh
          (by rw [hupres rN (by decide), hN]) hurZ huR
          (by rw [hupres rR2 (by decide), hR2]) (by rw [hupres rR3 (by decide), hR3])
          (by rw [hupres rWidx (by decide), hWidx]) hus hule humax humm
      exact ⟨u', hexu, houtu,
        fun r' hr' => hpresu r' (by change r'.val < 8; change r'.val ≤ 7 at hr'; omega),
        hleu', hmaxu', hmmu', hinu'⟩)

private lemma ProgExec_bLoopW {M : Machine} {n tHalt B R : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (h3B : 3 ≤ B) (hnB : n ≤ B) (hn2B : n * n ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B)
    (W : List (Fin n → Fin n → ℕ)) (hWlenB : W.length ≤ B) (hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    (hRB : R ≤ B) (hR2B : R ^ 2 ≤ B) (hR3B : R ^ 3 ≤ B) (hnRB : 2 * n * R ≤ B)
    (hEntryB : ∀ w ∈ W, ∀ i j : Fin n, R ^ 2 * w i j + R + 1 ≤ B)
    (s : RegState M Kreg) (hpc : s.pc = 0) (hnh : s.halted = false)
    (hN : s.regs rN = n) (hrZ : s.regs rZero = 0)
    (hR : s.regs rR = R) (hR2 : s.regs rR2 = R ^ 2) (hR3 : s.regs rR3 = R ^ 3)
    (hWlen : s.regs rWlen = W.length)
    (hle : ∀ r', s.regs r' ≤ s.maxReg r') (hmax : ∀ r', s.maxReg r' ≤ B)
    (hmmax : ∀ k, s.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) :
    let J := W.flatMap fun w =>
      (List.range R).flatMap fun sVal => (List.range R).flatMap fun xVal =>
      (List.range (R ^ 3)).flatMap fun kVal => none :: (List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v => some (kVal, fun i j =>
        if (j = u → i = v) ∧ (i = u → j = v) then
          R ^ 2 * w i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0)
    ∃ s', ProgExec M Kreg bLoopW n s s' ∧
      s'.output = s.output ++ encodeJ J ∧
      (∀ r', s'.regs r' ≤ s'.maxReg r') ∧ (∀ r', s'.maxReg r' ≤ B) ∧
      (∀ k, s'.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) := by
  intro J
  let f : ℕ → List Bool := fun wIdx =>
    if hw : wIdx < W.length then
      (List.range R).flatMap fun sVal => (List.range R).flatMap fun xVal =>
      (List.range (R ^ 3)).flatMap fun kVal =>
        false :: (List.finRange n).flatMap fun u => (List.finRange n).flatMap fun v =>
          true :: (codeNat kVal ++ (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
            codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
              R ^ 2 * (W[wIdx]'hw) i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0))
    else []
  obtain ⟨s', hex, hout, _, hle', hmax', hmm', _⟩ :=
    ProgExec_bForLoop_stream (idx := rWidx) (lim := rWlen) (by decide) (by decide) (by decide)
      bLoopS W.length f s hpc hnh hWlen hrZ hle hmax hmmax (by omega) hWlenB
      (by
        intro wIdx hwIdx u0 hupc hunh huw huWlen hurZ hupres hule humax humm huin
        obtain ⟨u', hexu, houtu, hpresu, hleu', hmaxu', hmmu', hinu'⟩ :=
          ProgExec_bLoopS htHalt h3B hnB hn2B hinB W hWlenB hWB hout_W hwIdx
            hRB hR2B hR3B hnRB (hEntryB _ (List.getElem_mem hwIdx)) u0 hupc hunh
            (by rw [hupres rN (by decide), hN]) hurZ
            (by rw [hupres rR (by decide), hR]) (by rw [hupres rR2 (by decide), hR2])
            (by rw [hupres rR3 (by decide), hR3]) huw hule humax humm
        exact ⟨u', hexu, by rw [houtu]; simp [f, hwIdx],
          fun r' hr' => hpresu r' (by change r'.val < 7; change r'.val ≤ 6 at hr'; omega),
          hleu', hmaxu', hmmu', hinu'⟩)
  refine ⟨s', hex, ?_, hle', hmax', hmm'⟩
  rw [hout]
  congr 1
  rw [flatMap_range_length_eq W (fun w =>
    (List.range R).flatMap fun sVal => (List.range R).flatMap fun xVal =>
    (List.range (R ^ 3)).flatMap fun kVal =>
      false :: (List.finRange n).flatMap fun u => (List.finRange n).flatMap fun v =>
        true :: (codeNat kVal ++ (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
          codeNat (if (j = u → i = v) ∧ (i = u → j = v) then
            R ^ 2 * w i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0))) f
    (fun k hk => by simp [f, hk])]
  simp only [J, encodeJ, List.flatMap_assoc, List.flatMap_cons, List.flatMap_map, List.singleton_append]

private lemma run_mainProg {M : Machine} {n d tHalt B : ℕ}
    (htHalt : (run M (List.replicate n true) tHalt).halted = some true)
    (W : List (Fin n → Fin n → ℕ))
    (hWlen : W.length ≤ (n + 2) ^ d)
    (hWval : ∀ w ∈ W, ∀ i j, w i j ≤ (n + 2) ^ d)
    (hout_W : (run M (List.replicate n true) tHalt).output = W.flatMap encodeMat)
    (hR3B : (2 * (n + 2) * ((n + 2) ^ d + 1)) ^ 3 ≤ B)
    (hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B) :
    let R := 2 * (n + 2) * ((n + 2) ^ d + 1)
    let J := W.flatMap fun w =>
      (List.range R).flatMap fun sVal => (List.range R).flatMap fun xVal =>
      (List.range (R ^ 3)).flatMap fun kVal => none :: (List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v => some (kVal, fun i j =>
        if (j = u → i = v) ∧ (i = u → j = v) then
          R ^ 2 * w i j + (i.val * xVal ^ j.val + j.val * xVal ^ i.val) % (sVal + 1) + 1 else 0)
    ∃ t, let sf := regRun M Kreg (mainProg d) n t (initRegState M Kreg)
      sf.halted = true ∧ sf.output = encodeJ J ∧
      (∀ r', sf.maxReg r' ≤ B) ∧
      (∀ k, sf.mMaxPos k ≤ (run M (List.replicate n true) tHalt).visited.card) := by
  intro R J
  have hpow_ge : 1 ≤ (n + 2) ^ d := Nat.one_le_pow d (n + 2) (by omega)
  have hR_ge4 : 4 ≤ R := by dsimp only [R]; nlinarith
  have hR_le_R2 : R ≤ R ^ 2 := by nlinarith
  have hR2_le_R3 : R ^ 2 ≤ R ^ 3 := by
    have : R ^ 3 = R ^ 2 * R := by ring
    rw [this]; nlinarith
  have hR3B' : R ^ 3 ≤ B := hR3B
  have hRB : R ≤ B := le_trans hR_le_R2 (le_trans hR2_le_R3 hR3B')
  have hR2B : R ^ 2 ≤ B := le_trans hR2_le_R3 hR3B
  have h3B : 3 ≤ B := by omega
  have hn_le_R : n ≤ R := by dsimp only [R]; nlinarith
  have hnB : n ≤ B := le_trans hn_le_R hRB
  have hn2B : n * n ≤ B := le_trans (Nat.mul_le_mul hn_le_R hn_le_R) (by rw [← sq]; exact hR2B)
  have hnRB : 2 * n * R ≤ B := by
    have h2n : 2 * n ≤ R := by dsimp only [R]; nlinarith
    exact le_trans (Nat.mul_le_mul_right R h2n) (by rw [← sq]; exact hR2B)
  have hpowd_le_R : (n + 2) ^ d + 1 ≤ R := by dsimp only [R]; nlinarith
  have hWlenB : W.length ≤ B := le_trans hWlen (le_trans (by omega) hRB)
  have hWB : ∀ w ∈ W, ∀ i j, w i j ≤ B := fun w hw i j =>
    le_trans (hWval w hw i j) (le_trans (by omega) hRB)
  have hEntryB : ∀ w ∈ W, ∀ i j : Fin n, R ^ 2 * w i j + R + 1 ≤ B := by
    intro w hw i j
    have hw_le : w i j ≤ (n + 2) ^ d := hWval w hw i j
    have h1 : R ^ 2 * w i j ≤ R ^ 2 * (n + 2) ^ d := Nat.mul_le_mul_left (R ^ 2) hw_le
    have h2 : (n + 2) ^ d + 1 ≤ R := hpowd_le_R
    have h3 : R ^ 2 * ((n + 2) ^ d + 1) ≤ R ^ 2 * R := Nat.mul_le_mul_left (R ^ 2) h2
    have h4 : R ^ 2 * R = R ^ 3 := by ring
    have h5 : R ^ 2 * ((n + 2) ^ d + 1) = R ^ 2 * (n + 2) ^ d + R ^ 2 := by ring
    have h6 : R + 1 ≤ R ^ 2 := by nlinarith
    omega
  -- Step 1: bReadInput rN
  let s0 := initRegState M Kreg
  have hex1 := ProgExec_bReadInput (n := n) rN s0 rfl rfl
  let s1 : RegState M Kreg :=
    { s0 with
      pc := 1
      inputPos := max s0.inputPos n
      regs := Function.update s0.regs rN (s0.regs rN + (n - s0.inputPos))
      maxReg := Function.update s0.maxReg rN (max (s0.maxReg rN) (s0.regs rN + (n - s0.inputPos))) }
  have hle1 : ∀ r', s1.regs r' ≤ s1.maxReg r' := by intro r'; by_cases h : r' = rN <;> simp [s1, s0, initRegState, h]
  have hmax1 : ∀ r', s1.maxReg r' ≤ B := maxReg_update_le (fun _ => Nat.zero_le B) (by simp [s0, initRegState]; exact hnB)
  have hN1 : s1.regs rN = n := by simp [s1, s0, initRegState]
  have hrZ1 : s1.regs rZero = 0 := by dsimp only [s1]; rw [Function.update_of_ne (by decide)]; rfl
  -- Step 2: bSetupR d
  obtain ⟨s2, hex2, hN2, hrZ2, hR2_eq, hR2_2, hR3_2, hle2, hmax2, hp2⟩ :=
    ProgExec_bSetupR (d := d) hR3B { s1 with pc := 0 } rfl rfl hN1 hrZ1 (fun r' => hle1 r') hmax1
  -- Step 3: bCountMatrices
  obtain ⟨s3, hex3, hWlen3, hoth3, hle3, hmax3, hmm3, hout3, _⟩ :=
    ProgExec_bCountMatrices htHalt h3B hnB hn2B hinB W hWlenB hWB hout_W
      { s2 with pc := 0 } rfl hex2.2.2.choose_spec.2.2.1 hN2 hrZ2 (fun r' => hle2 r') hmax2
      (by intro k; change s2.mMaxPos k ≤ _; rw [hp2.7]; exact Nat.zero_le _)
  -- Step 4: bLoopW
  obtain ⟨s4, hex4, hout4, _, hmax4, hmm4⟩ :=
    ProgExec_bLoopW htHalt h3B hnB hn2B hinB W hWlenB hWB hout_W hRB hR2B hR3B hnRB hEntryB
      { s3 with pc := 0 } rfl hex3.2.2.choose_spec.2.2.1
      (by change s3.regs rN = n; rw [hoth3 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hN2])
      (by change s3.regs rZero = 0; rw [hoth3 rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrZ2])
      (by change s3.regs rR = R; rw [hoth3 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR2_eq])
      (by change s3.regs rR2 = R ^ 2; rw [hoth3 rR2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR2_2])
      (by change s3.regs rR3 = R ^ 3; rw [hoth3 rR3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR3_2])
      hWlen3 (fun r' => hle3 r') hmax3 hmm3
  have hex_body := ProgExec_bSeq hex1 (ProgExec_bSeq hex2 (ProgExec_bSeq hex3 hex4))
  obtain ⟨t1, hrun1, _⟩ := ProgExec_embed_run (Embeds_append_left (mainBody d) [.halt]) hex_body
  have hrun1' : regRun M Kreg (mainProg d) n t1 s0 = { s4 with pc := (mainBody d).length } := by
    have h0 : regRun M Kreg (mainProg d) n t1 s0 = regRun M Kreg (mainBody d ++ [.halt]) n t1 { s0 with pc := 0 } := rfl
    rw [h0, hrun1]
    cases s4; simp [mainBody, bSeq_length, Nat.add_assoc]
  have hpc1' : (regRun M Kreg (mainProg d) n t1 s0).pc = (mainBody d).length := by rw [hrun1']
  have hnh1' : (regRun M Kreg (mainProg d) n t1 s0).halted = false := by
    rw [hrun1']; exact hex4.2.2.choose_spec.2.2.1
  have hstep_halt : regRun M Kreg (mainProg d) n (t1 + 1) s0 =
      { regRun M Kreg (mainProg d) n t1 s0 with halted := true } := by
    rw [regRun_add, regRun_one]
    exact regStep_halt hnh1' (by rw [hpc1']; simp [mainProg])
  refine ⟨t1 + 1, ?_, ?_, ?_, ?_⟩
  · change (regRun M Kreg (mainProg d) n (t1 + 1) s0).halted = true
    rw [hstep_halt]
  · change (regRun M Kreg (mainProg d) n (t1 + 1) s0).output = encodeJ J
    rw [hstep_halt]; change (regRun M Kreg (mainProg d) n t1 s0).output = encodeJ J
    rw [hrun1']; change s4.output = encodeJ J
    rw [hout4]; change s3.output ++ encodeJ J = encodeJ J
    rw [hout3]; change s2.output ++ encodeJ J = encodeJ J
    rw [hp2.6]; rfl
  · intro r'
    change (regRun M Kreg (mainProg d) n (t1 + 1) s0).maxReg r' ≤ B
    rw [hstep_halt]; change (regRun M Kreg (mainProg d) n t1 s0).maxReg r' ≤ B
    rw [hrun1']; exact hmax4 r'
  · intro k
    change (regRun M Kreg (mainProg d) n (t1 + 1) s0).mMaxPos k ≤ _
    rw [hstep_halt]; change (regRun M Kreg (mainProg d) n t1 s0).mMaxPos k ≤ _
    rw [hrun1']; exact hmm4 k

private lemma log2_le_self (n : ℕ) : Nat.log2 n ≤ n := by
  by_cases h : n = 0
  · subst h; simp
  · have h1 := Nat.log2_self_le h
    have h2 : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    omega

private lemma log2_lt_of_lt_two_pow {a k : ℕ} (h : a < 2 ^ k) : Nat.log2 a ≤ k := by
  by_cases h0 : a = 0
  · subst h0; simp
  · have hle := Nat.log2_self_le h0
    by_contra hc
    have hgt : k + 1 ≤ Nat.log2 a := by omega
    have hpow : 2 ^ k < 2 ^ Nat.log2 a := Nat.pow_lt_pow_right (by omega) (by omega)
    omega

private lemma log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 2 := by
  apply log2_lt_of_lt_two_pow
  have ha : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
  have hb : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
  calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) := Nat.mul_lt_mul'' ha hb
    _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by rw [← pow_add]; ring_nf

private lemma log2_add_le (a b : ℕ) : Nat.log2 (a + b) ≤ Nat.log2 a + Nat.log2 b + 2 := by
  by_cases hab : a ≤ b
  · have h1 : a + b ≤ 2 * b := by omega
    have h2 : Nat.log2 (2 * b) ≤ Nat.log2 b + 2 := by
      apply log2_lt_of_lt_two_pow
      have hlt : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
      rw [pow_succ]; omega
    exact le_trans (log2_mono h1) (by omega)
  · have h1 : a + b ≤ 2 * a := by omega
    have h2 : Nat.log2 (2 * a) ≤ Nat.log2 a + 2 := by
      apply log2_lt_of_lt_two_pow
      have hlt : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
      rw [pow_succ]; omega
    exact le_trans (log2_mono h1) (by omega)

private lemma log2_pow_le (a k : ℕ) : Nat.log2 (a ^ k) ≤ k * (Nat.log2 a + 2) := by
  induction k with
  | zero => simp; decide
  | succ k ih =>
    rw [pow_succ]
    have hm := log2_mul_le (a ^ k) a
    have : (k + 1) * (Nat.log2 a + 2) = k * (Nat.log2 a + 2) + Nat.log2 a + 2 := by ring
    omega

private lemma log2_max_le (a b : ℕ) : Nat.log2 (max a b) ≤ Nat.log2 a + Nat.log2 b := by
  rcases max_choice a b with h | h <;> rw [h] <;> omega


/-! ### Part C3c: Final Space Bound and Main Theorem `OMA.solution` -/

private lemma solution_proof : OMA.R_e_pm_nc_R1_H2_R1.H1 := by
  intro W d M b hW
  obtain ⟨c_out, hc_out⟩ := output_length_bound d
  let J : ∀ n, List (Option (ℕ × (Fin n → Fin n → ℕ))) := fun n =>
    let R := 2 * (n + 2) * ((n + 2) ^ d + 1)
    (W n).flatMap fun w =>
      (List.range R).flatMap fun s => (List.range R).flatMap fun x =>
      (List.range (R ^ 3)).flatMap fun k => none :: (List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v => some (k, fun i j =>
        if (j = u → i = v) ∧ (i = u → j = v) then
          R ^ 2 * w i j + (i.val * x ^ j.val + j.val * x ^ i.val) % (s + 1) + 1 else 0)
  let c_sp := 25 * (6 * d + 36 + Nat.log2 M.stateCount + M.workTapes * (b + 4) +
    (b + 1) * (Nat.log2 M.symbolCount + 2)) + M.workTapes * (b + 3)
  let c := max c_out c_sp
  refine ⟨J, compile M Kreg (mainProg d), c, ?_, fun _ => rfl⟩
  intro n
  obtain ⟨hWlen, hWsym, tHalt, htHalt, hVcard, hout_W⟩ := hW n
  have hWval : ∀ w ∈ W n, ∀ i j, w i j ≤ (n + 2) ^ d := fun w hw i j => (hWsym w hw i j).2
  let V := (run M (List.replicate n true) tHalt).visited
  let R := 2 * (n + 2) * ((n + 2) ^ d + 1)
  let I := n + M.stateCount * (V.card + 1) ^ M.workTapes * M.symbolCount ^ V.card
  let B := max (R ^ 3) I
  have hinB : ∀ v ≤ tHalt, (run M (List.replicate n true) v).inputPos ≤ B := fun v hv =>
    le_trans (inputPos_bound M n tHalt htHalt v hv) (le_max_right _ _)
  obtain ⟨t, hhalt, hout, hmaxB, hmmV⟩ :=
    run_mainProg (M := M) (n := n) (d := d) (tHalt := tHalt) (B := B)
      htHalt (W n) hWlen hWval hout_W (le_max_left _ _) hinB
  obtain ⟨k, hTk_halt, hTk_out, hTk_vis⟩ :=
    compile_correct (ProgValid_mainProg d) t hhalt
  refine ⟨k, hTk_halt, ?_, ?_, ?_⟩
  · -- Space bound: visited.card ≤ (c + 1) * (Nat.log2 (n + 2) + 1)
    let L := Nat.log2 (n + 2) + 1
    have hL1 : 1 ≤ L := by omega
    have hV_le : V.card ≤ (b + 1) * L := hVcard
    have hlog_powd : Nat.log2 ((n + 2) ^ d) ≤ 2 * d * L := by
      have h1 := log2_pow_le (n + 2) d
      have h2 : Nat.log2 (n + 2) + 2 ≤ 2 * L := by omega
      calc Nat.log2 ((n + 2) ^ d) ≤ d * (Nat.log2 (n + 2) + 2) := h1
        _ ≤ d * (2 * L) := Nat.mul_le_mul_left d h2
        _ = 2 * d * L := by ring
    have hlog_powd1 : Nat.log2 ((n + 2) ^ d + 1) ≤ (2 * d + 2) * L := by
      have h1 := log2_add_le ((n + 2) ^ d) 1
      have h2 : Nat.log2 1 = 0 := by decide
      have h3 : (2 * d + 2) * L = 2 * d * L + 2 * L := by ring
      omega
    have hlog_2n2 : Nat.log2 (2 * (n + 2)) ≤ 3 * L := by
      have h1 := log2_mul_le 2 (n + 2)
      have h2 : Nat.log2 2 = 1 := by decide
      omega
    have hlog_R : Nat.log2 R ≤ (2 * d + 7) * L := by
      have h1 := log2_mul_le (2 * (n + 2)) ((n + 2) ^ d + 1)
      have h2 : (2 * d + 7) * L = 3 * L + (2 * d + 2) * L + 2 * L := by ring
      dsimp only [R]; omega
    have hlog_R3 : Nat.log2 (R ^ 3) ≤ (6 * d + 27) * L := by
      have h1 := log2_pow_le R 3
      have h2 : (6 * d + 27) * L = 3 * ((2 * d + 7) * L + 2 * L) := by ring
      omega
    have hlog_n : Nat.log2 n ≤ L := by dsimp only [L]; have := log2_mono (show n ≤ n + 2 by omega); omega
    have hlog_V1 : Nat.log2 (V.card + 1) ≤ (b + 2) * L := by
      have h1 := log2_le_self (V.card + 1)
      have h2 : (b + 2) * L = (b + 1) * L + L := by ring
      omega
    have hlog_Vpow : Nat.log2 ((V.card + 1) ^ M.workTapes) ≤ M.workTapes * (b + 4) * L := by
      have h1 := log2_pow_le (V.card + 1) M.workTapes
      have h2 : Nat.log2 (V.card + 1) + 2 ≤ (b + 4) * L := by
        have : (b + 4) * L = (b + 2) * L + 2 * L := by ring
        omega
      calc Nat.log2 ((V.card + 1) ^ M.workTapes)
          ≤ M.workTapes * (Nat.log2 (V.card + 1) + 2) := h1
        _ ≤ M.workTapes * ((b + 4) * L) := Nat.mul_le_mul_left M.workTapes h2
        _ = M.workTapes * (b + 4) * L := by ring
    have hlog_sym : Nat.log2 (M.symbolCount ^ V.card) ≤ (b + 1) * (Nat.log2 M.symbolCount + 2) * L := by
      have h1 := log2_pow_le M.symbolCount V.card
      calc Nat.log2 (M.symbolCount ^ V.card)
          ≤ V.card * (Nat.log2 M.symbolCount + 2) := h1
        _ ≤ ((b + 1) * L) * (Nat.log2 M.symbolCount + 2) := Nat.mul_le_mul_right _ hV_le
        _ = (b + 1) * (Nat.log2 M.symbolCount + 2) * L := by ring
    have hlog_I : Nat.log2 I ≤
        (Nat.log2 M.stateCount + M.workTapes * (b + 4) + (b + 1) * (Nat.log2 M.symbolCount + 2) + 7) * L := by
      have h1 := log2_add_le n (M.stateCount * (V.card + 1) ^ M.workTapes * M.symbolCount ^ V.card)
      have h2 := log2_mul_le (M.stateCount * (V.card + 1) ^ M.workTapes) (M.symbolCount ^ V.card)
      have h3 := log2_mul_le M.stateCount ((V.card + 1) ^ M.workTapes)
      have h4 : Nat.log2 M.stateCount ≤ Nat.log2 M.stateCount * L := Nat.le_mul_of_pos_right _ (by omega)
      have h5 : (Nat.log2 M.stateCount + M.workTapes * (b + 4) + (b + 1) * (Nat.log2 M.symbolCount + 2) + 7) * L =
          Nat.log2 M.stateCount * L + M.workTapes * (b + 4) * L +
          (b + 1) * (Nat.log2 M.symbolCount + 2) * L + 7 * L := by ring
      dsimp only [I]; omega
    have hlog_B : Nat.log2 B + 2 ≤
        (6 * d + 36 + Nat.log2 M.stateCount + M.workTapes * (b + 4) + (b + 1) * (Nat.log2 M.symbolCount + 2)) * L := by
      have h1 := log2_max_le (R ^ 3) I
      have h2 : (6 * d + 36 + Nat.log2 M.stateCount + M.workTapes * (b + 4) + (b + 1) * (Nat.log2 M.symbolCount + 2)) * L =
          (6 * d + 27) * L + (Nat.log2 M.stateCount + M.workTapes * (b + 4) +
          (b + 1) * (Nat.log2 M.symbolCount + 2) + 7) * L + 2 * L := by ring
      dsimp only [B]; omega
    have hsum1 : ∑ r : Fin Kreg, (Nat.log2 ((regRun M Kreg (mainProg d) n t (initRegState M Kreg)).maxReg r) + 2) ≤
        25 * ((6 * d + 36 + Nat.log2 M.stateCount + M.workTapes * (b + 4) + (b + 1) * (Nat.log2 M.symbolCount + 2)) * L) := by
      calc ∑ r : Fin Kreg, (Nat.log2 ((regRun M Kreg (mainProg d) n t (initRegState M Kreg)).maxReg r) + 2)
          ≤ ∑ _r : Fin Kreg, ((6 * d + 36 + Nat.log2 M.stateCount + M.workTapes * (b + 4) +
              (b + 1) * (Nat.log2 M.symbolCount + 2)) * L) :=
            Finset.sum_le_sum fun r _ => le_trans (Nat.add_le_add_right (log2_mono (hmaxB r)) 2) hlog_B
        _ = 25 * ((6 * d + 36 + Nat.log2 M.stateCount + M.workTapes * (b + 4) +
              (b + 1) * (Nat.log2 M.symbolCount + 2)) * L) := by simp [Kreg]
    have hsum2 : ∑ i : Fin M.workTapes, ((regRun M Kreg (mainProg d) n t (initRegState M Kreg)).mMaxPos i + 2) ≤
        M.workTapes * ((b + 3) * L) := by
      calc ∑ i : Fin M.workTapes, ((regRun M Kreg (mainProg d) n t (initRegState M Kreg)).mMaxPos i + 2)
          ≤ ∑ _i : Fin M.workTapes, ((b + 3) * L) :=
            Finset.sum_le_sum fun i _ => by
              have hi : (regRun M Kreg (mainProg d) n t (initRegState M Kreg)).mMaxPos i ≤ V.card := hmmV i
              have : (b + 3) * L = (b + 1) * L + 2 * L := by ring
              omega
        _ = M.workTapes * ((b + 3) * L) := by simp
    have hsp : c_sp * L ≤ (c + 1) * L := Nat.mul_le_mul_right L (le_trans (le_max_right c_out c_sp) (Nat.le_succ c))
    have hcomb : 25 * ((6 * d + 36 + Nat.log2 M.stateCount + M.workTapes * (b + 4) +
        (b + 1) * (Nat.log2 M.symbolCount + 2)) * L) + M.workTapes * ((b + 3) * L) = c_sp * L := by
      dsimp only [c_sp]; ring
    exact le_trans hTk_vis (by change _ ≤ (c + 1) * L; omega)
  · -- Output length bound: output.length ≤ (c + 1) * (n + 2) ^ c
    rw [hTk_out, hout]
    have ho := hc_out n (W n) hWlen hWval
    have hle1 : c_out + 1 ≤ c + 1 := Nat.add_le_add_right (le_max_left c_out c_sp) 1
    have hle2 : (n + 2) ^ c_out ≤ (n + 2) ^ c := Nat.pow_le_pow_right (by omega) (le_max_left c_out c_sp)
    exact le_trans ho (Nat.mul_le_mul hle1 hle2)
  · -- Output equality
    exact hTk_out.trans hout

end EpmNcH1Proof

theorem OMA.solution : OMA.R_e_pm_nc_R1_H2_R1.H1 :=
  EpmNcH1Proof.solution_proof

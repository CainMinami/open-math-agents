import OMAReductions.R_word_equations_in_np_R1

/-!
Exponent of periodicity bound for minimal solutions of word equations (`word-equations-in-np.R1.H2`).
Proves `OMA.R_word_equations_in_np_R1.H2` via the Koscielski-Pacholski linear Diophantine
system on maximal runs of the minimal-period primitive root and a Hilbert-basis minimal-solution
bound via Cramer / Caratheodory ray decomposition.
-/

namespace WordEqH2

open OMA.S_word_equations_in_np

/-! ### Definitions (hoisted for parallel elaboration) -/

private def suppFinset {d : ℕ} (v : Fin d → ℚ) : Finset (Fin d) :=
  Finset.univ.filter fun j => v j ≠ 0

def uPow (u : List Bool) (k : ℕ) : List Bool :=
  (List.replicate k u).flatten

def hasU (u w : List Bool) (a : ℕ) : Prop :=
  a + u.length ≤ w.length ∧ (w.drop a).take u.length = u

instance instDecidableHasU (u w : List Bool) (a : ℕ) : Decidable (hasU u w a) := by
  unfold hasU
  infer_instance

def IsPrimitive (u : List Bool) : Prop :=
  0 < u.length ∧ ∀ d, 0 < d → d < u.length →
    ∃ (t : ℕ) (ht : t < u.length), u[(t + d) % u.length]'(Nat.mod_lt _ (by omega)) ≠ u[t]

def IsMaxRun (u w : List Bool) (a k : ℕ) : Prop :=
  3 ≤ k ∧ a + k * u.length ≤ w.length ∧
  (∀ m < k, hasU u w (a + m * u.length)) ∧
  (a < u.length ∨ ¬ hasU u w (a - u.length)) ∧
  ¬ hasU u w (a + k * u.length)

def runCount (u w : List Bool) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => if hasU u w a then 1 + runCount u w (a + u.length) fuel else 0

def runs (u w : List Bool) : List (ℕ × ℕ) :=
  (List.range w.length).filterMap fun a =>
    if a < u.length ∨ ¬ hasU u w (a - u.length) then
      let k := runCount u w a w.length
      if 3 ≤ k then some (a, k) else none
    else none

def replaceIvsAux (w : List Bool) (cur : ℕ) : List (ℕ × ℕ × List Bool) → List Bool
  | [] => w.drop cur
  | (lo, hi, rep) :: rest => (w.drop cur).take (lo - cur) ++ rep ++ replaceIvsAux w hi rest

def replaceIvs (w : List Bool) (ivs : List (ℕ × ℕ × List Bool)) : List Bool :=
  replaceIvsAux w 0 ivs

def ValidIvs (len : ℕ) : ℕ → List (ℕ × ℕ × List Bool) → Prop
  | cur, [] => cur ≤ len
  | cur, (lo, hi, _) :: rest => cur ≤ lo ∧ lo ≤ hi ∧ ValidIvs len hi rest

def toRep (u : List Bool) (ivs : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × List Bool) :=
  ivs.map fun x => (x.1, x.2.1, uPow u x.2.2)

private def coalesce : List Sym → List (List Bool ⊕ ℕ)
  | [] => []
  | .var i :: rest => .inr i :: coalesce rest
  | .letter c :: rest =>
    match coalesce rest with
    | .inl cs :: tl => .inl (c :: cs) :: tl
    | tl => .inl [c] :: tl

private def evalSeg (σ : ℕ → List Bool) : List Bool ⊕ ℕ → List Bool
  | .inl cs => cs
  | .inr i => σ i

private def evalSegs (σ : ℕ → List Bool) (segs : List (List Bool ⊕ ℕ)) : List Bool :=
  (segs.map (evalSeg σ)).flatten

private def NoAdjInl : List (List Bool ⊕ ℕ) → Prop
  | [] => True
  | [_] => True
  | .inl _ :: .inl _ :: _ => False
  | _ :: b :: rest => NoAdjInl (b :: rest)

private def segPos (ws : List (List Bool)) (s : ℕ) : ℕ :=
  ((ws.take s).map List.length).sum

private def varCountSym (s : List Sym) : ℕ :=
  (s.filterMap fun
    | .letter _ => none
    | .var i => some i).length

private def rebuildWord (u w : List Bool) (f : ℕ → ℕ) : List Bool :=
  replaceIvs w (toRep u ((runs u w).mapIdx fun r x =>
    (x.1 + u.length, x.1 + (x.2 - 1) * u.length, f r)))

private def ContainedInSeg (u : List Bool) (ws : List (List Bool)) (s : Fin ws.length) (a k : ℕ) : Prop :=
  segPos ws s.1 ≤ a ∧ a + k * u.length ≤ segPos ws s.1 + ws[s.1].length

private abbrev SegRun (u : List Bool) (ws : List (List Bool)) : Type :=
  Σ s : Fin ws.length, Fin (runs u ws[s.1]).length

private def allSegRuns (u : List Bool) (ws : List (List Bool)) : List (SegRun u ws) :=
  (List.finRange ws.length).flatMap fun s =>
    (List.finRange (runs u ws[s.1]).length).map fun r => ⟨s, r⟩

private abbrev VRun (u : List Bool) (σ : ℕ → List Bool) (varFinset : Finset ℕ) : Type :=
  Σ j : varFinset, Fin (runs u (σ j.1)).length

private def varRunVal {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ}
    (v : VRun u σ varFinset) : ℕ :=
  (runs u (σ v.1.1))[v.2.1].2 - 2

private def tauOf (u : List Bool) (σ : ℕ → List Bool) (varFinset : Finset ℕ)
    (x : VRun u σ varFinset → ℕ) (j : ℕ) : List Bool :=
  if hj : j ∈ varFinset then
    rebuildWord u (σ j) (fun r =>
      if hr : r < (runs u (σ j)).length then x ⟨⟨j, hj⟩, ⟨r, hr⟩⟩ else 0)
  else σ j

private structure SideCtx (u : List Bool) (σ : ℕ → List Bool) (varFinset : Finset ℕ) (W : List Bool) where
  s : List Sym
  ws : List (List Bool)
  hws : ws = (coalesce s).map (evalSeg σ)
  hW : ws.flatten = W
  hmem_coal : ∀ j, .inr j ∈ coalesce s → j ∈ varFinset
  parent : (k : Fin ws.length) → Fin (runs u ws[k.1]).length → Fin (runs u W).length
  hpar_inj : ∀ k r₁ r₂, parent k r₁ = parent k r₂ → r₁ = r₂
  hpar_sum : ∀ R : Fin (runs u W).length,
    let sub := (allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)
    (sub.map fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum ≤ (runs u W)[R.1].2 - 2 ∧
    (runs u W)[R.1].2 - 2 ≤ (sub.map fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum + 4 * ws.length
  hpar_sing : ∀ (R : Fin (runs u W).length) (k₀ : Fin ws.length),
    ContainedInSeg u ws k₀ (runs u W)[R.1].1 (runs u W)[R.1].2 →
    ∃ r₀ : Fin (runs u ws[k₀.1]).length,
      ((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)) = [⟨k₀, r₀⟩] ∧
      (runs u ws[k₀.1])[r₀.1].1 = (runs u W)[R.1].1 - segPos ws k₀.1 ∧
      (runs u ws[k₀.1])[r₀.1].2 = (runs u W)[R.1].2
  hpar_mid : ∀ (k : Fin ws.length) (r : Fin (runs u ws[k.1]).length),
    0 < r.1 → r.1 + 1 < (runs u ws[k.1]).length →
    ContainedInSeg u ws k (runs u W)[(parent k r).1].1 (runs u W)[(parent k r).1].2
  hpar_reb : ∀ f : (k : Fin ws.length) → Fin (runs u ws[k.1]).length → ℕ,
    ((List.finRange ws.length).map fun k =>
      rebuildWord u ws[k.1] (fun r => if h : r < (runs u ws[k.1]).length then f k ⟨r, h⟩ else 0)).flatten =
    replaceIvs W ((List.finRange (runs u W).length).map fun R =>
      let a := (runs u W)[R.1].1
      let k := (runs u W)[R.1].2
      let sub := (allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)
      (a + u.length, a + (k - 1) * u.length,
        uPow u ((k - 2) - (sub.map fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum +
          (sub.map fun sr => f sr.1 sr.2).sum)))

private def SideCtx.sub {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (R : Fin (runs u W).length) : List (SegRun u sc.ws) :=
  (allSegRuns u sc.ws).filter fun sr => decide (sc.parent sr.1 sr.2 = R)

private def SideCtx.cVal {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (R : Fin (runs u W).length) : ℕ :=
  ((runs u W)[R.1].2 - 2) -
    ((sc.sub R).map fun sr => (runs u sc.ws[sr.1.1])[sr.2.1].2 - 2).sum

private def SideCtx.segToVRun {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (sr : SegRun u sc.ws) : Option (VRun u σ varFinset) :=
  have hlen : sr.1.1 < (coalesce sc.s).length := by
    have h := congrArg List.length sc.hws
    simp only [List.length_map] at h
    exact h ▸ sr.1.2
  match hL : (coalesce sc.s)[sr.1.1]'hlen with
  | .inl _ => none
  | .inr j =>
    have hj : j ∈ varFinset := sc.hmem_coal j (hL ▸ List.getElem_mem hlen)
    have hws_eq : sc.ws[sr.1.1] = σ j := by
      have h1 : ∀ (l : List (List Bool)) (hl : l = (coalesce sc.s).map (evalSeg σ)) (k : ℕ) (hk : k < l.length),
          l[k]'hk = ((coalesce sc.s).map (evalSeg σ))[k]'(hl ▸ hk) := by
        rintro _ rfl _ _; rfl
      rw [h1 sc.ws sc.hws sr.1.1 sr.1.2, List.getElem_map, hL]
      rfl
    some ⟨⟨j, hj⟩, ⟨sr.2.1, hws_eq ▸ sr.2.2⟩⟩

private def SideCtx.fVal {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (x : VRun u σ varFinset → ℕ)
    (k : Fin sc.ws.length) (r : Fin (runs u sc.ws[k.1]).length) : ℕ :=
  match sc.segToVRun ⟨k, r⟩ with
  | none => (runs u sc.ws[k.1])[r.1].2 - 2
  | some v => x v

private def SideCtx.Contained {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (R : Fin (runs u W).length) : Prop :=
  ∃ k : Fin sc.ws.length, ContainedInSeg u sc.ws k (runs u W)[R.1].1 (runs u W)[R.1].2

private def IsCross {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (scL scR : SideCtx u σ varFinset W) (R : Fin (runs u W).length) : Prop :=
  ¬ scL.Contained R ∨ ¬ scR.Contained R

private def PureEdge {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (scL scR : SideCtx u σ varFinset W) (v₁ v₂ : VRun u σ varFinset) : Prop :=
  ∃ R : Fin (runs u W).length, ¬ IsCross scL scR R ∧
    ∃ srL srR, scL.sub R = [srL] ∧ scR.sub R = [srR] ∧
      scL.segToVRun srL = some v₁ ∧ scR.segToVRun srR = some v₂

private abbrev RunCls {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (scL scR : SideCtx u σ varFinset W) : Type :=
  Quotient (Relation.EqvGen.setoid (PureEdge scL scR))

private abbrev mkCls {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (scL scR : SideCtx u σ varFinset W) : VRun u σ varFinset → RunCls scL scR :=
  Quotient.mk _

private def IsConstPinV {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (scL scR : SideCtx u σ varFinset W) (v : VRun u σ varFinset) : Prop :=
  ∃ R : Fin (runs u W).length, ¬ IsCross scL scR R ∧
    ∃ srL srR, scL.sub R = [srL] ∧ scR.sub R = [srR] ∧
      ((scL.segToVRun srL = some v ∧ scR.segToVRun srR = none) ∨
       (scL.segToVRun srL = none ∧ scR.segToVRun srR = some v))

private def ConstFixed {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (scL scR : SideCtx u σ varFinset W) (C : RunCls scL scR) : Prop :=
  ∃ v : VRun u σ varFinset, mkCls scL scR v = C ∧ IsConstPinV scL scR v

private def InCross {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (scL scR : SideCtx u σ varFinset W) (C : RunCls scL scR) : Prop :=
  ¬ ConstFixed scL scR C ∧
  ∃ R : Fin (runs u W).length, IsCross scL scR R ∧
    ((∃ sr ∈ scL.sub R, ∃ v, scL.segToVRun sr = some v ∧ mkCls scL scR v = C) ∨
     (∃ sr ∈ scR.sub R, ∃ v, scR.segToVRun sr = some v ∧ mkCls scL scR v = C))

/-! ### Part 1: Hilbert-Basis Minimal Solution Bound for Linear Diophantine Systems -/

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  have h1 : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
  have h2 : ((∑ i ∈ s, f i).natAbs : ℤ) ≤ ((∑ i ∈ s, (f i).natAbs : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs, Nat.cast_sum]
    simpa only [Int.natCast_natAbs] using h1
  exact Int.ofNat_le.mp h2

private lemma natAbs_sign_smul (u : ℤˣ) (x : ℤ) : (u • x).natAbs = x.natAbs := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma det_natAbs_le_aux {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (C : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ C) :
    M.det.natAbs ≤ Nat.factorial k * C ^ k := by
  rw [Matrix.det_apply]
  have h1 := natAbs_sum_le Finset.univ (fun σ : Equiv.Perm (Fin k) =>
    Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i)
  have h2 : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i).natAbs ≤ C ^ k := by
    intro σ
    rw [natAbs_sign_smul]
    have hprod : (∏ i : Fin k, M (σ i) i).natAbs = ∏ i : Fin k, (M (σ i) i).natAbs :=
      map_prod Int.natAbsHom (fun i => M (σ i) i) Finset.univ
    rw [hprod]
    calc ∏ i : Fin k, (M (σ i) i).natAbs
        ≤ ∏ _i : Fin k, C := Finset.prod_le_prod' (fun i _ => hM (σ i) i)
      _ = C ^ k := by simp
  calc (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i).natAbs := h1
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), C ^ k := Finset.sum_le_sum (fun σ _ => h2 σ)
    _ = Nat.factorial k * C ^ k := by simp [Fintype.card_perm]

private lemma det_updateCol_natAbs_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (v : Fin k → ℤ)
    (col : Fin k) (A_max b_max : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ A_max) (hv : ∀ i, (v i).natAbs ≤ b_max) :
    (M.updateCol col v).det.natAbs ≤ Nat.factorial k * (A_max + 1) ^ k * b_max := by
  rw [Matrix.det_apply]
  have h1 := natAbs_sum_le Finset.univ (fun σ : Equiv.Perm (Fin k) =>
    Equiv.Perm.sign σ • ∏ i : Fin k, (M.updateCol col v) (σ i) i)
  have h2 : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ • ∏ i : Fin k, (M.updateCol col v) (σ i) i).natAbs ≤
        (A_max + 1) ^ k * b_max := by
    intro σ
    rw [natAbs_sign_smul]
    have hprod : (∏ i : Fin k, (M.updateCol col v) (σ i) i).natAbs =
        ∏ i : Fin k, ((M.updateCol col v) (σ i) i).natAbs :=
      map_prod Int.natAbsHom (fun i => (M.updateCol col v) (σ i) i) Finset.univ
    rw [hprod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => ((M.updateCol col v) (σ i) i).natAbs)
      (Finset.mem_univ col)]
    have hcol : ((M.updateCol col v) (σ col) col).natAbs ≤ b_max := by
      simpa [Matrix.updateCol_self] using hv (σ col)
    have hrest : ∏ i ∈ Finset.univ.erase col, ((M.updateCol col v) (σ i) i).natAbs ≤
        (A_max + 1) ^ k := by
      calc ∏ i ∈ Finset.univ.erase col, ((M.updateCol col v) (σ i) i).natAbs
          ≤ ∏ _i ∈ Finset.univ.erase col, (A_max + 1) := by
            refine Finset.prod_le_prod' fun i hi => ?_
            have hne : i ≠ col := (Finset.mem_erase.mp hi).1
            rw [Matrix.updateCol_ne hne]
            exact Nat.le_succ_of_le (hM (σ i) i)
        _ = (A_max + 1) ^ (Finset.univ.erase col).card := by simp
        _ ≤ (A_max + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos _) (by
            have : (Finset.univ.erase col).card ≤ (Finset.univ : Finset (Fin k)).card :=
              Finset.card_le_card (Finset.erase_subset _ _)
            simp)
    calc ((M.updateCol col v) (σ col) col).natAbs *
          ∏ i ∈ Finset.univ.erase col, ((M.updateCol col v) (σ i) i).natAbs
        ≤ b_max * (A_max + 1) ^ k := Nat.mul_le_mul hcol hrest
      _ = (A_max + 1) ^ k * b_max := Nat.mul_comm _ _
  calc (∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ i : Fin k, (M.updateCol col v) (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ • ∏ i : Fin k, (M.updateCol col v) (σ i) i).natAbs := h1
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), (A_max + 1) ^ k * b_max :=
        Finset.sum_le_sum (fun σ _ => h2 σ)
    _ = Nat.factorial k * ((A_max + 1) ^ k * b_max) := by simp [Fintype.card_perm]
    _ = Nat.factorial k * (A_max + 1) ^ k * b_max := by ring

private lemma exists_rows_det_ne_zero {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℤ)
    (hli : LinearIndependent ℚ (fun j : Fin k => fun i : Fin r => (M i j : ℚ))) :
    ∃ rowIdx : Fin k → Fin r, (M.submatrix rowIdx id).det ≠ 0 := by
  let MQ : Matrix (Fin r) (Fin k) ℚ := M.map (Int.castRingHom ℚ)
  have hcol : LinearIndependent ℚ MQ.col := hli
  have hrank : MQ.rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols]
    simpa using finrank_span_eq_card hcol
  have hrow_rank : Module.finrank ℚ (Submodule.span ℚ (Set.range MQ.row)) = k := by
    rw [← Matrix.rank_eq_finrank_span_row, hrank]
  have htop : Submodule.span ℚ (Set.range MQ.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hrow_rank, Module.finrank_fin_fun]
  obtain ⟨s, hs_sub, hs_top, hs_li⟩ := exists_linearIndependent ℚ (Set.range MQ.row)
  have hs_span : Submodule.span ℚ s = ⊤ := by rw [hs_top, htop]
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  have hs_card : Fintype.card s = k := by
    have hfr := finrank_span_eq_card hs_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, finrank_top, Module.finrank_fin_fun] at hfr
    exact hfr.symm
  have hchoose : ∀ x : s, ∃ i : Fin r, MQ i = x.1 := fun x => hs_sub x.2
  choose f hf using hchoose
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  refine ⟨fun a => f (e a), ?_⟩
  have hli_rows : LinearIndependent ℚ (fun a : Fin k => (MQ.submatrix (fun a => f (e a)) id) a) := by
    have h1 : LinearIndependent ℚ (fun a : Fin k => (e a).1) := hs_li.comp e e.injective
    have h2 : (fun a : Fin k => (MQ.submatrix (fun a => f (e a)) id) a) = fun a : Fin k => (e a).1 := by
      ext a j
      simp [Matrix.submatrix_apply, hf]
    rw [h2]
    exact h1
  have hunit : IsUnit (MQ.submatrix (fun a => f (e a)) id) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp hli_rows
  have hdetQ : (MQ.submatrix (fun a => f (e a)) id).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  intro hdetZ
  apply hdetQ
  have hmap : (MQ.submatrix (fun a => f (e a)) id) =
      (Int.castRingHom ℚ).mapMatrix (M.submatrix (fun a => f (e a)) id) := by
    ext a j
    simp [MQ]
  rw [hmap, ← RingHom.map_det, hdetZ, map_zero]



private lemma exists_integer_ray {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℤ) (A_max : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ A_max)
    (r0 : Fin d → ℚ) (hr0_nonneg : ∀ j, 0 ≤ r0 j) (hr0_ne : r0 ≠ 0)
    (hr0_ker : (A.map (Int.castRingHom ℚ)).mulVec r0 = 0) :
    ∃ z : Fin d → ℕ, z ≠ 0 ∧ (∀ j, z j ≠ 0 → r0 j ≠ 0) ∧
      (∀ j, z j ≤ Nat.factorial d * (A_max + 1) ^ d) ∧
      A.mulVec (fun j => (z j : ℤ)) = 0 := by
  classical
  let AQ : Matrix (Fin r) (Fin d) ℚ := A.map (Int.castRingHom ℚ)
  -- Pick minimal-support nonzero nonnegative kernel vector inside supp(r0)
  let P : ℕ → Prop := fun m => ∃ v : Fin d → ℚ,
    (∀ j, 0 ≤ v j) ∧ v ≠ 0 ∧ AQ.mulVec v = 0 ∧ suppFinset v ⊆ suppFinset r0 ∧
    (suppFinset v).card = m
  have hPex : ∃ m, P m := ⟨(suppFinset r0).card, r0, hr0_nonneg, hr0_ne, hr0_ker, Finset.Subset.rfl, rfl⟩
  let m0 := Nat.find hPex
  obtain ⟨v, hv_nn, hv_ne, hv_ker, hv_sub, hv_card⟩ := Nat.find_spec hPex
  have hv_min : ∀ v' : Fin d → ℚ, (∀ j, 0 ≤ v' j) → v' ≠ 0 → AQ.mulVec v' = 0 →
      suppFinset v' ⊆ suppFinset r0 → (suppFinset v).card ≤ (suppFinset v').card := by
    intro v' h1 h2 h3 h4
    rw [hv_card]
    exact Nat.find_min' hPex ⟨v', h1, h2, h3, h4, rfl⟩
  have hsupp_ne : (suppFinset v).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hv_ne
    ext j
    have : j ∉ suppFinset v := by simp [h]
    simpa [suppFinset] using this
  obtain ⟨j0, hj0⟩ := hsupp_ne
  have hvj0_ne : v j0 ≠ 0 := (Finset.mem_filter.mp hj0).2
  have hvj0_pos : 0 < v j0 := lt_of_le_of_ne (hv_nn j0) (Ne.symm hvj0_ne)
  let I : Finset (Fin d) := (suppFinset v).erase j0
  let k := I.card
  have hk_le : k ≤ d := by
    calc k = I.card := rfl
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = d := by simp
  let eI : Fin k ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let colIdx : Fin k → Fin d := fun b => (eI b).1
  have hcol_inj : Function.Injective colIdx := fun a b h => eI.injective (Subtype.ext h)
  have hcol_ne_j0 : ∀ b : Fin k, colIdx b ≠ j0 := fun b => (Finset.mem_erase.mp (eI b).2).1
  have hcol_in_supp : ∀ b : Fin k, colIdx b ∈ suppFinset v := fun b =>
    (Finset.mem_erase.mp (eI b).2).2
  -- Show columns in I are linearly independent over ℚ
  have hli : LinearIndependent ℚ (fun b : Fin k => fun i : Fin r => (A i (colIdx b) : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hc_ne
    push Not at hc_ne
    -- Build w supported on I with AQ *ᵥ w = 0
    let w : Fin d → ℚ := fun j =>
      if h : j ∈ I then c (eI.symm ⟨j, h⟩) else 0
    have hw_ker : AQ.mulVec w = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hsum : ∑ j : Fin d, AQ i j * w j = ∑ b : Fin k, AQ i (colIdx b) * c b := by
        rw [← Finset.sum_subset (Finset.subset_univ I)]
        · rw [← Finset.sum_attach I]
          symm
          exact Fintype.sum_equiv eI _ _ (fun b => by simp [w, colIdx])
        · intro j _ hj
          simp [w, hj]
      rw [hsum]
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
      convert hci using 1
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [AQ, mul_comm]
    have hw_ne : ∃ j ∈ I, w j ≠ 0 := by
      obtain ⟨b, hb⟩ := hc_ne
      refine ⟨colIdx b, (eI b).2, ?_⟩
      simpa [w, colIdx] using hb
    -- Choose sign s ∈ {1, -1} so s * w has a positive entry
    have hpos_ex : ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ ∃ j ∈ I, 0 < s * w j := by
      obtain ⟨j, hj, hne⟩ := hw_ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨-1, Or.inr rfl, j, hj, by linarith⟩
      · exact ⟨1, Or.inl rfl, j, hj, by linarith⟩
    obtain ⟨s, _hs, j_pos, hj_pos, hsw_pos⟩ := hpos_ex
    let u : Fin d → ℚ := fun j => s * w j
    have hu_ker : AQ.mulVec u = 0 := by
      have : u = s • w := by ext j; simp [u]
      rw [this, Matrix.mulVec_smul, hw_ker, smul_zero]
    let posS : Finset (Fin d) := I.filter fun j => 0 < u j
    have hposS_ne : posS.Nonempty := ⟨j_pos, Finset.mem_filter.mpr ⟨hj_pos, hsw_pos⟩⟩
    obtain ⟨j_star, hj_star, hj_min⟩ :=
      Finset.exists_min_image posS (fun j => v j / u j) hposS_ne
    have huj_star : 0 < u j_star := (Finset.mem_filter.mp hj_star).2
    have hvj_star : 0 < v j_star := by
      have hmem : j_star ∈ suppFinset v := (Finset.mem_erase.mp (Finset.mem_filter.mp hj_star).1).2
      exact lt_of_le_of_ne (hv_nn j_star) (Ne.symm (Finset.mem_filter.mp hmem).2)
    let t : ℚ := v j_star / u j_star
    have ht_pos : 0 < t := div_pos hvj_star huj_star
    let v' : Fin d → ℚ := fun j => v j - t * u j
    have hv'_nn : ∀ j, 0 ≤ v' j := by
      intro j
      simp only [v']
      by_cases hju : 0 < u j
      · have hjI : j ∈ I := by
          by_contra hnot
          have : u j = 0 := by simp [u, w, hnot]
          linarith
        have hjpos : j ∈ posS := Finset.mem_filter.mpr ⟨hjI, hju⟩
        have hle : t ≤ v j / u j := hj_min j hjpos
        have := (le_div_iff₀ hju).mp hle
        linarith
      · push Not at hju
        have : t * u j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hju
        linarith [hv_nn j]
    have hv'_j0 : v' j0 = v j0 := by
      have hj0_notI : j0 ∉ I := Finset.notMem_erase j0 _
      simp [v', u, w, hj0_notI]
    have hv'_ne : v' ≠ 0 := by
      intro h
      have := congrFun h j0
      rw [hv'_j0] at this
      exact hvj0_ne this
    have hv'_ker : AQ.mulVec v' = 0 := by
      have : v' = v - t • u := by ext j; simp [v']
      rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul, hv_ker, hu_ker, smul_zero, sub_zero]
    have hv'_sub : suppFinset v' ⊆ suppFinset v := by
      intro j hj
      simp only [suppFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      intro hv0
      apply hj
      have hjnotI : j ∉ I := fun hI => (Finset.mem_filter.mp (Finset.mem_erase.mp hI).2).2 hv0
      simp [v', u, w, hjnotI, hv0]
    have hv'_jstar : v' j_star = 0 := by
      simp only [v', t]
      field_simp [ne_of_gt huj_star]
      ring
    have hj_star_not_in : j_star ∉ suppFinset v' := by
      simp [suppFinset, hv'_jstar]
    have hj_star_in : j_star ∈ suppFinset v :=
      (Finset.mem_erase.mp (Finset.mem_filter.mp hj_star).1).2
    have hssub : suppFinset v' ⊂ suppFinset v :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hv'_sub, fun heq => hj_star_not_in (heq ▸ hj_star_in)⟩
    have hlt := Finset.card_lt_card hssub
    have hle := hv_min v' hv'_nn hv'_ne hv'_ker (hv'_sub.trans hv_sub)
    omega
  -- Extract k rows with nonzero determinant
  let M : Matrix (Fin r) (Fin k) ℤ := fun i b => A i (colIdx b)
  obtain ⟨rowIdx, hdet_ne⟩ := exists_rows_det_ne_zero M hli
  let B : Matrix (Fin k) (Fin k) ℤ := M.submatrix rowIdx id
  let colJ0 : Fin k → ℤ := fun a => A (rowIdx a) j0
  let cr : Fin k → ℤ := B.cramer colJ0
  let zInt : Fin d → ℤ := fun j =>
    if j = j0 then B.det
    else if h : j ∈ I then -(cr (eI.symm ⟨j, h⟩))
    else 0
  -- Prove proportionality: (zInt j : ℚ) * v j0 = (B.det : ℚ) * v j
  have hprop : ∀ j : Fin d, (zInt j : ℚ) * v j0 = (B.det : ℚ) * v j := by
    have hrel : (B.map (Int.castRingHom ℚ)).mulVec (fun b : Fin k => v (colIdx b)) =
        -(v j0 • (fun a : Fin k => (colJ0 a : ℚ))) := by
      ext a
      have h0 := congrFun hv_ker (rowIdx a)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
      have hsplit : ∑ j : Fin d, AQ (rowIdx a) j * v j =
          AQ (rowIdx a) j0 * v j0 + ∑ b : Fin k, AQ (rowIdx a) (colIdx b) * v (colIdx b) := by
        rw [← Finset.sum_subset (Finset.subset_univ (suppFinset v))]
        · rw [← Finset.add_sum_erase (suppFinset v) _ hj0]
          congr 1
          change ∑ x ∈ I, AQ (rowIdx a) x * v x = _
          rw [← Finset.sum_attach I]
          symm
          exact Fintype.sum_equiv eI _ _ (fun _ => rfl)
        · intro j _ hj
          have hv0 : v j = 0 := by simpa [suppFinset] using hj
          simp [hv0]
      rw [hsplit] at h0
      change (A (rowIdx a) j0 : ℚ) * v j0 +
          ∑ b : Fin k, (A (rowIdx a) (colIdx b) : ℚ) * v (colIdx b) = 0 at h0
      change ∑ b : Fin k, (A (rowIdx a) (colIdx b) : ℚ) * v (colIdx b) =
          -(v j0 * (A (rowIdx a) j0 : ℚ))
      linarith
    have hcrQ : (B.map (Int.castRingHom ℚ)).adjugate.mulVec
        ((B.map (Int.castRingHom ℚ)).mulVec (fun b : Fin k => v (colIdx b))) =
        ((B.det : ℚ)) • (fun b : Fin k => v (colIdx b)) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hdet_map : (B.map (Int.castRingHom ℚ)).det = (B.det : ℚ) := by
        change ((Int.castRingHom ℚ).mapMatrix B).det = (Int.castRingHom ℚ) B.det
        exact (RingHom.map_det (Int.castRingHom ℚ) B).symm
      rw [hdet_map]
    have hcr_vec : ∀ b : Fin k, (-(cr b : ℚ)) * v j0 = (B.det : ℚ) * v (colIdx b) := by
      intro b
      have h1 := congrFun hcrQ b
      rw [hrel, Matrix.mulVec_neg, Matrix.mulVec_smul] at h1
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1
      have hcr_eq : ((B.map (Int.castRingHom ℚ)).adjugate.mulVec (fun a : Fin k => (colJ0 a : ℚ))) b =
          (cr b : ℚ) := by
        rw [← Matrix.cramer_eq_adjugate_mulVec]
        simp only [cr, Matrix.cramer_apply]
        have hupd : (B.map (Int.castRingHom ℚ)).updateCol b (fun a => (colJ0 a : ℚ)) =
            (Int.castRingHom ℚ).mapMatrix (B.updateCol b colJ0) := by
          ext a c
          by_cases hcb : c = b <;> simp [hcb]
        rw [hupd]
        exact (RingHom.map_det (Int.castRingHom ℚ) (B.updateCol b colJ0)).symm
      rw [hcr_eq] at h1
      linarith
    intro j
    by_cases hj : j = j0
    · subst hj
      simp [zInt]
    · by_cases hjI : j ∈ I
      · simp only [zInt, hj, ↓reduceIte, dif_pos hjI, Int.cast_neg]
        have h := hcr_vec (eI.symm ⟨j, hjI⟩)
        simpa [colIdx] using h
      · have hv0 : v j = 0 := by
          by_contra hne
          have hmem : j ∈ suppFinset v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          exact hjI (Finset.mem_erase.mpr ⟨hj, hmem⟩)
        simp [zInt, hj, hjI, hv0]
  -- Take sign to make zInt nonnegative
  let sgn : ℤ := if 0 < B.det then 1 else -1
  have hsgn_det : 0 < (sgn : ℚ) * (B.det : ℚ) := by
    by_cases h : 0 < B.det
    · have hQ : (0 : ℚ) < (B.det : ℚ) := by exact_mod_cast h
      simp [sgn, h, hQ]
    · have hlt : B.det < 0 := lt_of_le_of_ne (not_lt.mp h) hdet_ne
      have hQ : (B.det : ℚ) < 0 := by exact_mod_cast hlt
      simp only [sgn, h, ↓reduceIte, Int.cast_neg, Int.cast_one]
      linarith
  have hnonneg : ∀ j, 0 ≤ sgn * zInt j := by
    intro j
    have hq : 0 ≤ ((sgn * zInt j : ℤ) : ℚ) := by
      have hmul : ((sgn * zInt j : ℤ) : ℚ) * v j0 = ((sgn : ℚ) * (B.det : ℚ)) * v j := by
        rw [Int.cast_mul]
        calc (sgn : ℚ) * (zInt j : ℚ) * v j0
            = (sgn : ℚ) * ((zInt j : ℚ) * v j0) := by ring
          _ = (sgn : ℚ) * ((B.det : ℚ) * v j) := by rw [hprop j]
          _ = (sgn : ℚ) * (B.det : ℚ) * v j := by ring
      have hrhs : 0 ≤ ((sgn : ℚ) * (B.det : ℚ)) * v j := mul_nonneg (le_of_lt hsgn_det) (hv_nn j)
      nlinarith
    exact_mod_cast hq
  let z : Fin d → ℕ := fun j => (sgn * zInt j).natAbs
  have hz_cast : ∀ j, (z j : ℤ) = sgn * zInt j := fun j => Int.natAbs_of_nonneg (hnonneg j)
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro hz0
    have h0 := congrFun hz0 j0
    have hc := hz_cast j0
    rw [h0] at hc
    simp only [zInt, ↓reduceIte] at hc
    have hq : ((sgn * B.det : ℤ) : ℚ) = 0 := by exact_mod_cast hc.symm
    rw [Int.cast_mul] at hq
    linarith
  · intro j hzj
    have hne : zInt j ≠ 0 := by
      intro h0
      apply hzj
      simp [z, h0]
    have hvj : v j ≠ 0 := by
      intro hv0
      have := hprop j
      rw [hv0, mul_zero] at this
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hne (by exact_mod_cast h1)
      · exact hvj0_ne h2
    have hmem : j ∈ suppFinset v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
    exact (Finset.mem_filter.mp (hv_sub hmem)).2
  · intro j
    have hsgn_abs : sgn.natAbs = 1 := by
      by_cases h : 0 < B.det <;> simp [sgn, h]
    have hz_eq : z j = (zInt j).natAbs := by
      simp [z, Int.natAbs_mul, hsgn_abs]
    rw [hz_eq]
    have hB_le : ∀ a b, (B a b).natAbs ≤ A_max := fun a b => hA (rowIdx a) (colIdx b)
    have hfact_le : Nat.factorial k * (A_max + 1) ^ k ≤ Nat.factorial d * (A_max + 1) ^ d :=
      Nat.mul_le_mul (Nat.factorial_le hk_le) (Nat.pow_le_pow_right (Nat.succ_pos _) hk_le)
    by_cases hj : j = j0
    · simp only [zInt, hj, ↓reduceIte]
      calc B.det.natAbs
          ≤ Nat.factorial k * A_max ^ k := det_natAbs_le_aux B A_max hB_le
        _ ≤ Nat.factorial k * (A_max + 1) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
        _ ≤ Nat.factorial d * (A_max + 1) ^ d := hfact_le
    · by_cases hjI : j ∈ I
      · simp only [zInt, hj, ↓reduceIte, dif_pos hjI, Int.natAbs_neg]
        change (B.cramer colJ0 (eI.symm ⟨j, hjI⟩)).natAbs ≤ _
        rw [Matrix.cramer_apply]
        have hupd : ∀ a c, (B.updateCol (eI.symm ⟨j, hjI⟩) colJ0 a c).natAbs ≤ A_max := by
          intro a c
          by_cases hc : c = eI.symm ⟨j, hjI⟩
          · subst hc; simpa [Matrix.updateCol_self, colJ0] using hA (rowIdx a) j0
          · rw [Matrix.updateCol_ne hc]; exact hB_le a c
        calc (B.updateCol (eI.symm ⟨j, hjI⟩) colJ0).det.natAbs
            ≤ Nat.factorial k * A_max ^ k := det_natAbs_le_aux _ A_max hupd
          _ ≤ Nat.factorial k * (A_max + 1) ^ k :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
          _ ≤ Nat.factorial d * (A_max + 1) ^ d := hfact_le
      · simp [zInt, hj, hjI]
  · ext i
    have hq : ((A.mulVec (fun j => (z j : ℤ)) i : ℤ) : ℚ) = 0 := by
      have hvec : (fun j => ((z j : ℤ) : ℚ)) = (((sgn : ℚ) * (B.det : ℚ)) / v j0) • v := by
        ext j
        rw [hz_cast j]
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
        field_simp [hvj0_ne]
        calc (sgn : ℚ) * (zInt j : ℚ) * v j0
            = (sgn : ℚ) * ((zInt j : ℚ) * v j0) := by ring
          _ = (sgn : ℚ) * ((B.det : ℚ) * v j) := by rw [hprop j]
          _ = (sgn : ℚ) * (B.det : ℚ) * v j := by ring
      have h1 : ((A.mulVec (fun j => (z j : ℤ)) i : ℤ) : ℚ) =
          (AQ.mulVec (fun j => ((z j : ℤ) : ℚ))) i := by
        simp [Matrix.mulVec, dotProduct, AQ]
      rw [h1, hvec, Matrix.mulVec_smul, hv_ker, smul_zero, Pi.zero_apply]
    exact_mod_cast hq

private lemma polytope_vertex_bound {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℤ) (b : Fin r → ℤ)
    (A_max b_max : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ A_max) (hb : ∀ i, (b i).natAbs ≤ b_max) :
    ∀ m : ℕ, ∀ y : Fin d → ℚ,
      (suppFinset y).card = m →
      (∀ j, 0 ≤ y j) →
      (A.map (Int.castRingHom ℚ)).mulVec y = (fun i => (b i : ℚ)) →
      (¬ ∃ r0 : Fin d → ℚ, (∀ j, 0 ≤ r0 j) ∧ r0 ≠ 0 ∧
        (A.map (Int.castRingHom ℚ)).mulVec r0 = 0 ∧ suppFinset r0 ⊆ suppFinset y) →
      ∀ j, y j ≤ ((Nat.factorial d * (A_max + 1) ^ d * b_max : ℕ) : ℚ) := by
  classical
  let AQ : Matrix (Fin r) (Fin d) ℚ := A.map (Int.castRingHom ℚ)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro y hcard hy_nn hsol hnoray
    let S := suppFinset y
    let k := S.card
    have hk_le : k ≤ d := by
      calc k = S.card := rfl
        _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = d := by simp
    let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let colIdx : Fin k → Fin d := fun c => (eS c).1
    by_cases hli : LinearIndependent ℚ (fun c : Fin k => fun i : Fin r => (A i (colIdx c) : ℚ))
    · -- Linearly independent columns on S: Cramer's rule
      let M : Matrix (Fin r) (Fin k) ℤ := fun i c => A i (colIdx c)
      obtain ⟨rowIdx, hdet_ne⟩ := exists_rows_det_ne_zero M hli
      let B : Matrix (Fin k) (Fin k) ℤ := M.submatrix rowIdx id
      let bR : Fin k → ℤ := fun a => b (rowIdx a)
      have hBy : (B.map (Int.castRingHom ℚ)).mulVec (fun c => y (colIdx c)) = fun a => (bR a : ℚ) := by
        ext a
        have h0 := congrFun hsol (rowIdx a)
        simp only [Matrix.mulVec, dotProduct] at h0 ⊢
        rw [← Finset.sum_subset (Finset.subset_univ S)] at h0
        · rw [← Finset.sum_coe_sort S] at h0
          change ∑ x : S, AQ (rowIdx a) x.1 * y x.1 = (b (rowIdx a) : ℚ) at h0
          rw [← Fintype.sum_equiv eS (fun c => AQ (rowIdx a) (colIdx c) * y (colIdx c))
            (fun x : S => AQ (rowIdx a) x.1 * y x.1) (fun _ => rfl)] at h0
          simp only [B, M, bR, AQ, Matrix.map_apply] at h0 ⊢
          exact h0
        · intro j _ hj
          have hy0 : y j = 0 := by simpa [S, suppFinset] using hj
          simp [hy0]
      have hcr : ∀ c : Fin k, (B.det : ℚ) * y (colIdx c) = (B.cramer bR c : ℚ) := by
        intro c
        have h1 : ((B.map (Int.castRingHom ℚ)).adjugate.mulVec
            ((B.map (Int.castRingHom ℚ)).mulVec (fun c => y (colIdx c)))) c =
            (B.det : ℚ) * y (colIdx c) := by
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
          have hdet_map : (B.map (Int.castRingHom ℚ)).det = (B.det : ℚ) := by
            change ((Int.castRingHom ℚ).mapMatrix B).det = (Int.castRingHom ℚ) B.det
            exact (RingHom.map_det (Int.castRingHom ℚ) B).symm
          rw [hdet_map]
          rfl
        rw [hBy, ← Matrix.cramer_eq_adjugate_mulVec] at h1
        have h2 : (B.map (Int.castRingHom ℚ)).cramer (fun a => (bR a : ℚ)) c = (B.cramer bR c : ℚ) := by
          simp only [Matrix.cramer_apply]
          have hupd : (B.map (Int.castRingHom ℚ)).updateCol c (fun a => (bR a : ℚ)) =
              (Int.castRingHom ℚ).mapMatrix (B.updateCol c bR) := by
            ext a c'
            by_cases hc' : c' = c <;> simp [hc']
          rw [hupd]
          exact (RingHom.map_det (Int.castRingHom ℚ) (B.updateCol c bR)).symm
        rw [h2] at h1
        exact h1.symm
      intro j
      by_cases hjS : j ∈ S
      · let c := eS.symm ⟨j, hjS⟩
        have hcj : colIdx c = j := by simp [colIdx, c]
        have hceq := hcr c
        rw [hcj] at hceq
        have hdet_pos : (1 : ℚ) ≤ |(B.det : ℚ)| := by
          have h1 : 1 ≤ B.det.natAbs := Int.natAbs_pos.mpr hdet_ne
          have h2 : |(B.det : ℚ)| = (B.det.natAbs : ℚ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [h2]
          exact_mod_cast h1
        have hcr_le : |(B.cramer bR c : ℚ)| ≤
            ((Nat.factorial d * (A_max + 1) ^ d * b_max : ℕ) : ℚ) := by
          have h1 : (B.cramer bR c).natAbs ≤ Nat.factorial k * (A_max + 1) ^ k * b_max := by
            rw [Matrix.cramer_apply]
            exact det_updateCol_natAbs_le B bR c A_max b_max
              (fun a c' => hA (rowIdx a) (colIdx c')) (fun a => hb (rowIdx a))
          have h2 : Nat.factorial k * (A_max + 1) ^ k * b_max ≤
              Nat.factorial d * (A_max + 1) ^ d * b_max :=
            Nat.mul_le_mul_right b_max
              (Nat.mul_le_mul (Nat.factorial_le hk_le) (Nat.pow_le_pow_right (Nat.succ_pos _) hk_le))
          have h3 : |(B.cramer bR c : ℚ)| = ((B.cramer bR c).natAbs : ℚ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [h3]
          exact_mod_cast h1.trans h2
        have hy_abs : |y j| = y j := abs_of_nonneg (hy_nn j)
        have hmul_abs : |(B.det : ℚ)| * y j = |(B.cramer bR c : ℚ)| := by
          rw [← hy_abs, ← abs_mul, hceq]
        nlinarith [hy_nn j]
      · have hy0 : y j = 0 := by simpa [S, suppFinset] using hjS
        rw [hy0]
        positivity
    · -- Linearly dependent columns on S: convex combination of two strictly smaller supports
      rw [Fintype.linearIndependent_iff] at hli
      push Not at hli
      obtain ⟨c, hc, c0, hc0⟩ := hli
      let w : Fin d → ℚ := fun j =>
        if h : j ∈ S then c (eS.symm ⟨j, h⟩) else 0
      have hw_ker : AQ.mulVec w = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hsum : ∑ j : Fin d, AQ i j * w j = ∑ b : Fin k, AQ i (colIdx b) * c b := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [← Finset.sum_attach S]
            symm
            exact Fintype.sum_equiv eS _ _ (fun b => by simp [w, colIdx])
          · intro j _ hj; simp [w, hj]
        rw [hsum]
        have hci := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
        convert hci using 1
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [AQ, mul_comm]
      have hw_sub : suppFinset w ⊆ S := by
        intro j hj
        by_contra hnot
        have : w j = 0 := by simp [w, hnot]
        exact (Finset.mem_filter.mp hj).2 this
      have hw_ne : w ≠ 0 := by
        intro h
        apply hc0
        have := congrFun h (colIdx c0)
        simpa [w, colIdx] using this
      have hpos_ex : ∃ j ∈ S, 0 < w j := by
        by_contra h
        push Not at h
        apply hnoray
        refine ⟨fun j => -w j, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hjS : j ∈ S
          · linarith [h j hjS]
          · simp [w, hjS]
        · intro h0
          apply hw_ne
          ext j
          have hj0 := congrFun h0 j
          change -w j = 0 at hj0
          change w j = 0
          linarith
        · have : (fun j => -w j) = -w := rfl
          rw [this, Matrix.mulVec_neg, hw_ker, neg_zero]
        · intro j hj
          have : w j ≠ 0 := by simpa [suppFinset] using hj
          exact hw_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
      have hneg_ex : ∃ j ∈ S, w j < 0 := by
        by_contra h
        push Not at h
        apply hnoray
        refine ⟨w, ?_, hw_ne, hw_ker, hw_sub⟩
        intro j
        by_cases hjS : j ∈ S
        · exact h j hjS
        · simp [w, hjS]
      let posS := S.filter fun j => 0 < w j
      let negS := S.filter fun j => w j < 0
      obtain ⟨jp, hjp, hwp⟩ := hpos_ex
      obtain ⟨jn, hjn, hwn⟩ := hneg_ex
      have hposS_ne : posS.Nonempty := ⟨jp, Finset.mem_filter.mpr ⟨hjp, hwp⟩⟩
      have hnegS_ne : negS.Nonempty := ⟨jn, Finset.mem_filter.mpr ⟨hjn, hwn⟩⟩
      obtain ⟨j1, hj1, hj1_min⟩ := Finset.exists_min_image posS (fun j => y j / w j) hposS_ne
      obtain ⟨j2, hj2, hj2_min⟩ := Finset.exists_min_image negS (fun j => y j / (-w j)) hnegS_ne
      have hw1 : 0 < w j1 := (Finset.mem_filter.mp hj1).2
      have hw2 : w j2 < 0 := (Finset.mem_filter.mp hj2).2
      have hy1 : 0 < y j1 := lt_of_le_of_ne (hy_nn j1)
        (Ne.symm (Finset.mem_filter.mp (Finset.mem_filter.mp hj1).1).2)
      have hy2 : 0 < y j2 := lt_of_le_of_ne (hy_nn j2)
        (Ne.symm (Finset.mem_filter.mp (Finset.mem_filter.mp hj2).1).2)
      let tp : ℚ := y j1 / w j1
      let tm : ℚ := y j2 / (-w j2)
      have htp_pos : 0 < tp := div_pos hy1 hw1
      have htm_pos : 0 < tm := div_pos hy2 (by linarith)
      let yp : Fin d → ℚ := fun j => y j - tp * w j
      let ym : Fin d → ℚ := fun j => y j + tm * w j
      have hyp_nn : ∀ j, 0 ≤ yp j := by
        intro j
        simp only [yp]
        by_cases hju : 0 < w j
        · have hjS : j ∈ S := by
            by_contra hnot
            have hw0 : w j = 0 := by simp [w, hnot]
            linarith
          have hle : tp ≤ y j / w j := hj1_min j (Finset.mem_filter.mpr ⟨hjS, hju⟩)
          have := (le_div_iff₀ hju).mp hle
          linarith
        · push Not at hju
          have : tp * w j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt htp_pos) hju
          linarith [hy_nn j]
      have hym_nn : ∀ j, 0 ≤ ym j := by
        intro j
        simp only [ym]
        by_cases hju : w j < 0
        · have hjS : j ∈ S := by
            by_contra hnot
            have hw0 : w j = 0 := by simp [w, hnot]
            linarith
          have hle : tm ≤ y j / (-w j) := hj2_min j (Finset.mem_filter.mpr ⟨hjS, hju⟩)
          have := (le_div_iff₀ (show 0 < -w j by linarith)).mp hle
          linarith
        · push Not at hju
          have : 0 ≤ tm * w j := mul_nonneg (le_of_lt htm_pos) hju
          linarith [hy_nn j]
      have hyp_sol : AQ.mulVec yp = fun i => (b i : ℚ) := by
        have : yp = y - tp • w := by ext j; simp [yp]
        rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul, hsol, hw_ker, smul_zero, sub_zero]
      have hym_sol : AQ.mulVec ym = fun i => (b i : ℚ) := by
        have : ym = y + tm • w := by ext j; simp [ym]
        rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, hsol, hw_ker, smul_zero, add_zero]
      have hyp_sub : suppFinset yp ⊆ S := by
        intro j hj
        by_contra hnot
        have hy0 : y j = 0 := by simpa [S, suppFinset] using hnot
        have hw0 : w j = 0 := by simp [w, hnot]
        exact (Finset.mem_filter.mp hj).2 (by simp [yp, hy0, hw0])
      have hym_sub : suppFinset ym ⊆ S := by
        intro j hj
        by_contra hnot
        have hy0 : y j = 0 := by simpa [S, suppFinset] using hnot
        have hw0 : w j = 0 := by simp [w, hnot]
        exact (Finset.mem_filter.mp hj).2 (by simp [ym, hy0, hw0])
      have hyp_j1 : yp j1 = 0 := by
        simp only [yp, tp]
        field_simp [ne_of_gt hw1]
        ring
      have hym_j2 : ym j2 = 0 := by
        simp only [ym, tm]
        have hne : w j2 ≠ 0 := ne_of_lt hw2
        rw [div_neg, neg_mul, ← sub_eq_add_neg, div_mul_cancel₀ _ hne, sub_self]
      have hyp_lt : (suppFinset yp).card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hyp_sub, fun heq => (by simp [suppFinset, hyp_j1] : j1 ∉ suppFinset yp)
            (heq ▸ (Finset.mem_filter.mp hj1).1)⟩)
      have hym_lt : (suppFinset ym).card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hym_sub, fun heq => (by simp [suppFinset, hym_j2] : j2 ∉ suppFinset ym)
            (heq ▸ (Finset.mem_filter.mp hj2).1)⟩)
      have hbp := ih _ hyp_lt yp rfl hyp_nn hyp_sol
        (fun ⟨r0, h1, h2, h3, h4⟩ => hnoray ⟨r0, h1, h2, h3, h4.trans hyp_sub⟩)
      have hbm := ih _ hym_lt ym rfl hym_nn hym_sol
        (fun ⟨r0, h1, h2, h3, h4⟩ => hnoray ⟨r0, h1, h2, h3, h4.trans hym_sub⟩)
      intro j
      have hcomb : (tp + tm) * y j = tm * yp j + tp * ym j := by
        simp only [yp, ym]; ring
      have hpos : 0 < tp + tm := by linarith
      have hle1 := hbp j
      have hle2 := hbm j
      nlinarith

private lemma ray_decomp {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℤ) (b : Fin r → ℤ)
    (A_max b_max : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ A_max) (hb : ∀ i, (b i).natAbs ≤ b_max) :
    ∀ m : ℕ, ∀ y : Fin d → ℚ,
      (suppFinset y).card = m →
      (∀ j, 0 ≤ y j) →
      (A.map (Int.castRingHom ℚ)).mulVec y = (fun i => (b i : ℚ)) →
      ∃ (u : Fin d → ℚ) (rays : List (ℚ × (Fin d → ℕ))),
        rays.length ≤ m ∧
        (∀ j, 0 ≤ u j ∧ u j ≤ ((Nat.factorial d * (A_max + 1) ^ d * b_max : ℕ) : ℚ)) ∧
        (∀ p ∈ rays, 0 < p.1 ∧ p.2 ≠ 0 ∧
          (∀ j, p.2 j ≤ Nat.factorial d * (A_max + 1) ^ d) ∧
          A.mulVec (fun j => (p.2 j : ℤ)) = 0) ∧
        ∀ j, y j = u j + (rays.map fun p => p.1 * (p.2 j : ℚ)).sum := by
  classical
  let AQ : Matrix (Fin r) (Fin d) ℚ := A.map (Int.castRingHom ℚ)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro y hcard hy_nn hsol
    by_cases hray : ∃ r0 : Fin d → ℚ, (∀ j, 0 ≤ r0 j) ∧ r0 ≠ 0 ∧
        AQ.mulVec r0 = 0 ∧ suppFinset r0 ⊆ suppFinset y
    · obtain ⟨r0, hr0_nn, hr0_ne, hr0_ker, hr0_sub⟩ := hray
      obtain ⟨z, hz_ne, hz_sub, hz_le, hz_ker⟩ :=
        exists_integer_ray A A_max hA r0 hr0_nn hr0_ne hr0_ker
      let posZ := Finset.univ.filter fun j : Fin d => 0 < z j
      have hposZ_ne : posZ.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hz_ne
        ext j
        have : j ∉ posZ := by simp [h]
        have : ¬ 0 < z j := by simpa [posZ] using this
        change z j = 0
        omega
      obtain ⟨j_star, hj_star, hj_min⟩ :=
        Finset.exists_min_image posZ (fun j => y j / (z j : ℚ)) hposZ_ne
      have hz_jstar_pos : 0 < z j_star := (Finset.mem_filter.mp hj_star).2
      have hz_jstar_Q : (0 : ℚ) < (z j_star : ℚ) := by exact_mod_cast hz_jstar_pos
      have hy_jstar_pos : 0 < y j_star := by
        have h1 : r0 j_star ≠ 0 := hz_sub j_star (Nat.ne_of_gt hz_jstar_pos)
        have h2 : j_star ∈ suppFinset y := hr0_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        exact lt_of_le_of_ne (hy_nn j_star) (Ne.symm (Finset.mem_filter.mp h2).2)
      let lam : ℚ := y j_star / (z j_star : ℚ)
      have hlam_pos : 0 < lam := div_pos hy_jstar_pos hz_jstar_Q
      let y' : Fin d → ℚ := fun j => y j - lam * (z j : ℚ)
      have hy'_nn : ∀ j, 0 ≤ y' j := by
        intro j
        simp only [y']
        by_cases hzj : 0 < z j
        · have hle := hj_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩)
          have hzjQ : (0 : ℚ) < (z j : ℚ) := by exact_mod_cast hzj
          have := (le_div_iff₀ hzjQ).mp hle
          linarith
        · have hz0 : z j = 0 := by omega
          simp [hz0, hy_nn j]
      have hz_kerQ : AQ.mulVec (fun j => (z j : ℚ)) = 0 := by
        ext i
        have h0 := congrFun hz_ker i
        have h1 : AQ.mulVec (fun j => (z j : ℚ)) i = ((A.mulVec (fun j => (z j : ℤ)) i : ℤ) : ℚ) := by
          simp [Matrix.mulVec, dotProduct, AQ]
        rw [h1, h0]
        simp
      have hy'_sol : AQ.mulVec y' = fun i => (b i : ℚ) := by
        have : y' = y - lam • (fun j => (z j : ℚ)) := by ext j; simp [y']
        rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul, hsol, hz_kerQ, smul_zero, sub_zero]
      have hy'_sub : suppFinset y' ⊆ suppFinset y := by
        intro j hj
        by_contra hnot
        have hy0 : y j = 0 := by simpa [suppFinset] using hnot
        have hz0 : z j = 0 := by
          by_contra hzne
          have hr0ne := hz_sub j hzne
          exact hnot (hr0_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0ne⟩))
        exact (Finset.mem_filter.mp hj).2 (by simp [y', hy0, hz0])
      have hy'_jstar : y' j_star = 0 := by
        simp [y', lam]
        field_simp [ne_of_gt hz_jstar_Q]
        ring
      have hy'_lt : (suppFinset y').card < m := by
        rw [← hcard]
        have hj_in : j_star ∈ suppFinset y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt hy_jstar_pos⟩
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hy'_sub, fun heq => (by simp [suppFinset, hy'_jstar] : j_star ∉ suppFinset y')
            (heq ▸ hj_in)⟩)
      obtain ⟨u, rays, hlen, hu, hrays, hsum⟩ := ih _ hy'_lt y' rfl hy'_nn hy'_sol
      refine ⟨u, (lam, z) :: rays, by simp; omega, hu, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact ⟨hlam_pos, hz_ne, hz_le, hz_ker⟩
        · exact hrays p hmem
      · intro j
        simp only [List.map_cons, List.sum_cons]
        have := hsum j
        simp only [y'] at this
        linarith
    · have hbd := polytope_vertex_bound A b A_max b_max hA hb m y hcard hy_nn hsol hray
      refine ⟨y, [], by simp, fun j => ⟨hy_nn j, hbd j⟩, by simp, fun j => by simp⟩

private lemma hilbert_minimal_bound {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℤ) (b : Fin r → ℤ)
    (A_max b_max : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ A_max)
    (hb : ∀ i, (b i).natAbs ≤ b_max)
    (y : Fin d → ℕ)
    (hsol : A.mulVec (fun j => (y j : ℤ)) = b)
    (hmin : ∀ z : Fin d → ℕ, z ≠ 0 → (∀ j, z j ≤ y j) →
      A.mulVec (fun j => (z j : ℤ)) ≠ 0) :
    ∀ j, y j ≤ Nat.factorial d * (A_max + 1) ^ d * (b_max + d) := by
  let yQ : Fin d → ℚ := fun j => (y j : ℚ)
  have hyQ_sol : (A.map (Int.castRingHom ℚ)).mulVec yQ = fun i => (b i : ℚ) := by
    ext i
    have h0 := congrFun hsol i
    have h1 : (A.map (Int.castRingHom ℚ)).mulVec yQ i =
        ((A.mulVec (fun j => (y j : ℤ)) i : ℤ) : ℚ) := by
      simp [Matrix.mulVec, dotProduct, yQ]
    rw [h1, h0]
  have hcard_le : (suppFinset yQ).card ≤ d := by
    calc (suppFinset yQ).card ≤ (Finset.univ : Finset (Fin d)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = d := by simp
  obtain ⟨u, rays, hlen, hu, hrays, hsum⟩ :=
    ray_decomp A b A_max b_max hA hb (suppFinset yQ).card yQ rfl (fun j => Nat.cast_nonneg _) hyQ_sol
  have hlam_lt : ∀ p ∈ rays, p.1 < 1 := by
    intro p hp
    by_contra hge
    push Not at hge
    obtain ⟨hpos, hz_ne, _hz_le, hz_ker⟩ := hrays p hp
    apply hmin p.2 hz_ne _ hz_ker
    intro j
    have hsum_nonneg : ∀ q ∈ rays, 0 ≤ q.1 * (q.2 j : ℚ) := fun q hq =>
      mul_nonneg (le_of_lt (hrays q hq).1) (Nat.cast_nonneg _)
    have hp_le_sum : p.1 * (p.2 j : ℚ) ≤ (rays.map fun q => q.1 * (q.2 j : ℚ)).sum := by
      exact List.single_le_sum (x := p.1 * (p.2 j : ℚ)) (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact hsum_nonneg q hq) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have h1 : (p.2 j : ℚ) ≤ p.1 * (p.2 j : ℚ) := by
      nlinarith [Nat.cast_nonneg (α := ℚ) (p.2 j)]
    have h2 : (p.2 j : ℚ) ≤ (y j : ℚ) := by
      have hyj := hsum j
      simp only [yQ] at hyj
      linarith [(hu j).1]
    exact_mod_cast h2
  intro j
  have hsum_le : (rays.map fun p => p.1 * (p.2 j : ℚ)).sum ≤
      (rays.length : ℚ) * ((Nat.factorial d * (A_max + 1) ^ d : ℕ) : ℚ) := by
    have hterm : ∀ x ∈ rays.map (fun p => p.1 * (p.2 j : ℚ)),
        x ≤ ((Nat.factorial d * (A_max + 1) ^ d : ℕ) : ℚ) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have h1 : p.1 < 1 := hlam_lt p hp
      have h2 : (p.2 j : ℚ) ≤ ((Nat.factorial d * (A_max + 1) ^ d : ℕ) : ℚ) := by
        exact_mod_cast (hrays p hp).2.2.1 j
      nlinarith [Nat.cast_nonneg (α := ℚ) (p.2 j)]
    have hlist := List.sum_le_card_nsmul (rays.map fun p => p.1 * (p.2 j : ℚ))
      ((Nat.factorial d * (A_max + 1) ^ d : ℕ) : ℚ) hterm
    simpa [nsmul_eq_mul] using hlist
  have hlen_le : (rays.length : ℚ) ≤ (d : ℚ) := by
    exact_mod_cast hlen.trans hcard_le
  have hyQ_le : (y j : ℚ) ≤ ((Nat.factorial d * (A_max + 1) ^ d * (b_max + d) : ℕ) : ℚ) := by
    have hyj := hsum j
    simp only [yQ] at hyj
    have hu2 := (hu j).2
    have hM_nn : (0 : ℚ) ≤ ((Nat.factorial d * (A_max + 1) ^ d : ℕ) : ℚ) := Nat.cast_nonneg _
    have h1 : (rays.length : ℚ) * ((Nat.factorial d * (A_max + 1) ^ d : ℕ) : ℚ) ≤
        (d : ℚ) * ((Nat.factorial d * (A_max + 1) ^ d : ℕ) : ℚ) :=
      mul_le_mul_of_nonneg_right hlen_le hM_nn
    push_cast at hu2 h1 hsum_le ⊢
    nlinarith
  exact_mod_cast hyQ_le

/-! ### Part 2A: uPow, Periodicity, and Primitivity -/

private lemma div_mul_eq_of_mod_zero {n p : ℕ} (h : n % p = 0) : (n / p) * p = n := by
  have hd := Nat.div_add_mod n p
  rw [h, add_zero, Nat.mul_comm] at hd
  exact hd

private lemma validIvs_le_end {len : ℕ} :
    ∀ {ivs : List (ℕ × ℕ × List Bool)} {cur : ℕ}, ValidIvs len cur ivs → cur ≤ len
  | [], _, h => h
  | (_, _, _) :: _, _, ⟨h1, h2, h3⟩ => le_trans h1 (le_trans h2 (validIvs_le_end h3))

private lemma validIvs_mem_le {len : ℕ} :
    ∀ {ivs : List (ℕ × ℕ × List Bool)} {cur : ℕ},
      ValidIvs len cur ivs → ∀ x ∈ ivs, cur ≤ x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ len
  | [], _, _, _, hx => nomatch hx
  | (lo, hi, rep) :: rest, cur, ⟨h1, h2, h3⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨h1, h2, validIvs_le_end h3⟩
    · have ⟨ha, hb, hc⟩ := validIvs_mem_le h3 x hmem
      exact ⟨le_trans h1 (le_trans h2 ha), hb, hc⟩

private lemma toRep_nil (u : List Bool) : toRep u [] = [] := rfl

private lemma toRep_cons (u : List Bool) (x : ℕ × ℕ × ℕ) (xs : List (ℕ × ℕ × ℕ)) :
    toRep u (x :: xs) = (x.1, x.2.1, uPow u x.2.2) :: toRep u xs := rfl

private lemma toRep_append (u : List Bool) (xs ys : List (ℕ × ℕ × ℕ)) :
    toRep u (xs ++ ys) = toRep u xs ++ toRep u ys := by
  simp [toRep]

private lemma uPow_zero (u : List Bool) : uPow u 0 = [] := rfl

private lemma uPow_succ (u : List Bool) (k : ℕ) : uPow u (k + 1) = u ++ uPow u k := by
  simp [uPow, List.replicate_succ]

private lemma uPow_add (u : List Bool) (a b : ℕ) : uPow u (a + b) = uPow u a ++ uPow u b := by
  induction a with
  | zero => simp [uPow_zero]
  | succ a ih => simp [Nat.succ_add, uPow_succ, ih, List.append_assoc]

private lemma uPow_length (u : List Bool) (k : ℕ) : (uPow u k).length = k * u.length := by
  induction k with
  | zero => simp [uPow_zero]
  | succ k ih => simp [uPow_succ, ih, Nat.succ_mul, Nat.add_comm]

private lemma drop_take_uPow (u : List Bool) (E a b : ℕ) (hab : a + b ≤ E) :
    ((uPow u E).drop (a * u.length)).take (b * u.length) = uPow u b := by
  have hE : E = a + (b + (E - a - b)) := by omega
  conv_lhs => rw [hE, uPow_add, uPow_add]
  have h1 : (uPow u a).length = a * u.length := uPow_length u a
  rw [← h1, List.drop_left]
  have h2 : (uPow u b).length = b * u.length := uPow_length u b
  rw [← h2, List.take_left]

private lemma hasPeriod_getElem (w : List Bool) (p : ℕ) (hp : 0 < p) (hle : p ≤ w.length)
    (hper : w.drop p = w.take (w.length - p)) :
    ∀ k (hk : k < w.length), w[k] = (w.take p)[k % p]'(by simp [hle]; exact Nat.mod_lt k hp) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hkp : k < p
    · have hm : k % p = k := Nat.mod_eq_of_lt hkp
      simp [hm]
    · have hge : p ≤ k := Nat.le_of_not_lt hkp
      have hk' : k - p < w.length - p := by omega
      have hstep : w[k] = w[k - p]'(by omega) := by
        have h1 : (w.drop p)[k - p]'(by simp; omega) = (w.take (w.length - p))[k - p]'(by simp; omega) := by
          simp [hper]
        simp only [List.getElem_drop, List.getElem_take] at h1
        have heq : p + (k - p) = k := by omega
        simpa [heq] using h1
      rw [hstep, ih (k - p) (by omega) (by omega)]
      congr 1
      have h1 : k = (k - p) + p := by omega
      conv_rhs => rw [h1, Nat.add_mod_right]

private lemma minPeriod_primitive (w : List Bool) (p : ℕ) (hp : 0 < p) (hle : p ≤ w.length)
    (hper : w.drop p = w.take (w.length - p))
    (hmin : ∀ q, 0 < q → w.drop q = w.take (w.length - q) → p ≤ q) :
    IsPrimitive (w.take p) := by
  have hulen : (w.take p).length = p := by simp [hle]
  refine ⟨by omega, ?_⟩
  intro d hd_pos hd_lt
  rw [hulen] at hd_lt
  by_contra hall
  push Not at hall
  have hper_d : w.drop d = w.take (w.length - d) := by
    refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
    simp only [List.length_drop] at hk1
    simp only [List.getElem_drop, List.getElem_take]
    rw [hasPeriod_getElem w p hp hle hper (d + k) (by omega)]
    rw [hasPeriod_getElem w p hp hle hper k (by omega)]
    have ht : k % p < (w.take p).length := by rw [hulen]; exact Nat.mod_lt _ hp
    have hshift := hall (k % p) ht
    have hmod_eq : (d + k) % p = (k % p + d) % (w.take p).length := by
      rw [hulen, Nat.add_comm d k, Nat.add_comm (k % p) d, Nat.add_mod_mod, Nat.add_comm d k]
    convert hshift using 2
  have := hmin d hd_pos hper_d
  omega

/-! ### Part 2B: Maximal u-Runs -/

private lemma hasU_iff_getElem (u w : List Bool) (a : ℕ) :
    hasU u w a ↔ ∃ hle : a + u.length ≤ w.length,
      ∀ (t : ℕ) (ht : t < u.length), w[a + t]'(by omega) = u[t] := by
  constructor
  · rintro ⟨hle, heq⟩
    refine ⟨hle, fun t ht => ?_⟩
    have h1 : ((w.drop a).take u.length)[t]'(by simp; omega) = u[t] := by simp [heq]
    simpa [List.getElem_take, List.getElem_drop] using h1
  · rintro ⟨hle, hget⟩
    refine ⟨hle, ?_⟩
    refine List.ext_getElem (by simp; omega) fun t ht1 ht2 => ?_
    simpa [List.getElem_take, List.getElem_drop] using hget t ht2

private lemma prim_no_shift (u w : List Bool) (hprim : IsPrimitive u)
    (a b : ℕ) (ha1 : hasU u w a) (ha2 : hasU u w (a + u.length)) (hb : hasU u w b)
    (hab1 : a < b) (hab2 : b < a + u.length) : False := by
  have hp : 0 < u.length := hprim.1
  let d := b - a
  obtain ⟨t, ht, hne⟩ := hprim.2 d (by omega) (by omega)
  obtain ⟨h1_le, h1_get⟩ := (hasU_iff_getElem u w a).mp ha1
  obtain ⟨h2_le, h2_get⟩ := (hasU_iff_getElem u w (a + u.length)).mp ha2
  obtain ⟨h3_le, h3_get⟩ := (hasU_iff_getElem u w b).mp hb
  have hbt : w[b + t]'(by omega) = u[t] := h3_get t ht
  apply hne
  by_cases htd : t + d < u.length
  · have hmod : (t + d) % u.length = t + d := Nat.mod_eq_of_lt htd
    have hwa : w[a + (t + d)]'(by omega) = u[t + d] := h1_get (t + d) htd
    have hidx : a + (t + d) = b + t := by omega
    simp only [hmod]
    rw [← hwa, ← hbt]
    congr 1
  · have htd_sub : t + d - u.length < u.length := by omega
    have hmod : (t + d) % u.length = t + d - u.length := by
      have hsub : t + d = (t + d - u.length) + u.length := by omega
      conv_lhs => rw [hsub, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt htd_sub
    have hwa : w[(a + u.length) + (t + d - u.length)]'(by omega) = u[t + d - u.length] :=
      h2_get (t + d - u.length) htd_sub
    have hidx : (a + u.length) + (t + d - u.length) = b + t := by omega
    simp only [hmod]
    rw [← hwa, ← hbt]
    congr 1

private lemma maxRun_unique_k (u w : List Bool) (a k₁ k₂ : ℕ)
    (h1 : IsMaxRun u w a k₁) (h2 : IsMaxRun u w a k₂) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h1.2.2.2.2 (h2.2.2.1 k₁ hlt)
  · exact h2.2.2.2.2 (h1.2.2.1 k₂ hgt)

private lemma maxRun_sep (u w : List Bool) (hprim : IsPrimitive u)
    (a₁ k₁ a₂ k₂ : ℕ) (h1 : IsMaxRun u w a₁ k₁) (h2 : IsMaxRun u w a₂ k₂) (hlt : a₁ < a₂) :
    a₁ + (k₁ - 1) * u.length < a₂ := by
  have hp : 0 < u.length := hprim.1
  have hk1_ge : 3 ≤ k₁ := h1.1
  have hk2_ge : 3 ≤ k₂ := h2.1
  by_contra hge
  push Not at hge
  let q := (a₂ - a₁) / u.length
  let d := (a₂ - a₁) % u.length
  have hdiv : a₂ - a₁ = q * u.length + d := by
    have := Nat.div_add_mod (a₂ - a₁) u.length
    rw [Nat.mul_comm] at this
    exact this.symm
  have hd_lt : d < u.length := Nat.mod_lt _ hp
  by_cases hd0 : d = 0
  · have hq_pos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := Nat.eq_zero_of_not_pos (fun hpq => h0 hpq)
      rw [hq0, Nat.zero_mul, hd0] at hdiv
      omega
    have hq_le : q ≤ k₁ - 1 := by
      have : q * u.length ≤ (k₁ - 1) * u.length := by omega
      exact Nat.le_of_mul_le_mul_right this hp
    have hprev : a₂ - u.length = a₁ + (q - 1) * u.length := by
      have h1' : q * u.length = (q - 1) * u.length + u.length := by
        have hqs : q = (q - 1) + 1 := (Nat.sub_add_cancel hq_pos).symm
        conv_lhs => rw [hqs, Nat.succ_mul]
      omega
    have hge_p : u.length ≤ a₂ := by
      have : u.length ≤ q * u.length := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hhas : hasU u w (a₂ - u.length) := by
      rw [hprev]
      exact h1.2.2.1 (q - 1) (by omega)
    rcases h2.2.2.2.1 with hltp | hnot
    · omega
    · exact hnot hhas
  · have hq_le : q + 1 < k₁ := by
      have : q * u.length < (k₁ - 1) * u.length := by omega
      have hqlt : q < k₁ - 1 := Nat.lt_of_mul_lt_mul_right this
      omega
    have ha1 : hasU u w (a₁ + q * u.length) := h1.2.2.1 q (by omega)
    have ha2 : hasU u w ((a₁ + q * u.length) + u.length) := by
      have : (a₁ + q * u.length) + u.length = a₁ + (q + 1) * u.length := by
        simp [Nat.succ_mul]; omega
      rw [this]
      exact h1.2.2.1 (q + 1) hq_le
    have hb : hasU u w a₂ := by simpa using h2.2.2.1 0 (by omega)
    exact prim_no_shift u w hprim (a₁ + q * u.length) a₂ ha1 ha2 hb (by omega) (by omega)

private lemma maxRun_triple (u w : List Bool) (hprim : IsPrimitive u)
    (a₁ k₁ a₂ k₂ a₃ k₃ : ℕ)
    (h1 : IsMaxRun u w a₁ k₁) (h2 : IsMaxRun u w a₂ k₂) (h3 : IsMaxRun u w a₃ k₃)
    (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
    a₁ + k₁ * u.length < a₃ := by
  have hk1_ge : 3 ≤ k₁ := h1.1
  have hk2_ge : 3 ≤ k₂ := h2.1
  have s1 := maxRun_sep u w hprim a₁ k₁ a₂ k₂ h1 h2 h12
  have s2 := maxRun_sep u w hprim a₂ k₂ a₃ k₃ h2 h3 h23
  have hk1 : k₁ * u.length = (k₁ - 1) * u.length + u.length := by
    have : k₁ = (k₁ - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.succ_mul]
  have hk2 : 2 * u.length ≤ (k₂ - 1) * u.length :=
    Nat.mul_le_mul_right u.length (by omega)
  omega

private lemma runCount_spec (u w : List Bool) :
    ∀ fuel a,
      (∀ m < runCount u w a fuel, hasU u w (a + m * u.length)) ∧
      (runCount u w a fuel < fuel → ¬ hasU u w (a + runCount u w a fuel * u.length)) := by
  intro fuel
  induction fuel with
  | zero => intro a; simp [runCount]
  | succ fuel ih =>
    intro a
    by_cases h : hasU u w a
    · simp only [runCount, h, ↓reduceIte]
      have ⟨h1, h2⟩ := ih (a + u.length)
      constructor
      · intro m hm
        cases m with
        | zero => simpa using h
        | succ m' =>
          have : a + (m' + 1) * u.length = (a + u.length) + m' * u.length := by
            simp [Nat.succ_mul]; omega
          rw [this]
          exact h1 m' (by omega)
      · intro hlt
        have : a + (1 + runCount u w (a + u.length) fuel) * u.length =
            (a + u.length) + runCount u w (a + u.length) fuel * u.length := by
          rw [Nat.add_comm 1, Nat.succ_mul]; omega
        rw [this]
        exact h2 (by omega)
    · simp only [runCount, h, ↓reduceIte]
      exact ⟨fun m hm => by omega, fun _ => by simpa using h⟩

private lemma runCount_eq_of_max (u w : List Bool) (hu : 0 < u.length) (a k : ℕ)
    (h1 : ∀ m < k, hasU u w (a + m * u.length)) (h2 : ¬ hasU u w (a + k * u.length)) :
    runCount u w a w.length = k := by
  have hk_le : k ≤ w.length := by
    by_cases hk0 : k = 0
    · omega
    · have hlast := h1 (k - 1) (by omega)
      have hlen : a + (k - 1) * u.length + u.length ≤ w.length := hlast.1
      have hku : k * u.length = (k - 1) * u.length + u.length := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.succ_mul]
      have : k ≤ k * u.length := Nat.le_mul_of_pos_right k hu
      omega
  have ⟨hc1, hc2⟩ := runCount_spec u w w.length a
  have hle1 : runCount u w a w.length ≤ k := by
    by_contra hgt
    push Not at hgt
    exact h2 (hc1 k hgt)
  have hle2 : k ≤ runCount u w a w.length := by
    by_contra hlt
    push Not at hlt
    have hlt_fuel : runCount u w a w.length < w.length := by omega
    exact hc2 hlt_fuel (h1 _ hlt)
  omega

private lemma mem_runs_iff (u w : List Bool) (hu : 0 < u.length) (a k : ℕ) :
    (a, k) ∈ runs u w ↔ IsMaxRun u w a k := by
  simp only [runs, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨a', ha', hite⟩
    split_ifs at hite with hl hk
    · simp only [Option.some.injEq, Prod.mk.injEq] at hite
      rcases hite with ⟨rfl, rfl⟩
      have ⟨hc1, hc2⟩ := runCount_spec u w w.length a'
      have hlast := hc1 (runCount u w a' w.length - 1) (by omega)
      have hbound : a' + runCount u w a' w.length * u.length ≤ w.length := by
        have hku : runCount u w a' w.length * u.length =
            (runCount u w a' w.length - 1) * u.length + u.length := by
          have : runCount u w a' w.length = (runCount u w a' w.length - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.succ_mul]
        have := hlast.1
        omega
      have hnot : ¬ hasU u w (a' + runCount u w a' w.length * u.length) := by
        by_cases hlt : runCount u w a' w.length < w.length
        · exact hc2 hlt
        · intro hhas
          have h1 := hhas.1
          have h2 : runCount u w a' w.length ≤ runCount u w a' w.length * u.length :=
            Nat.le_mul_of_pos_right _ hu
          omega
      exact ⟨hk, hbound, hc1, hl, hnot⟩
  · intro hm
    have hrc : runCount u w a w.length = k :=
      runCount_eq_of_max u w hu a k hm.2.2.1 hm.2.2.2.2
    have ha_lt : a < w.length := by
      have hbound := hm.2.1
      have : 3 * u.length ≤ k * u.length := Nat.mul_le_mul_right _ hm.1
      omega
    refine ⟨a, ha_lt, ?_⟩
    simp [hm.2.2.2.1, hrc, hm.1]

private lemma runs_pairwise_lt (u w : List Bool) :
    (runs u w).Pairwise (fun x y => x.1 < y.1) := by
  have hr : (List.range w.length).Pairwise (· < ·) := List.pairwise_lt_range
  unfold runs
  exact List.Pairwise.filterMap (f := fun a =>
    if a < u.length ∨ ¬ hasU u w (a - u.length) then
      let k := runCount u w a w.length
      if 3 ≤ k then some (a, k) else none
    else none) (fun {a b} hab {x} hx {y} hy => by
      dsimp only at hx hy
      split_ifs at hx
      split_ifs at hy
      simp only [Option.some.injEq] at hx hy
      subst hx; subst hy
      exact hab) hr

private lemma runs_pairwise_sep (u w : List Bool) (hprim : IsPrimitive u) :
    (runs u w).Pairwise (fun x y => x.1 + (x.2 - 1) * u.length < y.1) := by
  have hlt := runs_pairwise_lt u w
  rw [List.pairwise_iff_getElem] at hlt ⊢
  intro i j hi hj hij
  have hxi : (runs u w)[i] ∈ runs u w := List.getElem_mem hi
  have hxj : (runs u w)[j] ∈ runs u w := List.getElem_mem hj
  have hm1 := (mem_runs_iff u w hprim.1 _ _).mp hxi
  have hm2 := (mem_runs_iff u w hprim.1 _ _).mp hxj
  exact maxRun_sep u w hprim _ _ _ _ hm1 hm2 (hlt i j hi hj hij)

private lemma extend_to_maxRun (u w : List Bool) (hu : 0 < u.length)
    (a' k' : ℕ) (hk' : 3 ≤ k') (hhas : ∀ m < k', hasU u w (a' + m * u.length)) :
    ∃ a k, IsMaxRun u w a k ∧ a ≤ a' ∧ a' + k' * u.length ≤ a + k * u.length ∧
      (a' - a) % u.length = 0 := by
  let P : ℕ → Prop := fun a => a ≤ a' ∧ (a' - a) % u.length = 0 ∧
    ∀ m, a + m * u.length < a' → hasU u w (a + m * u.length)
  have hPex : ∃ a, P a := ⟨a', le_refl _, by simp, fun m hm => by omega⟩
  classical
  let a := Nat.find hPex
  have ⟨ha_le, ha_mod, ha_all⟩ := Nat.find_spec hPex
  have hleft : a < u.length ∨ ¬ hasU u w (a - u.length) := by
    by_cases hlt : a < u.length
    · exact Or.inl hlt
    · right
      intro hprev
      have ha_sub_lt : a - u.length < a := by omega
      have hPprev : P (a - u.length) := by
        refine ⟨by omega, ?_, ?_⟩
        · have : a' - (a - u.length) = (a' - a) + u.length := by omega
          rw [this, Nat.add_mod_right, ha_mod]
        · intro m hm
          cases m with
          | zero => simpa using hprev
          | succ m' =>
            have : (a - u.length) + (m' + 1) * u.length = a + m' * u.length := by
              simp [Nat.succ_mul]; omega
            rw [this]
            exact ha_all m' (by omega)
      exact Nat.find_min hPex ha_sub_lt hPprev
  let q := (a' - a) / u.length
  have hq_eq : a + q * u.length = a' := by
    have hmul : q * u.length = a' - a := div_mul_eq_of_mod_zero ha_mod
    rw [hmul]
    exact Nat.add_sub_of_le ha_le
  have hall_qk : ∀ m < q + k', hasU u w (a + m * u.length) := by
    intro m hm
    by_cases hmq : m < q
    · apply ha_all m
      have : m * u.length < q * u.length := Nat.mul_lt_mul_of_pos_right hmq hu
      omega
    · have : a + m * u.length = a' + (m - q) * u.length := by
        have h1 : m = q + (m - q) := by omega
        conv_lhs => rw [h1, Nat.add_mul]
        omega
      rw [this]
      exact hhas (m - q) (by omega)
  let k := runCount u w a w.length
  have ⟨hc1, hc2⟩ := runCount_spec u w w.length a
  have hqk_le_k : q + k' ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk_lt_w : k < w.length := by
      have hlast := hall_qk (q + k' - 1) (by omega)
      have hlen := hlast.1
      have hku : (q + k') * u.length = (q + k' - 1) * u.length + u.length := by
        have : q + k' = (q + k' - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.succ_mul]
      have : q + k' ≤ (q + k') * u.length := Nat.le_mul_of_pos_right _ hu
      omega
    exact hc2 hk_lt_w (hall_qk k hlt)
  have hk_ge : 3 ≤ k := le_trans hk' (le_trans (Nat.le_add_left k' q) hqk_le_k)
  have hbound : a + k * u.length ≤ w.length := by
    have hlast := hc1 (k - 1) (by omega)
    have hku : k * u.length = (k - 1) * u.length + u.length := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.succ_mul]
    have := hlast.1
    omega
  have hright : ¬ hasU u w (a + k * u.length) := by
    by_cases hlt : k < w.length
    · exact hc2 hlt
    · intro hh
      have h1 := hh.1
      have h2 : k ≤ k * u.length := Nat.le_mul_of_pos_right k hu
      omega
  refine ⟨a, k, ⟨hk_ge, hbound, hc1, hleft, hright⟩, ha_le, ?_, ha_mod⟩
  have : (q + k') * u.length ≤ k * u.length := Nat.mul_le_mul_right _ hqk_le_k
  rw [Nat.add_mul] at this
  omega

private lemma maxRun_unique_containing (u w : List Bool) (hprim : IsPrimitive u)
    (a₁ k₁ a₂ k₂ b : ℕ)
    (h1 : IsMaxRun u w a₁ k₁) (h2 : IsMaxRun u w a₂ k₂)
    (hb1 : a₁ ≤ b) (hb1' : b + 2 * u.length ≤ a₁ + k₁ * u.length)
    (hb2 : a₂ ≤ b) (hb2' : b + 2 * u.length ≤ a₂ + k₂ * u.length) :
    a₁ = a₂ ∧ k₁ = k₂ := by
  have hk1_ge : 3 ≤ k₁ := h1.1
  have hk2_ge : 3 ≤ k₂ := h2.1
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs := maxRun_sep u w hprim a₁ k₁ a₂ k₂ h1 h2 hlt
      have hk1 : k₁ * u.length = (k₁ - 1) * u.length + u.length := by
        have : k₁ = (k₁ - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.succ_mul]
      omega
    · have hs := maxRun_sep u w hprim a₂ k₂ a₁ k₁ h2 h1 hgt
      have hk2 : k₂ * u.length = (k₂ - 1) * u.length + u.length := by
        have : k₂ = (k₂ - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.succ_mul]
      omega
  subst ha
  exact ⟨rfl, maxRun_unique_k u w a₁ k₁ k₂ h1 h2⟩

private lemma maxRun_slice_uPow (u w : List Bool) (a k : ℕ) (hm : IsMaxRun u w a k) :
    (w.drop (a + u.length)).take ((k - 2) * u.length) = uPow u (k - 2) := by
  have hk_ge : 3 ≤ k := hm.1
  have hp_case : ∀ n : ℕ, n ≤ k - 2 →
      (w.drop (a + (k - 1 - n) * u.length)).take (n * u.length) = uPow u n := by
    intro n
    induction n with
    | zero => intro _; simp [uPow_zero]
    | succ n ih =>
      intro hn
      have hhas : hasU u w (a + (k - 1 - (n + 1)) * u.length) := hm.2.2.1 _ (by omega)
      have hsplit : (w.drop (a + (k - 1 - (n + 1)) * u.length)).take ((n + 1) * u.length) =
          (w.drop (a + (k - 1 - (n + 1)) * u.length)).take u.length ++
          ((w.drop (a + (k - 1 - (n + 1)) * u.length)).drop u.length).take (n * u.length) := by
        rw [Nat.succ_mul, Nat.add_comm (n * u.length) u.length, List.take_add]
      rw [hsplit, hhas.2, List.drop_drop]
      have hidx : a + (k - 1 - (n + 1)) * u.length + u.length = a + (k - 1 - n) * u.length := by
        have : k - 1 - n = (k - 1 - (n + 1)) + 1 := by omega
        rw [this, Nat.succ_mul]; omega
      rw [hidx, ih (by omega), uPow_succ]
  have h0 := hp_case (k - 2) (le_refl _)
  have h1 : k - 1 - (k - 2) = 1 := by omega
  simpa [h1] using h0

/-! ### Part 2C: Interval Replacement Lemmas -/

private lemma replaceIvsAux_length (w : List Bool) :
    ∀ (ivs : List (ℕ × ℕ × List Bool)) (cur : ℕ),
      ValidIvs w.length cur ivs →
      (replaceIvsAux w cur ivs).length + (ivs.map fun x => x.2.1 - x.1).sum =
        (w.length - cur) + (ivs.map fun x => x.2.2.length).sum := by
  intro ivs
  induction ivs with
  | nil =>
    intro cur _
    simp [replaceIvsAux]
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, rep⟩
    intro cur ⟨h1, h2, hval⟩
    have hhi_le : hi ≤ w.length := validIvs_le_end hval
    have hih := ih hi hval
    simp only [replaceIvsAux, List.length_append, List.length_take, List.length_drop,
      List.map_cons, List.sum_cons]
    omega

private lemma replaceIvsAux_id (w : List Bool) :
    ∀ (ivs : List (ℕ × ℕ × List Bool)) (cur : ℕ),
      ValidIvs w.length cur ivs →
      (∀ x ∈ ivs, x.2.2 = (w.drop x.1).take (x.2.1 - x.1)) →
      replaceIvsAux w cur ivs = w.drop cur := by
  intro ivs
  induction ivs with
  | nil => intro cur _ _; rfl
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, rep⟩
    intro cur ⟨h1, h2, hval⟩ hall
    have hrep : rep = (w.drop lo).take (hi - lo) := hall (lo, hi, rep) (List.mem_cons_self ..)
    have hrest := ih hi hval (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [replaceIvsAux, hrep, hrest]
    have htake : (w.drop cur).take (lo - cur) ++ (w.drop lo).take (hi - lo) =
        (w.drop cur).take (hi - cur) := by
      have : hi - cur = (lo - cur) + (hi - lo) := by omega
      rw [this, List.take_add, List.drop_drop]
      have hsum : cur + (lo - cur) = lo := by omega
      rw [hsum]
    rw [htake]
    have hdrop : w.drop hi = (w.drop cur).drop (hi - cur) := by
      rw [List.drop_drop]
      have hsum : cur + (hi - cur) = hi := by omega
      rw [hsum]
    rw [hdrop, List.take_append_drop]

private lemma replaceIvsAux_append (w₁ w₂ : List Bool) :
    ∀ (ivs₁ ivs₂ : List (ℕ × ℕ × List Bool)) (cur : ℕ),
      ValidIvs w₁.length cur ivs₁ →
      ValidIvs w₂.length 0 ivs₂ →
      replaceIvsAux (w₁ ++ w₂) cur
        (ivs₁ ++ ivs₂.map (fun x => (w₁.length + x.1, w₁.length + x.2.1, x.2.2))) =
        replaceIvsAux w₁ cur ivs₁ ++ replaceIvsAux w₂ 0 ivs₂ := by
  intro ivs₁
  induction ivs₁ with
  | nil =>
    intro ivs₂ cur hcur hv₂
    have hcur_le : cur ≤ w₁.length := hcur
    simp only [List.nil_append, replaceIvsAux]
    cases ivs₂ with
    | nil =>
      simp only [List.map_nil, replaceIvsAux, List.drop_zero]
      rw [List.drop_append_of_le_length hcur_le]
    | cons hd tl =>
      rcases hd with ⟨lo, hi, rep⟩
      simp only [List.map_cons, replaceIvsAux, List.drop_zero]
      have h1 : ((w₁ ++ w₂).drop cur).take (w₁.length + lo - cur) =
          w₁.drop cur ++ w₂.take lo := by
        rw [List.drop_append_of_le_length hcur_le, List.take_append]
        have hlen : (w₁.drop cur).length = w₁.length - cur := by simp
        have hsub : w₁.length + lo - cur - (w₁.drop cur).length = lo := by omega
        have htake1 : (w₁.drop cur).take (w₁.length + lo - cur) = w₁.drop cur :=
          List.take_of_length_le (by omega)
        rw [htake1, hsub]
      have htail : ∀ (l : List (ℕ × ℕ × List Bool)) (c : ℕ),
          replaceIvsAux (w₁ ++ w₂) (w₁.length + c)
            (l.map fun x => (w₁.length + x.1, w₁.length + x.2.1, x.2.2)) =
          replaceIvsAux w₂ c l := by
        intro l
        induction l with
        | nil =>
          intro c
          simp only [List.map_nil, replaceIvsAux]
          rw [List.drop_append]
          simp
        | cons x xs ihx =>
          rcases x with ⟨a, b, r⟩
          intro c
          simp only [List.map_cons, replaceIvsAux]
          have hd : (w₁ ++ w₂).drop (w₁.length + c) = w₂.drop c := by
            rw [List.drop_append]; simp
          have hsub : w₁.length + a - (w₁.length + c) = a - c := by omega
          rw [hd, hsub, ihx b]
      rw [h1, htail tl hi]
      simp [List.append_assoc]
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, rep⟩
    intro ivs₂ cur ⟨h1, h2, hval⟩ hv₂
    have hhi_le : hi ≤ w₁.length := validIvs_le_end hval
    simp only [List.cons_append, replaceIvsAux]
    have hpref : ((w₁ ++ w₂).drop cur).take (lo - cur) = (w₁.drop cur).take (lo - cur) := by
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    rw [hpref, ih ivs₂ hi hval hv₂]
    simp [List.append_assoc]

private lemma validIvs_append {n₁ n₂ : ℕ} :
    ∀ (ivs₁ ivs₂ : List (ℕ × ℕ × List Bool)) (cur : ℕ),
      ValidIvs n₁ cur ivs₁ →
      ValidIvs n₂ 0 ivs₂ →
      ValidIvs (n₁ + n₂) cur
        (ivs₁ ++ ivs₂.map (fun x => (n₁ + x.1, n₁ + x.2.1, x.2.2))) := by
  intro ivs₁
  induction ivs₁ with
  | nil =>
    intro ivs₂ cur hcur hv₂
    have hcur_le : cur ≤ n₁ := hcur
    simp only [List.nil_append]
    have hshift : ∀ (l : List (ℕ × ℕ × List Bool)) (c : ℕ),
        ValidIvs n₂ c l →
        ValidIvs (n₁ + n₂) (n₁ + c) (l.map fun x => (n₁ + x.1, n₁ + x.2.1, x.2.2)) := by
      intro l
      induction l with
      | nil =>
        intro c hc
        have hc_le : c ≤ n₂ := hc
        simp only [List.map_nil, ValidIvs]
        omega
      | cons x xs ihx =>
        rcases x with ⟨a, b, r⟩
        intro c ⟨h1, h2, h3⟩
        simp only [List.map_cons, ValidIvs]
        exact ⟨by omega, by omega, ihx b h3⟩
    cases ivs₂ with
    | nil =>
      simp only [List.map_nil, ValidIvs]
      omega
    | cons x xs =>
      rcases x with ⟨a, b, r⟩
      have ha_le : 0 ≤ a := hv₂.1
      have hab_le : a ≤ b := hv₂.2.1
      simp only [List.map_cons, ValidIvs]
      exact ⟨by omega, by omega, hshift xs b hv₂.2.2⟩
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, rep⟩
    intro ivs₂ cur ⟨h1, h2, hval⟩ hv₂
    exact ⟨h1, h2, ih ivs₂ hi hval hv₂⟩

private lemma replaceIvsAux_uPow (u : List Bool) (hu : 0 < u.length) (E : ℕ) :
    ∀ (ivs : List (ℕ × ℕ × ℕ)) (cur : ℕ),
      cur ≤ E * u.length →
      cur % u.length = 0 →
      ValidIvs (E * u.length) cur (toRep u ivs) →
      (∀ x ∈ ivs, x.1 % u.length = 0 ∧ x.2.1 % u.length = 0) →
      replaceIvsAux (uPow u E) cur (toRep u ivs) =
        uPow u ((E - cur / u.length) -
          (ivs.map fun x => (x.2.1 - x.1) / u.length).sum +
          (ivs.map fun x => x.2.2).sum) := by
  intro ivs
  induction ivs with
  | nil =>
    intro cur hle hmod _ _
    simp only [toRep_nil, replaceIvsAux, List.map_nil, List.sum_nil, Nat.sub_zero, add_zero]
    have hcur_eq : (cur / u.length) * u.length = cur := div_mul_eq_of_mod_zero hmod
    have hq_le : cur / u.length ≤ E :=
      Nat.le_of_mul_le_mul_right (by omega : (cur / u.length) * u.length ≤ E * u.length) hu
    have h1 := drop_take_uPow u E (cur / u.length) (E - cur / u.length) (by omega)
    rw [hcur_eq] at h1
    have htake : ((uPow u E).drop cur).take ((E - cur / u.length) * u.length) = (uPow u E).drop cur := by
      apply List.take_of_length_le
      rw [List.length_drop, uPow_length, Nat.sub_mul, hcur_eq]
    rw [htake] at h1
    exact h1
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, f⟩
    intro cur hle hmod hval0 hall
    rcases hval0 with ⟨h1, h2, hval⟩
    change cur ≤ lo at h1
    change lo ≤ hi at h2
    have ⟨hlo_mod, hhi_mod⟩ := hall (lo, hi, f) (List.mem_cons_self ..)
    change lo % u.length = 0 at hlo_mod
    change hi % u.length = 0 at hhi_mod
    have hhi_le : hi ≤ E * u.length := validIvs_le_end hval
    have hcur_eq : (cur / u.length) * u.length = cur := div_mul_eq_of_mod_zero hmod
    have hlo_eq : (lo / u.length) * u.length = lo := div_mul_eq_of_mod_zero hlo_mod
    have hhi_eq : (hi / u.length) * u.length = hi := div_mul_eq_of_mod_zero hhi_mod
    have hq1 : cur / u.length ≤ lo / u.length := Nat.div_le_div_right h1
    have hq2 : lo / u.length ≤ hi / u.length := Nat.div_le_div_right h2
    have hq3 : hi / u.length ≤ E :=
      Nat.le_of_mul_le_mul_right (by omega : (hi / u.length) * u.length ≤ E * u.length) hu
    have hseg : ((uPow u E).drop cur).take (lo - cur) = uPow u (lo / u.length - cur / u.length) := by
      have hsub : lo - cur = (lo / u.length - cur / u.length) * u.length := by
        rw [Nat.sub_mul, hlo_eq, hcur_eq]
      rw [hsub]
      have hdt := drop_take_uPow u E (cur / u.length) (lo / u.length - cur / u.length) (by omega)
      rwa [hcur_eq] at hdt
    have htail := ih hi hhi_le hhi_mod hval (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    have hsum_le : (tl.map fun x => (x.2.1 - x.1) / u.length).sum ≤ E - hi / u.length := by
      clear ih htail hseg
      have haux : ∀ (l : List (ℕ × ℕ × ℕ)) (c : ℕ),
          c ≤ E * u.length → c % u.length = 0 →
          ValidIvs (E * u.length) c (toRep u l) →
          (∀ x ∈ l, x.1 % u.length = 0 ∧ x.2.1 % u.length = 0) →
          (l.map fun x => (x.2.1 - x.1) / u.length).sum ≤ E - c / u.length := by
        intro l
        induction l with
        | nil => intro c _ _ _ _; simp
        | cons y ys ihy =>
          rcases y with ⟨a, b, r⟩
          intro c hc hcm hvb0 hally
          rcases hvb0 with ⟨ha1, ha2, hvb⟩
          change c ≤ a at ha1; change a ≤ b at ha2
          have ⟨ham, hbm⟩ := hally (a, b, r) (List.mem_cons_self ..)
          change a % u.length = 0 at ham; change b % u.length = 0 at hbm
          have hb_le : b ≤ E * u.length := validIvs_le_end hvb
          have hih := ihy b hb_le hbm hvb (fun x hx => hally x (List.mem_cons_of_mem _ hx))
          have hae : (a / u.length) * u.length = a := div_mul_eq_of_mod_zero ham
          have hbe : (b / u.length) * u.length = b := div_mul_eq_of_mod_zero hbm
          have hdiv_sub : (b - a) / u.length = b / u.length - a / u.length := by
            have hsub : b - a = (b / u.length - a / u.length) * u.length := by
              rw [Nat.sub_mul, hbe, hae]
            rw [hsub, Nat.mul_div_cancel _ hu]
          have hca : c / u.length ≤ a / u.length := Nat.div_le_div_right ha1
          have hab : a / u.length ≤ b / u.length := Nat.div_le_div_right ha2
          have hbE : b / u.length ≤ E :=
            Nat.le_of_mul_le_mul_right (by omega : (b / u.length) * u.length ≤ E * u.length) hu
          simp only [List.map_cons, List.sum_cons, hdiv_sub]
          omega
      exact haux tl hi hhi_le hhi_mod hval (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    have hdiv_hd : (hi - lo) / u.length = hi / u.length - lo / u.length := by
      have hsub : hi - lo = (hi / u.length - lo / u.length) * u.length := by
        rw [Nat.sub_mul, hhi_eq, hlo_eq]
      rw [hsub, Nat.mul_div_cancel _ hu]
    rw [toRep_cons]
    simp only [replaceIvsAux, List.map_cons, List.sum_cons]
    rw [hseg, htail, ← uPow_add, ← uPow_add]
    congr 1
    rw [hdiv_hd]
    omega

private lemma replaceIvsAux_split_at (w : List Bool) (hi : ℕ) (hhi : hi ≤ w.length) :
    ∀ (ivs₁ ivs₂ : List (ℕ × ℕ × List Bool)) (cur : ℕ),
      ValidIvs hi cur ivs₁ →
      ValidIvs w.length hi ivs₂ →
      replaceIvsAux w cur (ivs₁ ++ ivs₂) =
        replaceIvsAux (w.take hi) cur ivs₁ ++ replaceIvsAux w hi ivs₂ := by
  intro ivs₁
  induction ivs₁ with
  | nil =>
    intro ivs₂ cur hcur hv₂
    have hcur_le : cur ≤ hi := hcur
    simp only [List.nil_append, replaceIvsAux]
    cases ivs₂ with
    | nil =>
      simp only [replaceIvsAux]
      have hlen : (w.take hi).length = hi := by simp [hhi]
      conv_lhs => rw [← List.take_append_drop hi w, List.drop_append_of_le_length (by omega)]
    | cons hd tl =>
      rcases hd with ⟨lo, hi', rep⟩
      simp only [replaceIvsAux]
      have hlo : hi ≤ lo := hv₂.1
      have h1 : (w.drop cur).take (lo - cur) = (w.take hi).drop cur ++ (w.drop hi).take (lo - hi) := by
        have hsplit : lo - cur = (hi - cur) + (lo - hi) := by omega
        rw [hsplit, List.take_add, List.drop_drop]
        have hsum : cur + (hi - cur) = hi := by omega
        rw [hsum]
        congr 1
        rw [List.drop_take]
      rw [h1]
      simp [List.append_assoc]
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi', rep⟩
    intro ivs₂ cur ⟨h1, h2, hval⟩ hv₂
    have hhi'_le : hi' ≤ hi := validIvs_le_end hval
    simp only [List.cons_append, replaceIvsAux]
    have hpref : (w.drop cur).take (lo - cur) = ((w.take hi).drop cur).take (lo - cur) := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hpref, ih ivs₂ hi' hval hv₂]
    simp [List.append_assoc]

private lemma replaceIvsAux_slice_shift (w : List Bool) (Lo Hi : ℕ) :
    ∀ (ivs : List (ℕ × ℕ × List Bool)) (cur : ℕ),
      Lo ≤ cur →
      ValidIvs Hi cur ivs →
      replaceIvsAux (w.take Hi) cur ivs =
        replaceIvsAux ((w.drop Lo).take (Hi - Lo)) (cur - Lo)
          (ivs.map fun x => (x.1 - Lo, x.2.1 - Lo, x.2.2)) := by
  intro ivs
  induction ivs with
  | nil =>
    intro cur hlo _
    simp only [List.map_nil, replaceIvsAux]
    rw [List.drop_take, List.drop_take, List.drop_drop]
    have h1 : Lo + (cur - Lo) = cur := by omega
    have h2 : Hi - Lo - (cur - Lo) = Hi - cur := by omega
    rw [h1, h2]
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, rep⟩
    intro cur hlo ⟨h1, h2, hval⟩
    have hhi_le : hi ≤ Hi := validIvs_le_end hval
    simp only [List.map_cons, replaceIvsAux]
    have hpref : ((w.take Hi).drop cur).take (lo - cur) =
        ((((w.drop Lo).take (Hi - Lo)).drop (cur - Lo)).take (lo - Lo - (cur - Lo))) := by
      rw [List.drop_take, List.drop_take, List.drop_drop, List.take_take, List.take_take]
      have ha : Lo + (cur - Lo) = cur := by omega
      have hb : lo - Lo - (cur - Lo) = lo - cur := by omega
      have hc : min (lo - cur) (Hi - cur) = lo - cur := by omega
      have hd' : min (lo - cur) (Hi - Lo - (cur - Lo)) = lo - cur := by omega
      rw [ha, hb, hc, hd']
    rw [hpref, ih hi (by omega) hval]

private lemma validIvs_shift_down {u : List Bool} (Lo Hi : ℕ) :
    ∀ (ivs : List (ℕ × ℕ × ℕ)) (cur : ℕ),
      Lo ≤ cur →
      ValidIvs Hi cur (toRep u ivs) →
      ValidIvs (Hi - Lo) (cur - Lo) (toRep u (ivs.map fun x => (x.1 - Lo, x.2.1 - Lo, x.2.2))) := by
  intro ivs
  induction ivs with
  | nil =>
    intro cur hlo hval
    have hcur_le : cur ≤ Hi := hval
    simp only [List.map_nil, toRep_nil, ValidIvs]
    omega
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi, f⟩
    intro cur hlo hval0
    rcases hval0 with ⟨h1, h2, hval⟩
    change cur ≤ lo at h1
    change lo ≤ hi at h2
    simp only [List.map_cons, toRep_cons, ValidIvs]
    exact ⟨by omega, by omega, ih hi (by omega) hval⟩

private lemma validIvs_concat {len b : ℕ} :
    ∀ (l1 l2 : List (ℕ × ℕ × List Bool)) (a c0 : ℕ),
      c0 ≤ a → a ≤ b → ValidIvs b a l1 → ValidIvs len b l2 → ValidIvs len c0 (l1 ++ l2) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 a c0 hc0 hab _ hl2
    simp only [List.nil_append]
    cases l2 with
    | nil => exact le_trans hc0 (le_trans hab hl2)
    | cons y ys =>
      rcases y with ⟨p, q, r⟩
      exact ⟨le_trans hc0 (le_trans hab hl2.1), hl2.2.1, hl2.2.2⟩
  | cons y ys ihy =>
    rcases y with ⟨p, q, r⟩
    intro l2 a c0 hc0 _ ⟨hap, hpq, hvys⟩ hl2
    have hq_le : q ≤ b := validIvs_le_end hvys
    exact ⟨le_trans hc0 hap, hpq, ihy l2 q q (le_refl _) hq_le hvys hl2⟩

private lemma replaceIvsAux_group (u w : List Bool) (hu : 0 < u.length) :
    ∀ (outer : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) (cur : ℕ),
      ValidIvs w.length cur (outer.map fun x => (x.1, x.2.1, [])) →
      (∀ x ∈ outer,
        (x.2.1 - x.1) % u.length = 0 ∧
        (w.drop x.1).take (x.2.1 - x.1) = uPow u ((x.2.1 - x.1) / u.length) ∧
        ValidIvs x.2.1 x.1 (toRep u x.2.2) ∧
        ∀ y ∈ x.2.2, x.1 ≤ y.1 ∧ (y.1 - x.1) % u.length = 0 ∧ (y.2.1 - x.1) % u.length = 0) →
      replaceIvsAux w cur (toRep u (outer.flatMap fun x => x.2.2)) =
        replaceIvsAux w cur (outer.map fun x =>
          (x.1, x.2.1, uPow u ((x.2.1 - x.1) / u.length -
            (x.2.2.map fun y => (y.2.1 - y.1) / u.length).sum +
            (x.2.2.map fun y => y.2.2).sum))) := by
  intro outer
  induction outer with
  | nil =>
    intro cur _ _
    simp [toRep_nil, replaceIvsAux]
  | cons hd tl ih =>
    rcases hd with ⟨Lo, Hi, inner⟩
    intro cur hval0 hall
    rcases hval0 with ⟨hcurLo, hLoHi, hvalTl⟩
    change cur ≤ Lo at hcurLo
    change Lo ≤ Hi at hLoHi
    have ⟨hmod_outer, hslice_outer, hval_inner, hall_inner⟩ := hall (Lo, Hi, inner) (List.mem_cons_self ..)
    change (Hi - Lo) % u.length = 0 at hmod_outer
    change (w.drop Lo).take (Hi - Lo) = uPow u ((Hi - Lo) / u.length) at hslice_outer
    change ValidIvs Hi Lo (toRep u inner) at hval_inner
    have hHi_le : Hi ≤ w.length := validIvs_le_end hvalTl
    have hval_flat_tl : ValidIvs w.length Hi (toRep u (tl.flatMap fun x => x.2.2)) := by
      clear ih hslice_outer hval_inner hall_inner
      have haux : ∀ (l : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) (c : ℕ),
          ValidIvs w.length c (l.map fun x => (x.1, x.2.1, [])) →
          (∀ x ∈ l, ValidIvs x.2.1 x.1 (toRep u x.2.2)) →
          ValidIvs w.length c (toRep u (l.flatMap fun x => x.2.2)) := by
        intro l
        induction l with
        | nil => intro c hc _; simpa [toRep_nil, ValidIvs] using hc
        | cons x xs ihx =>
          rcases x with ⟨a, b, ins⟩
          intro c ⟨hca, hab, hvb⟩ hvs
          change c ≤ a at hca; change a ≤ b at hab
          have hvins : ValidIvs b a (toRep u ins) := hvs (a, b, ins) (List.mem_cons_self ..)
          have hvt : ValidIvs w.length b (toRep u (xs.flatMap fun z => z.2.2)) :=
            ihx b hvb (fun z hz => hvs z (List.mem_cons_of_mem _ hz))
          rw [List.flatMap_cons, toRep_append]
          exact validIvs_concat _ _ a c hca hab hvins hvt
      exact haux tl Hi hvalTl (fun x hx => (hall x (List.mem_cons_of_mem _ hx)).2.2.1)
    have hval_inner_cur : ValidIvs Hi cur (toRep u inner) := by
      cases inner with
      | nil =>
        simp only [toRep_nil, ValidIvs]
        omega
      | cons y ys =>
        rcases y with ⟨lo, hi, f⟩
        exact ⟨le_trans hcurLo hval_inner.1, hval_inner.2.1, hval_inner.2.2⟩
    rw [List.flatMap_cons, toRep_append]
    rw [replaceIvsAux_split_at w Hi hHi_le _ _ cur hval_inner_cur hval_flat_tl]
    have hhead_split : replaceIvsAux (w.take Hi) cur (toRep u inner) =
        (w.drop cur).take (Lo - cur) ++ replaceIvsAux (w.take Hi) Lo (toRep u inner) := by
      have hpref_split : replaceIvsAux (w.take Hi) cur ([] ++ toRep u inner) =
          replaceIvsAux ((w.take Hi).take Lo) cur [] ++ replaceIvsAux (w.take Hi) Lo (toRep u inner) :=
        replaceIvsAux_split_at (w.take Hi) Lo (by simp; omega) [] (toRep u inner) cur hcurLo
          (by simpa [List.length_take, Nat.min_eq_left hHi_le] using hval_inner)
      simp only [List.nil_append, replaceIvsAux] at hpref_split
      rw [hpref_split]
      congr 1
      rw [List.take_take, Nat.min_eq_left hLoHi, List.drop_take]
    rw [hhead_split]
    rw [replaceIvsAux_slice_shift w Lo Hi (toRep u inner) Lo (le_refl _) hval_inner]
    rw [Nat.sub_self, hslice_outer]
    have hmap_toRep : (toRep u inner).map (fun x => (x.1 - Lo, x.2.1 - Lo, x.2.2)) =
        toRep u (inner.map fun x => (x.1 - Lo, x.2.1 - Lo, x.2.2)) := by
      simp [toRep, List.map_map]
    rw [hmap_toRep]
    have hE_mul : (Hi - Lo) / u.length * u.length = Hi - Lo := div_mul_eq_of_mod_zero hmod_outer
    have hval_shifted : ValidIvs ((Hi - Lo) / u.length * u.length) 0
        (toRep u (inner.map fun x => (x.1 - Lo, x.2.1 - Lo, x.2.2))) := by
      rw [hE_mul]
      simpa [Nat.sub_self] using validIvs_shift_down (u := u) Lo Hi inner Lo (le_refl _) hval_inner
    have hall_shifted : ∀ x ∈ inner.map (fun y => (y.1 - Lo, y.2.1 - Lo, y.2.2)),
        x.1 % u.length = 0 ∧ x.2.1 % u.length = 0 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have ⟨_, h1, h2⟩ := hall_inner y hy
      exact ⟨h1, h2⟩
    rw [replaceIvsAux_uPow u hu ((Hi - Lo) / u.length) _ 0 (Nat.zero_le _) (Nat.zero_mod _)
      hval_shifted hall_shifted]
    have hsum1 : ((inner.map fun x => (x.1 - Lo, x.2.1 - Lo, x.2.2)).map
        fun x => (x.2.1 - x.1) / u.length).sum =
        (inner.map fun y => (y.2.1 - y.1) / u.length).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro y hy
      have hlo_le : Lo ≤ y.1 := (hall_inner y hy).1
      have hmem_rep : (y.1, y.2.1, uPow u y.2.2) ∈ toRep u inner :=
        List.mem_map.mpr ⟨y, hy, rfl⟩
      have hlo_hi_y : y.1 ≤ y.2.1 := (validIvs_mem_le hval_inner _ hmem_rep).2.1
      simp only [Function.comp_apply]
      congr 1
      omega
    have hsum2 : ((inner.map fun x => (x.1 - Lo, x.2.1 - Lo, x.2.2)).map fun x => x.2.2).sum =
        (inner.map fun y => y.2.2).sum := by
      rw [List.map_map]
      rfl
    rw [Nat.zero_div, Nat.sub_zero, hsum1, hsum2]
    have htl := ih Hi hvalTl (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    rw [htl]
    simp only [List.map_cons, replaceIvsAux, List.append_assoc]


/-! ### Part 3A: Coalesce and Substitution Length Lemmas -/

private lemma evalSegs_coalesce (σ : ℕ → List Bool) (s : List Sym) :
    evalSegs σ (coalesce s) = subst σ s := by
  induction s with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | var i =>
      simp only [coalesce, evalSegs, List.map_cons, evalSeg, List.flatten_cons, subst,
        List.flatMap_cons]
      exact congrArg (σ i ++ ·) ih
    | letter c =>
      have hsub : subst σ (.letter c :: rest) = c :: subst σ rest := rfl
      rw [hsub]
      simp only [coalesce]
      cases hc : coalesce rest with
      | nil =>
        simp only [evalSegs, List.map_cons, List.map_nil, evalSeg, List.flatten_cons,
          List.flatten_nil, List.append_nil]
        rw [hc] at ih
        simp only [evalSegs, List.map_nil, List.flatten_nil] at ih
        rw [← ih]
      | cons hd tl =>
        cases hd with
        | inl cs =>
          simp only [evalSegs, List.map_cons, evalSeg, List.flatten_cons] at ih ⊢
          rw [hc] at ih
          simp only [List.map_cons, evalSeg, List.flatten_cons] at ih
          rw [List.cons_append, ih]
        | inr j =>
          simp only [evalSegs, List.map_cons, evalSeg, List.flatten_cons, List.singleton_append]
          rw [hc] at ih
          simp only [evalSegs, List.map_cons, evalSeg, List.flatten_cons] at ih
          rw [ih]

private lemma varCount_coalesce (s : List Sym) :
    (coalesce s).countP Sum.isRight = varCountSym s := by
  induction s with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | var i =>
      simp only [coalesce, List.countP_cons, Sum.isRight_inr, ↓reduceIte, varCountSym,
        List.filterMap_cons, List.length_cons]
      exact congrArg (· + 1) ih
    | letter c =>
      simp only [coalesce, varCountSym, List.filterMap_cons] at ih ⊢
      cases hc : coalesce rest with
      | nil =>
        rw [hc] at ih
        simpa [varCountSym] using ih
      | cons hd tl =>
        cases hd with
        | inl cs =>
          rw [hc] at ih
          simpa [varCountSym] using ih
        | inr j =>
          rw [hc] at ih
          simpa [varCountSym] using ih

private lemma noAdjInl_tail {a b : List Bool ⊕ ℕ} {rest : List (List Bool ⊕ ℕ)}
    (h : NoAdjInl (a :: b :: rest)) : NoAdjInl (b :: rest) := by
  cases a with
  | inl _ => cases b with
    | inl _ => exact False.elim h
    | inr _ => exact h
  | inr _ => cases b <;> exact h

private lemma noAdjInl_coalesce (s : List Sym) : NoAdjInl (coalesce s) := by
  induction s with
  | nil => trivial
  | cons a rest ih =>
    cases a with
    | var i =>
      simp only [coalesce]
      cases hc : coalesce rest with
      | nil => trivial
      | cons b bs =>
        rw [hc] at ih
        cases b <;> exact ih
    | letter c =>
      simp only [coalesce]
      cases hc : coalesce rest with
      | nil => trivial
      | cons b bs =>
        rw [hc] at ih
        cases b with
        | inl cs =>
          cases bs with
          | nil => trivial
          | cons d ds =>
            cases d with
            | inl _ => exact ih
            | inr _ => exact ih
        | inr j =>
          exact ih

private lemma length_le_of_noAdjInl :
    ∀ xs : List (List Bool ⊕ ℕ), NoAdjInl xs → xs.length ≤ 2 * xs.countP Sum.isRight + 1
  | [], _ => by simp
  | [_], _ => by simp
  | .inl _ :: .inl _ :: _, h => False.elim h
  | .inl _ :: .inr j :: rest, h => by
    have hrest : rest.length ≤ 2 * rest.countP Sum.isRight + 1 := by
      cases rest with
      | nil => simp
      | cons b bs =>
        exact length_le_of_noAdjInl (b :: bs) (noAdjInl_tail h)
    simp only [List.length_cons, List.countP_cons, Sum.isRight_inl, Sum.isRight_inr,
      Bool.false_eq_true, ↓reduceIte]
    omega
  | .inr i :: b :: rest, h => by
    have ih := length_le_of_noAdjInl (b :: rest) (noAdjInl_tail h)
    simp only [List.length_cons, List.countP_cons, Sum.isRight_inr, ↓reduceIte] at ih ⊢
    omega

private lemma length_coalesce_le (s : List Sym) :
    (coalesce s).length ≤ 2 * varCountSym s + 1 := by
  rw [← varCount_coalesce]
  exact length_le_of_noAdjInl (coalesce s) (noAdjInl_coalesce s)

private lemma constLen_coalesce_le (s : List Sym) :
    ∀ cs, Sum.inl cs ∈ coalesce s → cs.length ≤ s.length := by
  induction s with
  | nil => intro cs h; cases h
  | cons a rest ih =>
    cases a with
    | var i =>
      intro cs h
      simp only [coalesce, List.mem_cons, reduceCtorEq, false_or] at h
      exact Nat.le_succ_of_le (ih cs h)
    | letter c =>
      intro cs h
      simp only [coalesce] at h
      cases hc : coalesce rest with
      | nil =>
        rw [hc] at h
        simp only [List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false] at h
        subst h
        simp
      | cons hd tl =>
        rw [hc] at h
        cases hd with
        | inl cs' =>
          simp only [List.mem_cons, Sum.inl.injEq] at h
          rcases h with rfl | hmem
          · have hle := ih cs' (by rw [hc]; exact List.mem_cons_self ..)
            simp; omega
          · exact Nat.le_succ_of_le (ih cs (by rw [hc]; exact List.mem_cons_of_mem _ hmem))
        | inr j =>
          simp only [List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or] at h
          rcases h with rfl | hmem
          · simp
          · exact Nat.le_succ_of_le (ih cs (by rw [hc]; exact List.mem_cons_of_mem _ hmem))

private lemma mem_var_coalesce (s : List Sym) (i : ℕ) :
    Sum.inr i ∈ coalesce s ↔ Sym.var i ∈ s := by
  induction s with
  | nil => simp [coalesce]
  | cons a rest ih =>
    cases a with
    | var j =>
      simp [coalesce, ih]
    | letter c =>
      simp only [coalesce, List.mem_cons, reduceCtorEq, false_or]
      cases hc : coalesce rest with
      | nil =>
        rw [hc] at ih
        simpa using ih
      | cons hd tl =>
        cases hd with
        | inl cs =>
          rw [hc] at ih
          simpa using ih
        | inr j =>
          rw [hc] at ih
          simpa using ih

private lemma subst_append (σ : ℕ → List Bool) (a b : List Sym) :
    subst σ (a ++ b) = subst σ a ++ subst σ b := by
  simp [subst, List.flatMap_append]

private lemma subst_cons_letter (σ : ℕ → List Bool) (c : Bool) (rest : List Sym) :
    subst σ (Sym.letter c :: rest) = c :: subst σ rest := rfl

private lemma subst_cons_var (σ : ℕ → List Bool) (j : ℕ) (rest : List Sym) :
    subst σ (Sym.var j :: rest) = σ j ++ subst σ rest := rfl

private lemma subst_length_le_of_le (σ τ : ℕ → List Bool) (s : List Sym)
    (hle : ∀ j, (τ j).length ≤ (σ j).length) :
    (subst τ s).length ≤ (subst σ s).length := by
  induction s with
  | nil => simp [subst]
  | cons a rest ih =>
    cases a with
    | letter c =>
      rw [subst_cons_letter, subst_cons_letter, List.length_cons, List.length_cons]
      omega
    | var j =>
      rw [subst_cons_var, subst_cons_var, List.length_append, List.length_append]
      exact Nat.add_le_add (hle j) ih

private lemma subst_length_lt_of_le (σ τ : ℕ → List Bool) (s : List Sym)
    (hle : ∀ j, (τ j).length ≤ (σ j).length)
    (hlt : ∃ j, Sym.var j ∈ s ∧ (τ j).length < (σ j).length) :
    (subst τ s).length < (subst σ s).length := by
  induction s with
  | nil => rcases hlt with ⟨_, hm, _⟩; cases hm
  | cons a rest ih =>
    rcases hlt with ⟨j, hj, hjlt⟩
    simp only [List.mem_cons] at hj
    cases a with
    | letter c =>
      rcases hj with h | h
      · cases h
      · rw [subst_cons_letter, subst_cons_letter, List.length_cons, List.length_cons]
        have := ih ⟨j, h, hjlt⟩
        omega
    | var k =>
      rw [subst_cons_var, subst_cons_var, List.length_append, List.length_append]
      rcases hj with h | h
      · cases h
        have hrest := subst_length_le_of_le σ τ rest hle
        omega
      · have hrest := ih ⟨j, h, hjlt⟩
        have hk := hle k
        omega

/-! ### Part 3B: Segment Offsets, SubRun Parent Map, Uncovered Bound, and Rebuild -/

private lemma segPos_zero (ws : List (List Bool)) : segPos ws 0 = 0 := by
  simp [segPos]

private lemma segPos_succ (ws : List (List Bool)) (s : ℕ) (hs : s < ws.length) :
    segPos ws (s + 1) = segPos ws s + ws[s].length := by
  unfold segPos
  rw [List.take_succ_eq_append_getElem hs, List.map_append, List.sum_append]
  simp

private lemma segPos_length (ws : List (List Bool)) :
    segPos ws ws.length = ws.flatten.length := by
  simp [segPos, List.length_flatten]

private lemma segPos_mono (ws : List (List Bool)) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    segPos ws s₁ ≤ segPos ws s₂ := by
  induction h with
  | refl => exact le_refl _
  | @step m hm ih =>
    by_cases hlt : m < ws.length
    · rw [segPos_succ ws m hlt]; omega
    · have h1 : segPos ws (m + 1) = segPos ws m := by
        unfold segPos
        rw [List.take_of_length_le (show ws.length ≤ m + 1 by omega),
          List.take_of_length_le (show ws.length ≤ m by omega)]
      rw [h1]
      exact ih

private lemma segPos_cons_succ (w : List Bool) (ws : List (List Bool)) (s : ℕ) :
    segPos (w :: ws) (s + 1) = w.length + segPos ws s := by
  simp [segPos]

private lemma flatten_drop_take_seg (ws : List (List Bool)) (s : ℕ) (hs : s < ws.length) :
    (ws.flatten.drop (segPos ws s)).take ws[s].length = ws[s] := by
  induction ws generalizing s with
  | nil => simp at hs
  | cons w rest ih =>
    cases s with
    | zero =>
      simp [segPos_zero]
    | succ s' =>
      simp only [segPos_cons_succ, List.flatten_cons, List.getElem_cons_succ]
      rw [List.drop_append]
      simp only [Nat.le_add_right, List.drop_of_length_le, Nat.add_sub_cancel_left, List.nil_append]
      exact ih s' (by simpa using hs)

private lemma hasU_of_seg (u : List Bool) (ws : List (List Bool)) (s : ℕ) (hs : s < ws.length)
    (a' : ℕ) (h : hasU u ws[s] a') :
    hasU u ws.flatten (segPos ws s + a') := by
  have hseg_end : segPos ws s + ws[s].length ≤ ws.flatten.length := by
    rw [← segPos_succ ws s hs, ← segPos_length ws]
    exact segPos_mono ws (by omega)
  refine ⟨by have := h.1; omega, ?_⟩
  have hslice := flatten_drop_take_seg ws s hs
  have h1 : (ws.flatten.drop (segPos ws s + a')).take u.length =
      (((ws.flatten.drop (segPos ws s)).take ws[s].length).drop a').take u.length := by
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by have := h.1; omega)]
  rw [h1, hslice]
  exact h.2

private lemma hasU_seg_of_flatten (u : List Bool) (ws : List (List Bool)) (s : ℕ) (hs : s < ws.length)
    (a : ℕ) (hlo : segPos ws s ≤ a) (hhi : a + u.length ≤ segPos ws s + ws[s].length)
    (h : hasU u ws.flatten a) :
    hasU u ws[s] (a - segPos ws s) := by
  refine ⟨by omega, ?_⟩
  have hslice := flatten_drop_take_seg ws s hs
  rw [← hslice, List.drop_take, List.take_take, List.drop_drop]
  have hsum : segPos ws s + (a - segPos ws s) = a := by omega
  rw [hsum, Nat.min_eq_left (by omega)]
  exact h.2

private lemma flatMap_filter_of_mono {α : Type*} {M : ℕ} (key : α → Fin M) :
    ∀ (xs : List α),
      xs.Pairwise (fun x y => (key x).1 ≤ (key y).1) →
      xs = (List.finRange M).flatMap (fun m => xs.filter (fun x => decide (key x = m))) := by
  have hdiff : ∀ (d k : ℕ), k + d = M →
      ∀ (xs : List α),
        xs.Pairwise (fun x y => (key x).1 ≤ (key y).1) →
        (∀ x ∈ xs, k ≤ (key x).1) →
        xs = ((List.finRange M).drop k).flatMap (fun m => xs.filter (fun x => decide (key x = m))) := by
    intro d
    induction d with
    | zero =>
      intro k heq xs _ hge
      have hkM : k = M := by omega
      subst hkM
      have hnil : xs = [] := by
        cases xs with
        | nil => rfl
        | cons x _ =>
          have h1 := hge x (List.mem_cons_self ..)
          have h2 := (key x).2
          omega
      subst hnil
      simp
    | succ d ih =>
      intro k heq xs hpw hge
      have hk_lt : k < M := by omega
      have hdrop : (List.finRange M).drop k = ⟨k, hk_lt⟩ :: (List.finRange M).drop (k + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
        simp
      rw [hdrop, List.flatMap_cons]
      have hsplit : xs = xs.filter (fun x => decide (key x = ⟨k, hk_lt⟩)) ++
          xs.filter (fun x => decide (key x ≠ ⟨k, hk_lt⟩)) := by
        clear ih hdrop
        induction xs with
        | nil => simp
        | cons x rest ihr =>
          rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
          have hr := ihr htail (fun y hy => hge y (List.mem_cons_of_mem _ hy))
          by_cases hkx : key x = ⟨k, hk_lt⟩
          · simp only [List.filter_cons, hkx, decide_true, ↓reduceIte, ne_eq, not_true_eq_false,
              decide_false, Bool.false_eq_true, List.cons_append]
            exact congrArg (x :: ·) hr
          · have hkx_gt : k < (key x).1 := by
              have h1 := hge x (List.mem_cons_self ..)
              have h2 : (key x).1 ≠ k := fun h => hkx (Fin.ext h)
              omega
            have hnone : rest.filter (fun y => decide (key y = ⟨k, hk_lt⟩)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy
              have hle := hhead y hy
              simp only [decide_eq_true_eq]
              intro heqy
              have : (key y).1 = k := congrArg Fin.val heqy
              omega
            have hall : rest.filter (fun y => decide (key y ≠ ⟨k, hk_lt⟩)) = rest := by
              rw [List.filter_eq_self]
              intro y hy
              have hle := hhead y hy
              simp only [ne_eq, decide_eq_true_eq]
              intro heqy
              have : (key y).1 = k := congrArg Fin.val heqy
              omega
            simp only [List.filter_cons, hkx, decide_false, Bool.false_eq_true, ↓reduceIte,
              ne_eq, not_false_eq_true, decide_true, hnone, hall, List.nil_append]
      conv_lhs => rw [hsplit]
      congr 1
      let suf := xs.filter (fun x => decide (key x ≠ ⟨k, hk_lt⟩))
      have hsuf_pw : suf.Pairwise (fun x y => (key x).1 ≤ (key y).1) := hpw.filter _
      have hsuf_ge : ∀ x ∈ suf, k + 1 ≤ (key x).1 := by
        intro x hx
        have ⟨hmem, hne⟩ := List.mem_filter.mp hx
        have h1 := hge x hmem
        have h2 : (key x).1 ≠ k := by
          simp only [ne_eq, decide_eq_true_eq] at hne
          exact fun h => hne (Fin.ext h)
        omega
      have hih := ih (k + 1) (by omega) suf hsuf_pw hsuf_ge
      change suf = _
      rw [hih]
      apply List.flatMap_congr
      intro m hm
      have hm_gt : k + 1 ≤ m.1 := by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm
        simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]
        omega
      simp only [suf, List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hxm : key x = m
      · have hne : key x ≠ ⟨k, hk_lt⟩ := by
          intro h
          have : m.1 = k := by rw [← hxm, h]
          omega
        simp [hxm]
        rw [← hxm]
        exact hne
      · simp [hxm]
  intro xs hpw
  simpa using hdiff M 0 (by omega) xs hpw (fun _ _ => Nat.zero_le _)

private lemma sum_interval_partition (ws : List (List Bool)) (Lo Hi : ℕ)
    (hLoHi : Lo ≤ Hi) (hHi : Hi ≤ ws.flatten.length) :
    ((List.finRange ws.length).map fun s =>
      min (segPos ws s.1 + ws[s.1].length) Hi - max (segPos ws s.1) Lo).sum = Hi - Lo := by
  induction ws generalizing Lo Hi with
  | nil =>
    simp at hHi ⊢
    omega
  | cons w rest ih =>
    have hfr : List.finRange (w :: rest).length =
        ⟨0, Nat.zero_lt_succ _⟩ :: (List.finRange rest.length).map Fin.succ := by
      simp [List.finRange_succ]
    rw [hfr, List.map_cons, List.sum_cons, List.map_map]
    simp only [segPos_zero, Nat.zero_add, List.getElem_cons_zero]
    have htail_eq : ((List.finRange rest.length).map
        ((fun s : Fin (w :: rest).length =>
          min (segPos (w :: rest) s.1 + (w :: rest)[s.1].length) Hi - max (segPos (w :: rest) s.1) Lo) ∘
          Fin.succ)).sum =
      ((List.finRange rest.length).map fun x : Fin rest.length =>
        min (segPos rest x.1 + rest[x.1].length) (Hi - w.length) -
          max (segPos rest x.1) (Lo - w.length)).sum := by
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, Fin.val_succ, segPos_cons_succ, List.getElem_cons_succ]
      omega
    rw [htail_eq]
    have hHi' : Hi - w.length ≤ rest.flatten.length := by
      simp only [List.flatten_cons, List.length_append] at hHi
      omega
    have hih := ih (Lo - w.length) (Hi - w.length) (by omega) hHi'
    rw [hih]
    omega

private lemma validIvs_of_runs (u w : List Bool) (hprim : IsPrimitive u) (f : ℕ → ℕ) :
    ValidIvs w.length 0 (toRep u ((runs u w).mapIdx fun r x =>
      (x.1 + u.length, x.1 + (x.2 - 1) * u.length, f r))) := by
  have hp : 0 < u.length := hprim.1
  have haux : ∀ (l : List (ℕ × ℕ)) (off cur : ℕ),
      l.Pairwise (fun x y => x.1 + (x.2 - 1) * u.length < y.1) →
      (∀ x ∈ l, IsMaxRun u w x.1 x.2) →
      (∀ x ∈ l, cur ≤ x.1 + u.length) →
      cur ≤ w.length →
      ValidIvs w.length cur (toRep u (l.mapIdx (fun r x =>
        (x.1 + u.length, x.1 + (x.2 - 1) * u.length, f (off + r))))) := by
    intro l
    induction l with
    | nil =>
      intro off cur _ _ _ hcur
      simp [toRep_nil, ValidIvs, hcur]
    | cons hd tl ih =>
      rcases hd with ⟨a, k⟩
      intro off cur hpw hall hge hcur
      rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
      have hm : IsMaxRun u w a k := hall (a, k) (List.mem_cons_self ..)
      have h1 : cur ≤ a + u.length := hge (a, k) (List.mem_cons_self ..)
      have hk_ge : 3 ≤ k := hm.1
      have h2 : a + u.length ≤ a + (k - 1) * u.length := by
        have : 1 * u.length ≤ (k - 1) * u.length := Nat.mul_le_mul_right _ (by omega)
        omega
      have hend_le : a + (k - 1) * u.length ≤ w.length := by
        have := hm.2.1
        have : (k - 1) * u.length ≤ k * u.length := Nat.mul_le_mul_right _ (by omega)
        omega
      have hnext_ge : ∀ x ∈ tl, a + (k - 1) * u.length ≤ x.1 + u.length := by
        intro x hx
        have hlt := hhead x hx
        dsimp only at hlt
        omega
      have hmap_cons : ((a, k) :: tl).mapIdx (fun r x =>
          (x.1 + u.length, x.1 + (x.2 - 1) * u.length, f (off + r))) =
        (a + u.length, a + (k - 1) * u.length, f off) ::
          tl.mapIdx (fun r x => (x.1 + u.length, x.1 + (x.2 - 1) * u.length, f ((off + 1) + r))) := by
        simp only [List.mapIdx_cons, Nat.add_zero]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.getElem_mapIdx, Prod.mk.injEq, true_and]
        exact congrArg f (by omega)
      rw [hmap_cons, toRep_cons]
      refine ⟨h1, h2, ih (off + 1) (a + (k - 1) * u.length) htail
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hnext_ge hend_le⟩
  simpa using haux (runs u w) 0 0 (runs_pairwise_sep u w hprim)
    (fun x hx => (mem_runs_iff u w hp x.1 x.2).mp hx) (fun _ _ => Nat.zero_le _) (Nat.zero_le _)

private lemma validIvs_of_runs_empty (u w : List Bool) (hprim : IsPrimitive u) :
    ValidIvs w.length 0 ((List.finRange (runs u w).length).map fun R =>
      ((runs u w)[R.1].1 + u.length, (runs u w)[R.1].1 + ((runs u w)[R.1].2 - 1) * u.length, [])) := by
  have h1 := validIvs_of_runs u w hprim (fun _ => 0)
  have heq : toRep u ((runs u w).mapIdx fun r x =>
      (x.1 + u.length, x.1 + (x.2 - 1) * u.length, 0)) =
      (List.finRange (runs u w).length).map fun R =>
        ((runs u w)[R.1].1 + u.length, (runs u w)[R.1].1 + ((runs u w)[R.1].2 - 1) * u.length, []) := by
    refine List.ext_getElem (by simp [toRep]) fun i hi1 hi2 => ?_
    simp [toRep, uPow_zero]
  rwa [← heq]

private lemma rebuildWord_orig (u w : List Bool) (hprim : IsPrimitive u) :
    rebuildWord u w (fun r => if h : r < (runs u w).length then (runs u w)[r].2 - 2 else 0) = w := by
  unfold rebuildWord replaceIvs
  have hval := validIvs_of_runs u w hprim
    (fun r => if h : r < (runs u w).length then (runs u w)[r].2 - 2 else 0)
  have hmatch : ∀ x ∈ toRep u ((runs u w).mapIdx fun r x =>
      (x.1 + u.length, x.1 + (x.2 - 1) * u.length,
        if h : r < (runs u w).length then (runs u w)[r].2 - 2 else 0)),
      x.2.2 = (w.drop x.1).take (x.2.1 - x.1) := by
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    simp only [toRep, List.length_map, List.length_mapIdx] at hidx
    simp only [toRep, List.getElem_map, List.getElem_mapIdx, dif_pos hidx]
    have hm : IsMaxRun u w (runs u w)[idx].1 (runs u w)[idx].2 :=
      (mem_runs_iff u w hprim.1 _ _).mp (List.getElem_mem hidx)
    have hsub : (runs u w)[idx].1 + ((runs u w)[idx].2 - 1) * u.length -
        ((runs u w)[idx].1 + u.length) = ((runs u w)[idx].2 - 2) * u.length := by
      have hk := hm.1
      have : ((runs u w)[idx].2 - 1) * u.length = ((runs u w)[idx].2 - 2) * u.length + u.length := by
        have h1 : (runs u w)[idx].2 - 1 = ((runs u w)[idx].2 - 2) + 1 := by omega
        conv_lhs => rw [h1, Nat.succ_mul]
      omega
    rw [hsub]
    exact (maxRun_slice_uPow u w _ _ hm).symm
  simpa using replaceIvsAux_id w _ 0 hval hmatch

private lemma rebuildWord_length (u w : List Bool) (hprim : IsPrimitive u) (f : ℕ → ℕ) :
    (rebuildWord u w f).length +
      ((List.finRange (runs u w).length).map fun r => ((runs u w)[r.1].2 - 2) * u.length).sum =
    w.length +
      ((List.finRange (runs u w).length).map fun r => f r.1 * u.length).sum := by
  have hlen := replaceIvsAux_length w _ 0 (validIvs_of_runs u w hprim f)
  simp only [Nat.sub_zero] at hlen
  have h1 : ((toRep u ((runs u w).mapIdx fun r x =>
      (x.1 + u.length, x.1 + (x.2 - 1) * u.length, f r))).map fun x => x.2.1 - x.1).sum =
    ((List.finRange (runs u w).length).map fun r => ((runs u w)[r.1].2 - 2) * u.length).sum := by
    congr 1
    refine List.ext_getElem (by simp [toRep]) fun i hi1 hi2 => ?_
    simp only [toRep, List.length_map, List.length_mapIdx] at hi1
    simp only [toRep, List.getElem_map, List.getElem_mapIdx, List.getElem_finRange, Fin.val_cast]
    have hm : IsMaxRun u w (runs u w)[i].1 (runs u w)[i].2 :=
      (mem_runs_iff u w hprim.1 _ _).mp (List.getElem_mem hi1)
    have hk := hm.1
    have : ((runs u w)[i].2 - 1) * u.length = ((runs u w)[i].2 - 2) * u.length + u.length := by
      have hsub : (runs u w)[i].2 - 1 = ((runs u w)[i].2 - 2) + 1 := by omega
      conv_lhs => rw [hsub, Nat.succ_mul]
    omega
  have h2 : ((toRep u ((runs u w).mapIdx fun r x =>
      (x.1 + u.length, x.1 + (x.2 - 1) * u.length, f r))).map fun x => x.2.2.length).sum =
    ((List.finRange (runs u w).length).map fun r => f r.1 * u.length).sum := by
    congr 1
    refine List.ext_getElem (by simp [toRep]) fun i hi1 hi2 => ?_
    simp only [toRep, List.getElem_map, List.getElem_mapIdx, List.getElem_finRange,
      Fin.val_cast, uPow_length]
  rw [h1, h2] at hlen
  exact hlen

private lemma rebuildWord_length_le (u w : List Bool) (hprim : IsPrimitive u) (f : ℕ → ℕ)
    (hle : ∀ r (hr : r < (runs u w).length), f r ≤ (runs u w)[r].2 - 2) :
    (rebuildWord u w f).length ≤ w.length := by
  have heq := rebuildWord_length u w hprim f
  have hsum : ((List.finRange (runs u w).length).map fun r => f r.1 * u.length).sum ≤
      ((List.finRange (runs u w).length).map fun r => ((runs u w)[r.1].2 - 2) * u.length).sum := by
    have haux : ∀ (l : List (Fin (runs u w).length)),
        (l.map fun r => f r.1 * u.length).sum ≤
        (l.map fun r => ((runs u w)[r.1].2 - 2) * u.length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (hle a.1 a.2)) ih
    exact haux _
  omega

private lemma rebuildWord_length_lt (u w : List Bool) (hprim : IsPrimitive u) (f : ℕ → ℕ)
    (hle : ∀ r (hr : r < (runs u w).length), f r ≤ (runs u w)[r].2 - 2)
    (hlt : ∃ r, ∃ hr : r < (runs u w).length, f r < (runs u w)[r].2 - 2) :
    (rebuildWord u w f).length < w.length := by
  have heq := rebuildWord_length u w hprim f
  obtain ⟨r0, hr0, hlt0⟩ := hlt
  have hsum : ((List.finRange (runs u w).length).map fun r => f r.1 * u.length).sum <
      ((List.finRange (runs u w).length).map fun r => ((runs u w)[r.1].2 - 2) * u.length).sum := by
    have haux : ∀ (l : List (Fin (runs u w).length)),
        (⟨r0, hr0⟩ ∈ l) →
        (l.map fun r => f r.1 * u.length).sum <
        (l.map fun r => ((runs u w)[r.1].2 - 2) * u.length).sum := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons a rest ih =>
        intro hm
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hm with rfl | hmem
        · have hlt1 : f r0 * u.length < ((runs u w)[r0].2 - 2) * u.length :=
            Nat.mul_lt_mul_of_pos_right hlt0 hprim.1
          have hle2 : (rest.map fun r => f r.1 * u.length).sum ≤
              (rest.map fun r => ((runs u w)[r.1].2 - 2) * u.length).sum := by
            clear ih hm
            induction rest with
            | nil => simp
            | cons b bs ihb =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (Nat.mul_le_mul_right _ (hle b.1 b.2)) ihb
          dsimp only at *
          omega
        · have hle1 : f a.1 * u.length ≤ ((runs u w)[a.1].2 - 2) * u.length :=
            Nat.mul_le_mul_right _ (hle a.1 a.2)
          have hlt2 := ih hmem
          omega
    exact haux _ (List.mem_finRange ⟨r0, hr0⟩)
  omega

private lemma replaceIvs_flatten (ws : List (List Bool))
    (f : Fin ws.length → List (ℕ × ℕ × List Bool))
    (hf : ∀ s, ValidIvs ws[s.1].length 0 (f s)) :
    ((List.finRange ws.length).map fun s => replaceIvs ws[s.1] (f s)).flatten =
      replaceIvs ws.flatten ((List.finRange ws.length).flatMap fun s =>
        (f s).map fun x => (segPos ws s.1 + x.1, segPos ws s.1 + x.2.1, x.2.2)) ∧
    ValidIvs ws.flatten.length 0 ((List.finRange ws.length).flatMap fun s =>
      (f s).map fun x => (segPos ws s.1 + x.1, segPos ws s.1 + x.2.1, x.2.2)) := by
  induction ws with
  | nil =>
    simp [replaceIvs, replaceIvsAux, ValidIvs]
  | cons w rest ih =>
    have hfr : List.finRange (w :: rest).length =
        ⟨0, Nat.zero_lt_succ _⟩ :: (List.finRange rest.length).map Fin.succ := by
      simp [List.finRange_succ]
    let f' : Fin rest.length → List (ℕ × ℕ × List Bool) := fun s => f s.succ
    have hf' : ∀ s, ValidIvs rest[s.1].length 0 (f' s) := fun s => hf s.succ
    obtain ⟨ih_eq, ih_val⟩ := ih f' hf'
    have h0_val : ValidIvs w.length 0 (f ⟨0, Nat.zero_lt_succ _⟩) := hf ⟨0, Nat.zero_lt_succ _⟩
    have hmap_head : (f ⟨0, Nat.zero_lt_succ _⟩).map
        (fun x => (segPos (w :: rest) 0 + x.1, segPos (w :: rest) 0 + x.2.1, x.2.2)) =
        f ⟨0, Nat.zero_lt_succ _⟩ := by
      simp [segPos_zero]
    have hmap_tail : ((List.finRange rest.length).map Fin.succ).flatMap
        (fun s => (f s).map fun x =>
          (segPos (w :: rest) s.1 + x.1, segPos (w :: rest) s.1 + x.2.1, x.2.2)) =
        (((List.finRange rest.length).flatMap fun s =>
          (f' s).map fun x => (segPos rest s.1 + x.1, segPos rest s.1 + x.2.1, x.2.2))).map
          fun x => (w.length + x.1, w.length + x.2.1, x.2.2) := by
      rw [List.flatMap_map, List.map_flatMap]
      apply List.flatMap_congr
      intro s _
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      simp [segPos_cons_succ, Nat.add_assoc]
    constructor
    · rw [hfr, List.map_cons, List.flatten_cons, List.flatMap_cons, hmap_head, hmap_tail]
      simp only [List.getElem_cons_zero, List.flatten_cons]
      have htail_lhs : ((List.map Fin.succ (List.finRange rest.length)).map
          fun s : Fin (w :: rest).length => replaceIvs (w :: rest)[s.1] (f s)).flatten =
          ((List.finRange rest.length).map fun s => replaceIvs rest[s.1] (f' s)).flatten := by
        rw [List.map_map]
        rfl
      rw [htail_lhs, ih_eq]
      exact (replaceIvsAux_append w rest.flatten _ _ 0 h0_val ih_val).symm
    · rw [hfr, List.flatMap_cons, hmap_head, hmap_tail, List.flatten_cons, List.length_append]
      exact validIvs_append _ _ 0 h0_val ih_val

private lemma validIvs_uPow_sum_le (u : List Bool) (hu : 0 < u.length) (Lo Hi : ℕ)
    (_hmod : (Hi - Lo) % u.length = 0) (ivs : List (ℕ × ℕ × ℕ))
    (hval : ValidIvs Hi Lo (toRep u ivs))
    (halign : ∀ x ∈ ivs, Lo ≤ x.1 ∧ (x.1 - Lo) % u.length = 0 ∧ (x.2.1 - Lo) % u.length = 0) :
    (ivs.map fun x => (x.2.1 - x.1) / u.length).sum ≤ (Hi - Lo) / u.length := by
  have haux : ∀ (l : List (ℕ × ℕ × ℕ)) (cur : ℕ),
      Lo ≤ cur → (cur - Lo) % u.length = 0 →
      ValidIvs Hi cur (toRep u l) →
      (∀ x ∈ l, Lo ≤ x.1 ∧ (x.1 - Lo) % u.length = 0 ∧ (x.2.1 - Lo) % u.length = 0) →
      (l.map fun x => (x.2.1 - x.1) / u.length).sum ≤ (Hi - Lo) / u.length - (cur - Lo) / u.length := by
    intro l
    induction l with
    | nil => intro cur _ _ _ _; simp
    | cons hd tl ih =>
      rcases hd with ⟨a, b, r⟩
      intro cur hlocur hcurm hval0 hall
      rcases hval0 with ⟨hca, hab, hvtl⟩
      change cur ≤ a at hca; change a ≤ b at hab
      have ⟨hloa, ham, hbm⟩ := hall (a, b, r) (List.mem_cons_self ..)
      change Lo ≤ a at hloa; change (a - Lo) % u.length = 0 at ham; change (b - Lo) % u.length = 0 at hbm
      have hb_le : b ≤ Hi := validIvs_le_end hvtl
      have hih := ih b (by omega) hbm hvtl (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hae : ((a - Lo) / u.length) * u.length = a - Lo := div_mul_eq_of_mod_zero ham
      have hbe : ((b - Lo) / u.length) * u.length = b - Lo := div_mul_eq_of_mod_zero hbm
      have hdiv_sub : (b - a) / u.length = (b - Lo) / u.length - (a - Lo) / u.length := by
        have hsub : b - a = ((b - Lo) / u.length - (a - Lo) / u.length) * u.length := by
          rw [Nat.sub_mul, hbe, hae]; omega
        rw [hsub, Nat.mul_div_cancel _ hu]
      have h1 : (cur - Lo) / u.length ≤ (a - Lo) / u.length := Nat.div_le_div_right (by omega)
      have h2 : (a - Lo) / u.length ≤ (b - Lo) / u.length := Nat.div_le_div_right (by omega)
      have h3 : (b - Lo) / u.length ≤ (Hi - Lo) / u.length := Nat.div_le_div_right (by omega)
      simp only [List.map_cons, List.sum_cons, hdiv_sub]
      omega
  simpa using haux ivs Lo (le_refl _) (by simp) hval halign

private lemma runs_getElem_isMaxRun (u w : List Bool) (hp : 0 < u.length)
    (i : ℕ) (hi : i < (runs u w).length) :
    IsMaxRun u w (runs u w)[i].1 (runs u w)[i].2 :=
  (mem_runs_iff u w hp _ _).mp (List.getElem_mem hi)

private lemma allSegRuns_nodup (u : List Bool) (ws : List (List Bool)) :
    (allSegRuns u ws).Nodup := by
  unfold allSegRuns
  rw [List.nodup_flatMap]
  refine ⟨fun s _ => (List.nodup_finRange _).map (fun _ _ h => by cases h; rfl), ?_⟩
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
  simp only [List.getElem_finRange]
  intro x hx hy
  obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨r₂, _, h2⟩ := List.mem_map.mp hy
  have h1 : (Fin.cast (List.length_finRange) ⟨i, hi⟩ : Fin ws.length).1 =
      (Fin.cast (List.length_finRange) ⟨j, hj⟩ : Fin ws.length).1 := by
    have := congrArg (fun sr : SegRun u ws => sr.1.1) h2
    exact this.symm
  simp only [Fin.val_cast] at h1
  omega

private lemma parent_uniq_of_spec (u : List Bool) (hprim : IsPrimitive u) (ws : List (List Bool))
    (parent : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → Fin (runs u ws.flatten).length)
    (hparent : ∀ s r,
      (runs u ws.flatten)[(parent s r).1].1 ≤ segPos ws s.1 + (runs u ws[s.1])[r.1].1 ∧
      segPos ws s.1 + (runs u ws[s.1])[r.1].1 + (runs u ws[s.1])[r.1].2 * u.length ≤
        (runs u ws.flatten)[(parent s r).1].1 + (runs u ws.flatten)[(parent s r).1].2 * u.length ∧
      (segPos ws s.1 + (runs u ws[s.1])[r.1].1 - (runs u ws.flatten)[(parent s r).1].1) % u.length = 0)
    (s : Fin ws.length) (r : Fin (runs u ws[s.1]).length) (R : Fin (runs u ws.flatten).length)
    (h1 : (runs u ws.flatten)[R.1].1 ≤ segPos ws s.1 + (runs u ws[s.1])[r.1].1)
    (h2 : segPos ws s.1 + (runs u ws[s.1])[r.1].1 + 2 * u.length ≤
      (runs u ws.flatten)[R.1].1 + (runs u ws.flatten)[R.1].2 * u.length) :
    parent s r = R := by
  have hp : 0 < u.length := hprim.1
  have hp_spec := hparent s r
  have hm' := runs_getElem_isMaxRun u ws[s.1] hp r.1 r.2
  have hm1 := runs_getElem_isMaxRun u ws.flatten hp (parent s r).1 (parent s r).2
  have hm2 := runs_getElem_isMaxRun u ws.flatten hp R.1 R.2
  have hk'2 : 2 * u.length ≤ (runs u ws[s.1])[r.1].2 * u.length :=
    Nat.mul_le_mul_right _ (by have := hm'.1; omega)
  have ⟨ha_eq, _⟩ := maxRun_unique_containing u ws.flatten hprim
    (runs u ws.flatten)[(parent s r).1].1 (runs u ws.flatten)[(parent s r).1].2
    (runs u ws.flatten)[R.1].1 (runs u ws.flatten)[R.1].2
    (segPos ws s.1 + (runs u ws[s.1])[r.1].1) hm1 hm2
    hp_spec.1 (by omega) h1 h2
  have hlt := List.pairwise_iff_getElem.mp (runs_pairwise_lt u ws.flatten)
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · have := hlt _ _ (parent s r).2 R.2 hlt'; omega
  · have := hlt _ _ R.2 (parent s r).2 hgt'; omega

private lemma parent_mono_of_spec (u : List Bool) (hprim : IsPrimitive u) (ws : List (List Bool))
    (parent : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → Fin (runs u ws.flatten).length)
    (hparent : ∀ s r,
      (runs u ws.flatten)[(parent s r).1].1 ≤ segPos ws s.1 + (runs u ws[s.1])[r.1].1 ∧
      segPos ws s.1 + (runs u ws[s.1])[r.1].1 + (runs u ws[s.1])[r.1].2 * u.length ≤
        (runs u ws.flatten)[(parent s r).1].1 + (runs u ws.flatten)[(parent s r).1].2 * u.length ∧
      (segPos ws s.1 + (runs u ws[s.1])[r.1].1 - (runs u ws.flatten)[(parent s r).1].1) % u.length = 0)
    (s₁ : Fin ws.length) (r₁ : Fin (runs u ws[s₁.1]).length)
    (s₂ : Fin ws.length) (r₂ : Fin (runs u ws[s₂.1]).length)
    (hord : s₁.1 < s₂.1 ∨ (s₁ = s₂ ∧ r₁.1 ≤ r₂.1)) :
    (parent s₁ r₁).1 ≤ (parent s₂ r₂).1 := by
  have hp : 0 < u.length := hprim.1
  by_contra hgt
  push Not at hgt
  have hp1 := hparent s₁ r₁
  have hp2 := hparent s₂ r₂
  have hm1 := runs_getElem_isMaxRun u ws.flatten hp (parent s₁ r₁).1 (parent s₁ r₁).2
  have hm2 := runs_getElem_isMaxRun u ws.flatten hp (parent s₂ r₂).1 (parent s₂ r₂).2
  have hm1' := runs_getElem_isMaxRun u ws[s₁.1] hp r₁.1 r₁.2
  have hm2' := runs_getElem_isMaxRun u ws[s₂.1] hp r₂.1 r₂.2
  have hlt_a : (runs u ws.flatten)[(parent s₂ r₂).1].1 < (runs u ws.flatten)[(parent s₁ r₁).1].1 :=
    (List.pairwise_iff_getElem.mp (runs_pairwise_lt u ws.flatten)) _ _ (parent s₂ r₂).2 (parent s₁ r₁).2 hgt
  have hsep := maxRun_sep u ws.flatten hprim _ _ _ _ hm2 hm1 hlt_a
  have hk2 : (runs u ws.flatten)[(parent s₂ r₂).1].2 * u.length =
      ((runs u ws.flatten)[(parent s₂ r₂).1].2 - 1) * u.length + u.length := by
    have hge := hm2.1
    have h1 : (runs u ws.flatten)[(parent s₂ r₂).1].2 = ((runs u ws.flatten)[(parent s₂ r₂).1].2 - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.succ_mul]
  have hpos_le : segPos ws s₁.1 + (runs u ws[s₁.1])[r₁.1].1 ≤
      segPos ws s₂.1 + (runs u ws[s₂.1])[r₂.1].1 := by
    rcases hord with hlt_s | ⟨rfl, hle_r⟩
    · have h1 := hm1'.2.1
      have h2 : segPos ws s₁.1 + ws[s₁.1].length ≤ segPos ws s₂.1 := by
        rw [← segPos_succ ws s₁.1 s₁.2]
        exact segPos_mono ws (by omega)
      omega
    · rcases eq_or_lt_of_le hle_r with heq | hlt_r
      · have : r₁ = r₂ := Fin.ext heq; subst this; exact le_refl _
      · have := (List.pairwise_iff_getElem.mp (runs_pairwise_lt u ws[s₁.1])) _ _ r₁.2 r₂.2 hlt_r
        omega
  have hk2' : 3 * u.length ≤ (runs u ws[s₂.1])[r₂.1].2 * u.length :=
    Nat.mul_le_mul_right _ hm2'.1
  omega

private lemma parent_inj_of_spec (u : List Bool) (hprim : IsPrimitive u) (ws : List (List Bool))
    (parent : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → Fin (runs u ws.flatten).length)
    (hparent : ∀ s r,
      (runs u ws.flatten)[(parent s r).1].1 ≤ segPos ws s.1 + (runs u ws[s.1])[r.1].1 ∧
      segPos ws s.1 + (runs u ws[s.1])[r.1].1 + (runs u ws[s.1])[r.1].2 * u.length ≤
        (runs u ws.flatten)[(parent s r).1].1 + (runs u ws.flatten)[(parent s r).1].2 * u.length ∧
      (segPos ws s.1 + (runs u ws[s.1])[r.1].1 - (runs u ws.flatten)[(parent s r).1].1) % u.length = 0)
    (s : Fin ws.length) (r₁ r₂ : Fin (runs u ws[s.1]).length)
    (heq : parent s r₁ = parent s r₂) : r₁ = r₂ := by
  have hp : 0 < u.length := hprim.1
  by_contra hne
  wlog hlt : r₁.1 < r₂.1 generalizing r₁ r₂
  · exact this r₂ r₁ heq.symm (Ne.symm hne) (by omega)
  have hm1' := runs_getElem_isMaxRun u ws[s.1] hp r₁.1 r₁.2
  have hm2' := runs_getElem_isMaxRun u ws[s.1] hp r₂.1 r₂.2
  have hm := runs_getElem_isMaxRun u ws.flatten hp (parent s r₁).1 (parent s r₁).2
  have hp1 := hparent s r₁
  have hp2 := hparent s r₂
  simp only [← heq] at hp2
  have hsep := (List.pairwise_iff_getElem.mp (runs_pairwise_sep u ws[s.1] hprim)) _ _ r₁.2 r₂.2 hlt
  set a := (runs u ws.flatten)[(parent s r₁).1].1
  set k := (runs u ws.flatten)[(parent s r₁).1].2
  set a₁' := (runs u ws[s.1])[r₁.1].1
  set k₁' := (runs u ws[s.1])[r₁.1].2
  set a₂' := (runs u ws[s.1])[r₂.1].1
  set k₂' := (runs u ws[s.1])[r₂.1].2
  have hq1 : ((segPos ws s.1 + a₁' - a) / u.length) * u.length = segPos ws s.1 + a₁' - a :=
    div_mul_eq_of_mod_zero hp1.2.2
  have hq2 : ((segPos ws s.1 + a₂' - a) / u.length) * u.length = segPos ws s.1 + a₂' - a :=
    div_mul_eq_of_mod_zero hp2.2.2
  have hdiff_mod : (a₂' - a₁') % u.length = 0 := by
    have h1 : a₂' - a₁' = (segPos ws s.1 + a₂' - a) - (segPos ws s.1 + a₁' - a) := by
      have := hp1.1; have := hp2.1; omega
    have h2 : a₂' - a₁' = ((segPos ws s.1 + a₂' - a) / u.length -
        (segPos ws s.1 + a₁' - a) / u.length) * u.length := by
      rw [Nat.sub_mul, hq2, hq1]; exact h1
    rw [h2, Nat.mul_mod_left]
  have ha12_le : a₁' + k₁' * u.length ≤ a₂' := by
    have hq : ((a₂' - a₁') / u.length) * u.length = a₂' - a₁' := div_mul_eq_of_mod_zero hdiff_mod
    have hgt : k₁' - 1 < (a₂' - a₁') / u.length := by
      apply Nat.lt_of_mul_lt_mul_right (a := u.length)
      omega
    have hge : k₁' ≤ (a₂' - a₁') / u.length := by omega
    have : k₁' * u.length ≤ ((a₂' - a₁') / u.length) * u.length := Nat.mul_le_mul_right _ hge
    omega
  have hk2'_pos : 3 * u.length ≤ k₂' * u.length := Nat.mul_le_mul_right _ hm2'.1
  have hstep_idx : (segPos ws s.1 + a₁' - a) / u.length + k₁' < k := by
    apply Nat.lt_of_mul_lt_mul_right (a := u.length)
    rw [Nat.add_mul, hq1]
    have := hp1.1; have := hp2.2.1; omega
  have hhasW : hasU u ws.flatten (segPos ws s.1 + (a₁' + k₁' * u.length)) := by
    have heq_pos : segPos ws s.1 + (a₁' + k₁' * u.length) =
        a + ((segPos ws s.1 + a₁' - a) / u.length + k₁') * u.length := by
      rw [Nat.add_mul, hq1]; have := hp1.1; omega
    rw [heq_pos]
    exact hm.2.2.1 _ hstep_idx
  have hhasSeg : hasU u ws[s.1] (a₁' + k₁' * u.length) := by
    have hseg_bound : a₁' + k₁' * u.length + u.length ≤ ws[s.1].length := by
      have := hm2'.2.1; omega
    simpa using hasU_seg_of_flatten u ws s.1 s.2 (segPos ws s.1 + (a₁' + k₁' * u.length))
      (by omega) (by omega) hhasW
  exact hm1'.2.2.2.2 hhasSeg

private lemma allSegRuns_pairwise_parent (u : List Bool) (ws : List (List Bool))
    (parent : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → Fin (runs u ws.flatten).length)
    (hmono : ∀ s₁ r₁ s₂ r₂,
      (s₁.1 < s₂.1 ∨ (s₁ = s₂ ∧ r₁.1 ≤ r₂.1)) → (parent s₁ r₁).1 ≤ (parent s₂ r₂).1) :
    (allSegRuns u ws).Pairwise (fun x y => (parent x.1 x.2).1 ≤ (parent y.1 y.2).1) := by
  unfold allSegRuns
  rw [List.pairwise_flatMap]
  refine ⟨fun s _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    simp only [List.getElem_finRange]
    exact hmono s _ s _ (Or.inr ⟨rfl, by simp; omega⟩)
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    intro x hx y hy
    obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r₂, _, rfl⟩ := List.mem_map.mp hy
    exact hmono _ r₁ _ r₂ (Or.inl (by simp only [List.getElem_finRange, Fin.val_cast]; omega))

private lemma allSegRuns_pairwise_interior (u : List Bool) (hprim : IsPrimitive u)
    (ws : List (List Bool)) :
    (allSegRuns u ws).Pairwise fun x y =>
      segPos ws x.1.1 + (runs u ws[x.1.1])[x.2.1].1 + ((runs u ws[x.1.1])[x.2.1].2 - 1) * u.length ≤
      segPos ws y.1.1 + (runs u ws[y.1.1])[y.2.1].1 + u.length := by
  have hp : 0 < u.length := hprim.1
  unfold allSegRuns
  rw [List.pairwise_flatMap]
  refine ⟨fun s _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    have hsep := List.pairwise_iff_getElem.mp (runs_pairwise_sep u ws[s.1] hprim)
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    simp only [List.getElem_finRange, Fin.val_cast]
    have := hsep i j (by simpa using hi) (by simpa using hj) hij
    omega
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    intro x hx y hy
    obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r₂, _, rfl⟩ := List.mem_map.mp hy
    simp only [List.getElem_finRange, Fin.val_cast]
    have hi' : i < ws.length := by simpa using hi
    have hj' : j < ws.length := by simpa using hj
    have hr₁' : r₁.1 < (runs u ws[i]).length := by simpa [List.getElem_finRange, Fin.val_cast] using r₁.2
    have hm1' := runs_getElem_isMaxRun u ws[i] hp r₁.1 hr₁'
    have h1 : (runs u ws[i])[r₁.1].1 + ((runs u ws[i])[r₁.1].2 - 1) * u.length ≤ ws[i].length := by
      have := hm1'.2.1
      have : ((runs u ws[i])[r₁.1].2 - 1) * u.length ≤ (runs u ws[i])[r₁.1].2 * u.length :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : segPos ws i + ws[i].length ≤ segPos ws j := by
      rw [← segPos_succ ws i hi']
      exact segPos_mono ws (by omega)
    omega

private lemma validIvs_toRep_of_pairwise (u : List Bool) (hi : ℕ) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (cur : ℕ),
    cur ≤ hi →
    l.Pairwise (fun x y => x.2.1 ≤ y.1) →
    (∀ y ∈ l, cur ≤ y.1 ∧ y.1 ≤ y.2.1 ∧ y.2.1 ≤ hi) →
    ValidIvs hi cur (toRep u l)
  | [], cur, hcur, _, _ => by simp [toRep_nil, ValidIvs, hcur]
  | y :: tl, cur, hcur, hpw, hall => by
    rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
    have ⟨h1, h2, h3⟩ := hall y (List.mem_cons_self ..)
    simp only [toRep_cons, ValidIvs]
    refine ⟨h1, h2, validIvs_toRep_of_pairwise u hi tl y.2.1 h3 htail fun z hz => ?_⟩
    have ⟨_, hz2, hz3⟩ := hall z (List.mem_cons_of_mem _ hz)
    exact ⟨hhead z hz, hz2, hz3⟩

private lemma parent_group_valid (u : List Bool) (hprim : IsPrimitive u) (ws : List (List Bool))
    (parent : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → Fin (runs u ws.flatten).length)
    (hparent : ∀ s r,
      (runs u ws.flatten)[(parent s r).1].1 ≤ segPos ws s.1 + (runs u ws[s.1])[r.1].1 ∧
      segPos ws s.1 + (runs u ws[s.1])[r.1].1 + (runs u ws[s.1])[r.1].2 * u.length ≤
        (runs u ws.flatten)[(parent s r).1].1 + (runs u ws.flatten)[(parent s r).1].2 * u.length ∧
      (segPos ws s.1 + (runs u ws[s.1])[r.1].1 - (runs u ws.flatten)[(parent s r).1].1) % u.length = 0)
    (R : Fin (runs u ws.flatten).length)
    (f : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → ℕ) :
    let a := (runs u ws.flatten)[R.1].1
    let k := (runs u ws.flatten)[R.1].2
    let sub := (allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)
    let inner := sub.map fun sr =>
      (segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + u.length,
       segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length,
       f sr.1 sr.2)
    ValidIvs (a + (k - 1) * u.length) (a + u.length) (toRep u inner) ∧
    ∀ y ∈ inner, a + u.length ≤ y.1 ∧ (y.1 - (a + u.length)) % u.length = 0 ∧
      (y.2.1 - (a + u.length)) % u.length = 0 := by
  have hp : 0 < u.length := hprim.1
  have hmR := runs_getElem_isMaxRun u ws.flatten hp R.1 R.2
  set a := (runs u ws.flatten)[R.1].1 with ha_def
  set k := (runs u ws.flatten)[R.1].2 with hk_def
  let sub := (allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)
  let inner := sub.map fun sr =>
    (segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + u.length,
     segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length,
     f sr.1 sr.2)
  have hsub_pw := (allSegRuns_pairwise_interior u hprim ws).filter
    (fun sr => decide (parent sr.1 sr.2 = R))
  have hsub_in : ∀ sr ∈ sub,
      a + u.length ≤ segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + u.length ∧
      segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + u.length ≤
        segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length ∧
      segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length ≤
        a + (k - 1) * u.length ∧
      ((segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + u.length) - (a + u.length)) % u.length = 0 ∧
      ((segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length) -
        (a + u.length)) % u.length = 0 := by
    intro sr hsr
    have hpeq : parent sr.1 sr.2 = R := by simpa using (List.mem_filter.mp hsr).2
    have hps := hparent sr.1 sr.2
    simp only [hpeq] at hps
    rw [← ha_def, ← hk_def] at hps
    have hm' := runs_getElem_isMaxRun u ws[sr.1.1] hp sr.2.1 sr.2.2
    have hk'_ge := hm'.1
    have hk_ge := hmR.1
    have hk'mul : (runs u ws[sr.1.1])[sr.2.1].2 * u.length =
        ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length + u.length := by
      have : (runs u ws[sr.1.1])[sr.2.1].2 = ((runs u ws[sr.1.1])[sr.2.1].2 - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.succ_mul]
    have hkmul : k * u.length = (k - 1) * u.length + u.length := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.succ_mul]
    have hk'1 : 1 * u.length ≤ ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨by have := hps.1; omega, by omega, by have := hps.2.1; omega, ?_, ?_⟩
    · have hsub1 : segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + u.length - (a + u.length) =
          segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 - a := by omega
      rw [hsub1]
      exact hps.2.2
    · have hsub2 : segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 +
          ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length - (a + u.length) =
          (segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 - a) +
          ((runs u ws[sr.1.1])[sr.2.1].2 - 2) * u.length := by
        have : ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length =
            ((runs u ws[sr.1.1])[sr.2.1].2 - 2) * u.length + u.length := by
          have h1 : (runs u ws[sr.1.1])[sr.2.1].2 - 1 = ((runs u ws[sr.1.1])[sr.2.1].2 - 2) + 1 := by omega
          conv_lhs => rw [h1, Nat.succ_mul]
        have := hps.1
        omega
      rw [hsub2, Nat.add_mod, hps.2.2, Nat.mul_mod_left]
      simp
  have hvalid : ValidIvs (a + (k - 1) * u.length) (a + u.length) (toRep u inner) := by
    have hcur0 : a + u.length ≤ a + (k - 1) * u.length := by
      have hkR := hmR.1
      have : 1 * u.length ≤ (k - 1) * u.length := Nat.mul_le_mul_right _ (by omega)
      omega
    refine validIvs_toRep_of_pairwise u (a + (k - 1) * u.length) inner (a + u.length) hcur0
      (List.pairwise_map.mpr hsub_pw) fun y hy => ?_
    obtain ⟨sr, hsr, rfl⟩ := List.mem_map.mp hy
    have h := hsub_in sr hsr
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨hvalid, ?_⟩
  intro y hy
  obtain ⟨sr, hsr, rfl⟩ := List.mem_map.mp hy
  have h := hsub_in sr hsr
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma parent_seg_contrib_le (u : List Bool) (hprim : IsPrimitive u) (ws : List (List Bool))
    (parent : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → Fin (runs u ws.flatten).length)
    (hparent : ∀ s r,
      (runs u ws.flatten)[(parent s r).1].1 ≤ segPos ws s.1 + (runs u ws[s.1])[r.1].1 ∧
      segPos ws s.1 + (runs u ws[s.1])[r.1].1 + (runs u ws[s.1])[r.1].2 * u.length ≤
        (runs u ws.flatten)[(parent s r).1].1 + (runs u ws.flatten)[(parent s r).1].2 * u.length ∧
      (segPos ws s.1 + (runs u ws[s.1])[r.1].1 - (runs u ws.flatten)[(parent s r).1].1) % u.length = 0)
    (R : Fin (runs u ws.flatten).length) (s : Fin ws.length) :
    let a := (runs u ws.flatten)[R.1].1
    let k := (runs u ws.flatten)[R.1].2
    min (segPos ws s.1 + ws[s.1].length) (a + (k - 1) * u.length) -
      max (segPos ws s.1) (a + u.length) ≤
      ((((List.finRange (runs u ws[s.1]).length).filter fun r => decide (parent s r = R)).map
        fun r => (runs u ws[s.1])[r.1].2 - 2).sum) * u.length + 4 * u.length := by
  dsimp only
  have hp : 0 < u.length := hprim.1
  have hmR := runs_getElem_isMaxRun u ws.flatten hp R.1 R.2
  set a := (runs u ws.flatten)[R.1].1 with ha_def
  set k := (runs u ws.flatten)[R.1].2 with hk_def
  have hkR := hmR.1
  set segContrib := (((List.finRange (runs u ws[s.1]).length).filter fun r => decide (parent s r = R)).map
    fun r => (runs u ws[s.1])[r.1].2 - 2).sum
  set lo_s := max (segPos ws s.1) (a + u.length)
  set hi_s := min (segPos ws s.1 + ws[s.1].length) (a + (k - 1) * u.length)
  have hlo_seg : segPos ws s.1 ≤ lo_s := le_max_left _ _
  have hlo_Lo : a + u.length ≤ lo_s := le_max_right _ _
  have hhi_seg : hi_s ≤ segPos ws s.1 + ws[s.1].length := min_le_left _ _
  have hhi_Hi : hi_s ≤ a + (k - 1) * u.length := min_le_right _ _
  clear_value lo_s hi_s
  by_cases hlt4 : hi_s - lo_s < 4 * u.length
  · omega
  · push Not at hlt4
    have hlo_lt_hi : lo_s + 4 * u.length ≤ hi_s := by omega
    have hlo_ge_a : a ≤ lo_s := by omega
    set q₁ := (lo_s - a + u.length - 1) / u.length with hq1_def
    set q₂ := (hi_s - a) / u.length with hq2_def
    have hq1_lo : lo_s ≤ a + q₁ * u.length := by
      have h1 := Nat.div_add_mod (lo_s - a + u.length - 1) u.length
      have h2 : (lo_s - a + u.length - 1) % u.length < u.length := Nat.mod_lt _ hp
      rw [← hq1_def, Nat.mul_comm] at h1
      omega
    have hq1_hi : a + q₁ * u.length < lo_s + u.length := by
      have h1 := Nat.div_mul_le_self (lo_s - a + u.length - 1) u.length
      rw [← hq1_def] at h1
      omega
    have hq2_hi : a + q₂ * u.length ≤ hi_s := by
      have h1 := Nat.div_mul_le_self (hi_s - a) u.length
      rw [← hq2_def] at h1
      omega
    have hq2_lo : hi_s < a + q₂ * u.length + u.length := by
      have h1 := Nat.div_add_mod (hi_s - a) u.length
      have h2 : (hi_s - a) % u.length < u.length := Nat.mod_lt _ hp
      rw [← hq2_def, Nat.mul_comm] at h1
      omega
    clear hq1_def hq2_def
    clear_value q₁ q₂
    have hq_diff_mul : (q₂ - q₁) * u.length = (a + q₂ * u.length) - (a + q₁ * u.length) := by
      have hq12 : q₁ ≤ q₂ := Nat.le_of_mul_le_mul_right (by omega : q₁ * u.length ≤ q₂ * u.length) hp
      rw [Nat.sub_mul]
      omega
    have hq_diff_ge3 : 3 ≤ q₂ - q₁ := by
      by_contra hlt3
      have hle2 : q₂ - q₁ ≤ 2 := by omega
      have : (q₂ - q₁) * u.length ≤ 2 * u.length := Nat.mul_le_mul_right _ hle2
      omega
    have hhas_seg : ∀ m < q₂ - q₁, hasU u ws[s.1] ((a + q₁ * u.length - segPos ws s.1) + m * u.length) := by
      intro m hm
      have hqm_lt_k : q₁ + m < k := by
        apply Nat.lt_of_mul_lt_mul_right (a := u.length)
        rw [Nat.add_mul]
        have hstep : m * u.length + u.length ≤ (q₂ - q₁) * u.length := by
          have : m + 1 ≤ q₂ - q₁ := by omega
          have h1 := Nat.mul_le_mul_right u.length this
          rwa [Nat.succ_mul] at h1
        have : (k - 1) * u.length ≤ k * u.length := Nat.mul_le_mul_right _ (by omega)
        omega
      have hhasW := hmR.2.2.1 (q₁ + m) hqm_lt_k
      have hbound_hi : a + (q₁ + m) * u.length + u.length ≤ segPos ws s.1 + ws[s.1].length := by
        have hstep : m * u.length + u.length ≤ (q₂ - q₁) * u.length := by
          have : m + 1 ≤ q₂ - q₁ := by omega
          have h1 := Nat.mul_le_mul_right u.length this
          rwa [Nat.succ_mul] at h1
        rw [Nat.add_mul]
        omega
      have hs_eq : (a + (q₁ + m) * u.length) - segPos ws s.1 =
          (a + q₁ * u.length - segPos ws s.1) + m * u.length := by
        rw [Nat.add_mul]; omega
      rw [← hs_eq]
      exact hasU_seg_of_flatten u ws s.1 s.2 _ (by rw [Nat.add_mul]; omega) hbound_hi hhasW
    obtain ⟨a', k', hm', ha'_le, hk'_ge, _⟩ := extend_to_maxRun u ws[s.1] hp
      (a + q₁ * u.length - segPos ws s.1) (q₂ - q₁) hq_diff_ge3 hhas_seg
    have hmem_r : (a', k') ∈ runs u ws[s.1] := (mem_runs_iff u ws[s.1] hp a' k').mpr hm'
    obtain ⟨ridx, hridx, hreq⟩ := List.getElem_of_mem hmem_r
    let r : Fin (runs u ws[s.1]).length := ⟨ridx, hridx⟩
    have hr_a : (runs u ws[s.1])[r.1].1 = a' := by simp [r, hreq]
    have hr_k : (runs u ws[s.1])[r.1].2 = k' := by simp [r, hreq]
    have hpar_eq : parent s r = R := by
      have hp_sr := hparent s r
      have hmp := runs_getElem_isMaxRun u ws.flatten hp (parent s r).1 (parent s r).2
      have hcontain : (runs u ws.flatten)[(parent s r).1].1 = a ∧ (runs u ws.flatten)[(parent s r).1].2 = k := by
        have hk_kmul : k * u.length = (k - 1) * u.length + u.length := by
          have h1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [h1, Nat.succ_mul]
        have h2mul : 2 * u.length ≤ (q₂ - q₁) * u.length := Nat.mul_le_mul_right _ (by omega)
        exact maxRun_unique_containing u ws.flatten hprim
          (runs u ws.flatten)[(parent s r).1].1 (runs u ws.flatten)[(parent s r).1].2 a k
          (a + q₁ * u.length) hmp hmR
          (by rw [hr_a] at hp_sr; omega)
          (by rw [hr_a, hr_k] at hp_sr; omega)
          (by omega) (by omega)
      apply Fin.ext
      by_contra hne
      have hpw := List.pairwise_iff_getElem.mp (runs_pairwise_lt u ws.flatten)
      have ha_eq' : (runs u ws.flatten)[(parent s r).1].1 = (runs u ws.flatten)[R.1].1 := by
        rw [← ha_def]; exact hcontain.1
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have := hpw _ _ (parent s r).2 R.2 h1; omega
      · have := hpw _ _ R.2 (parent s r).2 h2; omega
    have hr_in_filt : r ∈ (List.finRange (runs u ws[s.1]).length).filter (fun r' => decide (parent s r' = R)) := by
      rw [List.mem_filter]
      exact ⟨List.mem_finRange r, by simp [hpar_eq]⟩
    have hcontrib_ge : k' - 2 ≤ segContrib := by
      have hmem_map : k' - 2 ∈ (((List.finRange (runs u ws[s.1]).length).filter
          (fun r' => decide (parent s r' = R))).map fun r' => (runs u ws[s.1])[r'.1].2 - 2) :=
        List.mem_map.mpr ⟨r, hr_in_filt, by simp [hr_k]⟩
      exact List.le_sum_of_mem hmem_map
    have hk'_sub : (k' - 2) * u.length + 2 * u.length = k' * u.length := by
      have hk'3 := hm'.1
      have h1 : (k' - 2) + 2 = k' := by omega
      rw [← Nat.add_mul, h1]
    have hle_k' : (q₂ - q₁) * u.length ≤ k' * u.length := by omega
    have hmul_contrib : (k' - 2) * u.length ≤ segContrib * u.length :=
      Nat.mul_le_mul_right _ hcontrib_ge
    omega

private lemma parent_sum_bounds (u : List Bool) (hprim : IsPrimitive u) (ws : List (List Bool))
    (parent : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → Fin (runs u ws.flatten).length)
    (hparent : ∀ s r,
      (runs u ws.flatten)[(parent s r).1].1 ≤ segPos ws s.1 + (runs u ws[s.1])[r.1].1 ∧
      segPos ws s.1 + (runs u ws[s.1])[r.1].1 + (runs u ws[s.1])[r.1].2 * u.length ≤
        (runs u ws.flatten)[(parent s r).1].1 + (runs u ws.flatten)[(parent s r).1].2 * u.length ∧
      (segPos ws s.1 + (runs u ws[s.1])[r.1].1 - (runs u ws.flatten)[(parent s r).1].1) % u.length = 0)
    (R : Fin (runs u ws.flatten).length) :
    let sub := (allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)
    (sub.map fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum ≤
      (runs u ws.flatten)[R.1].2 - 2 ∧
    (runs u ws.flatten)[R.1].2 - 2 ≤
      (sub.map fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum + 4 * ws.length := by
  have hp : 0 < u.length := hprim.1
  have hmR := runs_getElem_isMaxRun u ws.flatten hp R.1 R.2
  set a := (runs u ws.flatten)[R.1].1
  set k := (runs u ws.flatten)[R.1].2
  have hkR := hmR.1
  have hdiff_eq : (a + (k - 1) * u.length) - (a + u.length) = (k - 2) * u.length := by
    have : (k - 1) * u.length = (k - 2) * u.length + u.length := by
      have h1 : k - 1 = (k - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.succ_mul]
    omega
  have ⟨hv, ha⟩ := parent_group_valid u hprim ws parent hparent R (fun _ _ => 0)
  have hsum_le : (((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)).map
      fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum ≤ k - 2 := by
    have h1 := validIvs_uPow_sum_le u hp (a + u.length) (a + (k - 1) * u.length)
      (by rw [hdiff_eq, Nat.mul_mod_left]) _ hv ha
    rw [hdiff_eq, Nat.mul_div_cancel _ hp, List.map_map] at h1
    have hmap_eq : (((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)).map
        ((fun x : ℕ × ℕ × ℕ => (x.2.1 - x.1) / u.length) ∘ fun sr =>
          (segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + u.length,
           segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length,
           0))) =
      ((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)).map
        fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2 := by
      apply List.map_congr_left
      intro sr _
      simp only [Function.comp_apply]
      have hm' := runs_getElem_isMaxRun u ws[sr.1.1] hp sr.2.1 sr.2.2
      have hk' := hm'.1
      have hsub : segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 +
          ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length -
          (segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + u.length) =
          ((runs u ws[sr.1.1])[sr.2.1].2 - 2) * u.length := by
        have : ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length =
            ((runs u ws[sr.1.1])[sr.2.1].2 - 2) * u.length + u.length := by
          have h2 : (runs u ws[sr.1.1])[sr.2.1].2 - 1 = ((runs u ws[sr.1.1])[sr.2.1].2 - 2) + 1 := by omega
          conv_lhs => rw [h2, Nat.succ_mul]
        omega
      rw [hsub, Nat.mul_div_cancel _ hp]
    rwa [hmap_eq] at h1
  refine ⟨hsum_le, ?_⟩
  set Lo := a + u.length
  set Hi := a + (k - 1) * u.length
  have hLoHi : Lo ≤ Hi := by
    have : 1 * u.length ≤ (k - 1) * u.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hHi_le : Hi ≤ ws.flatten.length := by
    have := hmR.2.1
    have : (k - 1) * u.length ≤ k * u.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpart := sum_interval_partition ws Lo Hi hLoHi hHi_le
  let segContrib : Fin ws.length → ℕ := fun s =>
    (((List.finRange (runs u ws[s.1]).length).filter fun r => decide (parent s r = R)).map
      fun r => (runs u ws[s.1])[r.1].2 - 2).sum
  have hseg_le : ∀ s : Fin ws.length,
      min (segPos ws s.1 + ws[s.1].length) Hi - max (segPos ws s.1) Lo ≤
        segContrib s * u.length + 4 * u.length :=
    fun s => parent_seg_contrib_le u hprim ws parent hparent R s
  have hsum_all : ((List.finRange ws.length).map fun s =>
      min (segPos ws s.1 + ws[s.1].length) Hi - max (segPos ws s.1) Lo).sum ≤
      ((List.finRange ws.length).map segContrib).sum * u.length + 4 * ws.length * u.length := by
    have haux : ∀ (l : List (Fin ws.length)),
        (l.map fun s => min (segPos ws s.1 + ws[s.1].length) Hi - max (segPos ws s.1) Lo).sum ≤
        (l.map segContrib).sum * u.length + 4 * l.length * u.length := by
      intro l
      induction l with
      | nil => simp
      | cons s rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hseg_le s
        have h2 : (segContrib s + (rest.map segContrib).sum) * u.length =
            segContrib s * u.length + (rest.map segContrib).sum * u.length := Nat.add_mul ..
        have h3 : 4 * (rest.length + 1) * u.length = 4 * rest.length * u.length + 4 * u.length := by ring
        omega
    simpa using haux (List.finRange ws.length)
  have hsum_eq : ((List.finRange ws.length).map segContrib).sum =
      (((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)).map
        fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum := by
    unfold allSegRuns segContrib
    have hsum_fm : ∀ (l : List (Fin ws.length)) (g : Fin ws.length → List ℕ),
        (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
      intro l g
      induction l with
      | nil => rfl
      | cons x tl ih => simp [List.flatMap_cons, List.sum_append, ih]
    rw [List.filter_flatMap, List.map_flatMap]
    rw [hsum_fm (List.finRange ws.length) (fun a =>
      List.map (fun sr : SegRun u ws => (runs u ws[sr.1.1])[sr.2.1].2 - 2)
        (List.filter (fun sr : SegRun u ws => decide (parent sr.1 sr.2 = R))
          (List.map (fun r => ⟨a, r⟩) (List.finRange (runs u ws[a.1]).length))))]
    congr 1
    apply List.map_congr_left
    intro s _
    rw [List.filter_map, List.map_map]
    rfl
  rw [hpart, hdiff_eq, hsum_eq] at hsum_all
  have hmul_le : (k - 2) * u.length ≤
      ((((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)).map
        fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum + 4 * ws.length) * u.length := by
    rw [Nat.add_mul]
    exact hsum_all
  exact Nat.le_of_mul_le_mul_right hmul_le hp

private lemma parent_contained_sing (u : List Bool) (hprim : IsPrimitive u) (ws : List (List Bool))
    (parent : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → Fin (runs u ws.flatten).length)
    (hparent : ∀ s r,
      (runs u ws.flatten)[(parent s r).1].1 ≤ segPos ws s.1 + (runs u ws[s.1])[r.1].1 ∧
      segPos ws s.1 + (runs u ws[s.1])[r.1].1 + (runs u ws[s.1])[r.1].2 * u.length ≤
        (runs u ws.flatten)[(parent s r).1].1 + (runs u ws.flatten)[(parent s r).1].2 * u.length ∧
      (segPos ws s.1 + (runs u ws[s.1])[r.1].1 - (runs u ws.flatten)[(parent s r).1].1) % u.length = 0)
    (R : Fin (runs u ws.flatten).length) (s₀ : Fin ws.length)
    (hcont : ContainedInSeg u ws s₀ (runs u ws.flatten)[R.1].1 (runs u ws.flatten)[R.1].2) :
    ∃ r₀ : Fin (runs u ws[s₀.1]).length,
      ((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)) = [⟨s₀, r₀⟩] ∧
      (runs u ws[s₀.1])[r₀.1].1 = (runs u ws.flatten)[R.1].1 - segPos ws s₀.1 ∧
      (runs u ws[s₀.1])[r₀.1].2 = (runs u ws.flatten)[R.1].2 := by
  have hp : 0 < u.length := hprim.1
  have hmR := runs_getElem_isMaxRun u ws.flatten hp R.1 R.2
  set a := (runs u ws.flatten)[R.1].1 with ha_def
  set k := (runs u ws.flatten)[R.1].2 with hk_def
  have hm0 : IsMaxRun u ws[s₀.1] (a - segPos ws s₀.1) k := by
    refine ⟨hmR.1, by have := hcont.1; have := hcont.2; omega, ?_, ?_, ?_⟩
    · intro m hm
      have hmu : m * u.length + u.length ≤ k * u.length := by
        have : m + 1 ≤ k := by omega
        have := Nat.mul_le_mul_right u.length this
        rwa [Nat.succ_mul] at this
      have hsub : (a + m * u.length) - segPos ws s₀.1 = (a - segPos ws s₀.1) + m * u.length := by
        have := hcont.1; omega
      rw [← hsub]
      exact hasU_seg_of_flatten u ws s₀.1 s₀.2 _ (by have := hcont.1; omega)
        (by have := hcont.2; omega) (hmR.2.2.1 m hm)
    · by_cases hlt : a - segPos ws s₀.1 < u.length
      · exact Or.inl hlt
      · right
        intro hhas
        have hW := hasU_of_seg u ws s₀.1 s₀.2 _ hhas
        have heq : segPos ws s₀.1 + (a - segPos ws s₀.1 - u.length) = a - u.length := by
          have := hcont.1; omega
        rw [heq] at hW
        rcases hmR.2.2.2.1 with h1 | h2
        · have := hcont.1; omega
        · exact h2 hW
    · intro hhas
      have hW := hasU_of_seg u ws s₀.1 s₀.2 _ hhas
      have heq : segPos ws s₀.1 + (a - segPos ws s₀.1 + k * u.length) = a + k * u.length := by
        have := hcont.1; omega
      rw [heq] at hW
      exact hmR.2.2.2.2 hW
  have hmem0 : (a - segPos ws s₀.1, k) ∈ runs u ws[s₀.1] := (mem_runs_iff u ws[s₀.1] hp _ _).mpr hm0
  obtain ⟨ridx, hridx, hreq⟩ := List.getElem_of_mem hmem0
  let r₀ : Fin (runs u ws[s₀.1]).length := ⟨ridx, hridx⟩
  have hpar0 : parent s₀ r₀ = R := by
    have ha' : (runs u ws[s₀.1])[r₀.1].1 = a - segPos ws s₀.1 := by simp [r₀, hreq]
    apply parent_uniq_of_spec u hprim ws parent hparent s₀ r₀ R
    · rw [ha', ← ha_def]; have := hcont.1; omega
    · rw [ha', ← ha_def, ← hk_def]; have := hcont.1; have hkR := hmR.1
      have : 2 * u.length ≤ k * u.length := Nat.mul_le_mul_right _ (by omega)
      omega
  refine ⟨r₀, ?_, by simp [r₀, hreq], by simp [r₀, hreq]⟩
  let filt := (allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)
  have hmem_filt : (⟨s₀, r₀⟩ : SegRun u ws) ∈ filt := by
    rw [List.mem_filter]
    refine ⟨?_, by simp [hpar0]⟩
    unfold allSegRuns
    exact List.mem_flatMap.mpr ⟨s₀, List.mem_finRange s₀, List.mem_map.mpr ⟨r₀, List.mem_finRange r₀, rfl⟩⟩
  have huniq_filt : ∀ sr ∈ filt, sr = ⟨s₀, r₀⟩ := by
    intro sr hsr
    have hpsr : parent sr.1 sr.2 = R := by simpa using (List.mem_filter.mp hsr).2
    have hps := hparent sr.1 sr.2
    simp only [hpsr] at hps
    rw [← ha_def, ← hk_def] at hps
    have hm' := runs_getElem_isMaxRun u ws[sr.1.1] hp sr.2.1 sr.2.2
    have hs_eq : sr.1 = s₀ := by
      apply Fin.ext
      by_contra hne
      have hk'_pos : 3 * u.length ≤ (runs u ws[sr.1.1])[sr.2.1].2 * u.length :=
        Nat.mul_le_mul_right _ hm'.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : segPos ws sr.1.1 + ws[sr.1.1].length ≤ segPos ws s₀.1 := by
          rw [← segPos_succ ws sr.1.1 sr.1.2]
          exact segPos_mono ws (by omega)
        have := hm'.2.1; have := hcont.1; have := hps.1
        omega
      · have h1 : segPos ws s₀.1 + ws[s₀.1].length ≤ segPos ws sr.1.1 := by
          rw [← segPos_succ ws s₀.1 s₀.2]
          exact segPos_mono ws (by omega)
        have := hcont.2; have := hps.2.1
        omega
    rcases sr with ⟨s1, r1⟩
    dsimp only at hs_eq hpsr
    subst hs_eq
    have hr_eq : r1 = r₀ := parent_inj_of_spec u hprim ws parent hparent s1 r1 r₀ (hpsr.trans hpar0.symm)
    subst hr_eq
    rfl
  have hnd : filt.Nodup := (allSegRuns_nodup u ws).filter _
  cases hf_eq : filt with
  | nil => rw [hf_eq] at hmem_filt; cases hmem_filt
  | cons x tl =>
    have hx : x = ⟨s₀, r₀⟩ := huniq_filt x (by rw [hf_eq]; exact List.mem_cons_self ..)
    subst hx
    cases tl with
    | nil => exact hf_eq
    | cons y ys =>
      have hy : y = ⟨s₀, r₀⟩ := huniq_filt y (by rw [hf_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      subst hy
      rw [hf_eq, List.nodup_cons] at hnd
      exact False.elim (hnd.1 (List.mem_cons_self ..))

private lemma parent_mid_contained (u : List Bool) (hprim : IsPrimitive u) (ws : List (List Bool))
    (parent : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → Fin (runs u ws.flatten).length)
    (hparent : ∀ s r,
      (runs u ws.flatten)[(parent s r).1].1 ≤ segPos ws s.1 + (runs u ws[s.1])[r.1].1 ∧
      segPos ws s.1 + (runs u ws[s.1])[r.1].1 + (runs u ws[s.1])[r.1].2 * u.length ≤
        (runs u ws.flatten)[(parent s r).1].1 + (runs u ws.flatten)[(parent s r).1].2 * u.length ∧
      (segPos ws s.1 + (runs u ws[s.1])[r.1].1 - (runs u ws.flatten)[(parent s r).1].1) % u.length = 0)
    (s : Fin ws.length) (r : Fin (runs u ws[s.1]).length)
    (hr_pos : 0 < r.1) (hr_lt : r.1 + 1 < (runs u ws[s.1]).length) :
    ContainedInSeg u ws s (runs u ws.flatten)[(parent s r).1].1
      (runs u ws.flatten)[(parent s r).1].2 := by
  have hp : 0 < u.length := hprim.1
  have hps := hparent s r
  have hm' := runs_getElem_isMaxRun u ws[s.1] hp r.1 r.2
  have hmP := runs_getElem_isMaxRun u ws.flatten hp (parent s r).1 (parent s r).2
  set a := (runs u ws.flatten)[(parent s r).1].1 with ha_def
  set k := (runs u ws.flatten)[(parent s r).1].2 with hk_def
  set a' := (runs u ws[s.1])[r.1].1 with ha'_def
  set k' := (runs u ws[s.1])[r.1].2 with hk'_def
  have hsep := List.pairwise_iff_getElem.mp (runs_pairwise_sep u ws[s.1] hprim)
  have ha'_ge_p : u.length ≤ a' := by
    have h0 := hsep 0 r.1 (by omega) r.2 hr_pos
    have hm0 := runs_getElem_isMaxRun u ws[s.1] hp 0 (by omega)
    have : 2 * u.length ≤ ((runs u ws[s.1])[0].2 - 1) * u.length := Nat.mul_le_mul_right _ (by have := hm0.1; omega)
    omega
  have ha_eq : a = segPos ws s.1 + a' := by
    by_contra hne
    have hlt : a < segPos ws s.1 + a' := lt_of_le_of_ne hps.1 hne
    have hq : ((segPos ws s.1 + a' - a) / u.length) * u.length = segPos ws s.1 + a' - a :=
      div_mul_eq_of_mod_zero hps.2.2
    have hq_pos : 1 ≤ (segPos ws s.1 + a' - a) / u.length := by
      by_contra h0
      have hq0 : (segPos ws s.1 + a' - a) / u.length = 0 := Nat.eq_zero_of_not_pos (fun h => h0 h)
      rw [hq0, Nat.zero_mul] at hq; omega
    have hq_lt_k : (segPos ws s.1 + a' - a) / u.length - 1 < k := by
      apply Nat.lt_of_mul_lt_mul_right (a := u.length)
      have h1 : ((segPos ws s.1 + a' - a) / u.length - 1) * u.length + u.length =
          ((segPos ws s.1 + a' - a) / u.length) * u.length := by
        have : ((segPos ws s.1 + a' - a) / u.length - 1) + 1 = (segPos ws s.1 + a' - a) / u.length := by omega
        rw [← Nat.add_one_mul, this]
      have := hps.2.1; have := hm'.1
      have : 3 * u.length ≤ k' * u.length := Nat.mul_le_mul_right _ hm'.1
      omega
    have hhasW : hasU u ws.flatten (a + ((segPos ws s.1 + a' - a) / u.length - 1) * u.length) :=
      hmP.2.2.1 ((segPos ws s.1 + a' - a) / u.length - 1) hq_lt_k
    have hpos : a + ((segPos ws s.1 + a' - a) / u.length - 1) * u.length =
        segPos ws s.1 + (a' - u.length) := by
      have h1 : ((segPos ws s.1 + a' - a) / u.length - 1) * u.length + u.length =
          ((segPos ws s.1 + a' - a) / u.length) * u.length := by
        have : ((segPos ws s.1 + a' - a) / u.length - 1) + 1 = (segPos ws s.1 + a' - a) / u.length := by omega
        rw [← Nat.add_one_mul, this]
      omega
    rw [hpos] at hhasW
    have hhasS : hasU u ws[s.1] (a' - u.length) := by
      have hbd : a' - u.length + u.length ≤ ws[s.1].length := by
        have := hm'.2.1
        have : 3 * u.length ≤ k' * u.length := Nat.mul_le_mul_right _ hm'.1
        omega
      simpa using hasU_seg_of_flatten u ws s.1 s.2 _ (by omega) (by omega) hhasW
    rcases hm'.2.2.2.1 with h1 | h2
    · omega
    · exact h2 hhasS
  have ha'_end_le : a' + k' * u.length + u.length ≤ ws[s.1].length := by
    have hnext := hsep r.1 (r.1 + 1) r.2 hr_lt (by omega)
    rw [← ha'_def, ← hk'_def] at hnext
    have hmn := runs_getElem_isMaxRun u ws[s.1] hp (r.1 + 1) hr_lt
    have h1 : k' * u.length = (k' - 1) * u.length + u.length := by
      have h2 : k' = (k' - 1) + 1 := by have := hm'.1; omega
      conv_lhs => rw [h2, Nat.succ_mul]
    have h2 : 3 * u.length ≤ (runs u ws[s.1])[r.1 + 1].2 * u.length := Nat.mul_le_mul_right _ hmn.1
    have := hmn.2.1
    omega
  have hk_eq : k = k' := by
    by_contra hne
    have hk_gt : k' < k := by
      have h1 : k' * u.length ≤ k * u.length := by have := hps.2.1; omega
      have h2 : k' ≤ k := Nat.le_of_mul_le_mul_right h1 hp
      omega
    have hhasW : hasU u ws.flatten (a + k' * u.length) := hmP.2.2.1 k' hk_gt
    rw [ha_eq, Nat.add_assoc] at hhasW
    have hhasS : hasU u ws[s.1] (a' + k' * u.length) := by
      simpa using hasU_seg_of_flatten u ws s.1 s.2 _ (by omega) (by omega) hhasW
    exact hm'.2.2.2.2 hhasS
  refine ⟨by omega, ?_⟩
  change a + k * u.length ≤ segPos ws s.1 + ws[s.1].length
  rw [ha_eq, hk_eq]
  have h1 := hm'.2.1
  omega

private lemma parent_rebuild_eq (u : List Bool) (hprim : IsPrimitive u) (ws : List (List Bool))
    (parent : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → Fin (runs u ws.flatten).length)
    (hparent : ∀ s r,
      (runs u ws.flatten)[(parent s r).1].1 ≤ segPos ws s.1 + (runs u ws[s.1])[r.1].1 ∧
      segPos ws s.1 + (runs u ws[s.1])[r.1].1 + (runs u ws[s.1])[r.1].2 * u.length ≤
        (runs u ws.flatten)[(parent s r).1].1 + (runs u ws.flatten)[(parent s r).1].2 * u.length ∧
      (segPos ws s.1 + (runs u ws[s.1])[r.1].1 - (runs u ws.flatten)[(parent s r).1].1) % u.length = 0)
    (f : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → ℕ) :
    ((List.finRange ws.length).map fun s =>
      rebuildWord u ws[s.1] (fun r => if h : r < (runs u ws[s.1]).length then f s ⟨r, h⟩ else 0)).flatten =
    replaceIvs ws.flatten ((List.finRange (runs u ws.flatten).length).map fun R =>
      let a := (runs u ws.flatten)[R.1].1
      let k := (runs u ws.flatten)[R.1].2
      let sub := (allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)
      (a + u.length, a + (k - 1) * u.length,
        uPow u ((k - 2) - (sub.map fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum +
          (sub.map fun sr => f sr.1 sr.2).sum))) := by
  have hp : 0 < u.length := hprim.1
  have hmono := parent_mono_of_spec u hprim ws parent hparent
  have hall_pw := allSegRuns_pairwise_parent u ws parent hmono
  have hfl := replaceIvs_flatten ws
    (fun s => toRep u ((runs u ws[s.1]).mapIdx fun r x =>
      (x.1 + u.length, x.1 + (x.2 - 1) * u.length,
        if h : r < (runs u ws[s.1]).length then f s ⟨r, h⟩ else 0)))
    (fun s => validIvs_of_runs u ws[s.1] hprim _)
  have h1 := hfl.1
  change ((List.finRange ws.length).map fun s =>
    rebuildWord u ws[s.1] (fun r => if h : r < (runs u ws[s.1]).length then f s ⟨r, h⟩ else 0)).flatten =
    replaceIvs ws.flatten ((List.finRange ws.length).flatMap fun s =>
      (toRep u ((runs u ws[s.1]).mapIdx fun r x =>
        (x.1 + u.length, x.1 + (x.2 - 1) * u.length,
          if h : r < (runs u ws[s.1]).length then f s ⟨r, h⟩ else 0))).map
        fun x => (segPos ws s.1 + x.1, segPos ws s.1 + x.2.1, x.2.2)) at h1
  rw [h1]
  let toIv : SegRun u ws → ℕ × ℕ × ℕ := fun sr =>
    (segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + u.length,
     segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length,
     f sr.1 sr.2)
  have hflat_eq : ((List.finRange ws.length).flatMap fun s =>
      (toRep u ((runs u ws[s.1]).mapIdx fun r x =>
        (x.1 + u.length, x.1 + (x.2 - 1) * u.length,
          if h : r < (runs u ws[s.1]).length then f s ⟨r, h⟩ else 0))).map
        fun x => (segPos ws s.1 + x.1, segPos ws s.1 + x.2.1, x.2.2)) =
      toRep u ((allSegRuns u ws).map toIv) := by
    unfold allSegRuns
    rw [List.map_flatMap, toRep, List.map_flatMap]
    apply List.flatMap_congr
    intro s _
    simp only [toRep, toIv, List.map_map, Function.comp_def]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.length_map, List.length_mapIdx] at hi1
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_finRange,
      Fin.cast_mk, dif_pos hi1, Nat.add_assoc]
  rw [hflat_eq]
  have hgroup_eq := flatMap_filter_of_mono (fun sr : SegRun u ws => parent sr.1 sr.2) (allSegRuns u ws) hall_pw
  conv_lhs => rw [hgroup_eq, List.map_flatMap]
  let outer : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
    (List.finRange (runs u ws.flatten).length).map fun R =>
      ((runs u ws.flatten)[R.1].1 + u.length,
       (runs u ws.flatten)[R.1].1 + ((runs u ws.flatten)[R.1].2 - 1) * u.length,
       ((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)).map toIv)
  have hflat_outer : ((List.finRange (runs u ws.flatten).length).flatMap fun R =>
      ((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)).map toIv) =
      outer.flatMap fun x => x.2.2 := by
    simp [outer, List.flatMap_map]
  rw [hflat_outer]
  have houter_val : ValidIvs ws.flatten.length 0 (outer.map fun x => (x.1, x.2.1, [])) := by
    simpa [outer, List.map_map, Function.comp_def] using validIvs_of_runs_empty u ws.flatten hprim
  have houter_all : ∀ x ∈ outer,
      (x.2.1 - x.1) % u.length = 0 ∧
      (ws.flatten.drop x.1).take (x.2.1 - x.1) = uPow u ((x.2.1 - x.1) / u.length) ∧
      ValidIvs x.2.1 x.1 (toRep u x.2.2) ∧
      ∀ y ∈ x.2.2, x.1 ≤ y.1 ∧ (y.1 - x.1) % u.length = 0 ∧ (y.2.1 - x.1) % u.length = 0 := by
    intro x hx
    obtain ⟨R, _, rfl⟩ := List.mem_map.mp hx
    have hmR := runs_getElem_isMaxRun u ws.flatten hp R.1 R.2
    have hdiff_eq : ((runs u ws.flatten)[R.1].1 + ((runs u ws.flatten)[R.1].2 - 1) * u.length) -
        ((runs u ws.flatten)[R.1].1 + u.length) = ((runs u ws.flatten)[R.1].2 - 2) * u.length := by
      have hk := hmR.1
      have : ((runs u ws.flatten)[R.1].2 - 1) * u.length = ((runs u ws.flatten)[R.1].2 - 2) * u.length + u.length := by
        have h1 : (runs u ws.flatten)[R.1].2 - 1 = ((runs u ws.flatten)[R.1].2 - 2) + 1 := by omega
        conv_lhs => rw [h1, Nat.succ_mul]
      omega
    have ⟨hv, ha⟩ := parent_group_valid u hprim ws parent hparent R f
    refine ⟨by rw [hdiff_eq, Nat.mul_mod_left], ?_, hv, ha⟩
    rw [hdiff_eq, Nat.mul_div_cancel _ hp]
    exact maxRun_slice_uPow u ws.flatten _ _ hmR
  unfold replaceIvs
  rw [replaceIvsAux_group u ws.flatten hp outer 0 houter_val houter_all]
  congr 1
  simp only [outer, List.map_map]
  apply List.map_congr_left
  intro R _
  have hmR := runs_getElem_isMaxRun u ws.flatten hp R.1 R.2
  have hdiff_eq : ((runs u ws.flatten)[R.1].1 + ((runs u ws.flatten)[R.1].2 - 1) * u.length) -
      ((runs u ws.flatten)[R.1].1 + u.length) = ((runs u ws.flatten)[R.1].2 - 2) * u.length := by
    have hk := hmR.1
    have : ((runs u ws.flatten)[R.1].2 - 1) * u.length = ((runs u ws.flatten)[R.1].2 - 2) * u.length + u.length := by
      have h1 : (runs u ws.flatten)[R.1].2 - 1 = ((runs u ws.flatten)[R.1].2 - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.succ_mul]
    omega
  have hsum1 : ((((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)).map toIv).map
      fun y => (y.2.1 - y.1) / u.length).sum =
      (((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)).map
        fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum := by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro sr _
    simp only [Function.comp_apply, toIv]
    have hm' := runs_getElem_isMaxRun u ws[sr.1.1] hp sr.2.1 sr.2.2
    have hsub : segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 +
        ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length -
        (segPos ws sr.1.1 + (runs u ws[sr.1.1])[sr.2.1].1 + u.length) =
        ((runs u ws[sr.1.1])[sr.2.1].2 - 2) * u.length := by
      have hk' := hm'.1
      have : ((runs u ws[sr.1.1])[sr.2.1].2 - 1) * u.length =
          ((runs u ws[sr.1.1])[sr.2.1].2 - 2) * u.length + u.length := by
        have h1 : (runs u ws[sr.1.1])[sr.2.1].2 - 1 = ((runs u ws[sr.1.1])[sr.2.1].2 - 2) + 1 := by omega
        conv_lhs => rw [h1, Nat.succ_mul]
      omega
    rw [hsub, Nat.mul_div_cancel _ hp]
  have hsum2 : ((((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)).map toIv).map
      fun y => y.2.2).sum =
      (((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)).map
        fun sr => f sr.1 sr.2).sum := by
    rw [List.map_map]
    rfl
  simp only [Function.comp_apply, hdiff_eq, Nat.mul_div_cancel _ hp, hsum1, hsum2]

private lemma exists_parent_map (u : List Bool) (hprim : IsPrimitive u) (ws : List (List Bool)) :
    ∃ parent : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → Fin (runs u ws.flatten).length,
      (∀ s r,
        let a' := (runs u ws[s.1])[r.1].1
        let k' := (runs u ws[s.1])[r.1].2
        let a := (runs u ws.flatten)[(parent s r).1].1
        let k := (runs u ws.flatten)[(parent s r).1].2
        a ≤ segPos ws s.1 + a' ∧
        segPos ws s.1 + a' + k' * u.length ≤ a + k * u.length ∧
        (segPos ws s.1 + a' - a) % u.length = 0) ∧
      (∀ s₁ r₁ s₂ r₂,
        (s₁.1 < s₂.1 ∨ (s₁ = s₂ ∧ r₁.1 ≤ r₂.1)) →
        (parent s₁ r₁).1 ≤ (parent s₂ r₂).1) ∧
      (∀ s r₁ r₂, parent s r₁ = parent s r₂ → r₁ = r₂) ∧
      (∀ R : Fin (runs u ws.flatten).length,
        let sub := (allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)
        (sub.map fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum ≤
          (runs u ws.flatten)[R.1].2 - 2 ∧
        (runs u ws.flatten)[R.1].2 - 2 ≤
          (sub.map fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum + 4 * ws.length) ∧
      (∀ (R : Fin (runs u ws.flatten).length) (s₀ : Fin ws.length),
        ContainedInSeg u ws s₀ (runs u ws.flatten)[R.1].1 (runs u ws.flatten)[R.1].2 →
        ∃ r₀ : Fin (runs u ws[s₀.1]).length,
          ((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)) = [⟨s₀, r₀⟩] ∧
          (runs u ws[s₀.1])[r₀.1].1 = (runs u ws.flatten)[R.1].1 - segPos ws s₀.1 ∧
          (runs u ws[s₀.1])[r₀.1].2 = (runs u ws.flatten)[R.1].2) ∧
      (∀ (s : Fin ws.length) (r : Fin (runs u ws[s.1]).length),
        0 < r.1 → r.1 + 1 < (runs u ws[s.1]).length →
        ContainedInSeg u ws s (runs u ws.flatten)[(parent s r).1].1
          (runs u ws.flatten)[(parent s r).1].2) ∧
      (∀ f : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → ℕ,
        ((List.finRange ws.length).map fun s =>
          rebuildWord u ws[s.1] (fun r => if h : r < (runs u ws[s.1]).length then f s ⟨r, h⟩ else 0)).flatten =
        replaceIvs ws.flatten ((List.finRange (runs u ws.flatten).length).map fun R =>
          let a := (runs u ws.flatten)[R.1].1
          let k := (runs u ws.flatten)[R.1].2
          let sub := (allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)
          (a + u.length, a + (k - 1) * u.length,
            uPow u ((k - 2) - (sub.map fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum +
              (sub.map fun sr => f sr.1 sr.2).sum)))) := by
  classical
  have hp : 0 < u.length := hprim.1
  have hex : ∀ (s : Fin ws.length) (r : Fin (runs u ws[s.1]).length),
      ∃ R : Fin (runs u ws.flatten).length,
        (runs u ws.flatten)[R.1].1 ≤ segPos ws s.1 + (runs u ws[s.1])[r.1].1 ∧
        segPos ws s.1 + (runs u ws[s.1])[r.1].1 + (runs u ws[s.1])[r.1].2 * u.length ≤
          (runs u ws.flatten)[R.1].1 + (runs u ws.flatten)[R.1].2 * u.length ∧
        (segPos ws s.1 + (runs u ws[s.1])[r.1].1 - (runs u ws.flatten)[R.1].1) % u.length = 0 := by
    intro s r
    have hm' := runs_getElem_isMaxRun u ws[s.1] hp r.1 r.2
    have hhasW : ∀ m < (runs u ws[s.1])[r.1].2,
        hasU u ws.flatten (segPos ws s.1 + (runs u ws[s.1])[r.1].1 + m * u.length) := by
      intro m hm
      rw [Nat.add_assoc]
      exact hasU_of_seg u ws s.1 s.2 _ (hm'.2.2.1 m hm)
    obtain ⟨a, k, hm, h1, h2, h3⟩ := extend_to_maxRun u ws.flatten hp
      (segPos ws s.1 + (runs u ws[s.1])[r.1].1) (runs u ws[s.1])[r.1].2 hm'.1 hhasW
    have hmem : (a, k) ∈ runs u ws.flatten := (mem_runs_iff u ws.flatten hp a k).mpr hm
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, hidx⟩, ?_⟩
    simp only [heq]
    exact ⟨h1, h2, h3⟩
  choose parent hparent using hex
  exact ⟨parent, hparent,
    parent_mono_of_spec u hprim ws parent hparent,
    parent_inj_of_spec u hprim ws parent hparent,
    parent_sum_bounds u hprim ws parent hparent,
    parent_contained_sing u hprim ws parent hparent,
    parent_mid_contained u hprim ws parent hparent,
    parent_rebuild_eq u hprim ws parent hparent⟩

private lemma sigma_i_has_run (w : List Bool) (p : ℕ) (hp : 0 < p) (hgt : 4 * p < w.length)
    (hper : w.drop p = w.take (w.length - p)) :
    (0, w.length / p) ∈ runs (w.take p) w := by
  have hulen : (w.take p).length = p := by simp; omega
  rw [mem_runs_iff (w.take p) w (by omega)]
  refine ⟨?_, ?_, ?_, Or.inl (by omega), ?_⟩
  · have : 4 ≤ w.length / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    omega
  · rw [hulen, Nat.zero_add]
    exact Nat.div_mul_le_self w.length p
  · intro m hm
    rw [hasU_iff_getElem]
    have hbound : 0 + m * (w.take p).length + (w.take p).length ≤ w.length := by
      rw [hulen]
      have h1 : (m + 1) * p ≤ (w.length / p) * p := Nat.mul_le_mul_right p (by omega)
      have h2 := Nat.div_mul_le_self w.length p
      rw [Nat.succ_mul] at h1
      omega
    refine ⟨hbound, fun t ht => ?_⟩
    rw [hasPeriod_getElem w p hp (by omega) hper _ (by omega)]
    congr 1
    rw [hulen] at ht ⊢
    rw [Nat.zero_add, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht]
  · intro hhas
    have h1 := hhas.1
    rw [hulen, Nat.zero_add] at h1
    have h2 := Nat.div_add_mod w.length p
    have h3 : w.length % p < p := Nat.mod_lt _ hp
    rw [Nat.mul_comm] at h2
    omega



/-! ### Part 3C: Equivalence Classes, Linear System, and Main Theorem -/

private lemma factorial_le_two_pow_sq (k : ℕ) : Nat.factorial k ≤ 2 ^ (k * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    have h1 : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
    calc (k + 1) * Nat.factorial k
        ≤ 2 ^ (k + 1) * 2 ^ (k * k) := Nat.mul_le_mul h1 ih
      _ = 2 ^ (k + 1 + k * k) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((k + 1) * (k + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)

private lemma poly_bound_aux (n d : ℕ) (hd : d ≤ 6 * n + 4) :
    Nat.factorial d * (n + 1) ^ d * (14 * n + 11) ≤ 2 ^ (42 * n ^ 2 + 72 * n + 31) := by
  let D := 6 * n + 4
  have hfac : Nat.factorial d ≤ 2 ^ (D * D) :=
    (Nat.factorial_le hd).trans (factorial_le_two_pow_sq D)
  have hpow : (n + 1) ^ d ≤ 2 ^ ((n + 1) * D) := by
    calc (n + 1) ^ d
        ≤ (n + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos n) hd
      _ ≤ (2 ^ (n + 1)) ^ D := Nat.pow_le_pow_left Nat.lt_two_pow_self.le D
      _ = 2 ^ ((n + 1) * D) := (pow_mul 2 (n + 1) D).symm
  have hlin : 14 * n + 11 ≤ 2 ^ (14 * n + 11) := Nat.lt_two_pow_self.le
  have hexp : D * D + (n + 1) * D + (14 * n + 11) = 42 * n ^ 2 + 72 * n + 31 := by
    dsimp only [D]; ring
  calc Nat.factorial d * (n + 1) ^ d * (14 * n + 11)
      ≤ 2 ^ (D * D) * 2 ^ ((n + 1) * D) * 2 ^ (14 * n + 11) :=
        Nat.mul_le_mul (Nat.mul_le_mul hfac hpow) hlin
    _ = 2 ^ (D * D + (n + 1) * D + (14 * n + 11)) := by rw [← pow_add, ← pow_add]
    _ = 2 ^ (42 * n ^ 2 + 72 * n + 31) := by rw [hexp]

private lemma varCountSym_append (l r : List Sym) :
    varCountSym (l ++ r) = varCountSym l + varCountSym r := by
  simp [varCountSym, List.filterMap_append]

private lemma exists_parent_map_eq (u : List Bool) (hprim : IsPrimitive u)
    (ws : List (List Bool)) (W : List Bool) (hW : ws.flatten = W) :
    ∃ parent : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → Fin (runs u W).length,
      (∀ s r,
        let a' := (runs u ws[s.1])[r.1].1
        let k' := (runs u ws[s.1])[r.1].2
        let a := (runs u W)[(parent s r).1].1
        let k := (runs u W)[(parent s r).1].2
        a ≤ segPos ws s.1 + a' ∧
        segPos ws s.1 + a' + k' * u.length ≤ a + k * u.length ∧
        (segPos ws s.1 + a' - a) % u.length = 0) ∧
      (∀ s₁ r₁ s₂ r₂,
        (s₁.1 < s₂.1 ∨ (s₁ = s₂ ∧ r₁.1 ≤ r₂.1)) →
        (parent s₁ r₁).1 ≤ (parent s₂ r₂).1) ∧
      (∀ s r₁ r₂, parent s r₁ = parent s r₂ → r₁ = r₂) ∧
      (∀ R : Fin (runs u W).length,
        let sub := (allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)
        (sub.map fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum ≤
          (runs u W)[R.1].2 - 2 ∧
        (runs u W)[R.1].2 - 2 ≤
          (sub.map fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum + 4 * ws.length) ∧
      (∀ (R : Fin (runs u W).length) (s₀ : Fin ws.length),
        ContainedInSeg u ws s₀ (runs u W)[R.1].1 (runs u W)[R.1].2 →
        ∃ r₀ : Fin (runs u ws[s₀.1]).length,
          ((allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)) = [⟨s₀, r₀⟩] ∧
          (runs u ws[s₀.1])[r₀.1].1 = (runs u W)[R.1].1 - segPos ws s₀.1 ∧
          (runs u ws[s₀.1])[r₀.1].2 = (runs u W)[R.1].2) ∧
      (∀ (s : Fin ws.length) (r : Fin (runs u ws[s.1]).length),
        0 < r.1 → r.1 + 1 < (runs u ws[s.1]).length →
        ContainedInSeg u ws s (runs u W)[(parent s r).1].1
          (runs u W)[(parent s r).1].2) ∧
      (∀ f : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → ℕ,
        ((List.finRange ws.length).map fun s =>
          rebuildWord u ws[s.1] (fun r => if h : r < (runs u ws[s.1]).length then f s ⟨r, h⟩ else 0)).flatten =
        replaceIvs W ((List.finRange (runs u W).length).map fun R =>
          let a := (runs u W)[R.1].1
          let k := (runs u W)[R.1].2
          let sub := (allSegRuns u ws).filter fun sr => decide (parent sr.1 sr.2 = R)
          (a + u.length, a + (k - 1) * u.length,
            uPow u ((k - 2) - (sub.map fun sr => (runs u ws[sr.1.1])[sr.2.1].2 - 2).sum +
              (sub.map fun sr => f sr.1 sr.2).sum)))) := by
  subst hW
  exact exists_parent_map u hprim ws

private lemma finset_card_le_two_of_no_triple {m : ℕ} (S : Finset (Fin m))
    (hno : ∀ a b c : Fin m, a ∈ S → b ∈ S → c ∈ S → a.1 < b.1 → b.1 < c.1 → False) :
    S.card ≤ 2 := by
  by_contra hgt
  have hge : 3 ≤ S.card := by omega
  let L := S.sort (· ≤ ·)
  have hlen : L.length = S.card := Finset.length_sort _
  have hpw0 : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd0 : L.Nodup := S.sort_nodup (· ≤ ·)
  have hpw := List.pairwise_iff_getElem.mp hpw0
  have hnd := List.pairwise_iff_getElem.mp hnd0
  have hmem : ∀ i (hi : i < L.length), L[i] ∈ S := fun i hi =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have ha_mem : L[0]'(by omega) ∈ S := hmem 0 (by omega)
  have hb_mem : L[1]'(by omega) ∈ S := hmem 1 (by omega)
  have hc_mem : L[2]'(by omega) ∈ S := hmem 2 (by omega)
  have hab_le : (L[0]'(by omega)).1 ≤ (L[1]'(by omega)).1 :=
    Fin.le_iff_val_le_val.mp (hpw 0 1 (by omega) (by omega) (by omega))
  have hbc_le : (L[1]'(by omega)).1 ≤ (L[2]'(by omega)).1 :=
    Fin.le_iff_val_le_val.mp (hpw 1 2 (by omega) (by omega) (by omega))
  have hab_ne : L[0]'(by omega) ≠ L[1]'(by omega) := hnd 0 1 (by omega) (by omega) (by omega)
  have hbc_ne : L[1]'(by omega) ≠ L[2]'(by omega) := hnd 1 2 (by omega) (by omega) (by omega)
  have hab_lt : (L[0]'(by omega)).1 < (L[1]'(by omega)).1 :=
    lt_of_le_of_ne hab_le (fun h => hab_ne (Fin.ext h))
  have hbc_lt : (L[1]'(by omega)).1 < (L[2]'(by omega)).1 :=
    lt_of_le_of_ne hbc_le (fun h => hbc_ne (Fin.ext h))
  exact hno _ _ _ ha_mem hb_mem hc_mem hab_lt hbc_lt

open scoped Classical in
private lemma cross_one_side_card_le (u : List Bool) (hprim : IsPrimitive u)
    (ws : List (List Bool)) (W : List Bool) (hW : ws.flatten = W) :
    ((Finset.univ : Finset (Fin (runs u W).length)).filter fun R : Fin (runs u W).length =>
      ¬ ∃ s : Fin ws.length, ContainedInSeg u ws s (runs u W)[R.1].1 (runs u W)[R.1].2).card ≤
    2 * ws.length := by
  have hp : 0 < u.length := hprim.1
  let B : Fin ws.length → Finset (Fin (runs u W).length) := fun t =>
    Finset.univ.filter fun R =>
      (runs u W)[R.1].1 < segPos ws t.1 ∧
      segPos ws t.1 < (runs u W)[R.1].1 + (runs u W)[R.1].2 * u.length
  have hsub : ((Finset.univ : Finset (Fin (runs u W).length)).filter fun R =>
      ¬ ∃ s : Fin ws.length, ContainedInSeg u ws s (runs u W)[R.1].1 (runs u W)[R.1].2) ⊆
      Finset.univ.biUnion B := by
    intro R hR
    have hnot : ¬ ∃ s : Fin ws.length, ContainedInSeg u ws s (runs u W)[R.1].1 (runs u W)[R.1].2 :=
      (Finset.mem_filter.mp hR).2
    have hmR := runs_getElem_isMaxRun u W hp R.1 R.2
    set a := (runs u W)[R.1].1
    set k := (runs u W)[R.1].2
    have hk_pos : 0 < k * u.length := Nat.mul_pos (by have := hmR.1; omega) hp
    have hWlen : segPos ws ws.length = W.length := by
      rw [segPos_length, hW]
    have hex : ∃ m : ℕ, a < segPos ws m := ⟨ws.length, by have := hmR.2.1; omega⟩
    let t := Nat.find hex
    have ht_gt : a < segPos ws t := Nat.find_spec hex
    have ht_le : t ≤ ws.length := Nat.find_min' hex (by have := hmR.2.1; omega)
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, segPos_zero] at ht_gt
      omega
    have hprev : segPos ws (t - 1) ≤ a := by
      by_contra hgt
      exact Nat.find_min hex (show t - 1 < t by omega) (by omega)
    have hsucc : segPos ws t = segPos ws (t - 1) + (ws[t - 1]'(by omega)).length := by
      have h1 := segPos_succ ws (t - 1) (by omega)
      have h2 : t - 1 + 1 = t := by omega
      rwa [h2] at h1
    have ht_lt_end : segPos ws t < a + k * u.length := by
      by_contra hge
      apply hnot
      refine ⟨⟨t - 1, by omega⟩, ?_, ?_⟩
      · exact hprev
      · dsimp only; omega
    have ht_lt_len : t < ws.length := by
      by_contra hge
      have hteq : t = ws.length := by omega
      rw [hteq, hWlen] at ht_lt_end
      have := hmR.2.1
      omega
    exact Finset.mem_biUnion.mpr ⟨⟨t, ht_lt_len⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_gt, ht_lt_end⟩⟩
  have hcard_B : ∀ t : Fin ws.length, (B t).card ≤ 2 := by
    intro t
    apply finset_card_le_two_of_no_triple
    intro R₁ R₂ R₃ h1 h2 h3 h12 h23
    have h1' := (Finset.mem_filter.mp h1).2
    have h3' := (Finset.mem_filter.mp h3).2
    have hsep := List.pairwise_iff_getElem.mp (runs_pairwise_sep u W hprim)
    have hs12 := hsep R₁.1 R₂.1 R₁.2 R₂.2 h12
    have hs23 := hsep R₂.1 R₃.1 R₂.2 R₃.2 h23
    have hm1 := runs_getElem_isMaxRun u W hp R₁.1 R₁.2
    have hm2 := runs_getElem_isMaxRun u W hp R₂.1 R₂.2
    have hk1 : (runs u W)[R₁.1].2 * u.length = ((runs u W)[R₁.1].2 - 1) * u.length + u.length := by
      have h : (runs u W)[R₁.1].2 = ((runs u W)[R₁.1].2 - 1) + 1 := by have := hm1.1; omega
      conv_lhs => rw [h, Nat.succ_mul]
    have hk2 : 2 * u.length ≤ ((runs u W)[R₂.1].2 - 1) * u.length :=
      Nat.mul_le_mul_right _ (by have := hm2.1; omega)
    omega
  calc ((Finset.univ : Finset (Fin (runs u W).length)).filter fun R =>
        ¬ ∃ s : Fin ws.length, ContainedInSeg u ws s (runs u W)[R.1].1 (runs u W)[R.1].2).card
      ≤ (Finset.univ.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ t : Fin ws.length, (B t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin ws.length, 2 := Finset.sum_le_sum fun t _ => hcard_B t
    _ = 2 * ws.length := by simp [Nat.mul_comm]

private lemma list_sum_split_coeff {α : Type*} {d : ℕ}
    (sub : List α)
    (val : α → ℕ) (fixed : α → ℕ) (idx : α → Option (Fin d)) (y : Fin d → ℕ)
    (hsplit : ∀ a ∈ sub,
      match idx a with
      | none => val a = fixed a
      | some j => val a = y j ∧ fixed a = 0) :
    (sub.map val).sum =
      (sub.map fixed).sum +
      ∑ j : Fin d, ((sub.filter fun a => decide (idx a = some j)).length) * y j := by
  induction sub with
  | nil => simp
  | cons a rest ih =>
    have hrest := ih (fun b hb => hsplit b (List.mem_cons_of_mem _ hb))
    have ha := hsplit a (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, hrest]
    cases hidx : idx a with
    | none =>
      rw [hidx] at ha
      have hfilt : ∀ j : Fin d,
          ((a :: rest).filter fun b => decide (idx b = some j)).length =
          (rest.filter fun b => decide (idx b = some j)).length := by
        intro j
        simp [hidx]
      simp only [hfilt, ha]
      omega
    | some j₀ =>
      rw [hidx] at ha
      have hfilt : ∀ j : Fin d,
          ((a :: rest).filter fun b => decide (idx b = some j)).length * y j =
          (rest.filter fun b => decide (idx b = some j)).length * y j +
          if j = j₀ then y j₀ else 0 := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          simp [hidx, Nat.succ_mul]
        · have hne : j₀ ≠ j := fun h => hj h.symm
          simp [hidx, hne, hj]
      simp only [hfilt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ha.1, ha.2]
      omega

private lemma segs_eval_flatten_eq (σ τ : ℕ → List Bool)
    (segs : List (List Bool ⊕ ℕ)) (ws : List (List Bool)) (hws : ws = segs.map (evalSeg σ))
    (u : List Bool) (f : (s : Fin ws.length) → Fin (runs u ws[s.1]).length → ℕ)
    (hmatch : ∀ s : Fin ws.length,
      evalSeg τ (segs[s.1]'(by have h := congrArg List.length hws; simp only [List.length_map] at h; exact h ▸ s.2)) =
      rebuildWord u ws[s.1] (fun r => if h : r < (runs u ws[s.1]).length then f s ⟨r, h⟩ else 0)) :
    evalSegs τ segs =
      ((List.finRange ws.length).map fun s =>
        rebuildWord u ws[s.1] (fun r => if h : r < (runs u ws[s.1]).length then f s ⟨r, h⟩ else 0)).flatten := by
  unfold evalSegs
  congr 1
  have hlen : segs.length = ws.length := by simp [hws]
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
  simp only [List.length_map] at hi1
  simp only [List.getElem_map]
  have hi_fr : (List.finRange ws.length)[i]'(by simpa [hlen] using hi1) = ⟨i, by omega⟩ :=
    Fin.ext (by simp)
  rw [hi_fr]
  exact hmatch ⟨i, by omega⟩

private lemma nodup_fst_filter_le {ws : List (List Bool)} {u : List Bool}
    (sub : List (SegRun u ws)) (hnd : sub.Nodup)
    (hinj : ∀ a ∈ sub, ∀ b ∈ sub, a.1 = b.1 → a = b)
    (P : Fin ws.length → Bool)
    (hP : ∀ a ∈ sub, P a.1 = true) :
    sub.length ≤ ((List.finRange ws.length).filter P).length := by
  have hnd_map : (sub.map Sigma.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    exact hinj
  have hsub_map : sub.map Sigma.fst ⊆ (List.finRange ws.length).filter P := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    exact List.mem_filter.mpr ⟨List.mem_finRange a.1, hP a ha⟩
  have hcard := List.Subperm.length_le (List.subperm_of_subset hnd_map hsub_map)
  simpa using hcard

/-! #### Modular SideCtx & Equivalence-Class Lemmas -/

private lemma SideCtx.ws_len_eq {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) : sc.ws.length = (coalesce sc.s).length := by
  have h := congrArg List.length sc.hws
  simpa only [List.length_map] using h

private lemma SideCtx.ws_getElem {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (k : Fin sc.ws.length) :
    sc.ws[k.1] = evalSeg σ ((coalesce sc.s)[k.1]'(sc.ws_len_eq ▸ k.2)) := by
  have h1 : ∀ (l : List (List Bool)) (hl : l = (coalesce sc.s).map (evalSeg σ)) (i : ℕ) (hi : i < l.length),
      l[i]'hi = ((coalesce sc.s).map (evalSeg σ))[i]'(hl ▸ hi) := by
    rintro _ rfl _ _; rfl
  rw [h1 sc.ws sc.hws k.1 k.2, List.getElem_map]

private lemma SideCtx.segToVRun_val {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (sr : SegRun u sc.ws) (v : VRun u σ varFinset)
    (hv : sc.segToVRun sr = some v) :
    varRunVal v = (runs u sc.ws[sr.1.1])[sr.2.1].2 - 2 := by
  dsimp only [SideCtx.segToVRun] at hv
  split at hv
  · cases hv
  · rename_i j hL
    cases hv
    dsimp only [varRunVal]
    congr 2
    have hws_eq : sc.ws[sr.1.1] = σ j := by
      rw [sc.ws_getElem sr.1, hL]; rfl
    have h1 : ∀ (w₁ w₂ : List Bool) (h : w₁ = w₂) (k : ℕ) (hk : k < (runs u w₁).length),
        (runs u w₂)[k]'(h ▸ hk) = (runs u w₁)[k]'hk := by
      rintro _ _ rfl _ _; rfl
    exact h1 sc.ws[sr.1.1] (σ j) hws_eq sr.2.1 sr.2.2

private lemma SideCtx.segToVRun_none_le {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (p B : ℕ) (hp : 0 < p) (hulen : u.length = p)
    (hs_le : sc.s.length ≤ B) (sr : SegRun u sc.ws) (hnone : sc.segToVRun sr = none) :
    (runs u sc.ws[sr.1.1])[sr.2.1].2 - 2 ≤ B / p := by
  dsimp only [SideCtx.segToVRun] at hnone
  split at hnone
  · rename_i cs hL
    have hws_eq : sc.ws[sr.1.1] = cs := by
      rw [sc.ws_getElem sr.1, hL]; rfl
    have hcs_le : cs.length ≤ B :=
      (constLen_coalesce_le sc.s cs (hL ▸ List.getElem_mem _)).trans hs_le
    have hlen_ws : sc.ws[sr.1.1].length = cs.length := congrArg List.length hws_eq
    have hm := runs_getElem_isMaxRun u sc.ws[sr.1.1] (by omega) sr.2.1 sr.2.2
    have h2 : (runs u sc.ws[sr.1.1])[sr.2.1].1 + (runs u sc.ws[sr.1.1])[sr.2.1].2 * u.length ≤
        sc.ws[sr.1.1].length := hm.2.1
    rw [hulen, hlen_ws] at h2
    have hmul : (runs u sc.ws[sr.1.1])[sr.2.1].2 * p ≤ B := by omega
    have hdiv : (runs u sc.ws[sr.1.1])[sr.2.1].2 ≤ B / p := (Nat.le_div_iff_mul_le hp).mpr hmul
    omega
  · cases hnone

private lemma SideCtx.segToVRun_mid_iff {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (sr : SegRun u sc.ws) (v : VRun u σ varFinset)
    (hv : sc.segToVRun sr = some v) :
    (0 < sr.2.1 ∧ sr.2.1 + 1 < (runs u sc.ws[sr.1.1]).length ↔
     0 < v.2.1 ∧ v.2.1 + 1 < (runs u (σ v.1.1)).length) := by
  dsimp only [SideCtx.segToVRun] at hv
  split at hv
  · cases hv
  · rename_i j hL
    cases hv
    have hws_eq : sc.ws[sr.1.1] = σ j := by
      rw [sc.ws_getElem sr.1, hL]; rfl
    simp only [hws_eq]

private lemma SideCtx.cVal_le {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (R : Fin (runs u W).length) :
    sc.cVal R ≤ 4 * sc.ws.length := by
  have h1 := (sc.hpar_sum R).1
  have h2 := (sc.hpar_sum R).2
  dsimp only [SideCtx.cVal, SideCtx.sub] at *
  omega

private lemma SideCtx.cont_sing {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (R : Fin (runs u W).length) (hC : sc.Contained R) :
    ∃ sr : SegRun u sc.ws, sc.sub R = [sr] ∧
      (runs u sc.ws[sr.1.1])[sr.2.1].2 = (runs u W)[R.1].2 ∧ sc.cVal R = 0 := by
  obtain ⟨k₀, hcs⟩ := hC
  obtain ⟨r₀, hsub, _, hk⟩ := sc.hpar_sing R k₀ hcs
  refine ⟨⟨k₀, r₀⟩, hsub, hk, ?_⟩
  dsimp only [SideCtx.cVal, SideCtx.sub]
  rw [hsub]
  simp [hk]

private lemma SideCtx.sub_len_le {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (R : Fin (runs u W).length) :
    (sc.sub R).length ≤ sc.ws.length := by
  have h1 := nodup_fst_filter_le (sc.sub R) ((allSegRuns_nodup u sc.ws).filter _)
    (fun a ha b hb hfst => by
      have ha' : sc.parent a.1 a.2 = R := by simpa [SideCtx.sub] using (List.mem_filter.mp ha).2
      have hb' : sc.parent b.1 b.2 = R := by simpa [SideCtx.sub] using (List.mem_filter.mp hb).2
      rcases a with ⟨s₁, r₁⟩; rcases b with ⟨s₂, r₂⟩
      dsimp only at hfst ha' hb'
      subst hfst
      have hr := sc.hpar_inj s₁ r₁ r₂ (ha'.trans hb'.symm)
      subst hr; rfl)
    (fun _ => true) (fun _ _ => rfl)
  simpa using h1

private lemma SideCtx.segToVRun_isRight {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (sr : SegRun u sc.ws) (v : VRun u σ varFinset)
    (hv : sc.segToVRun sr = some v) :
    ((coalesce sc.s)[sr.1.1]'(sc.ws_len_eq ▸ sr.1.2)).isRight = true := by
  dsimp only [SideCtx.segToVRun] at hv
  split at hv
  · cases hv
  · rename_i j hL
    rw [hL]; rfl

private lemma SideCtx.segToVRun_inl {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (sr : SegRun u sc.ws) (cs : List Bool)
    (hL : (coalesce sc.s)[sr.1.1]'(sc.ws_len_eq ▸ sr.1.2) = .inl cs) :
    sc.segToVRun sr = none := by
  dsimp only [SideCtx.segToVRun]
  split
  · rfl
  · rename_i j hL'; rw [hL] at hL'; cases hL'

private lemma SideCtx.segToVRun_inr {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (sr : SegRun u sc.ws) (j : ℕ)
    (hL : (coalesce sc.s)[sr.1.1]'(sc.ws_len_eq ▸ sr.1.2) = .inr j) :
    ∃ (hj : j ∈ varFinset) (hr : sr.2.1 < (runs u (σ j)).length),
      sc.segToVRun sr = some ⟨⟨j, hj⟩, ⟨sr.2.1, hr⟩⟩ := by
  have hj : j ∈ varFinset := sc.hmem_coal j (hL ▸ List.getElem_mem _)
  have hws : sc.ws[sr.1.1] = σ j := by rw [sc.ws_getElem sr.1, hL]; rfl
  have hr : sr.2.1 < (runs u (σ j)).length := hws ▸ sr.2.2
  refine ⟨hj, hr, ?_⟩
  dsimp only [SideCtx.segToVRun]
  split
  · rename_i cs hL'; rw [hL] at hL'; cases hL'
  · rename_i j' hL'
    rw [hL] at hL'
    injection hL' with hj_eq
    subst hj_eq
    rfl

private lemma SideCtx.coeff_le {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (sc : SideCtx u σ varFinset W) (R : Fin (runs u W).length)
    (P : VRun u σ varFinset → Bool) :
    ((sc.sub R).filter fun sr =>
      match sc.segToVRun sr with | none => false | some v => P v).length ≤ varCountSym sc.s := by
  let subFilt := (sc.sub R).filter fun sr =>
    match sc.segToVRun sr with | none => false | some v => P v
  have hnd : subFilt.Nodup := ((allSegRuns_nodup u sc.ws).filter _).filter _
  have hinj : ∀ a ∈ subFilt, ∀ b ∈ subFilt, a.1 = b.1 → a = b := by
    intro a ha b hb hfst
    have ha' : sc.parent a.1 a.2 = R := by
      simpa [SideCtx.sub] using (List.mem_filter.mp (List.mem_filter.mp ha).1).2
    have hb' : sc.parent b.1 b.2 = R := by
      simpa [SideCtx.sub] using (List.mem_filter.mp (List.mem_filter.mp hb).1).2
    rcases a with ⟨s₁, r₁⟩; rcases b with ⟨s₂, r₂⟩
    dsimp only at hfst ha' hb'
    subst hfst
    have hr := sc.hpar_inj s₁ r₁ r₂ (ha'.trans hb'.symm)
    subst hr; rfl
  have hP : ∀ a ∈ subFilt, ((coalesce sc.s)[a.1.1]'(sc.ws_len_eq ▸ a.1.2)).isRight = true := by
    intro a ha
    have hpred := (List.mem_filter.mp ha).2
    cases hv : sc.segToVRun a with
    | none => simp [hv] at hpred
    | some v => exact sc.segToVRun_isRight a v hv
  have h1 := nodup_fst_filter_le subFilt hnd hinj
    (fun k => ((coalesce sc.s)[k.1]'(sc.ws_len_eq ▸ k.2)).isRight) hP
  have h2 : ((List.finRange sc.ws.length).filter fun k =>
      ((coalesce sc.s)[k.1]'(sc.ws_len_eq ▸ k.2)).isRight).length =
      (coalesce sc.s).countP Sum.isRight := by
    rw [List.countP_eq_length_filter]
    have hmap : coalesce sc.s =
        (List.finRange sc.ws.length).map fun k => (coalesce sc.s)[k.1]'(sc.ws_len_eq ▸ k.2) := by
      refine List.ext_getElem (by simp [sc.ws_len_eq]) fun i hi1 hi2 => by simp
    conv_rhs => rw [hmap, List.filter_map, List.length_map]
    rfl
  rw [h2, varCount_coalesce] at h1
  exact h1

private lemma SideCtx.subst_tau_eq {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (hprim : IsPrimitive u) (sc : SideCtx u σ varFinset W) (x : VRun u σ varFinset → ℕ) :
    subst (tauOf u σ varFinset x) sc.s =
      replaceIvs W ((List.finRange (runs u W).length).map fun R =>
        let a := (runs u W)[R.1].1
        let k := (runs u W)[R.1].2
        (a + u.length, a + (k - 1) * u.length,
          uPow u (sc.cVal R + ((sc.sub R).map fun sr => sc.fVal x sr.1 sr.2).sum))) := by
  rw [← evalSegs_coalesce (tauOf u σ varFinset x) sc.s]
  have hflat : evalSegs (tauOf u σ varFinset x) (coalesce sc.s) =
      ((List.finRange sc.ws.length).map fun k =>
        rebuildWord u sc.ws[k.1] (fun r =>
          if h : r < (runs u sc.ws[k.1]).length then sc.fVal x k ⟨r, h⟩ else 0)).flatten := by
    apply segs_eval_flatten_eq σ (tauOf u σ varFinset x) (coalesce sc.s) sc.ws sc.hws u (sc.fVal x)
    intro k
    have hlen : k.1 < (coalesce sc.s).length := sc.ws_len_eq ▸ k.2
    cases hL : (coalesce sc.s)[k.1]'hlen with
    | inl cs =>
      have hws_eq : sc.ws[k.1] = cs := by rw [sc.ws_getElem k, hL]; rfl
      have hf_eq : (fun r => if h : r < (runs u sc.ws[k.1]).length then sc.fVal x k ⟨r, h⟩ else 0) =
          (fun r => if h : r < (runs u sc.ws[k.1]).length then (runs u sc.ws[k.1])[r].2 - 2 else 0) := by
        ext r
        split_ifs with hr
        · dsimp only [SideCtx.fVal]
          rw [sc.segToVRun_inl ⟨k, ⟨r, hr⟩⟩ cs hL]
        · rfl
      rw [hf_eq, rebuildWord_orig u sc.ws[k.1] hprim, hws_eq]
      rfl
    | inr j =>
      have hj : j ∈ varFinset := sc.hmem_coal j (hL ▸ List.getElem_mem hlen)
      have hws_eq : sc.ws[k.1] = σ j := by rw [sc.ws_getElem k, hL]; rfl
      simp only [evalSeg, tauOf, dif_pos hj]
      have hfun : (fun r => if hr : r < (runs u (σ j)).length then x ⟨⟨j, hj⟩, ⟨r, hr⟩⟩ else 0) =
          (fun r => if h : r < (runs u sc.ws[k.1]).length then sc.fVal x k ⟨r, h⟩ else 0) := by
        ext r
        by_cases hr : r < (runs u (σ j)).length
        · have hr' : r < (runs u sc.ws[k.1]).length := hws_eq.symm ▸ hr
          simp only [dif_pos hr, dif_pos hr', SideCtx.fVal]
          obtain ⟨hj', hr'', hseg⟩ := sc.segToVRun_inr ⟨k, ⟨r, hr'⟩⟩ j hL
          rw [hseg]
        · have hr' : ¬ r < (runs u sc.ws[k.1]).length := by simpa [hws_eq] using hr
          simp [hr, hr']
      have hcongr : ∀ (w₁ w₂ : List Bool) (g₁ g₂ : ℕ → ℕ), w₁ = w₂ → g₁ = g₂ →
          rebuildWord u w₁ g₁ = rebuildWord u w₂ g₂ := by
        rintro _ _ _ _ rfl rfl; rfl
      exact hcongr (σ j) sc.ws[k.1] _ _ hws_eq.symm hfun
  rw [hflat, sc.hpar_reb (sc.fVal x)]
  rfl

private lemma h2_subst_tau_eq {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ} {W : List Bool}
    (hprim : IsPrimitive u) (scL scR : SideCtx u σ varFinset W)
    (x : VRun u σ varFinset → ℕ)
    (heqR : ∀ R : Fin (runs u W).length,
      scL.cVal R + ((scL.sub R).map fun sr => scL.fVal x sr.1 sr.2).sum =
      scR.cVal R + ((scR.sub R).map fun sr => scR.fVal x sr.1 sr.2).sum) :
    subst (tauOf u σ varFinset x) scL.s = subst (tauOf u σ varFinset x) scR.s := by
  rw [scL.subst_tau_eq hprim x, scR.subst_tau_eq hprim x]
  congr 1
  apply List.map_congr_left
  intro R _
  dsimp only
  congr 2
  exact congrArg (uPow u) (heqR R)

private lemma h2_no_strict_drop {u : List Bool} {l r : List Sym} {σ : ℕ → List Bool}
    {varFinset : Finset ℕ}
    (hprim : IsPrimitive u) (hsol : subst σ l = subst σ r)
    (hmin_sol : ∀ τ, subst τ l = subst τ r → (subst σ l).length ≤ (subst τ l).length)
    (hmem_varFinset : ∀ j, j ∈ varFinset ↔ Sym.var j ∈ l ++ r)
    (x : VRun u σ varFinset → ℕ)
    (hle : ∀ v, x v ≤ varRunVal v) (hlt : ∃ v, x v < varRunVal v)
    (htx : subst (tauOf u σ varFinset x) l = subst (tauOf u σ varFinset x) r) : False := by
  obtain ⟨v₀, hlt₀⟩ := hlt
  have hlen_le : ∀ j, (tauOf u σ varFinset x j).length ≤ (σ j).length := by
    intro j
    dsimp only [tauOf]
    split_ifs with hj
    · exact rebuildWord_length_le u (σ j) hprim _ (fun r hr => by
        simpa [dif_pos hr, varRunVal] using hle ⟨⟨j, hj⟩, ⟨r, hr⟩⟩)
    · exact le_refl _
  have hlen_lt : (tauOf u σ varFinset x v₀.1.1).length < (σ v₀.1.1).length := by
    dsimp only [tauOf]
    rw [dif_pos v₀.1.2]
    exact rebuildWord_length_lt u (σ v₀.1.1) hprim _
      (fun r hr => by simpa [dif_pos hr, varRunVal] using hle ⟨v₀.1, ⟨r, hr⟩⟩)
      ⟨v₀.2.1, v₀.2.2, by simpa [dif_pos v₀.2.2, varRunVal] using hlt₀⟩
  have hmem_lr : Sym.var v₀.1.1 ∈ l ++ r := (hmem_varFinset v₀.1.1).mp v₀.1.2
  have hmin_tx := hmin_sol (tauOf u σ varFinset x) htx
  rcases List.mem_append.mp hmem_lr with hml | hmr
  · have := subst_length_lt_of_le σ (tauOf u σ varFinset x) l hlen_le ⟨v₀.1.1, hml, hlen_lt⟩
    omega
  · have := subst_length_lt_of_le σ (tauOf u σ varFinset x) r hlen_le ⟨v₀.1.1, hmr, hlen_lt⟩
    rw [← htx, ← hsol] at this
    omega

private lemma h2_varRunVal_eq_of_cls {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ}
    {W : List Bool} (scL scR : SideCtx u σ varFinset W)
    (v₁ v₂ : VRun u σ varFinset) (hq : mkCls scL scR v₁ = mkCls scL scR v₂) :
    varRunVal v₁ = varRunVal v₂ := by
  have hedge : ∀ a b, PureEdge scL scR a b → varRunVal a = varRunVal b := by
    rintro a b ⟨R, hnc, srL, srR, hsubL, hsubR, hva, hvb⟩
    have hCL : scL.Contained R := by by_contra h; exact hnc (Or.inl h)
    have hCR : scR.Contained R := by by_contra h; exact hnc (Or.inr h)
    obtain ⟨srL', hsubL', hkL, _⟩ := scL.cont_sing R hCL
    obtain ⟨srR', hsubR', hkR, _⟩ := scR.cont_sing R hCR
    have heL : srL = srL' := by simpa using hsubL.symm.trans hsubL'
    have heR : srR = srR' := by simpa using hsubR.symm.trans hsubR'
    subst heL heR
    rw [scL.segToVRun_val srL a hva, scR.segToVRun_val srR b hvb, hkL, hkR]
  have hrel : Relation.EqvGen (PureEdge scL scR) v₁ v₂ := Quotient.exact hq
  clear hq
  induction hrel with
  | rel a b h => exact hedge a b h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma h2_constFixed_le {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ}
    {W : List Bool} (scL scR : SideCtx u σ varFinset W) (p B : ℕ)
    (hp : 0 < p) (hulen : u.length = p)
    (hL_le : scL.s.length ≤ B) (hR_le : scR.s.length ≤ B)
    (v : VRun u σ varFinset) (hcf : ConstFixed scL scR (mkCls scL scR v)) :
    varRunVal v ≤ B / p := by
  obtain ⟨v₀, hq, R, hnc, srL, srR, hsubL, hsubR, hcase⟩ := hcf
  rw [← h2_varRunVal_eq_of_cls scL scR v₀ v hq]
  have hCL : scL.Contained R := by by_contra h; exact hnc (Or.inl h)
  have hCR : scR.Contained R := by by_contra h; exact hnc (Or.inr h)
  obtain ⟨srL', hsubL', hkL, _⟩ := scL.cont_sing R hCL
  obtain ⟨srR', hsubR', hkR, _⟩ := scR.cont_sing R hCR
  have heL : srL = srL' := by simpa using hsubL.symm.trans hsubL'
  have heR : srR = srR' := by simpa using hsubR.symm.trans hsubR'
  subst heL heR
  rcases hcase with ⟨hv, hnone⟩ | ⟨hnone, hv⟩
  · rw [scL.segToVRun_val srL v₀ hv, hkL, ← hkR]
    exact scR.segToVRun_none_le p B hp hulen hR_le srR hnone
  · rw [scR.segToVRun_val srR v₀ hv, hkR, ← hkL]
    exact scL.segToVRun_none_le p B hp hulen hL_le srL hnone

private lemma h2_no_free {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ}
    {W : List Bool} (hprim : IsPrimitive u) (scL scR : SideCtx u σ varFinset W)
    (hno_drop : ∀ x : VRun u σ varFinset → ℕ,
      (∀ v, x v ≤ varRunVal v) → (∃ v, x v < varRunVal v) →
      subst (tauOf u σ varFinset x) scL.s = subst (tauOf u σ varFinset x) scR.s → False) :
    ∀ C : RunCls scL scR, ConstFixed scL scR C ∨ InCross scL scR C := by
  classical
  intro C
  by_cases hcf : ConstFixed scL scR C
  · exact Or.inl hcf
  · right
    refine ⟨hcf, ?_⟩
    by_contra hnot_cross
    obtain ⟨v₀, hv₀⟩ := Quotient.exists_rep C
    let x' : VRun u σ varFinset → ℕ := fun v => if mkCls scL scR v = C then 0 else varRunVal v
    have hx'_le : ∀ v, x' v ≤ varRunVal v := by
      intro v; dsimp only [x']; split_ifs <;> omega
    have hx'_lt : ∃ v, x' v < varRunVal v := by
      refine ⟨v₀, ?_⟩
      dsimp only [x']
      rw [if_pos hv₀]
      have hm := runs_getElem_isMaxRun u (σ v₀.1.1) hprim.1 v₀.2.1 v₀.2.2
      have := hm.1
      dsimp only [varRunVal]
      omega
    have hx'_eq : subst (tauOf u σ varFinset x') scL.s = subst (tauOf u σ varFinset x') scR.s := by
      apply h2_subst_tau_eq hprim scL scR x'
      intro R
      by_cases hcr : IsCross scL scR R
      · have hL_same : ((scL.sub R).map fun sr => scL.fVal x' sr.1 sr.2).sum =
            ((scL.sub R).map fun sr => (runs u scL.ws[sr.1.1])[sr.2.1].2 - 2).sum := by
          congr 1
          apply List.map_congr_left
          intro sr hsr
          dsimp only [SideCtx.fVal]
          cases hv : scL.segToVRun sr with
          | none => rfl
          | some v =>
            have hne : mkCls scL scR v ≠ C := fun hcls =>
              hnot_cross ⟨R, hcr, Or.inl ⟨sr, hsr, v, hv, hcls⟩⟩
            simp [x', hne, scL.segToVRun_val sr v hv]
        have hR_same : ((scR.sub R).map fun sr => scR.fVal x' sr.1 sr.2).sum =
            ((scR.sub R).map fun sr => (runs u scR.ws[sr.1.1])[sr.2.1].2 - 2).sum := by
          congr 1
          apply List.map_congr_left
          intro sr hsr
          dsimp only [SideCtx.fVal]
          cases hv : scR.segToVRun sr with
          | none => rfl
          | some v =>
            have hne : mkCls scL scR v ≠ C := fun hcls =>
              hnot_cross ⟨R, hcr, Or.inr ⟨sr, hsr, v, hv, hcls⟩⟩
            simp [x', hne, scR.segToVRun_val sr v hv]
        rw [hL_same, hR_same]
        have h1 := (scL.hpar_sum R).1
        have h2 := (scR.hpar_sum R).1
        dsimp only [SideCtx.cVal, SideCtx.sub] at *
        omega
      · have hCL : scL.Contained R := by by_contra h; exact hcr (Or.inl h)
        have hCR : scR.Contained R := by by_contra h; exact hcr (Or.inr h)
        obtain ⟨srL, hsubL, hkL, hcL0⟩ := scL.cont_sing R hCL
        obtain ⟨srR, hsubR, hkR, hcR0⟩ := scR.cont_sing R hCR
        rw [hcL0, hcR0, hsubL, hsubR]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
        dsimp only [SideCtx.fVal]
        cases hvL : scL.segToVRun srL with
        | none =>
          cases hvR : scR.segToVRun srR with
          | none => rw [hkL, hkR]
          | some vR =>
            have hne : mkCls scL scR vR ≠ C := fun hcls =>
              hcf ⟨vR, hcls, R, hcr, srL, srR, hsubL, hsubR, Or.inr ⟨hvL, hvR⟩⟩
            simp [x', hne, scR.segToVRun_val srR vR hvR, hkL, hkR]
        | some vL =>
          cases hvR : scR.segToVRun srR with
          | none =>
            have hne : mkCls scL scR vL ≠ C := fun hcls =>
              hcf ⟨vL, hcls, R, hcr, srL, srR, hsubL, hsubR, Or.inl ⟨hvL, hvR⟩⟩
            simp [x', hne, scL.segToVRun_val srL vL hvL, hkL, hkR]
          | some vR =>
            have hclseq : mkCls scL scR vL = mkCls scL scR vR :=
              Quotient.sound (Relation.EqvGen.rel vL vR ⟨R, hcr, srL, srR, hsubL, hsubR, hvL, hvR⟩)
            dsimp only [x']
            rw [hclseq, h2_varRunVal_eq_of_cls scL scR vL vR hclseq]
    exact hno_drop x' hx'_le hx'_lt hx'_eq

section
open scoped Classical

private lemma h2_cross_card_le {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ}
    {W : List Bool} (hprim : IsPrimitive u) (scL scR : SideCtx u σ varFinset W)
    (n : ℕ) (hLR_len : scL.ws.length + scR.ws.length ≤ 2 * n + 2) :
    ((Finset.univ : Finset (Fin (runs u W).length)).filter (IsCross scL scR)).card ≤ 4 * n + 4 := by
  let CrossL := (Finset.univ : Finset (Fin (runs u W).length)).filter fun R => ¬ scL.Contained R
  let CrossR := (Finset.univ : Finset (Fin (runs u W).length)).filter fun R => ¬ scR.Contained R
  have hsub : ((Finset.univ : Finset (Fin (runs u W).length)).filter (IsCross scL scR)) ⊆
      CrossL ∪ CrossR := by
    intro R hR
    rcases (Finset.mem_filter.mp hR).2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have h1 : CrossL.card ≤ 2 * scL.ws.length := by
    have heq : CrossL = (Finset.univ : Finset (Fin (runs u W).length)).filter fun R =>
        ¬ ∃ s : Fin scL.ws.length, ContainedInSeg u scL.ws s (runs u W)[R.1].1 (runs u W)[R.1].2 := by
      ext R; simp [CrossL, SideCtx.Contained]
    rw [heq]
    exact cross_one_side_card_le u hprim scL.ws W scL.hW
  have h2 : CrossR.card ≤ 2 * scR.ws.length := by
    have heq : CrossR = (Finset.univ : Finset (Fin (runs u W).length)).filter fun R =>
        ¬ ∃ s : Fin scR.ws.length, ContainedInSeg u scR.ws s (runs u W)[R.1].1 (runs u W)[R.1].2 := by
      ext R; simp [CrossR, SideCtx.Contained]
    rw [heq]
    exact cross_one_side_card_le u hprim scR.ws W scR.hW
  calc ((Finset.univ : Finset (Fin (runs u W).length)).filter (IsCross scL scR)).card
      ≤ (CrossL ∪ CrossR).card := Finset.card_le_card hsub
    _ ≤ CrossL.card + CrossR.card := Finset.card_union_le _ _
    _ ≤ 2 * scL.ws.length + 2 * scR.ws.length := Nat.add_le_add h1 h2
    _ ≤ 4 * n + 4 := by omega

private lemma h2_active_card_le {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ}
    {W : List Bool} (scL scR : SideCtx u σ varFinset W)
    (n : ℕ) (hvar_card : varFinset.card ≤ n)
    (hCross_card : ((Finset.univ : Finset (Fin (runs u W).length)).filter (IsCross scL scR)).card ≤ 4 * n + 4) :
    ((Finset.univ : Finset (RunCls scL scR)).filter (InCross scL scR)).card ≤ 6 * n + 4 := by
  let CrossFin := (Finset.univ : Finset (Fin (runs u W).length)).filter (IsCross scL scR)
  let ActiveFin := (Finset.univ : Finset (RunCls scL scR)).filter (InCross scL scR)
  let EndV : Finset (VRun u σ varFinset) := Finset.univ.filter fun v =>
    v.2.1 = 0 ∨ v.2.1 + 1 = (runs u (σ v.1.1)).length
  let EndCls : Finset (RunCls scL scR) := EndV.image (mkCls scL scR)
  have hEndV_card : EndV.card ≤ 2 * varFinset.card := by
    let perVar : varFinset → Finset (VRun u σ varFinset) := fun j =>
      (Finset.univ.filter fun r : Fin (runs u (σ j.1)).length =>
        r.1 = 0 ∨ r.1 + 1 = (runs u (σ j.1)).length).image fun r => ⟨j, r⟩
    have hsub : EndV ⊆ Finset.univ.biUnion perVar := by
      intro v hv
      refine Finset.mem_biUnion.mpr ⟨v.1, Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.mpr ⟨v.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hv).2⟩, rfl⟩
    have hper_le : ∀ j : varFinset, (perVar j).card ≤ 2 := by
      intro j
      refine (Finset.card_image_le).trans ?_
      apply finset_card_le_two_of_no_triple
      intro a b c ha hb hc hab hbc
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hc' := (Finset.mem_filter.mp hc).2
      omega
    calc EndV.card ≤ (Finset.univ.biUnion perVar).card := Finset.card_le_card hsub
      _ ≤ ∑ j : varFinset, (perVar j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : varFinset, 2 := Finset.sum_le_sum fun j _ => hper_le j
      _ = 2 * varFinset.card := by simp [Nat.mul_comm]
  let midCls : CrossFin → Option (RunCls scL scR) := fun R =>
    if hL : scL.Contained R.1 then
      let srL := Classical.choose (scL.cont_sing R.1 hL)
      (scL.segToVRun srL).map (mkCls scL scR)
    else if hR : scR.Contained R.1 then
      let srR := Classical.choose (scR.cont_sing R.1 hR)
      (scR.segToVRun srR).map (mkCls scL scR)
    else none
  let MidCls : Finset (RunCls scL scR) := Finset.univ.biUnion fun R : CrossFin => (midCls R).toFinset
  have hMidCls_card : MidCls.card ≤ CrossFin.card := by
    calc MidCls.card ≤ ∑ R : CrossFin, (midCls R).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _R : CrossFin, 1 := Finset.sum_le_sum fun R _ => by
          cases midCls R <;> simp
      _ = CrossFin.card := by simp
  have hAct_sub : ActiveFin ⊆ EndCls ∪ MidCls := by
    intro C hC
    obtain ⟨_, R, hcr, hmemR⟩ := (Finset.mem_filter.mp hC).2
    have hRfin : R ∈ CrossFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩
    rcases hmemR with ⟨sr, hsr, v, hv, rfl⟩ | ⟨sr, hsr, v, hv, rfl⟩
    · by_cases hend : v.2.1 = 0 ∨ v.2.1 + 1 = (runs u (σ v.1.1)).length
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hend⟩, rfl⟩)
      · apply Finset.mem_union_right
        have hmid_v : 0 < v.2.1 ∧ v.2.1 + 1 < (runs u (σ v.1.1)).length := by
          have := v.2.2; omega
        have hmid_sr := (scL.segToVRun_mid_iff sr v hv).mpr hmid_v
        have hpar_eq : scL.parent sr.1 sr.2 = R := by
          simpa [SideCtx.sub] using (List.mem_filter.mp hsr).2
        have hCL : scL.Contained R := by
          refine ⟨sr.1, ?_⟩
          rw [← hpar_eq]
          exact scL.hpar_mid sr.1 sr.2 hmid_sr.1 hmid_sr.2
        refine Finset.mem_biUnion.mpr ⟨⟨R, hRfin⟩, Finset.mem_univ _, ?_⟩
        have hspec := Classical.choose_spec (scL.cont_sing R hCL)
        have hsr_eq : sr = Classical.choose (scL.cont_sing R hCL) := by
          have h1 : sr ∈ [Classical.choose (scL.cont_sing R hCL)] := hspec.1 ▸ hsr
          simpa using h1
        simp only [midCls, dif_pos hCL, ← hsr_eq, hv, Option.map_some, Option.toFinset_some,
          Finset.mem_singleton]
    · by_cases hend : v.2.1 = 0 ∨ v.2.1 + 1 = (runs u (σ v.1.1)).length
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hend⟩, rfl⟩)
      · apply Finset.mem_union_right
        have hmid_v : 0 < v.2.1 ∧ v.2.1 + 1 < (runs u (σ v.1.1)).length := by
          have := v.2.2; omega
        have hmid_sr := (scR.segToVRun_mid_iff sr v hv).mpr hmid_v
        have hpar_eq : scR.parent sr.1 sr.2 = R := by
          simpa [SideCtx.sub] using (List.mem_filter.mp hsr).2
        have hCR : scR.Contained R := by
          refine ⟨sr.1, ?_⟩
          rw [← hpar_eq]
          exact scR.hpar_mid sr.1 sr.2 hmid_sr.1 hmid_sr.2
        have hnotCL : ¬ scL.Contained R := by
          rcases hcr with h1 | h2
          · exact h1
          · exact (h2 hCR).elim
        refine Finset.mem_biUnion.mpr ⟨⟨R, hRfin⟩, Finset.mem_univ _, ?_⟩
        have hspec := Classical.choose_spec (scR.cont_sing R hCR)
        have hsr_eq : sr = Classical.choose (scR.cont_sing R hCR) := by
          have h1 : sr ∈ [Classical.choose (scR.cont_sing R hCR)] := hspec.1 ▸ hsr
          simpa using h1
        simp only [midCls, dif_neg hnotCL, dif_pos hCR, ← hsr_eq, hv, Option.map_some,
          Option.toFinset_some, Finset.mem_singleton]
  calc ActiveFin.card ≤ (EndCls ∪ MidCls).card := Finset.card_le_card hAct_sub
    _ ≤ EndCls.card + MidCls.card := Finset.card_union_le _ _
    _ ≤ EndV.card + CrossFin.card := Nat.add_le_add Finset.card_image_le hMidCls_card
    _ ≤ 2 * varFinset.card + (4 * n + 4) := Nat.add_le_add hEndV_card hCross_card
    _ ≤ 6 * n + 4 := by omega

private lemma h2_linear_bound {u : List Bool} {σ : ℕ → List Bool} {varFinset : Finset ℕ}
    {W : List Bool} (hprim : IsPrimitive u) (scL scR : SideCtx u σ varFinset W)
    (n p B : ℕ) (hp : 0 < p) (hulen : u.length = p)
    (hL_len : scL.ws.length ≤ 2 * n + 1) (hR_len : scR.ws.length ≤ 2 * n + 1)
    (hL_vc : varCountSym scL.s ≤ n) (hR_vc : varCountSym scR.s ≤ n)
    (hL_slen : scL.s.length ≤ B) (hR_slen : scR.s.length ≤ B)
    (hno_drop : ∀ x : VRun u σ varFinset → ℕ,
      (∀ v, x v ≤ varRunVal v) → (∃ v, x v < varRunVal v) →
      subst (tauOf u σ varFinset x) scL.s = subst (tauOf u σ varFinset x) scR.s → False)
    (hno_free : ∀ C : RunCls scL scR, ConstFixed scL scR C ∨ InCross scL scR C)
    (hAct_card : ((Finset.univ : Finset (RunCls scL scR)).filter (InCross scL scR)).card ≤ 6 * n + 4)
    (v_star : VRun u σ varFinset) :
    varRunVal v_star + 3 ≤ 2 ^ (42 * n ^ 2 + 72 * n + 31) * (B / p + 1) := by
  let M : ℕ := B / p
  let CrossFin := (Finset.univ : Finset (Fin (runs u W).length)).filter (IsCross scL scR)
  let ActiveFin := (Finset.univ : Finset (RunCls scL scR)).filter (InCross scL scR)
  let x₀_cls : RunCls scL scR → ℕ :=
    Quotient.lift varRunVal (fun a b h => h2_varRunVal_eq_of_cls scL scR a b (Quotient.sound h))
  let r_num := CrossFin.card
  let d_num := ActiveFin.card
  let eR : Fin r_num ≃ CrossFin := (Fintype.equivFinOfCardEq (Fintype.card_coe CrossFin)).symm
  let eC : Fin d_num ≃ ActiveFin := (Fintype.equivFinOfCardEq (Fintype.card_coe ActiveFin)).symm
  let y : Fin d_num → ℕ := fun j => x₀_cls (eC j).1
  let liftY : (Fin d_num → ℕ) → VRun u σ varFinset → ℕ := fun y' v =>
    if h : mkCls scL scR v ∈ ActiveFin then y' (eC.symm ⟨mkCls scL scR v, h⟩) else varRunVal v
  have hlift_y : ∀ v, liftY y v = varRunVal v := by
    intro v
    dsimp only [liftY, y]
    split_ifs with h
    · simp [x₀_cls]
    · rfl
  let idxOf (sc : SideCtx u σ varFinset W) : SegRun u sc.ws → Option (Fin d_num) := fun sr =>
    match sc.segToVRun sr with
    | none => none
    | some v => if h : mkCls scL scR v ∈ ActiveFin then some (eC.symm ⟨mkCls scL scR v, h⟩) else none
  let fixedOf (sc : SideCtx u σ varFinset W) : SegRun u sc.ws → ℕ := fun sr =>
    match sc.segToVRun sr with
    | none => (runs u sc.ws[sr.1.1])[sr.2.1].2 - 2
    | some v => if mkCls scL scR v ∈ ActiveFin then 0 else varRunVal v
  let coeffOf (sc : SideCtx u σ varFinset W) (R : Fin (runs u W).length) (j : Fin d_num) : ℕ :=
    ((sc.sub R).filter fun sr => decide (idxOf sc sr = some j)).length
  have hsum_split : ∀ (sc : SideCtx u σ varFinset W) (y' : Fin d_num → ℕ) (R : Fin (runs u W).length),
      ((sc.sub R).map fun sr => sc.fVal (liftY y') sr.1 sr.2).sum =
      ((sc.sub R).map (fixedOf sc)).sum + ∑ j : Fin d_num, coeffOf sc R j * y' j := by
    intro sc y' R
    apply list_sum_split_coeff (sc.sub R) (fun sr => sc.fVal (liftY y') sr.1 sr.2) (fixedOf sc) (idxOf sc) y'
    intro sr _
    dsimp only [SideCtx.fVal, fixedOf, idxOf, liftY]
    cases sc.segToVRun sr with
    | none => rfl
    | some v =>
      by_cases h : mkCls scL scR v ∈ ActiveFin
      · simp [dif_pos h, if_pos h]
      · simp [dif_neg h, if_neg h]
  let A : Matrix (Fin r_num) (Fin d_num) ℤ := fun row col =>
    (coeffOf scL (eR row).1 col : ℤ) - (coeffOf scR (eR row).1 col : ℤ)
  let b : Fin r_num → ℤ := fun row =>
    ((scR.cVal (eR row).1 + ((scR.sub (eR row).1).map (fixedOf scR)).sum : ℕ) : ℤ) -
    ((scL.cVal (eR row).1 + ((scL.sub (eR row).1).map (fixedOf scL)).sum : ℕ) : ℤ)
  have hcoeff_side : ∀ (sc : SideCtx u σ varFinset W) (R : Fin (runs u W).length) (col : Fin d_num),
      coeffOf sc R col ≤ varCountSym sc.s := by
    intro sc R col
    have hpred_eq : (fun sr : SegRun u sc.ws => decide (idxOf sc sr = some col)) =
        (fun sr : SegRun u sc.ws => match sc.segToVRun sr with
          | none => false
          | some v => decide (mkCls scL scR v = (eC col).1)) := by
      funext sr
      dsimp only [idxOf]
      by_cases hnone : sc.segToVRun sr = none
      · simp [hnone]
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hnone
        simp only [hv]
        by_cases h : mkCls scL scR v ∈ ActiveFin
        · simp only [dif_pos h, Option.some.injEq]
          have hiff : eC.symm ⟨mkCls scL scR v, h⟩ = col ↔ mkCls scL scR v = (eC col).1 := by
            constructor
            · intro h1; have := congrArg (fun t => (eC t).1) h1; simpa using this
            · intro h1; apply eC.injective; apply Subtype.ext; simpa using h1
          simp [hiff]
        · have hne : mkCls scL scR v ≠ (eC col).1 := fun h1 => h (h1 ▸ (eC col).2)
          simp [dif_neg h, hne]
    dsimp only [coeffOf]
    rw [hpred_eq]
    exact sc.coeff_le R (fun v => decide (mkCls scL scR v = (eC col).1))
  have hA_bound : ∀ row col, (A row col).natAbs ≤ n := by
    intro row col
    have h1 : coeffOf scL (eR row).1 col ≤ n := (hcoeff_side scL _ col).trans hL_vc
    have h2 : coeffOf scR (eR row).1 col ≤ n := (hcoeff_side scR _ col).trans hR_vc
    dsimp only [A]
    omega
  have hfixed_side_le : ∀ (sc : SideCtx u σ varFinset W), sc.s.length ≤ B →
      ∀ sr : SegRun u sc.ws, fixedOf sc sr ≤ M := by
    intro sc hslen sr
    dsimp only [fixedOf]
    cases hv : sc.segToVRun sr with
    | none => exact sc.segToVRun_none_le p B hp hulen hslen sr hv
    | some v =>
      dsimp only
      split_ifs with hact
      · exact Nat.zero_le _
      · have hcf : ConstFixed scL scR (mkCls scL scR v) := by
          rcases hno_free (mkCls scL scR v) with h1 | h2
          · exact h1
          · exact False.elim (hact (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        exact h2_constFixed_le scL scR p B hp hulen hL_slen hR_slen v hcf
  have hside_tot : ∀ (sc : SideCtx u σ varFinset W), sc.ws.length ≤ 2 * n + 1 → sc.s.length ≤ B →
      ∀ R : Fin (runs u W).length,
      sc.cVal R + ((sc.sub R).map (fixedOf sc)).sum ≤ (2 * n + 1) * (M + 4) := by
    intro sc hlen hslen R
    have hsum_le : ((sc.sub R).map (fixedOf sc)).sum ≤ sc.ws.length * M := by
      have h1 := List.sum_le_card_nsmul ((sc.sub R).map (fixedOf sc)) M (fun x hx => by
        obtain ⟨sr, _, rfl⟩ := List.mem_map.mp hx
        exact hfixed_side_le sc hslen sr)
      simp only [List.length_map, smul_eq_mul] at h1
      exact h1.trans (Nat.mul_le_mul_right M (sc.sub_len_le R))
    have hc := sc.cVal_le R
    have hmul : sc.ws.length * (M + 4) ≤ (2 * n + 1) * (M + 4) := Nat.mul_le_mul_right _ hlen
    nlinarith
  have hb_bound : ∀ row, (b row).natAbs ≤ (2 * n + 1) * (M + 4) := by
    intro row
    have h1 := hside_tot scL hL_len hL_slen (eR row).1
    have h2 := hside_tot scR hR_len hR_slen (eR row).1
    dsimp only [b]
    omega
  have hAy_eq_b : A.mulVec (fun j => (y j : ℤ)) = b := by
    ext row
    let R := (eR row).1
    have horig : ∀ (sc : SideCtx u σ varFinset W),
        ((sc.sub R).map fun sr => sc.fVal (liftY y) sr.1 sr.2).sum =
        ((sc.sub R).map fun sr => (runs u sc.ws[sr.1.1])[sr.2.1].2 - 2).sum := by
      intro sc
      congr 1
      apply List.map_congr_left
      intro sr _
      dsimp only [SideCtx.fVal]
      cases hv : sc.segToVRun sr with
      | none => rfl
      | some v => simp only [hlift_y, sc.segToVRun_val sr v hv]
    have heq_nat : scL.cVal R + ((scL.sub R).map (fixedOf scL)).sum + ∑ j : Fin d_num, coeffOf scL R j * y j =
        scR.cVal R + ((scR.sub R).map (fixedOf scR)).sum + ∑ j : Fin d_num, coeffOf scR R j * y j := by
      rw [Nat.add_assoc, ← hsum_split scL y R, horig scL,
          Nat.add_assoc, ← hsum_split scR y R, horig scR]
      have h1 := (scL.hpar_sum R).1
      have h2 := (scR.hpar_sum R).1
      dsimp only [SideCtx.cVal, SideCtx.sub] at *
      omega
    have heq_int : ((scL.cVal R + ((scL.sub R).map (fixedOf scL)).sum : ℕ) : ℤ) +
        (∑ j : Fin d_num, (coeffOf scL R j : ℤ) * (y j : ℤ)) =
        ((scR.cVal R + ((scR.sub R).map (fixedOf scR)).sum : ℕ) : ℤ) +
        (∑ j : Fin d_num, (coeffOf scR R j : ℤ) * (y j : ℤ)) := by
      have hcast := congrArg (Nat.cast (R := ℤ)) heq_nat
      simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] using hcast
    simp only [Matrix.mulVec, dotProduct, A, b, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hy_min : ∀ z : Fin d_num → ℕ, z ≠ 0 → (∀ j, z j ≤ y j) →
      A.mulVec (fun j => (z j : ℤ)) ≠ 0 := by
    intro z hz_ne hz_le hAz
    let y' : Fin d_num → ℕ := fun j => y j - z j
    have hy'_sub_int : ∀ j, (y' j : ℤ) = (y j : ℤ) - (z j : ℤ) := fun j => by
      have := hz_le j; dsimp only [y']; omega
    have hAy' : A.mulVec (fun j => (y' j : ℤ)) = b := by
      ext row
      have h1 := congrFun hAy_eq_b row
      have h2 := congrFun hAz row
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 h2 ⊢
      have h3 : ∑ j : Fin d_num, A row j * (y' j : ℤ) =
          (∑ j : Fin d_num, A row j * (y j : ℤ)) - ∑ j : Fin d_num, A row j * (z j : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hy'_sub_int j, mul_sub]
      rw [h3, h1, h2, sub_zero]
    have htx : subst (tauOf u σ varFinset (liftY y')) scL.s =
        subst (tauOf u σ varFinset (liftY y')) scR.s := by
      apply h2_subst_tau_eq hprim scL scR (liftY y')
      intro R
      by_cases hcr : IsCross scL scR R
      · have hRmem : R ∈ CrossFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩
        let row : Fin r_num := eR.symm ⟨R, hRmem⟩
        have hrow_eq : (eR row).1 = R := by simp [row]
        have hEq := congrFun hAy' row
        simp only [Matrix.mulVec, dotProduct, A, b, hrow_eq, sub_mul, Finset.sum_sub_distrib,
          Nat.cast_add] at hEq
        rw [hsum_split scL y' R, hsum_split scR y' R]
        have hcast : (((scL.cVal R + ((scL.sub R).map (fixedOf scL)).sum +
            ∑ j : Fin d_num, coeffOf scL R j * y' j : ℕ) : ℤ)) =
            (((scR.cVal R + ((scR.sub R).map (fixedOf scR)).sum +
            ∑ j : Fin d_num, coeffOf scR R j * y' j : ℕ) : ℤ)) := by
          simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
          linarith
        have hnat := Int.ofNat.inj hcast
        omega
      · have hCL : scL.Contained R := by by_contra h; exact hcr (Or.inl h)
        have hCR : scR.Contained R := by by_contra h; exact hcr (Or.inr h)
        obtain ⟨srL, hsubL, hkL, hcL0⟩ := scL.cont_sing R hCL
        obtain ⟨srR, hsubR, hkR, hcR0⟩ := scR.cont_sing R hCR
        rw [hcL0, hcR0, hsubL, hsubR]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
        dsimp only [SideCtx.fVal]
        cases hvL : scL.segToVRun srL with
        | none =>
          cases hvR : scR.segToVRun srR with
          | none => rw [hkL, hkR]
          | some vR =>
            have hcf : ConstFixed scL scR (mkCls scL scR vR) :=
              ⟨vR, rfl, R, hcr, srL, srR, hsubL, hsubR, Or.inr ⟨hvL, hvR⟩⟩
            have hnot_act : mkCls scL scR vR ∉ ActiveFin := fun hm => (Finset.mem_filter.mp hm).2.1 hcf
            simp [liftY, dif_neg hnot_act, scR.segToVRun_val srR vR hvR, hkL, hkR]
        | some vL =>
          cases hvR : scR.segToVRun srR with
          | none =>
            have hcf : ConstFixed scL scR (mkCls scL scR vL) :=
              ⟨vL, rfl, R, hcr, srL, srR, hsubL, hsubR, Or.inl ⟨hvL, hvR⟩⟩
            have hnot_act : mkCls scL scR vL ∉ ActiveFin := fun hm => (Finset.mem_filter.mp hm).2.1 hcf
            simp [liftY, dif_neg hnot_act, scL.segToVRun_val srL vL hvL, hkL, hkR]
          | some vR =>
            have hclseq : mkCls scL scR vL = mkCls scL scR vR :=
              Quotient.sound (Relation.EqvGen.rel vL vR ⟨R, hcr, srL, srR, hsubL, hsubR, hvL, hvR⟩)
            dsimp only [liftY]
            rw [hclseq, h2_varRunVal_eq_of_cls scL scR vL vR hclseq]
    have hle_lift : ∀ v, liftY y' v ≤ varRunVal v := by
      intro v
      dsimp only [liftY]
      split_ifs with h
      · have h1 : y (eC.symm ⟨mkCls scL scR v, h⟩) = varRunVal v := by simp [y, x₀_cls]
        dsimp only [y']; omega
      · exact le_refl _
    have hlt_lift : ∃ v, liftY y' v < varRunVal v := by
      have hex_j : ∃ j : Fin d_num, 0 < z j := by
        by_contra hall; push Not at hall; apply hz_ne; ext j; have := hall j; change z j = 0; omega
      obtain ⟨j₀, hj₀⟩ := hex_j
      obtain ⟨v₀, hv₀⟩ := Quotient.exists_rep (eC j₀).1
      refine ⟨v₀, ?_⟩
      have hmem : mkCls scL scR v₀ ∈ ActiveFin := by rw [show mkCls scL scR v₀ = (eC j₀).1 from hv₀]; exact (eC j₀).2
      dsimp only [liftY]; rw [dif_pos hmem]
      have hidx_eq : eC.symm ⟨mkCls scL scR v₀, hmem⟩ = j₀ := by
        apply eC.injective; apply Subtype.ext; simpa using hv₀
      rw [hidx_eq]
      have hyj : y j₀ = varRunVal v₀ := by
        dsimp only [y]; rw [← hv₀]; rfl
      have := hz_le j₀; dsimp only [y']; omega
    exact hno_drop (liftY y') hle_lift hlt_lift htx
  have hy_bound := hilbert_minimal_bound A b n ((2 * n + 1) * (M + 4))
    hA_bound hb_bound y hAy_eq_b hy_min
  by_cases hact : mkCls scL scR v_star ∈ ActiveFin
  · let j_star : Fin d_num := eC.symm ⟨mkCls scL scR v_star, hact⟩
    have hxv_y : varRunVal v_star = y j_star := by
      dsimp only [y, j_star]; simp [x₀_cls]
    have hbd_y := hy_bound j_star
    rw [← hxv_y] at hbd_y
    have hfac_pos : 1 ≤ Nat.factorial d_num * (n + 1) ^ d_num :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.succ_pos n))
    have hinner : (2 * n + 1) * (M + 4) + d_num + 3 ≤ (14 * n + 11) * (M + 1) := by
      have hd : d_num ≤ 6 * n + 4 := hAct_card
      nlinarith
    have hxv3 : varRunVal v_star + 3 ≤
        Nat.factorial d_num * (n + 1) ^ d_num * (14 * n + 11) * (M + 1) := by
      have h1 : varRunVal v_star + 3 ≤
          Nat.factorial d_num * (n + 1) ^ d_num * ((2 * n + 1) * (M + 4) + d_num + 3) := by
        nlinarith
      calc varRunVal v_star + 3
          ≤ Nat.factorial d_num * (n + 1) ^ d_num * ((2 * n + 1) * (M + 4) + d_num + 3) := h1
        _ ≤ Nat.factorial d_num * (n + 1) ^ d_num * ((14 * n + 11) * (M + 1)) :=
          Nat.mul_le_mul_left _ hinner
        _ = Nat.factorial d_num * (n + 1) ^ d_num * (14 * n + 11) * (M + 1) := by ring
    exact hxv3.trans (Nat.mul_le_mul_right (M + 1) (poly_bound_aux n d_num hAct_card))
  · have hcf : ConstFixed scL scR (mkCls scL scR v_star) := by
      rcases hno_free (mkCls scL scR v_star) with h1 | h2
      · exact h1
      · exact False.elim (hact (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    have hxv_le : varRunVal v_star ≤ M :=
      h2_constFixed_le scL scR p B hp hulen hL_slen hR_slen v_star hcf
    have h2ge3 : 3 ≤ 2 ^ (42 * n ^ 2 + 72 * n + 31) := by
      calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (42 * n ^ 2 + 72 * n + 31) := Nat.pow_le_pow_right (by omega) (by omega)
    calc varRunVal v_star + 3 ≤ M + 3 := by omega
      _ ≤ 3 * (M + 1) := by omega
      _ ≤ 2 ^ (42 * n ^ 2 + 72 * n + 31) * (M + 1) := Nat.mul_le_mul_right (M + 1) h2ge3

private lemma h2_main_proof : OMA.R_word_equations_in_np_R1.H2 := by
  let P : Polynomial ℕ :=
    Polynomial.C 42 * Polynomial.X ^ 2 + Polynomial.C 72 * Polynomial.X + Polynomial.C 31
  refine ⟨P, ?_⟩
  intro n l r σ hn hsol hmin_sol _hnonempty i p hi hp hper hmin_p
  have hP_eval : P.eval n = 42 * n ^ 2 + 72 * n + 31 := by simp [P]
  rw [hP_eval]
  have h2pow_ge4 : 4 ≤ 2 ^ (42 * n ^ 2 + 72 * n + 31) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (42 * n ^ 2 + 72 * n + 31) := Nat.pow_le_pow_right (by omega) (by omega)
  by_cases hgt : 4 * p < (σ i).length
  swap
  · calc (σ i).length ≤ 4 * p := by omega
      _ ≤ ((l ++ r).length + 1 + p) * 4 := by omega
      _ ≤ ((l ++ r).length + 1 + p) * 2 ^ (42 * n ^ 2 + 72 * n + 31) :=
        Nat.mul_le_mul_left _ h2pow_ge4
  let u := (σ i).take p
  have hulen : u.length = p := by simp [u]; omega
  have hprim : IsPrimitive u :=
    minPeriod_primitive (σ i) p hp (by omega) hper (fun q hq hqper => hmin_p i q hi hq hqper)
  let varList : List ℕ := (l ++ r).filterMap fun
    | .letter _ => none
    | .var j => some j
  let varFinset : Finset ℕ := varList.toFinset
  have hmem_varFinset : ∀ j, j ∈ varFinset ↔ Sym.var j ∈ l ++ r := by
    intro j
    simp only [varFinset, varList, List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨s, hs, hEq⟩
      cases s with
      | letter _ => cases hEq
      | var k => simp only [Option.some.injEq] at hEq; subst hEq; exact hs
    · intro hj; exact ⟨.var j, hj, rfl⟩
  have hvarFinset_card : varFinset.card ≤ n := (List.toFinset_card_le varList).trans hn
  let W := subst σ l
  let wsL := (coalesce l).map (evalSeg σ)
  let wsR := (coalesce r).map (evalSeg σ)
  have hWL : wsL.flatten = W := evalSegs_coalesce σ l
  have hWR : wsR.flatten = W := (evalSegs_coalesce σ r).trans hsol.symm
  obtain ⟨parL, _, _, hL_inj, hL_sum, hL_sing, hL_mid, hL_reb⟩ :=
    exists_parent_map_eq u hprim wsL W hWL
  obtain ⟨parR, _, _, hR_inj, hR_sum, hR_sing, hR_mid, hR_reb⟩ :=
    exists_parent_map_eq u hprim wsR W hWR
  let scL : SideCtx u σ varFinset W :=
    { s := l, ws := wsL, hws := rfl, hW := hWL,
      hmem_coal := fun j hj => (hmem_varFinset j).mpr (List.mem_append_left r ((mem_var_coalesce l j).mp hj)),
      parent := parL, hpar_inj := hL_inj, hpar_sum := hL_sum, hpar_sing := hL_sing,
      hpar_mid := hL_mid, hpar_reb := hL_reb }
  let scR : SideCtx u σ varFinset W :=
    { s := r, ws := wsR, hws := rfl, hW := hWR,
      hmem_coal := fun j hj => (hmem_varFinset j).mpr (List.mem_append_right l ((mem_var_coalesce r j).mp hj)),
      parent := parR, hpar_inj := hR_inj, hpar_sum := hR_sum, hpar_sing := hR_sing,
      hpar_mid := hR_mid, hpar_reb := hR_reb }
  have hvc_lr : varCountSym l + varCountSym r ≤ n := by
    have h1 : varCountSym (l ++ r) ≤ n := hn; rwa [varCountSym_append] at h1
  have hL_len : scL.ws.length ≤ 2 * varCountSym l + 1 := by simpa [scL, wsL] using length_coalesce_le l
  have hR_len : scR.ws.length ≤ 2 * varCountSym r + 1 := by simpa [scR, wsR] using length_coalesce_le r
  have hno_drop : ∀ x : VRun u σ varFinset → ℕ,
      (∀ v, x v ≤ varRunVal v) → (∃ v, x v < varRunVal v) →
      subst (tauOf u σ varFinset x) scL.s = subst (tauOf u σ varFinset x) scR.s → False :=
    fun x hle hlt htx => h2_no_strict_drop hprim hsol hmin_sol hmem_varFinset x hle hlt htx
  have hno_free := h2_no_free hprim scL scR hno_drop
  have hCross_card := h2_cross_card_le hprim scL scR n (by omega)
  have hAct_card := h2_active_card_le scL scR n hvarFinset_card hCross_card
  have hmem_run : (0, (σ i).length / p) ∈ runs u (σ i) := sigma_i_has_run (σ i) p hp hgt hper
  obtain ⟨ridx, hridx, hreq⟩ := List.getElem_of_mem hmem_run
  let v_star : VRun u σ varFinset := ⟨⟨i, (hmem_varFinset i).mpr hi⟩, ⟨ridx, hridx⟩⟩
  have hlin := h2_linear_bound hprim scL scR n p (l ++ r).length hp hulen
    (by omega) (by omega) (by dsimp only [scL]; omega) (by dsimp only [scR]; omega)
    (by simp [scL]) (by simp [scR])
    hno_drop hno_free hAct_card v_star
  have hxv_eq : varRunVal v_star = (σ i).length / p - 2 := by
    dsimp only [varRunVal, v_star]; simp [hreq]
  have hlen_le_xv : (σ i).length ≤ (varRunVal v_star + 3) * p := by
    have hdiv := Nat.div_add_mod (σ i).length p
    have hmod : (σ i).length % p < p := Nat.mod_lt _ hp
    have hge4 : 4 ≤ (σ i).length / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have heq : (varRunVal v_star + 3) * p = ((σ i).length / p) * p + p := by
      rw [hxv_eq]
      have h1 : (σ i).length / p - 2 + 3 = (σ i).length / p + 1 := by omega
      rw [h1, Nat.succ_mul]
    rw [Nat.mul_comm] at hdiv
    omega
  have hMp : ((l ++ r).length / p + 1) * p ≤ (l ++ r).length + 1 + p := by
    have h1 : ((l ++ r).length / p) * p ≤ (l ++ r).length := Nat.div_mul_le_self (l ++ r).length p
    rw [Nat.succ_mul]
    omega
  calc (σ i).length
      ≤ (varRunVal v_star + 3) * p := hlen_le_xv
    _ ≤ (2 ^ (42 * n ^ 2 + 72 * n + 31) * ((l ++ r).length / p + 1)) * p :=
      Nat.mul_le_mul_right p hlin
    _ = (((l ++ r).length / p + 1) * p) * 2 ^ (42 * n ^ 2 + 72 * n + 31) := by ring
    _ ≤ ((l ++ r).length + 1 + p) * 2 ^ (42 * n ^ 2 + 72 * n + 31) :=
      Nat.mul_le_mul_right _ hMp

end

end WordEqH2

theorem OMA.solution : OMA.R_word_equations_in_np_R1.H2 := WordEqH2.h2_main_proof

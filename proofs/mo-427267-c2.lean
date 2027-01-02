import OMAStatements.S_mo_427267_c2

open OMA.S_mo_427267_c2
open Finset

namespace BarProof

variable {m n k : ℕ} [NeZero k]

private lemma join_iff (x y : Option (Fin k)) :
    outgoing x = incoming y ↔
      ∀ d e : Fin k, d.val + 1 = e.val → (x = some d ↔ y = some e) := by
  cases x with
  | none =>
    cases y with
    | none => simp [outgoing, incoming]
    | some b =>
      simp only [outgoing, incoming, Option.getD_some, reduceCtorEq, Option.some.injEq]
      constructor
      · rintro rfl d e h
        simp only [false_iff, Fin.ext_iff, Fin.val_zero]
        omega
      · intro h
        by_contra hn
        have hb : b.val ≠ 0 := fun h => hn (Fin.ext h.symm)
        exact (h ⟨b.val-1, by omega⟩ b (by simp; omega)).mpr rfl
  | some a =>
    cases y with
    | none =>
      simp only [outgoing, incoming, Option.getD_none, reduceCtorEq, Option.some.injEq]
      split
      · rename_i ha
        constructor
        · intro h
          have := congrArg Fin.val h
          simp at this
        · intro h
          exact False.elim ((h a ⟨a.val+1, ha⟩ rfl).mp rfl)
      · refine ⟨fun _ d e he => ?_, fun _ => rfl⟩
        simp only [iff_false, Fin.ext_iff]
        omega
    | some b =>
      simp only [outgoing, incoming, Option.getD_some, Option.some.injEq]
      split
      · rename_i ha
        constructor
        · intro h d e he
          simp only [Fin.ext_iff] at *
          omega
        · intro h
          exact ((h a ⟨a.val+1, ha⟩ rfl).mp rfl).symm
      · rename_i ha
        constructor
        · rintro rfl d e he
          simp only [Fin.ext_iff, Fin.val_zero]
          omega
        · intro h
          by_contra hn
          have hb : b.val ≠ 0 := fun h => hn (Fin.ext h.symm)
          have eq := (h ⟨b.val-1, by omega⟩ b (by simp; omega)).mpr rfl
          simp only [Fin.ext_iff] at eq
          omega

/- 沿整行向左找条的起点，再向右恢复所有偏移。 -/
private lemma line_iff (p : ℕ → Option (Fin k)) :
    intervals p ↔ incoming (p 0) = 0 ∧ ∀ i, outgoing (p i) = incoming (p (i+1)) := by
  simp only [join_iff]
  constructor
  · intro h
    constructor
    · cases hp : p 0 with
      | none => rfl
      | some d => exact Fin.ext (Nat.eq_zero_of_le_zero (h 0 d hp).1)
    · intro i d e he
      constructor
      · intro hd
        obtain ⟨hle, hall⟩ := h i d hd
        simpa only [show i - d.val + e.val = i+1 by omega] using hall e
      · intro hp
        obtain ⟨hle, hall⟩ := h (i+1) e hp
        simpa only [show i+1 - e.val + d.val = i by omega] using hall d
  · rintro ⟨h0, hstep⟩
    have back : ∀ i (d : Fin k), p i = some d → d.val ≤ i ∧ p (i-d.val) = some 0 := by
      intro i
      induction i with
      | zero =>
        intro d hd
        rw [hd] at h0
        change d = 0 at h0
        subst d
        simp [hd]
      | succ i ih =>
        intro d hd
        by_cases hz : d = 0
        · subst d
          simp [hd]
        have hpos : d.val ≠ 0 := fun h => hz (Fin.ext h)
        let b : Fin k := ⟨d.val-1, by omega⟩
        have hb : b.val + 1 = d.val := by dsimp [b]; omega
        obtain ⟨hle, hs⟩ := ih b ((hstep i b d hb).mpr hd)
        exact ⟨by omega, by rw [show i.succ - d.val = i - b.val by omega]; exact hs⟩
    intro i d hd
    obtain ⟨hle, hs⟩ := back i d hd
    refine ⟨hle, ?_⟩
    rintro ⟨t, ht⟩
    induction t with
    | zero => simpa using hs
    | succ t ih =>
      exact (hstep (i-d.val+t) ⟨t, by omega⟩ ⟨t+1, ht⟩ rfl).mp (ih (by omega))

/- a 记录左边界上每行尚需接续的水平条的偏移。 -/
private def strip (a : Profile m k) (B : Fin n → Column m k) : Prop :=
  (∀ i, upright (B i)) ∧
  (∀ r, incoming (row B r 0) = a r) ∧
  ∀ r i, outgoing (row B r i) = incoming (row B r (i+1))

private lemma strip_zero (B : Fin n → Column m k) :
    tiling B ↔ strip 0 B := by
  simp only [tiling, strip, line_iff, forall_and, Pi.zero_apply]

private lemma strip_nil (a : Profile m k) (B : Fin 0 → Column m k) :
    strip a B ↔ a = 0 := by
  simp [strip, row, incoming, outgoing, funext_iff, eq_comm]

omit [NeZero k] in
private lemma row_succ (c : Column m k) (B : Fin n → Column m k) (r : Fin m) (i : ℕ) :
    row (Fin.cons c B) r (i+1) = row B r i := by
  by_cases hi : i < n
  · simp only [row, dif_pos hi, dif_pos (Nat.succ_lt_succ hi)]
    change horizontal ((Fin.cons c B : Fin (n+1) → Column m k) (Fin.succ ⟨i, hi⟩) r) = _
    rw [Fin.cons_succ]
  · simp [row, hi]

private lemma strip_cons (a : Profile m k) (c : Column m k) (B : Fin n → Column m k) :
    strip a (Fin.cons c B) ↔ (upright c ∧ leftEdge c = a) ∧ strip (rightEdge c) B := by
  have h0 (r : Fin m) : row (Fin.cons c B) r 0 = horizontal (c r) := by simp [row]
  unfold strip
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, h0, leftEdge, rightEdge, funext_iff]
  constructor
  · rintro ⟨⟨hc,hB⟩,ha,h⟩
    refine ⟨⟨hc,ha⟩,hB,fun r => ?_,fun r i => ?_⟩
    · simpa only [h0, row_succ] using (h r 0).symm
    · simpa only [row_succ] using h r (i+1)
  · rintro ⟨⟨hc,ha⟩,hB,hcB,h⟩
    refine ⟨⟨hc,hB⟩,ha,fun r i => ?_⟩
    cases i with
    | zero => simpa only [h0, row_succ] using (hcB r).symm
    | succ i => simpa only [row_succ] using h r i

open Classical in
private lemma strip_sum (n : ℕ) (a : Profile m k) :
    (∑ B : Fin n → Column m k, if strip a B then (1 : ℂ) else 0) =
      ((transfer m k)^n) (emptyEdge m k) a := by
  induction n generalizing a with
  | zero =>
    rw [Fintype.sum_unique, pow_zero, Module.End.one_apply]
    simp only [strip_nil, emptyEdge]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Column m k)).sum_comp,
      Fintype.sum_prod_type, pow_succ', Module.End.mul_apply]
    change _ = ∑ c : Column m k, if upright c ∧ leftEdge c = a then
      ((transfer m k)^n) (emptyEdge m k) (rightEdge c) else 0
    refine Finset.sum_congr rfl fun c _ => ?_
    change (∑ B : Fin n → Column m k, if strip a (Fin.cons c B) then (1 : ℂ) else 0) = _
    rw [← ih]
    by_cases h : upright c ∧ leftEdge c = a <;>
      simp only [strip_cons, h, true_and, false_and, if_true, if_false,
        Finset.sum_const_zero]

private lemma count_eq (m n k : ℕ) [NeZero k] :
    (count m n k : ℂ) = ((transfer m k)^n) (emptyEdge m k) 0 := by
  classical
  rw [← strip_sum, count, ← Finset.sum_boole]
  simp only [strip_zero]

private lemma mem_iff (z : ℂ) (x : Space m k) :
    x ∈ (transfer m k).maxGenEigenspace z ↔ ((transfer m k - z • 1) ^ (k ^ m)) x = 0 := by
  have dim : Module.finrank ℂ (Space m k) = k^m := by
    rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, dim,
    Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]

/- 广义特征向量上的二项式展开，幂零性截断了求和。 -/
private lemma expand (A : Module.End ℂ (Space m k)) (z : ℂ) (x : Space m k)
    (D : ℕ) (hx : ((A - z • 1)^D) x = 0) (n : ℕ) :
    (A^n) x 0 = ∑ j ∈ range (min (n+1) D),
      (n.choose j : ℂ) * z^(n-j) * (((A - z • 1)^j) x 0) := by
  let N := A - z • 1
  have hc : Commute N (z • 1) := (Commute.one_right N).smul_right z
  have hp := hc.add_pow n
  rw [show N + z • 1 = A from sub_add_cancel _ _] at hp
  rw [hp, LinearMap.sum_apply, Finset.sum_apply]
  let term (j : ℕ) := (n.choose j : ℂ) * z^(n-j) * ((N^j) x 0)
  trans ∑ j ∈ range (n+1), term j
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Module.End.mul_apply, Module.End.natCast_apply, smul_pow, one_pow,
      LinearMap.smul_apply, Module.End.one_apply, ← Nat.cast_smul_eq_nsmul ℂ, map_smul, Pi.smul_apply,
      smul_eq_mul, term]
    ring
  · symm
    apply Finset.sum_subset (range_mono (min_le_left _ _))
    intro j hj hout
    simp only [mem_range] at hj hout
    have hd : D ≤ j := by omega
    have hn : (N^j) x = 0 := by
      rw [← Nat.sub_add_cancel hd, pow_add, Module.End.mul_apply]
      change (N^(j-D)) (((A - z • 1)^D) x) = 0
      rw [hx, map_zero]
    change term j = 0
    simp [term, hn]

open Polynomial

private lemma spectral_sum (m k : ℕ) [NeZero k] :
    ∃ v : ℂ →₀ Space m k, (∀ z : ℂ, ((transfer m k - z • 1) ^ (k ^ m)) (v z) = 0) ∧
      (∑ z ∈ nodes m k, v z) = emptyEdge m k := by
  have h : emptyEdge m k ∈ ⨆ z, (transfer m k).maxGenEigenspace z := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  obtain ⟨v,hv,hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h
  refine ⟨v, fun z => (mem_iff z _).mp (hv z), ?_⟩
  have sub : v.support ⊆ nodes m k := by
    intro z hz
    rw [nodes, Multiset.mem_toFinset, Polynomial.mem_roots (transfer m k).charpoly_monic.ne_zero,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := Module.finrank ℂ (Space m k))
    intro he
    have hm := hv z
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at hm
    rw [he] at hm
    exact (Finsupp.mem_support_iff.mp hz) (by simpa using hm)
  exact (sum_subset sub fun z _ hz => Finsupp.notMem_support_iff.mp hz).symm.trans hs

omit [NeZero k] in
private lemma kills {A : Module.End ℂ (Space m k)} {D : ℕ} {x : Space m k}
    {w : ℂ} (hx : ((A - w • 1)^D) x = 0)
    {p : ℂ[X]} (hp : (X - C w)^D ∣ p) : (aeval A p) x = 0 := by
  obtain ⟨q,rfl⟩ := hp
  rw [mul_comm, map_mul, map_pow, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, hx, map_zero]

/- 插值多项式在目标广义特征空间上为恒等，在其余空间上为零。 -/
omit [NeZero k] in
private lemma project {A : Module.End ℂ (Space m k)} {D : ℕ} {s : Finset ℂ}
    {v : ℂ →₀ Space m k} (hv : ∀ w : ℂ, ((A - w • 1)^D) (v w) = 0)
    {z : ℂ} (hz : z ∈ s) :
    (aeval A (projector s D z)) (∑ w ∈ s, v w) = v z := by
  let L := Lagrange.basis s (id : ℂ → ℂ) z
  rw [map_sum, sum_eq_single_of_mem z hz]
  · have hL : L.eval z = 1 := Lagrange.eval_basis_self (v := id) (fun _ _ _ _ h => h) hz
    have hd : X - C z ∣ 1 - L^D := by
      rw [dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_one, eval_pow, hL, one_pow, sub_self]
    have hn := kills (hv z) (pow_dvd_pow_of_dvd hd D)
    change aeval A (1 - (1 - L^D)^D) (v z) = v z
    rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, hn, sub_zero]
  · intro w hw hne
    have hL : L.eval w = 0 := Lagrange.eval_basis_of_ne (v := id) hne.symm hw
    have hd : X - C w ∣ L := dvd_iff_isRoot.mpr hL
    have hdiv : L^D ∣ 1 - (1 - L^D)^D := by
      simpa only [sub_sub_cancel] using one_sub_dvd_one_sub_pow (1 - L^D) D
    exact kills (hv w) ((pow_dvd_pow_of_dvd hd D).trans hdiv)

end BarProof

open BarProof

theorem OMA.solution : type_of% @OMA.S_mo_427267_c2.main := by
  intro m n k hk
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨v,hv,hs⟩ := spectral_sum m k
  rw [count_eq, ← hs, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hp := project hv hz
  rw [hs] at hp
  rw [expand (transfer m k) z (v z) (k^m) (hv z) n]
  simp only [weight, hp]

import OMAStatements.S_oeis_a229749

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72063439923c4ee81c3b4d775ffff94db0f7865e/proofs/oeis-a229749.lean (upstream version for comparison)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/mo-309455.lean (proof of this lemma)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a145052.lean (proof of this lemma)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/540b56d263879f0d36e4b47139ab5560847580f3/proofs/oeis-a266286.lean (proof of this lemma)

namespace OMA.P_oeis_a229749

open OMA.S_oeis_a229749
open OMA.S_oeis_a229749 renaming mistakes → errN, isRowMajor → rmA
open Fintype renaming card → cF, card_congr → cEq
open Fin renaming last → lf
open Finset renaming univ → Uv


def stepErr (p0 p1 c0 c1 : Fin 4) : ℕ :=
  (if c0 = c1 then 1 else 0) + (if p0 = c0 then 1 else 0) + (if p1 = c1 then 1 else 0) + (if p0 = c1 then 1 else 0) + (if p1 = c0 then 1 else 0)

def dp : ℕ → Bool → ℕ → ℕ
  | 0, _, _ => 0
  | 1, true, 1 => 4
  | 1, false, 0 => 12
  | 1, _, _ => 0
  | n + 1, false, 0 => 2 * dp n false 0
  | n + 1, false, 1 => 8 * dp n false 0 + 2 * dp n false 1 + 6 * dp n true 1
  | n + 1, true, 1 => 2 * dp n false 0
  | n + 1, false, 2 => 2 * dp n false 0 + 8 * dp n false 1 + 2 * dp n false 2 + 6 * dp n true 2
  | n + 1, true, 2 => 2 * dp n false 1 + 3 * dp n true 1
  | _ + 1, _, _ => 0

lemma dp_true_zero (n : ℕ) : dp n true 0 = 0 := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

lemma dp_closed (m : ℕ) :
    dp (m + 3) false 0 = 48 * 2 ^ m ∧
    dp (m + 3) false 1 = (336 * m + 576) * 2 ^ m ∧
    dp (m + 3) true 1 = 48 * 2 ^ m ∧
    dp (m + 3) false 2 = (1176 * m ^ 2 + 2112 * m + 1128) * 2 ^ m ∧
    dp (m + 3) true 2 = (336 * m + 312) * 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [show m + 1 + 3 = (m + 3) + 1 by omega, dp, h0, h1, h2, h3, h4]; ring)

lemma mistakes_succ (n : ℕ) (hn : 1 ≤ n) (A : Fin (n + 1) → Fin 2 → Fin 4) :
    errN (n + 1) A = errN n (λ r ↦ A r.castSucc) +
      stepErr (A ⟨n - 1, by omega⟩ 0) (A ⟨n - 1, by omega⟩ 1) (A (lf n) 0) (A (lf n) 1) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold errN stepErr
    conv_lhs =>
      lhs; rw [Fin.sum_univ_castSucc]
    conv_lhs =>
      rhs; erw [Fin.sum_univ_castSucc]
    rw [add_add_add_comm]
    simp only [← Nat.add_assoc]
    rfl

def ways (prev eq : Bool) (de : ℕ) : ℕ :=
  if de = 1 then
    if eq then (if prev then 3 else 2) else (if prev then 0 else 8)
  else if eq then 0 else if prev then 6 else 2

lemma step_card (p0 p1 : Fin 4) (eq : Bool) (de : ℕ) (hde : de ≤ 2) :
    cF {c : Fin 2 → Fin 4 // (decide (c 0 = c 1)) = eq ∧ stepErr p0 p1 (c 0) (c 1) = de} =
    ways (decide (p0=p1)) eq de := by
  interval_cases de <;> revert p0 p1 eq <;> decide +kernel

lemma card_total_eq_dp (n : ℕ) (hn : 1 ≤ n) :
    ∀ (eq : Bool) (err : ℕ), err ≤ 2 →
      cF {A : Fin n → Fin 2 → Fin 4 // errN n A = err ∧ decide (A ⟨n - 1, by omega⟩ 0 = A ⟨n - 1, by omega⟩ 1) = eq} =
      dp n eq err := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro eq err herr
      change cF {A : Fin 1 → Fin 2 → Fin 4 // errN 1 A = err ∧ decide (A 0 0 = A 0 1) = eq} = dp 1 eq err
      interval_cases err <;> cases eq <;> decide +kernel
    | succ k =>
      intro eq err herr
      let n := k + 1
      have hn' : 1 ≤ n := by omega
      -- Decompose A : Fin (n+1) into (A0 : Fin n, c : Fin 2)
      let φ : (Σ peq : Bool, Σ perr : Fin (err + 1),
          Σ A0 : {A : Fin n → Fin 2 → Fin 4 // errN n A = perr.1 ∧ decide (A ⟨n - 1, by omega⟩ 0 = A ⟨n - 1, by omega⟩ 1) = peq},
          {c : Fin 2 → Fin 4 // decide (c 0 = c 1) = eq ∧ stepErr (A0.1 ⟨n - 1, by omega⟩ 0) (A0.1 ⟨n - 1, by omega⟩ 1) (c 0) (c 1) = err - perr.1}) →
          {A : Fin (n + 1) → Fin 2 → Fin 4 // errN (n + 1) A = err ∧ decide (A ⟨n + 1 - 1, by omega⟩ 0 = A ⟨n + 1 - 1, by omega⟩ 1) = eq} :=
        λ ⟨_, perr, ⟨A0, hA0m, _⟩, ⟨c, hceq, hstep⟩⟩ ↦
          ⟨Fin.snoc A0 c, by
            have hcast : (λ r : Fin n => (Fin.snoc A0 c : Fin (n + 1) → Fin 2 → Fin 4) r.castSucc) = A0 := by
              funext r; exact Fin.snoc_castSucc _ _ r
            have hp : (Fin.snoc A0 c : Fin (n+1) → Fin 2 → Fin 4) ⟨n-1, by omega⟩ = A0 ⟨n-1, by omega⟩ :=
              congrFun hcast ⟨n-1, by omega⟩
            constructor
            · rw [mistakes_succ n hn', hcast, Fin.snoc_last, hp, hA0m, hstep]; omega
            · erw [Fin.snoc_last]; exact hceq⟩
      have hbij : Function.Bijective φ := by
        constructor
        · rintro ⟨peqa, perra, ⟨A0a, hma, hpa⟩, ⟨ca, _, _⟩⟩ ⟨peqb, perrb, ⟨A0b, hmb, hpb⟩, ⟨cb, _, _⟩⟩ heq
          have hfun : (Fin.snoc A0a ca : Fin (n + 1) → Fin 2 → Fin 4) = Fin.snoc A0b cb := congrArg Subtype.val heq
          have hA0 : A0a = A0b := by funext i; simpa using congrFun hfun i.castSucc
          have hc : ca = cb := by simpa using congrFun hfun (lf n)
          subst hA0; subst hc
          have hpeq : peqa = peqb := hpa.symm.trans hpb
          have hperr : perra = perrb := Fin.ext (hma.symm.trans hmb)
          subst hpeq; subst hperr; rfl
        · rintro ⟨A, hAm, hAeq⟩
          let A0 : Fin n → Fin 2 → Fin 4 := λ r ↦ A r.castSucc
          let c : Fin 2 → Fin 4 := A (lf n)
          have hms : errN (n + 1) A = errN n A0 + stepErr (A0 ⟨n - 1, by omega⟩ 0) (A0 ⟨n - 1, by omega⟩ 1) (c 0) (c 1) :=
            mistakes_succ n hn' A
          refine ⟨⟨_, ⟨errN n A0, by omega⟩, ⟨A0, rfl, rfl⟩, ⟨c, hAeq, ?_⟩⟩, ?_⟩
          · dsimp; omega
          apply Subtype.ext; funext i; refine Fin.lastCases ?_ ?_ i
          · dsimp [φ, c]; rw [Fin.snoc_last]
          · intro j; dsimp [φ, A0]; rw [Fin.snoc_castSucc]
      rw [cEq (Equiv.ofBijective φ hbij).symm, Fintype.card_sigma]
      trans ∑ p : Bool, ∑ d : Fin (err+1), dp n p d.1 * ways p eq (err-d.1)
      · refine Finset.sum_congr rfl λ p _ ↦ ?_
        rw [Fintype.card_sigma]
        refine Finset.sum_congr rfl λ d _ ↦ ?_
        rw [Fintype.card_sigma]
        conv_rhs =>
          lhs; rw [← ih hn' p d.1 (by omega), ← Finset.card_univ]
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl λ B _ ↦ ?_
        rw [step_card _ _ eq _ (by omega), B.2.2]
      rw [Fintype.sum_bool]
      interval_cases err <;> cases eq <;>
        simp [Fin.sum_univ_succ, dp, dp_true_zero, ways, n] <;> ring

lemma mistakes_mono_prefix (n : ℕ) (hn : 3 ≤ n) (A : Fin n → Fin 2 → Fin 4) :
    errN 3 (λ r ↦ A ⟨r.1, by omega⟩) ≤ errN n A := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [mistakes_succ n (by omega)]
    exact le_trans (ih (λ r ↦ A r.castSucc)) (Nat.le_add_right ..)

set_option maxHeartbeats 2400000 in
lemma prefix_bound : ∀ B : Fin 3 → Fin 2 → Fin 4, errN 3 B ≤ 2 →
    3 ≤ (Uv.image (λ p : Fin 3 × Fin 2 ↦ B p.1 p.2)).card := by
  have h : ∀ i j k : Fin 2 → Fin 4, let B := ![i,j,k]
      errN 3 B ≤ 2 → 3 ≤ (Uv.image (λ p : Fin 3 × Fin 2 ↦ B p.1 p.2)).card := by decide +kernel
  intro B
  have e : ![B 0, B 1, B 2] = B := by funext i; fin_cases i <;> rfl
  simpa only [e] using h (B 0) (B 1) (B 2)

lemma uses_ge_Km1 (n : ℕ) (hn : 3 ≤ n) (A : Fin n → Fin 2 → Fin 4) (hm : errN n A = 2) :
    3 ≤ (Uv.image (λ p : Fin n × Fin 2 => A p.1 p.2)).card := by
  refine (prefix_bound _ ((mistakes_mono_prefix n hn A).trans hm.le)).trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨⟨r,c⟩, _, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.mem_image.2 ⟨(⟨r.1, by omega⟩, c), Finset.mem_univ _, rfl⟩

lemma mistakes_comp_perm (n : ℕ) (σ : Equiv.Perm (Fin 4)) (A : Fin n → Fin 2 → Fin 4) :
    errN n (λ r c ↦ σ (A r c)) = errN n A := by
  unfold errN
  simp only [Equiv.apply_eq_iff_eq]

lemma rowMajor_unique_perm (n : ℕ) (A B : Fin n → Fin 2 → Fin 4)
    (hA : rmA n A) (hB : rmA n B)
    (hcard : 3 ≤ (Uv.image (λ p : Fin n × Fin 2 => A p.1 p.2)).card)
    (σ : Equiv.Perm (Fin 4)) (hσ : (λ r c ↦ σ (A r c)) = B) :
    σ = Equiv.refl _ := by
  subst B
  let f (i : Fin (2*n)) := A ⟨i.val/2, by omega⟩ ⟨i.val%2, by omega⟩
  -- A changed value forces an earlier change, on one side or the other.
  have fix (i : Fin (2*n)) : σ (f i) = f i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply Fin.ext
      rcases lt_trichotomy (σ (f i)).val (f i).val with h | h | h
      · obtain ⟨j,hj,g⟩ := hA i _ h
        have u : f j = σ (f i) := Fin.ext g
        have : f j = f i := σ.injective ((ih j hj).trans u)
        rw [this] at u
        exact congrArg Fin.val u.symm
      · exact h
      · obtain ⟨j,hj,g⟩ := hB i _ h
        have u : f j = f i := (ih j hj).symm.trans (Fin.ext g)
        rw [← u, ih j hj]
  have hfix : ∀ v : Fin 4, v ∈ Uv.image (λ p : Fin n × Fin 2 => A p.1 p.2) → σ v = v := by
    intro v hv
    obtain ⟨⟨r,c⟩,_,rfl⟩ := Finset.mem_image.mp hv
    have h := fix ⟨2*r.val+c.val, by omega⟩
    dsimp [f] at h
    rwa [show (⟨(2*r.val+c.val)/2, by omega⟩ : Fin n) = r from Fin.ext (by dsimp; omega),
      show (⟨(2*r.val+c.val)%2, by omega⟩ : Fin 2) = c from Fin.ext (by dsimp; omega)] at h
  change σ = 1
  rw [← Equiv.Perm.card_support_le_one]
  let S := Uv.image (λ p : Fin n × Fin 2 => A p.1 p.2)
  have hs : σ.support ⊆ Uv \ S := λ v hv ↦
    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, λ h ↦ Equiv.Perm.mem_support.1 hv (hfix v h)⟩
  apply (Finset.card_le_card hs).trans
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  dsimp [S]
  omega

lemma exists_perm_rowMajor (n : ℕ) (A : Fin n → Fin 2 → Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), rmA n (λ r c ↦ σ (A r c)) := by
  classical
  let f (i : Fin (2*n)) := A ⟨i.val/2, by omega⟩ ⟨i.val%2, by omega⟩
  let seen (c : Fin 4) := ∃ j : ℕ, ∃ h : j < 2*n, f ⟨j,h⟩ = c
  let pos (c : Fin 4) := if h : seen c then Nat.find h else 2*n
  -- Sorting first occurrences also handles unused colors, which sort to the end.
  let p := Tuple.sort pos
  refine ⟨p.symm, λ i v hv ↦ ?_⟩
  change v < (p.symm (f i)).val at hv
  let b : Fin 4 := ⟨v, by omega⟩
  have hb : b < p.symm (f i) := hv
  have h : pos (p b) ≤ pos (f i) := by
    simpa [p] using Tuple.monotone_sort pos hb.le
  have hi : seen (f i) := ⟨i.val, i.isLt, rfl⟩
  have le : pos (p b) ≤ i.val := h.trans (by
    rw [show pos (f i) = Nat.find hi by simp [pos,hi]]
    exact Nat.find_min' hi ⟨i.isLt,rfl⟩)
  unfold pos at le
  split at le
  next he =>
    obtain ⟨hj,hf⟩ := Nat.find_spec he
    let j : Fin (2*n) := ⟨Nat.find he,hj⟩
    have eq : p.symm (f j) = b := by rw [show f j = p b from hf]; simp
    refine ⟨j, lt_of_le_of_ne le ?_, congrArg Fin.val eq⟩
    intro e
    have q : j = i := Fin.ext e
    rw [q] at eq
    exact hb.ne eq.symm
  next => omega

lemma a_eq_total (n : ℕ) (hn : 3 ≤ n) :
    24 * a n = dp n false 2 + dp n true 2 := by
  unfold a; rw [if_neg (by omega)]
  have htot : cF {A : Fin n → Fin 2 → Fin 4 // errN n A = 2} =
      dp n false 2 + dp n true 2 := by
    rw [← card_total_eq_dp n (by omega) false 2 (le_refl _),
        ← card_total_eq_dp n (by omega) true 2 (le_refl _)]
    simp only [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl λ A _ ↦ ?_
    split_ifs <;> first | rfl | omega | grind
  rw [← htot]
  let ψ : Equiv.Perm (Fin 4) × {A : Fin n → Fin 2 → Fin 4 // errN n A = 2 ∧ rmA n A} →
      {A : Fin n → Fin 2 → Fin 4 // errN n A = 2} :=
    λ ⟨σ, ⟨A, hAm, _⟩⟩ ↦ ⟨λ r c ↦ σ (A r c), by rw [mistakes_comp_perm]; exact hAm⟩
  have hbij : Function.Bijective ψ := by
    constructor
    · rintro ⟨σa, ⟨Aa, hAma, hAra⟩⟩ ⟨σb, ⟨Ab, _, hArb⟩⟩ heq
      have hfun : (λ r c ↦ σa (Aa r c)) = λ r c ↦ σb (Ab r c) := congrArg Subtype.val heq
      have hcomp : (λ r c ↦ (σb.symm * σa) (Aa r c)) = Ab := by
        funext r c; simp only [Equiv.Perm.mul_apply]; exact congrArg σb.symm (congrFun (congrFun hfun r) c) |>.trans (σb.symm_apply_apply _)
      have hid := rowMajor_unique_perm n Aa Ab hAra hArb (uses_ge_Km1 n hn Aa hAma) (σb.symm * σa) hcomp
      have hσeq : σa = σb := (inv_mul_eq_one.mp (show σb⁻¹ * σa = 1 from hid)).symm
      subst hσeq
      have hAeq : Aa = Ab := by
        funext r c; exact σa.injective (congrFun (congrFun hfun r) c)
      subst hAeq; rfl
    · rintro ⟨A, hAm⟩
      obtain ⟨τ, hτ⟩ := exists_perm_rowMajor n A
      let B : Fin n → Fin 2 → Fin 4 := λ r c ↦ τ (A r c)
      have hBm : errN n B = 2 := by rw [mistakes_comp_perm]; exact hAm
      refine ⟨⟨τ.symm, ⟨B, hBm, hτ⟩⟩, ?_⟩
      apply Subtype.ext; funext r c; dsimp [ψ, B]; exact τ.symm_apply_apply _
  rw [← cEq (Equiv.ofBijective ψ hbij), Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  rfl

lemma a_closed_m (m : ℕ) : a (m + 3) = (49 * m ^ 2 + 102 * m + 60) * 2 ^ m := by
  have htot := a_eq_total (m + 3) (by omega)
  obtain ⟨h0, h1, h2, h3, h4⟩ := dp_closed m
  rw [h3, h4] at htot
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 24) (by rw [htot]; ring)

lemma a_zero : a 0 = 0 := by unfold a; simp
lemma a_val_1 : a 1 = 0 := by decide +kernel

set_option maxHeartbeats 2400000 in
lemma a_val_2 : a 2 = 3 := by decide +kernel

end OMA.P_oeis_a229749

open PowerSeries OMA.P_oeis_a229749 OMA.S_oeis_a229749 in
set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229749.main := by
  constructor
  · ext (_|_|_|_|_|_|m) <;>
      simp [a_zero,a_val_1,a_val_2,a_closed_m,pow_succ,mul_add,mul_sub,sub_mul,add_mul,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> ring
  · rintro (_|_|_|m) h <;> try omega
    rw [a_closed_m]
    push_cast
    ring

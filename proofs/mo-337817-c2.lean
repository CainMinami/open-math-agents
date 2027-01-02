import OMAStatements.S_mo_337817_c2
import Mathlib

namespace C2_337817
open Matrix OMA.S_mo_337817_c2

variable {K : Type} [Field K]

lemma shape (h2 : (2 : K) ≠ 0) (d : K) (hd : d ≠ 0) (M : GL (Fin 2) K) (hM : M ∈ pairStab d) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ M.1 1 1 = ε * M.1 0 0 ∧ M.1 0 1 = ε * d * M.1 1 0 := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 ≠ 0 := by
    have := (M.isUnit.map (Matrix.detMonoidHom)).ne_zero
    simpa [Matrix.det_fin_two] using this
  generalize ha : M.1 0 0 = a at *
  generalize hb : M.1 0 1 = b at *
  generalize hc : M.1 1 0 = c at *
  generalize he : M.1 1 1 = e at *
  set i := algebraMap K (AlgebraicClosure K) with hi
  have inj : Function.Injective i := i.injective
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (i d) (n := 2) (by norm_num)
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hd
    apply inj
    rw [map_zero, ← hs]
    norm_num
  have h2' : (2 : AlgebraicClosure K) ≠ 0 := by
    intro h
    apply h2
    apply inj
    rw [map_zero, map_ofNat, h]
  have p : ∀ t : AlgebraicClosure K, t ^ 2 = i d →
      (i a * t + i b) ^ 2 = i d * (i c * t + i e) ^ 2 := by
    intro t ht
    have h1 := (hM ![t, 1]).mpr (by simp [pair, ht, hi])
    simpa [pair, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha, hb, hc, he, hi] using h1
  have p1 := p s hs
  have p2 := p (-s) (by rw [neg_sq, hs])
  have q1 : a ^ 2 * d + b ^ 2 = d * (c ^ 2 * d + e ^ 2) := by
    apply inj
    simp only [map_add, map_mul, map_pow]
    apply mul_left_cancel₀ h2'
    linear_combination p1 + p2 + (2 * i d * i c ^ 2 - 2 * i a ^ 2) * hs
  have q2 : a * b = d * c * e := by
    apply inj
    simp only [map_mul]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2' h2') hs0)
    linear_combination p1 - p2
  have q3 : a ^ 2 - d * c ^ 2 ≠ 0 := by
    intro h
    apply hdet
    have h5 : d * (a * e - b * c) ^ 2 = 0 := by
      linear_combination (d * e ^ 2 - b ^ 2) * h + (a * b - d * c * e) * q2
    have := (mul_eq_zero.mp h5).resolve_left hd
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have q4 : (e - a) * (e + a) = 0 := by
    have : (d * (a ^ 2 - d * c ^ 2)) * ((e - a) * (e + a)) = 0 := by
      linear_combination (-a ^ 2) * q1 + (a * b + d * c * e) * q2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hd q3)
  have q5 : e ^ 2 = a ^ 2 := by linear_combination q4
  have q6 : (b - d * c) * (b + d * c) = 0 := by linear_combination q1 + d * q5
  by_cases ha0 : a = 0
  · have he0 : e = 0 := by
      rw [ha0] at q5
      simpa using q5
    rcases mul_eq_zero.mp q6 with h | h
    · exact ⟨1, Or.inl rfl, by rw [ha0, he0]; ring, by linear_combination h⟩
    · exact ⟨-1, Or.inr rfl, by rw [ha0, he0]; ring, by linear_combination h⟩
  · rcases mul_eq_zero.mp q4 with h | h
    · refine ⟨1, Or.inl rfl, by linear_combination h, ?_⟩
      apply mul_left_cancel₀ ha0
      linear_combination q2 + d * c * h
    · refine ⟨-1, Or.inr rfl, by linear_combination h, ?_⟩
      apply mul_left_cancel₀ ha0
      linear_combination q2 + d * c * h

/-- parameters of the matrices in the stabiliser -/
abbrev S (d : K) : Type := {p : K × K // p.1 ^ 2 - d * p.2 ^ 2 ≠ 0}

def sg (b : Bool) : K := if b then 1 else -1

lemma sg_sq (b : Bool) : (sg b : K) * sg b = 1 := by cases b <;> simp [sg]

noncomputable def mat (d : K) (p : Bool × S d) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![p.2.1.1, sg p.1 * d * p.2.1.2; p.2.1.2, sg p.1 * p.2.1.1] (by
    rw [Matrix.det_fin_two_of]
    have h := p.2.2
    have h1 : (sg p.1 : K) ≠ 0 := by cases p.1 <;> simp [sg]
    have := mul_ne_zero h1 h
    intro h3
    apply this
    linear_combination h3)

lemma mat_val (d : K) (p : Bool × S d) : (mat d p).1 =
    !![p.2.1.1, sg p.1 * d * p.2.1.2; p.2.1.2, sg p.1 * p.2.1.1] := rfl

lemma mat_mem (d : K) (p : Bool × S d) : mat d p ∈ pairStab d := by
  intro v
  obtain ⟨b, ⟨⟨a, c⟩, hp⟩⟩ := p
  set i := algebraMap K (AlgebraicClosure K) with hi
  have hε : i (sg b) * i (sg b) = 1 := by rw [← map_mul, sg_sq, map_one]
  have hp' : i a ^ 2 - i d * i c ^ 2 ≠ 0 := by
    have : i (a ^ 2 - d * c ^ 2) ≠ 0 := (map_ne_zero i).mpr hp
    simpa only [map_sub, map_mul, map_pow] using this
  have e : ((mat d (b, ⟨(a, c), hp⟩)).1.map i) *ᵥ v =
      ![i a * v 0 + i (sg b) * i d * i c * v 1, i c * v 0 + i (sg b) * i a * v 1] := by
    rw [mat_val]
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [e]
  simp only [pair, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, ← hi]
  constructor
  · intro h
    apply mul_left_cancel₀ hp'
    linear_combination h - (i d * i a ^ 2 * v 1 ^ 2 - i d ^ 2 * i c ^ 2 * v 1 ^ 2) * -hε
  · intro h
    linear_combination (i a ^ 2 - i d * i c ^ 2) * h -
      (i d * i a ^ 2 * v 1 ^ 2 - i d ^ 2 * i c ^ 2 * v 1 ^ 2) * hε

lemma card_stab [Finite K] (h2 : (2 : K) ≠ 0) (d : K) (hd : d ≠ 0) :
    Nat.card (pairStab d) = 2 * Nat.card (S d) := by
  have : Nat.card (Bool × S d) = Nat.card (pairStab d) := by
    refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨mat d p, mat_mem d p⟩) ⟨?_, ?_⟩)
    · rintro ⟨b, ⟨⟨a, c⟩, hp⟩⟩ ⟨b', ⟨⟨a', c'⟩, hp'⟩⟩ h
      have h1 : (mat d (b, ⟨(a, c), hp⟩)).1 = (mat d (b', ⟨(a', c'), hp'⟩)).1 :=
        congrArg (fun z : pairStab d => z.1.1) h
      rw [mat_val, mat_val] at h1
      have e1 := congrFun (congrFun h1 0) 0
      have e2 := congrFun (congrFun h1 0) 1
      have e3 := congrFun (congrFun h1 1) 0
      have e4 := congrFun (congrFun h1 1) 1
      simp at e1 e2 e3 e4
      subst e1 e3
      have hb : b = b' := by
        have key : ((sg b : K) - sg b') * (a ^ 2 - d * c ^ 2) = 0 := by
          linear_combination a * e4 - c * e2
        have h3 := (mul_eq_zero.mp key).resolve_right hp
        cases b <;> cases b' <;> simp [sg] at h3 ⊢
        · apply h2; linear_combination -h3
        · apply h2; linear_combination h3
      rw [hb]
    · rintro ⟨M, hM⟩
      obtain ⟨ε, hε, h1, h3⟩ := shape h2 d hd M hM
      have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 ≠ 0 := by
        have := (M.isUnit.map (Matrix.detMonoidHom)).ne_zero
        simpa [Matrix.det_fin_two] using this
      obtain ⟨b, hb⟩ : ∃ b : Bool, (sg b : K) = ε := by
        rcases hε with h | h
        · exact ⟨true, by simp [sg, h]⟩
        · exact ⟨false, by simp [sg, h]⟩
      have hp : M.1 0 0 ^ 2 - d * M.1 1 0 ^ 2 ≠ 0 := by
        intro h
        apply hdet
        rw [h1, h3]
        linear_combination ε * h
      refine ⟨(b, ⟨(M.1 0 0, M.1 1 0), hp⟩), ?_⟩
      apply Subtype.ext
      apply Units.ext
      change (mat d _).1 = M.1
      rw [mat_val]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, h1, h3]
  rw [← this, Nat.card_prod]
  simp

lemma card_proj [Finite K] (d : K) :
    (Nat.card K - 1) * Nat.card (nodalAut d) = Nat.card (pairStab d) := by
  let f : pairStab d →* ProjGenLinGroup (Fin 2) K := ProjGenLinGroup.mk.comp (pairStab d).subtype
  have hr : f.range = nodalAut d := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]; rfl
  have hsc : ∀ u : Kˣ, GeneralLinearGroup.scalar (Fin 2) u ∈ pairStab d := by
    intro u v
    have hu : algebraMap K (AlgebraicClosure K) u ≠ 0 := by simp
    have e : ((GeneralLinearGroup.scalar (Fin 2) u).1.map (algebraMap K (AlgebraicClosure K))) *ᵥ v
        = ![algebraMap K (AlgebraicClosure K) u * v 0, algebraMap K (AlgebraicClosure K) u * v 1] := by
      ext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [e]
    simp only [pair, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h
      apply mul_left_cancel₀ (pow_ne_zero 2 hu)
      linear_combination h
    · intro h
      linear_combination (algebraMap K (AlgebraicClosure K) u) ^ 2 * h
  have hk : Nat.card f.ker = Nat.card K - 1 := by
    rw [← Nat.card_units]
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun u => ⟨⟨GeneralLinearGroup.scalar (Fin 2) u, hsc u⟩, ?_⟩) ⟨?_, ?_⟩)
    · rw [MonoidHom.mem_ker]
      exact ProjGenLinGroup.mk_scalar u
    · intro u u' h
      have h1 : GeneralLinearGroup.scalar (Fin 2) u = GeneralLinearGroup.scalar (Fin 2) u' :=
        congrArg (fun z : f.ker => z.1.1) h
      have h2 : (GeneralLinearGroup.scalar (Fin 2) u).1 0 0 =
          (GeneralLinearGroup.scalar (Fin 2) u').1 0 0 := by rw [h1]
      apply Units.ext
      simpa using h2
    · rintro ⟨⟨M, hM⟩, h⟩
      rw [MonoidHom.mem_ker] at h
      have h1 : ProjGenLinGroup.mk M = 1 := h
      rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar] at h1
      obtain ⟨u, hu⟩ := h1
      exact ⟨u, Subtype.ext (Subtype.ext hu)⟩
  rw [← hk, ← hr, ← Subgroup.index_ker, Subgroup.card_mul_index]

lemma card_S_sq [Finite K] (h2 : (2 : K) ≠ 0) (s : K) (hs : s ≠ 0) :
    Nat.card (S (s * s)) = (Nat.card K - 1) * (Nat.card K - 1) := by
  rw [← Nat.card_units, ← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun p : Kˣ × Kˣ =>
    (⟨((p.1 + p.2) / 2, (p.1 - p.2) / (2 * s)), ?_⟩ : S (s * s))) ⟨?_, ?_⟩)
  · have : ((p.1 + p.2 : K) / 2) ^ 2 - s * s * ((p.1 - p.2) / (2 * s)) ^ 2 = p.1 * p.2 := by
      field_simp
      ring
    change ((p.1 + p.2 : K) / 2) ^ 2 - s * s * ((p.1 - p.2) / (2 * s)) ^ 2 ≠ 0
    rw [this]
    exact mul_ne_zero p.1.ne_zero p.2.ne_zero
  · rintro ⟨u, v⟩ ⟨u', v'⟩ h
    have h1 := congrArg (fun z : S (s * s) => z.1.1) h
    have h3 := congrArg (fun z : S (s * s) => z.1.2) h
    simp only at h1 h3
    field_simp at h1 h3
    have e1 : (u : K) = u' := mul_left_cancel₀ h2 (by linear_combination h1 + h3)
    have e2 : (v : K) = v' := mul_left_cancel₀ h2 (by linear_combination h1 - h3)
    rw [Units.ext e1, Units.ext e2]
  · rintro ⟨⟨a, c⟩, hp⟩
    have h : (a + s * c) * (a - s * c) ≠ 0 := by
      intro h; apply hp; simp only; linear_combination h
    refine ⟨(Units.mk0 _ (left_ne_zero_of_mul h), Units.mk0 _ (right_ne_zero_of_mul h)), ?_⟩
    apply Subtype.ext
    simp only [Units.val_mk0]
    ext
    · simp only; field_simp; ring
    · simp only; field_simp; ring

lemma card_S_nsq [Finite K] (d : K) (hd : ¬ IsSquare d) :
    Nat.card (S d) = Nat.card K * Nat.card K - 1 := by
  have hz : ∀ p : K × K, p.1 ^ 2 - d * p.2 ^ 2 ≠ 0 ↔ p ≠ 0 := by
    rintro ⟨a, c⟩
    constructor
    · rintro h h0
      rw [Prod.mk_eq_zero] at h0
      apply h
      simp [h0.1, h0.2]
    · intro h h0
      simp only at h0
      by_cases hc : c = 0
      · subst hc
        apply h
        have : a = 0 := by simpa using h0
        rw [this]; rfl
      · apply hd
        refine ⟨a / c, ?_⟩
        field_simp
        linear_combination -h0
  have e : Nat.card (S d) = Nat.card {p : K × K // p ≠ 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight hz)
  classical
  have := Fintype.ofFinite K
  rw [e, ← Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end C2_337817

open C2_337817 in
theorem OMA.solution : type_of% @OMA.S_mo_337817_c2.main := by
  intro K _ _ hK
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have hq : 1 < Nat.card K := Finite.one_lt_card
  obtain ⟨m, hm⟩ : ∃ m, Nat.card K = m + 2 := ⟨Nat.card K - 2, by omega⟩
  refine ⟨fun d hd hs => ?_, fun d hd hs => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hd
    have h := card_proj (s * s)
    rw [card_stab h2 _ hd, card_S_sq h2 s hs0, hm] at h
    rw [hm]
    have h3 : m + 2 - 1 = m + 1 := by omega
    rw [h3] at h ⊢
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m)
    rw [Nat.succ_eq_add_one, h]
    ring
  · have h := card_proj d
    rw [card_stab h2 _ hd, card_S_nsq d hs, hm] at h
    rw [hm]
    have h3 : m + 2 - 1 = m + 1 := by omega
    have h4 : (m + 2) * (m + 2) - 1 = (m + 1) * (m + 3) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
    rw [h3, h4] at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m)
    rw [Nat.succ_eq_add_one, h]
    ring
  · obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hK
    exact ⟨d, fun h => hd (h ▸ IsSquare.zero), hd⟩

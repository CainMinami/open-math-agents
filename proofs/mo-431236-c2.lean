import OMAStatements.S_mo_431236_c2

namespace OMA.P_mo_431236_c2

open OMA.S_mo_431236_c2

private lemma zmod2_eq_zero_iff_even (a : ℤ) : ((a : ℤ) : ZMod 2) = 0 ↔ Even a := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, by omega⟩, fun ⟨k, hk⟩ => ⟨k, by omega⟩⟩

private lemma zmod2_decide_eq_one :
    ∀ x : ZMod 2, (if decide (x = 1) then (1 : ZMod 2) else 0) = x := by
  decide

/-! ### Part 1: Disproof of the parent 5-representative claim -/

private lemma part1 : D9 ≠ {v | ∃ r ∈ reps, v - r ∈ Λ} := by
  intro hEq
  let e5 : Fin 9 → ℤ := Pi.single 5 1
  have hmemR : e5 ∈ {v | ∃ r ∈ reps, v - r ∈ Λ} := by
    refine ⟨e5, ?_, ?_⟩
    · simp [reps, e5]
    · simp [Λ.zero_mem]
  have hmemD : e5 ∈ D9 := hEq ▸ hmemR
  have hsum : (∑ i : Fin 9, e5 i) = 1 := by
    simp [e5]
  rw [D9] at hmemD
  change Even (∑ i : Fin 9, e5 i) at hmemD
  rw [hsum] at hmemD
  rcases hmemD with ⟨k, hk⟩
  omega

/-! ### Part 2: Exact parity characterization of `Λ` -/

private def parityHom : (Fin 9 → ℤ) →+ (Fin 5 → ZMod 2) where
  toFun := parity
  map_zero' := by
    funext j
    fin_cases j <;> simp [parity]
  map_add' u v := by
    funext j
    fin_cases j <;> simp [parity] <;> ring

private lemma parity_add (u v : Fin 9 → ℤ) : parity (u + v) = parity u + parity v :=
  parityHom.map_add u v

private lemma parity_sub (u v : Fin 9 → ℤ) : parity (u - v) = parity u - parity v :=
  parityHom.map_sub u v

private lemma parity_gens : ∀ k : Fin 9, parity (gens k) = 0 := by
  decide

private lemma part2 (v : Fin 9 → ℤ) : v ∈ Λ ↔ parity v = 0 := by
  constructor
  · intro hv
    have hle : Λ ≤ parityHom.ker := by
      rw [Λ, AddSubgroup.closure_le]
      rintro x ⟨k, rfl⟩
      exact parity_gens k
    exact hle hv
  · intro hp
    have h0 : Even (v 0 + v 1 + v 4) := (zmod2_eq_zero_iff_even _).mp (congr_fun hp 0)
    have h1 : Even (v 0 + v 5) := (zmod2_eq_zero_iff_even _).mp (congr_fun hp 1)
    have h2 : Even (v 0 + v 2 + v 6) := (zmod2_eq_zero_iff_even _).mp (congr_fun hp 2)
    have h3 : Even (v 0 + v 2 + v 3 + v 7) := (zmod2_eq_zero_iff_even _).mp (congr_fun hp 3)
    have h4 : Even (v 0 + v 2 + v 8) := (zmod2_eq_zero_iff_even _).mp (congr_fun hp 4)
    rcases h0 with ⟨k0, hk0⟩
    rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    rcases h3 with ⟨k3, hk3⟩
    rcases h4 with ⟨k4, hk4⟩
    let c0 : ℤ := v 0
    let c1 : ℤ := v 1 - v 0
    let c2 : ℤ := v 2 - v 0
    let c3 : ℤ := v 3
    let c4 : ℤ := k0 - v 1
    let c5 : ℤ := k1 - v 0
    let c6 : ℤ := k2 - v 2
    let c7 : ℤ := k3 - v 2 - v 3
    let c8 : ℤ := k4 - v 2
    have hv : v = c0 • gens 0 + c1 • gens 1 + c2 • gens 2 + c3 • gens 3 +
        c4 • gens 4 + c5 • gens 5 + c6 • gens 6 + c7 • gens 7 + c8 • gens 8 := by
      funext i
      fin_cases i <;>
        simp [gens, c0, c1, c2, c3, c4, c5, c6, c7, c8] <;>
        omega
    have hgen : ∀ k : Fin 9, gens k ∈ Λ := fun k => AddSubgroup.subset_closure ⟨k, rfl⟩
    rw [hv]
    refine Λ.add_mem (Λ.add_mem (Λ.add_mem (Λ.add_mem (Λ.add_mem (Λ.add_mem
      (Λ.add_mem (Λ.add_mem
        (Λ.zsmul_mem (hgen 0) c0)
        (Λ.zsmul_mem (hgen 1) c1))
        (Λ.zsmul_mem (hgen 2) c2))
        (Λ.zsmul_mem (hgen 3) c3))
        (Λ.zsmul_mem (hgen 4) c4))
        (Λ.zsmul_mem (hgen 5) c5))
        (Λ.zsmul_mem (hgen 6) c6))
        (Λ.zsmul_mem (hgen 7) c7))
        (Λ.zsmul_mem (hgen 8) c8)

/-! ### Part 3: Exact 16-coset decomposition of `D₉ / Λ` -/

private lemma sum_parity (v : Fin 9 → ℤ) :
    ∑ j : Fin 5, parity v j = ((∑ i : Fin 9, v i : ℤ) : ZMod 2) := by
  have h1 : ∑ j : Fin 5, parity v j =
      (((v 0 + v 1 + v 4) + (v 0 + v 5) + (v 0 + v 2 + v 6) +
        (v 0 + v 2 + v 3 + v 7) + (v 0 + v 2 + v 8) : ℤ) : ZMod 2) := by
    simp [Fin.sum_univ_succ, parity]
    ring
  have h2 : ∑ i : Fin 9, v i =
      v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [h1, h2, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨2 * v 0 + v 2, ?_⟩
  ring

private def repVec (b : Fin 5 → Bool) : Fin 9 → ℤ := fun i =>
  match i with
  | 4 => if b 0 then 1 else 0
  | 5 => if b 1 then 1 else 0
  | 6 => if b 2 then 1 else 0
  | 7 => if b 3 then 1 else 0
  | 8 => if b 4 then 1 else 0
  | _ => 0

private def evenBits5 : Finset (Fin 5 → Bool) :=
  (Finset.univ : Finset (Fin 5 → Bool)).filter (fun b =>
    (Finset.univ.filter fun i => b i).card % 2 = 0)

private lemma reps16_eq_image : reps16 = evenBits5.image repVec := rfl

private lemma evenBits5_card : evenBits5.card = 16 := by decide

private lemma parity_repVec :
    ∀ (b : Fin 5 → Bool) (j : Fin 5), parity (repVec b) j = if b j then 1 else 0 := by
  decide

private lemma evenBits5_iff_sum_parity :
    ∀ b : Fin 5 → Bool, b ∈ evenBits5 ↔ ∑ j : Fin 5, parity (repVec b) j = 0 := by
  decide

private lemma repVec_injective : Function.Injective repVec := by
  intro b₁ b₂ h
  funext j
  have hp : parity (repVec b₁) j = parity (repVec b₂) j := congrArg (fun f => parity f j) h
  rw [parity_repVec, parity_repVec] at hp
  cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp [hb1, hb2] at hp ⊢

private lemma part3 :
    reps16.card = 16 ∧
    D9 = {v | ∃ r ∈ reps16, v - r ∈ Λ} ∧
    (∀ r₁ ∈ reps16, ∀ r₂ ∈ reps16, r₁ - r₂ ∈ Λ → r₁ = r₂) ∧
    (∀ S : Finset (Fin 9 → ℤ), D9 ⊆ {v | ∃ r ∈ S, v - r ∈ Λ} → 16 ≤ S.card) := by
  have hcard : reps16.card = 16 := by
    rw [reps16_eq_image, Finset.card_image_of_injective _ repVec_injective, evenBits5_card]
  have hdisj : ∀ r₁ ∈ reps16, ∀ r₂ ∈ reps16, r₁ - r₂ ∈ Λ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ hsub
    rw [reps16_eq_image, Finset.mem_image] at hr₁ hr₂
    rcases hr₁ with ⟨b₁, _, rfl⟩
    rcases hr₂ with ⟨b₂, _, rfl⟩
    have hp : parity (repVec b₁) = parity (repVec b₂) := by
      have h0 := (part2 _).mp hsub
      rw [parity_sub, sub_eq_zero] at h0
      exact h0
    have hb : b₁ = b₂ := by
      funext j
      have hj := congr_fun hp j
      rw [parity_repVec, parity_repVec] at hj
      cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp [hb1, hb2] at hj ⊢
    rw [hb]
  have hD9 : D9 = {v | ∃ r ∈ reps16, v - r ∈ Λ} := by
    ext v
    constructor
    · intro hv
      have hsum0 : ∑ j : Fin 5, parity v j = 0 := by
        rw [sum_parity, zmod2_eq_zero_iff_even]
        exact hv
      let b : Fin 5 → Bool := fun j => decide (parity v j = 1)
      have hpb : parity (repVec b) = parity v := by
        funext j
        rw [parity_repVec]
        exact zmod2_decide_eq_one (parity v j)
      have hb_mem : b ∈ evenBits5 := by
        rw [evenBits5_iff_sum_parity, hpb]
        exact hsum0
      refine ⟨repVec b, ?_, ?_⟩
      · rw [reps16_eq_image]
        exact Finset.mem_image_of_mem _ hb_mem
      · rw [part2, parity_sub, hpb, sub_self]
    · rintro ⟨r, hr, hsub⟩
      rw [reps16_eq_image, Finset.mem_image] at hr
      rcases hr with ⟨b, hb, rfl⟩
      have hp : parity v = parity (repVec b) := by
        have h0 := (part2 _).mp hsub
        rw [parity_sub, sub_eq_zero] at h0
        exact h0
      change Even (∑ i : Fin 9, v i)
      rw [← zmod2_eq_zero_iff_even, ← sum_parity, hp]
      exact (evenBits5_iff_sum_parity b).mp hb
  refine ⟨hcard, hD9, hdisj, ?_⟩
  intro S hS
  have hrep_in_D9 : ∀ r ∈ reps16, r ∈ D9 := by
    intro r hr
    rw [hD9]
    exact ⟨r, hr, by simp [Λ.zero_mem]⟩
  have hex : ∀ r ∈ reps16, ∃ s ∈ S, r - s ∈ Λ := fun r hr => hS (hrep_in_D9 r hr)
  classical
  let f : (Fin 9 → ℤ) → (Fin 9 → ℤ) := fun r =>
    if hr : r ∈ reps16 then Classical.choose (hex r hr) else 0
  have hf_mem : ∀ r ∈ reps16, f r ∈ S := by
    intro r hr
    simp only [f, dif_pos hr]
    exact (Classical.choose_spec (hex r hr)).1
  have hf_sub : ∀ r ∈ reps16, r - f r ∈ Λ := by
    intro r hr
    simp only [f, dif_pos hr]
    exact (Classical.choose_spec (hex r hr)).2
  have hf_inj : Set.InjOn f ↑reps16 := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := hf_sub r₁ hr₁
    have h2 := hf_sub r₂ hr₂
    have h12 : r₁ - r₂ ∈ Λ := by
      have : r₁ - r₂ = (r₁ - f r₁) - (r₂ - f r₂) := by rw [heq]; abel
      rw [this]
      exact Λ.sub_mem h1 h2
    exact hdisj r₁ hr₁ r₂ hr₂ h12
  calc
    16 = reps16.card := hcard.symm
    _ ≤ S.card := Finset.card_le_card_of_injOn f (fun r hr => hf_mem r hr) hf_inj

/-! ### Part 4: Exact index-16 sublattice `2ℤ⁹ ⊆ Λ` and `roundCoset2` -/

private def innerVec (b : Fin 4 → Bool) : Fin 9 → ℤ := fun i =>
  ((if b 0 then gens 0 i else 0) +
   (if b 1 then gens 1 i else 0) +
   (if b 2 then gens 2 i else 0) +
   (if b 3 then gens 3 i else 0)) % 2

private lemma inner16_eq_image :
    inner16 = (Finset.univ : Finset (Fin 4 → Bool)).image innerVec := rfl

private lemma innerVec_injective : Function.Injective innerVec := by
  intro b₁ b₂ h
  have h0 : innerVec b₁ 0 = innerVec b₂ 0 := congr_fun h 0
  have h1 : innerVec b₁ 1 = innerVec b₂ 1 := congr_fun h 1
  have h2 : innerVec b₁ 2 = innerVec b₂ 2 := congr_fun h 2
  have h3 : innerVec b₁ 3 = innerVec b₂ 3 := congr_fun h 3
  simp [innerVec, gens] at h0 h1 h2 h3
  funext j
  fin_cases j
  · cases hb1 : b₁ 0 <;> cases hb2 : b₂ 0 <;> simp [hb1, hb2] at h0 ⊢
  · cases hb0 : b₁ 0 <;> cases hb0' : b₂ 0 <;>
      cases hb1 : b₁ 1 <;> cases hb2 : b₂ 1 <;>
      simp [hb0, hb0', hb1, hb2] at h0 h1 ⊢
  · cases hb0 : b₁ 0 <;> cases hb0' : b₂ 0 <;>
      cases hb1 : b₁ 2 <;> cases hb2 : b₂ 2 <;>
      simp [hb0, hb0', hb1, hb2] at h0 h2 ⊢
  · cases hb1 : b₁ 3 <;> cases hb2 : b₂ 3 <;> simp [hb1, hb2] at h3 ⊢

private lemma parity_innerVec : ∀ b : Fin 4 → Bool, parity (innerVec b) = 0 := by
  decide

private lemma roundCoset2_1d (t : ℝ) (c₀ k : ℤ) :
    (t - ((c₀ + 2 * ⌊(t - (c₀ : ℝ) + 1) / 2⌋ : ℤ) : ℝ)) ^ 2 ≤
      (t - ((c₀ + 2 * k : ℤ) : ℝ)) ^ 2 := by
  set m : ℤ := ⌊(t - (c₀ : ℝ) + 1) / 2⌋
  have hlo : (m : ℝ) ≤ (t - (c₀ : ℝ) + 1) / 2 := Int.floor_le _
  have hhi : (t - (c₀ : ℝ) + 1) / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  push_cast
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · have hk : (k : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith
  · exact le_rfl
  · have hk : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
    nlinarith

private lemma part4 :
    inner16.card = 16 ∧
    (∀ v : Fin 9 → ℤ, v ∈ Λ ↔ ∃ c ∈ inner16, ∀ i : Fin 9, Even (v i - c i)) ∧
    (∀ x : Fin 9 → ℝ, ∃ c ∈ inner16,
      roundCoset2 x c ∈ Λ ∧
      ∀ v ∈ Λ, distSq x (roundCoset2 x c) ≤ distSq x v) := by
  have hcard : inner16.card = 16 := by
    rw [inner16_eq_image, Finset.card_image_of_injective _ innerVec_injective]
    decide
  have hchar : ∀ v : Fin 9 → ℤ, v ∈ Λ ↔ ∃ c ∈ inner16, ∀ i : Fin 9, Even (v i - c i) := by
    intro v
    constructor
    · intro hv
      have hpv : parity v = 0 := (part2 v).mp hv
      let b : Fin 4 → Bool :=
        ![decide (v 0 % 2 ≠ 0),
          decide ((v 0 + v 1) % 2 ≠ 0),
          decide ((v 0 + v 2) % 2 ≠ 0),
          decide (v 3 % 2 ≠ 0)]
      let c := innerVec b
      have hc_mem : c ∈ inner16 := by
        rw [inner16_eq_image]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
      have hpc : parity c = 0 := parity_innerVec b
      have hp_sub : parity (v - c) = 0 := by rw [parity_sub, hpv, hpc, sub_self]
      have he0 : Even (v 0 - c 0) := by
        have hc0 : c 0 = if v 0 % 2 ≠ 0 then 1 else 0 := by
          simp [c, innerVec, gens, b]
          split_ifs <;> norm_num
        refine ⟨(v 0 - c 0) / 2, ?_⟩
        split_ifs at hc0 <;> omega
      have he1 : Even (v 1 - c 1) := by
        have hc1 : c 1 = ((if v 0 % 2 ≠ 0 then 1 else 0) +
            (if (v 0 + v 1) % 2 ≠ 0 then 1 else 0)) % 2 := by
          simp [c, innerVec, gens, b]
        refine ⟨(v 1 - c 1) / 2, ?_⟩
        split_ifs at hc1 <;> omega
      have he2 : Even (v 2 - c 2) := by
        have hc2 : c 2 = ((if v 0 % 2 ≠ 0 then 1 else 0) +
            (if (v 0 + v 2) % 2 ≠ 0 then 1 else 0)) % 2 := by
          simp [c, innerVec, gens, b]
        refine ⟨(v 2 - c 2) / 2, ?_⟩
        split_ifs at hc2 <;> omega
      have he3 : Even (v 3 - c 3) := by
        have hc3 : c 3 = if v 3 % 2 ≠ 0 then 1 else 0 := by
          simp [c, innerVec, gens, b]
          split_ifs <;> norm_num
        refine ⟨(v 3 - c 3) / 2, ?_⟩
        split_ifs at hc3 <;> omega
      have hp0 := (zmod2_eq_zero_iff_even _).mp (congr_fun hp_sub 0)
      have hp1 := (zmod2_eq_zero_iff_even _).mp (congr_fun hp_sub 1)
      have hp2 := (zmod2_eq_zero_iff_even _).mp (congr_fun hp_sub 2)
      have hp3 := (zmod2_eq_zero_iff_even _).mp (congr_fun hp_sub 3)
      have hp4 := (zmod2_eq_zero_iff_even _).mp (congr_fun hp_sub 4)
      rcases he0 with ⟨k0, hk0⟩
      rcases he1 with ⟨k1, hk1⟩
      rcases he2 with ⟨k2, hk2⟩
      rcases he3 with ⟨k3, hk3⟩
      rcases hp0 with ⟨m0, hm0⟩
      rcases hp1 with ⟨m1, hm1⟩
      rcases hp2 with ⟨m2, hm2⟩
      rcases hp3 with ⟨m3, hm3⟩
      rcases hp4 with ⟨m4, hm4⟩
      simp only [Pi.sub_apply] at hm0 hm1 hm2 hm3 hm4
      refine ⟨c, hc_mem, fun i => ?_⟩
      fin_cases i
      · exact ⟨k0, hk0⟩
      · exact ⟨k1, hk1⟩
      · exact ⟨k2, hk2⟩
      · exact ⟨k3, hk3⟩
      · exact ⟨m0 - k0 - k1, by change v 4 - c 4 = _; omega⟩
      · exact ⟨m1 - k0, by change v 5 - c 5 = _; omega⟩
      · exact ⟨m2 - k0 - k2, by change v 6 - c 6 = _; omega⟩
      · exact ⟨m3 - k0 - k2 - k3, by change v 7 - c 7 = _; omega⟩
      · exact ⟨m4 - k0 - k2, by change v 8 - c 8 = _; omega⟩
    · rintro ⟨c, hc, heven⟩
      rw [inner16_eq_image, Finset.mem_image] at hc
      rcases hc with ⟨b, _, rfl⟩
      rw [part2]
      have hsub : parity (v - innerVec b) = 0 := by
        have hzero : ∀ i : Fin 9, (v i : ZMod 2) = (innerVec b i : ZMod 2) := fun i => by
          have h := (zmod2_eq_zero_iff_even _).mpr (heven i)
          push_cast at h
          exact sub_eq_zero.mp h
        funext j
        fin_cases j <;> simp [parity, hzero]
      rw [parity_sub, parity_innerVec, sub_zero] at hsub
      exact hsub
  refine ⟨hcard, hchar, ?_⟩
  intro x
  have hne : inner16.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image inner16 (fun c => distSq x (roundCoset2 x c)) hne
  refine ⟨c₀, hc₀, ?_, ?_⟩
  · rw [hchar]
    refine ⟨c₀, hc₀, fun i => ?_⟩
    simp only [roundCoset2, add_sub_cancel_left]
    exact ⟨⌊(x i - (c₀ i : ℝ) + 1) / 2⌋, by ring⟩
  · intro v hv
    obtain ⟨c, hc, heven⟩ := (hchar v).mp hv
    have hstep1 : distSq x (roundCoset2 x c₀) ≤ distSq x (roundCoset2 x c) := hmin c hc
    have hstep2 : distSq x (roundCoset2 x c) ≤ distSq x v := by
      unfold distSq
      refine Finset.sum_le_sum fun i _ => ?_
      rcases heven i with ⟨k, hk⟩
      have hvi : v i = c i + 2 * k := by omega
      rw [hvi]
      exact roundCoset2_1d (x i) (c i) k
    exact hstep1.trans hstep2

/-! ### Part 5: Conway-Sloane closest-point decoder for `D_n` (`n ≥ 1`) -/

private lemma roundHalfDown_le (t : ℝ) (k : ℤ) :
    (t - (roundHalfDown t : ℝ)) ^ 2 ≤ (t - (k : ℝ)) ^ 2 := by
  set a : ℤ := roundHalfDown t
  have hlo : (a : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have hhi : t + 1 / 2 < (a : ℝ) + 1 := Int.lt_floor_add_one _
  rcases lt_trichotomy k a with hlt | rfl | hgt
  · have hk : (k : ℝ) ≤ (a : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith
  · exact le_rfl
  · have hk : (a : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
    nlinarith

private lemma roundHalfDown_flip_diff (t : ℝ) :
    let a := roundHalfDown t
    let b := if t ≥ (a : ℝ) then a + 1 else a - 1
    (t - (b : ℝ)) ^ 2 - (t - (a : ℝ)) ^ 2 = 1 - 2 * |t - (a : ℝ)| := by
  intro a b
  dsimp only [b]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    push_cast
    ring
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    push_cast
    ring

private lemma roundHalfDown_ne_ge (t : ℝ) (k : ℤ) (hk : k ≠ roundHalfDown t) :
    1 - 2 * |t - (roundHalfDown t : ℝ)| ≤
      (t - (k : ℝ)) ^ 2 - (t - (roundHalfDown t : ℝ)) ^ 2 := by
  set a : ℤ := roundHalfDown t
  have hlo : (a : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have hhi : t + 1 / 2 < (a : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases ht : (a : ℝ) ≤ t
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hk' : (k : ℝ) ≤ (a : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have hk' : (a : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge ht))]
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hk' : (k : ℝ) ≤ (a : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have hk' : (a : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith

private lemma part5 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) :
    decodeDn hn x ∈ Dn n ∧ ∀ v ∈ Dn n, distSq x (decodeDn hn x) ≤ distSq x v := by
  unfold decodeDn
  split_ifs with heven
  · refine ⟨heven, fun v _ => ?_⟩
    unfold distSq
    refine Finset.sum_le_sum fun i _ => roundHalfDown_le (x i) (v i)
  · set hspec := Classical.choose_spec
      (Finset.exists_max_image (Finset.univ : Finset (Fin n))
        (fun i => |x i - (nearestInt x i : ℝ)|) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    set j := Classical.choose
      (Finset.exists_max_image (Finset.univ : Finset (Fin n))
        (fun i => |x i - (nearestInt x i : ℝ)|) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    have hmax : ∀ i : Fin n, |x i - (nearestInt x i : ℝ)| ≤ |x j - (nearestInt x j : ℝ)| :=
      fun i => hspec.2 i (Finset.mem_univ i)
    dsimp only
    constructor
    · change Even (∑ i : Fin n, flipCoord x j i)
      have hdiff : ∑ i : Fin n, (flipCoord x j i - nearestInt x i) =
          if x j ≥ (nearestInt x j : ℝ) then 1 else -1 := by
        rw [Finset.sum_eq_single j]
        · simp [flipCoord]
          split_ifs <;> ring
        · intro i _ hij
          simp [flipCoord, hij]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [Finset.sum_sub_distrib] at hdiff
      have hodd : Odd (∑ i : Fin n, nearestInt x i) := Int.not_even_iff_odd.mp heven
      rcases hodd with ⟨m, hm⟩
      rw [hm] at hdiff
      split_ifs at hdiff
      · exact ⟨m + 1, by omega⟩
      · exact ⟨m, by omega⟩
    · intro v hv
      have hne : v ≠ nearestInt x := by
        intro heq
        rw [heq] at hv
        exact heven hv
      have hex : ∃ k : Fin n, v k ≠ nearestInt x k := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hex with ⟨k, hk⟩
      have hflip_dist : distSq x (flipCoord x j) - distSq x (nearestInt x) =
          1 - 2 * |x j - (nearestInt x j : ℝ)| := by
        unfold distSq
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · simp only [flipCoord, ↓reduceIte]
          exact roundHalfDown_flip_diff (x j)
        · intro i _ hij
          simp [flipCoord, hij]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hv_dist : 1 - 2 * |x k - (nearestInt x k : ℝ)| ≤
          distSq x v - distSq x (nearestInt x) := by
        unfold distSq
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            0 ≤ (x i - (v i : ℝ)) ^ 2 - (x i - (nearestInt x i : ℝ)) ^ 2 := fun i _ =>
          sub_nonneg.mpr (roundHalfDown_le (x i) (v i))
        have hle_sum : (x k - (v k : ℝ)) ^ 2 - (x k - (nearestInt x k : ℝ)) ^ 2 ≤
            ∑ i : Fin n, ((x i - (v i : ℝ)) ^ 2 - (x i - (nearestInt x i : ℝ)) ^ 2) :=
          Finset.single_le_sum hterm (Finset.mem_univ k)
        exact (roundHalfDown_ne_ge (x k) (v k) hk).trans hle_sum
      have hkj : 1 - 2 * |x j - (nearestInt x j : ℝ)| ≤
          1 - 2 * |x k - (nearestInt x k : ℝ)| := by
        linarith [hmax k]
      linarith

/-! ### Part 6: Reverse coset-union reduction -/

private lemma distSq_shift {n : ℕ} (x : Fin n → ℝ) (u s : Fin n → ℤ) :
    distSq x (u + s) = distSq (fun i => x i - (s i : ℝ)) u := by
  unfold distSq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Int.cast_add]
  ring

private lemma part6 (n : ℕ) (L : AddSubgroup (Fin n → ℤ)) (R : Finset (Fin n → ℤ))
    (Φ : (Fin n → ℝ) → Fin n → ℤ) (hR : R.Nonempty)
    (hΦ : ∀ x : Fin n → ℝ, Φ x ∈ L ∧ ∀ v ∈ L, distSq x (Φ x) ≤ distSq x v)
    (x : Fin n → ℝ) :
    ∃ r ∈ R,
      (Φ (fun i => x i - (r i : ℝ)) + r) ∈ {v | ∃ s ∈ R, v - s ∈ L} ∧
      ∀ v : Fin n → ℤ, (∃ s ∈ R, v - s ∈ L) →
        distSq x (Φ (fun i => x i - (r i : ℝ)) + r) ≤ distSq x v := by
  obtain ⟨r₀, hr₀, hmin⟩ := Finset.exists_min_image R
    (fun r => distSq x (Φ (fun i => x i - (r i : ℝ)) + r)) hR
  refine ⟨r₀, hr₀, ?_, ?_⟩
  · refine ⟨r₀, hr₀, ?_⟩
    rw [add_sub_cancel_right]
    exact (hΦ _).1
  · rintro v ⟨s, hs, hvs⟩
    have h1 : distSq x (Φ (fun i => x i - (r₀ i : ℝ)) + r₀) ≤
        distSq x (Φ (fun i => x i - (s i : ℝ)) + s) := hmin s hs
    have h2 : distSq (fun i => x i - (s i : ℝ)) (Φ (fun i => x i - (s i : ℝ))) ≤
        distSq (fun i => x i - (s i : ℝ)) (v - s) := (hΦ _).2 (v - s) hvs
    have h3 : distSq (fun i => x i - (s i : ℝ)) (v - s) = distSq x v := by
      rw [← distSq_shift, sub_add_cancel]
    calc
      distSq x (Φ (fun i => x i - (r₀ i : ℝ)) + r₀)
        ≤ distSq x (Φ (fun i => x i - (s i : ℝ)) + s) := h1
      _ = distSq (fun i => x i - (s i : ℝ)) (Φ (fun i => x i - (s i : ℝ))) := distSq_shift x _ s
      _ ≤ distSq (fun i => x i - (s i : ℝ)) (v - s) := h2
      _ = distSq x v := h3

theorem main_proof : type_of% @OMA.S_mo_431236_c2.main :=
  ⟨part1, part2, part3, part4, part5, part6⟩

end OMA.P_mo_431236_c2

theorem OMA.solution : type_of% @OMA.S_mo_431236_c2.main :=
  OMA.P_mo_431236_c2.main_proof

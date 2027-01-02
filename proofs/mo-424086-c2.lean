import OMAStatements.S_mo_424086_c2

namespace OMA.P_mo_424086_c2

open OMA.S_mo_424086_c2

/-! ### Basic properties of `cyc3n` and `genSet` -/

lemma cyc3n_apply_a {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (_hac : a ≠ c) (hbc : b ≠ c) :
    cyc3n n a b c a = b := by
  simp only [cyc3n, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hab.symm hbc

lemma cyc3n_apply_b' {n : ℕ} {a b c : Fin n} (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c) :
    cyc3n n a b c b = c := by
  simp only [cyc3n, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  exact Equiv.swap_apply_left a c

lemma cyc3n_apply_c' {n : ℕ} {a b c : Fin n} (_hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cyc3n n a b c c = a := by
  simp only [cyc3n, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right]

lemma cyc3n_apply_other {n : ℕ} {a b c x : Fin n}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    cyc3n n a b c x = x := by
  simp only [cyc3n, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxc]

lemma cyc3n_sign {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) :
    Equiv.Perm.sign (cyc3n n a b c) = 1 := by
  simp [cyc3n, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hac, Equiv.Perm.sign_swap hab]

lemma cyc3n_inv {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cyc3n n a b c)⁻¹ = cyc3n n a c b := by
  apply inv_eq_of_mul_eq_one_right
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases ha : x = a
  · subst ha; rw [cyc3n_apply_a hac hab hbc.symm, cyc3n_apply_c' hab hac hbc]
  · by_cases hb : x = b
    · subst hb; rw [cyc3n_apply_c' hac hab hbc.symm, cyc3n_apply_a hab hac hbc]
    · by_cases hc : x = c
      · subst hc; rw [cyc3n_apply_b' hac hab hbc.symm, cyc3n_apply_b' hab hac hbc]
      · rw [cyc3n_apply_other ha hc hb, cyc3n_apply_other ha hb hc]

lemma cyc3n_conj {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b c : Fin n) :
    σ * cyc3n n a b c * σ⁻¹ = cyc3n n (σ a) (σ b) (σ c) := by
  refine Equiv.ext fun x => ?_
  simp only [cyc3n, Equiv.Perm.mul_apply]
  have hswap : ∀ u v y : Fin n, σ (Equiv.swap u v (σ⁻¹ y)) = Equiv.swap (σ u) (σ v) y := by
    intro u v y
    by_cases hu : y = σ u
    · subst hu
      have hinv : σ⁻¹ (σ u) = u := σ.symm_apply_apply u
      rw [hinv, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hv : y = σ v
      · subst hv
        have hinv : σ⁻¹ (σ v) = v := σ.symm_apply_apply v
        rw [hinv, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · have h1 : σ⁻¹ y ≠ u := fun h => hu (by rw [← h]; exact (σ.apply_symm_apply y).symm)
        have h2 : σ⁻¹ y ≠ v := fun h => hv (by rw [← h]; exact (σ.apply_symm_apply y).symm)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hu hv]
        exact σ.apply_symm_apply y
  calc σ (Equiv.swap a c (Equiv.swap a b (σ⁻¹ x)))
      = σ (Equiv.swap a c (σ⁻¹ (σ (Equiv.swap a b (σ⁻¹ x))))) := by
        rw [show σ⁻¹ (σ (Equiv.swap a b (σ⁻¹ x))) = Equiv.swap a b (σ⁻¹ x) from σ.symm_apply_apply _]
    _ = Equiv.swap (σ a) (σ c) (σ (Equiv.swap a b (σ⁻¹ x))) := hswap a c _
    _ = Equiv.swap (σ a) (σ c) (Equiv.swap (σ a) (σ b) x) := by rw [hswap a b x]

lemma cyc3n_mem_genSet {n : ℕ} (hn : 3 ≤ n) {a b : Fin n}
    (ha : a ≠ ⟨0, by omega⟩) (hb : b ≠ ⟨0, by omega⟩) (hab : a ≠ b) :
    cyc3n n ⟨0, by omega⟩ a b ∈ genSet n hn :=
  Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, hab⟩, rfl⟩

lemma genSet_props (n : ℕ) (hn : 3 ≤ n) :
    (∀ s ∈ genSet n hn, s ∈ alternatingGroup (Fin n)) ∧
    (1 : Equiv.Perm (Fin n)) ∉ genSet n hn ∧
    (∀ s ∈ genSet n hn, s⁻¹ ∈ genSet n hn) ∧
    (genSet n hn).card = (n - 1) * (n - 2) := by
  let z0 : Fin n := ⟨0, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, hp, rfl⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨ha, hb, _⟩
    rw [Equiv.Perm.mem_alternatingGroup]
    exact cyc3n_sign ha.symm hb.symm
  · intro h1
    rcases Finset.mem_image.mp h1 with ⟨⟨a, b⟩, hp, heq⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨ha, hb, hab⟩
    have hv := congrArg (fun p : Equiv.Perm (Fin n) => p z0) heq
    rw [cyc3n_apply_a ha.symm hb.symm hab] at hv
    exact ha hv
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, hp, rfl⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨ha, hb, hab⟩
    rw [cyc3n_inv ha.symm hb.symm hab]
    exact cyc3n_mem_genSet hn hb ha hab.symm
  · let dom : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ z0 ∧ p.2 ≠ z0 ∧ p.1 ≠ p.2)
    have hcard_img : (genSet n hn).card = dom.card := by
      apply Finset.card_image_of_injOn
      intro ⟨a, b⟩ ha ⟨c, d⟩ hc heq
      rcases (Finset.mem_filter.mp ha).2 with ⟨ha0, hb0, hab⟩
      rcases (Finset.mem_filter.mp hc).2 with ⟨hc0, hd0, hcd⟩
      have hac : a = c := by
        have hv := congrArg (fun p : Equiv.Perm (Fin n) => p z0) heq
        rwa [cyc3n_apply_a ha0.symm hb0.symm hab, cyc3n_apply_a hc0.symm hd0.symm hcd] at hv
      have hbd : b = d := by
        have hv := congrArg (fun p : Equiv.Perm (Fin n) => p a) heq
        rw [cyc3n_apply_b' ha0.symm hb0.symm hab, hac, cyc3n_apply_b' hc0.symm hd0.symm hcd] at hv
        exact hv
      exact Prod.ext hac hbd
    rw [hcard_img]
    have hdom_card' : dom.card =
        (Finset.univ.erase z0).sum (fun a => ((Finset.univ.erase z0).erase a).card) := by
      have heq : dom = (Finset.univ.erase z0).biUnion
          (fun a => ((Finset.univ.erase z0).erase a).image (fun b => (a, b))) := by
        ext ⟨a, b⟩
        simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨ha0, hb0, hab⟩; exact ⟨a, ⟨ha0, trivial⟩, b, ⟨hab.symm, hb0, trivial⟩, rfl, rfl⟩
        · rintro ⟨a', ⟨ha0, _⟩, b', ⟨hba, hb0, _⟩, rfl, rfl⟩; exact ⟨ha0, hb0, hba.symm⟩
      rw [heq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ =>
          Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    rw [hdom_card']
    have hsum : ∀ a ∈ Finset.univ.erase z0,
        ((Finset.univ.erase z0).erase a).card = n - 2 := fun a ha => by
      rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem (Finset.mem_univ z0),
          Finset.card_fin]
      omega
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
        Finset.card_fin, smul_eq_mul]

/-! ### Lifting `Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))` fixing `Fin.last n` -/

def liftPerm {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.val < n then (p ⟨i.val, h⟩).castSucc else Fin.last n
  invFun i := if h : i.val < n then (p⁻¹ ⟨i.val, h⟩).castSucc else Fin.last n
  left_inv i := by
    by_cases h : i.val < n
    · simp [h]
    · simp [h]; ext; simp; omega
  right_inv i := by
    by_cases h : i.val < n
    · simp [h]
    · simp [h]; ext; simp; omega

lemma liftPerm_castSucc {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPerm p i.castSucc = (p i).castSucc := by
  simp [liftPerm, i.isLt]

lemma liftPerm_last {n : ℕ} (p : Equiv.Perm (Fin n)) :
    liftPerm p (Fin.last n) = Fin.last n := by
  simp [liftPerm]

lemma liftPerm_one {n : ℕ} : liftPerm (1 : Equiv.Perm (Fin n)) = 1 :=
  Equiv.ext fun i => by
    by_cases h : i.val < n
    · simp [liftPerm, h]
    · simp [liftPerm, h]; ext; simp; omega

lemma liftPerm_mul {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    liftPerm (p * q) = liftPerm p * liftPerm q :=
  Equiv.ext fun i => by
    by_cases h : i.val < n
    · simp [liftPerm, h, Equiv.Perm.mul_apply]
    · simp [liftPerm, h, Equiv.Perm.mul_apply]

lemma liftPerm_swap {n : ℕ} (a b : Fin n) :
    liftPerm (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc :=
  Equiv.ext fun i => by
    by_cases h : i.val < n
    · let j : Fin n := ⟨i.val, h⟩
      have hi : i = j.castSucc := Fin.ext rfl
      rw [hi, liftPerm_castSucc]
      by_cases ha : j = a
      · subst ha; simp [Equiv.swap_apply_left]
      · by_cases hb : j = b
        · subst hb; simp [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne ha hb,
              Equiv.swap_apply_of_ne_of_ne (fun e => ha (Fin.castSucc_inj.mp e))
                (fun e => hb (Fin.castSucc_inj.mp e))]
    · have hi : i = Fin.last n := Fin.ext (by simp; omega)
      rw [hi, liftPerm_last, Equiv.swap_apply_of_ne_of_ne
        (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne']

lemma liftPerm_sign {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (liftPerm p) = Equiv.Perm.sign p := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => simp [liftPerm_one]
  | swap_mul f x y hxy ih =>
    rw [liftPerm_mul, liftPerm_swap, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap hxy,
        Equiv.Perm.sign_swap (fun e => hxy (Fin.castSucc_inj.mp e)), ih]

lemma liftPerm_cyc3n {n : ℕ} (a b c : Fin n) :
    liftPerm (cyc3n n a b c) = cyc3n (n + 1) a.castSucc b.castSucc c.castSucc := by
  simp [cyc3n, liftPerm_mul, liftPerm_swap]

lemma exists_unlift {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (hp : p (Fin.last n) = Fin.last n) :
    ∃ q : Equiv.Perm (Fin n), liftPerm q = p := by
  have hlt : ∀ i : Fin n, (p i.castSucc).val < n := fun i => by
    have hne : p i.castSucc ≠ Fin.last n := fun e =>
      (Fin.castSucc_lt_last i).ne (p.injective (e.trans hp.symm))
    have := (p i.castSucc).isLt
    have hval : (p i.castSucc).val ≠ n := fun e => hne (Fin.ext e)
    omega
  have hp_inv : p⁻¹ (Fin.last n) = Fin.last n :=
    p.injective (by rw [show p (p⁻¹ (Fin.last n)) = Fin.last n from p.apply_symm_apply _, hp])
  have hlt_inv : ∀ i : Fin n, (p⁻¹ i.castSucc).val < n := fun i => by
    have hne : p⁻¹ i.castSucc ≠ Fin.last n := fun e =>
      (Fin.castSucc_lt_last i).ne (p⁻¹.injective (e.trans hp_inv.symm))
    have := (p⁻¹ i.castSucc).isLt
    have hval : (p⁻¹ i.castSucc).val ≠ n := fun e => hne (Fin.ext e)
    omega
  let q : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(p i.castSucc).val, hlt i⟩
      invFun := fun i => ⟨(p⁻¹ i.castSucc).val, hlt_inv i⟩
      left_inv := fun i => Fin.ext <| by
        change (p⁻¹ (p i.castSucc)).val = i.val; simp
      right_inv := fun i => Fin.ext <| by
        change (p (p⁻¹ i.castSucc)).val = i.val; simp }
  refine ⟨q, Equiv.ext fun i => ?_⟩
  by_cases h : i.val < n
  · let j : Fin n := ⟨i.val, h⟩
    have hi : i = j.castSucc := Fin.ext rfl
    rw [hi, liftPerm_castSucc]
    exact Fin.ext rfl
  · have hi : i = Fin.last n := Fin.ext (by simp; omega)
    rw [hi, liftPerm_last, hp]

/-! ### Key coset-splicing identities -/

lemma ne_zero_castSucc {n : ℕ} (hn : 3 ≤ n) {a : Fin n} (ha : a ≠ ⟨0, by omega⟩) :
    (⟨0, by omega⟩ : Fin (n + 1)) ≠ a.castSucc :=
  fun e => ha (Fin.ext (congrArg Fin.val e).symm)

lemma splice_comm' {n : ℕ} (hn : 3 ≤ n) {a b : Fin n}
    (ha : a ≠ ⟨0, by omega⟩) (hb : b ≠ ⟨0, by omega⟩) (hab : a ≠ b) :
    cyc3n (n + 1) ⟨0, by omega⟩ (Fin.last n) a.castSucc *
      cyc3n (n + 1) ⟨0, by omega⟩ a.castSucc b.castSucc =
    cyc3n (n + 1) ⟨0, by omega⟩ a.castSucc b.castSucc *
      cyc3n (n + 1) ⟨0, by omega⟩ b.castSucc (Fin.last n) := by
  let z0 : Fin (n + 1) := ⟨0, by omega⟩
  have h0a : z0 ≠ a.castSucc := ne_zero_castSucc hn ha
  have h0b : z0 ≠ b.castSucc := ne_zero_castSucc hn hb
  have h0L : z0 ≠ Fin.last n := (Fin.castSucc_lt_last (⟨0, by omega⟩ : Fin n)).ne
  have haL : a.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last a).ne
  have hbL : b.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last b).ne
  have hab' : a.castSucc ≠ b.castSucc := fun e => hab (Fin.castSucc_inj.mp e)
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hx0 : x = z0
  · subst hx0
    rw [cyc3n_apply_a h0a h0b hab', cyc3n_apply_c' h0L h0a haL.symm,
        cyc3n_apply_a h0b h0L hbL, cyc3n_apply_c' h0a h0b hab']
  · by_cases hxa : x = a.castSucc
    · subst hxa
      rw [cyc3n_apply_b' h0a h0b hab', cyc3n_apply_other h0b.symm hbL hab'.symm,
          cyc3n_apply_other h0a.symm hab' haL, cyc3n_apply_b' h0a h0b hab']
    · by_cases hxb : x = b.castSucc
      · subst hxb
        rw [cyc3n_apply_c' h0a h0b hab', cyc3n_apply_a h0L h0a haL.symm,
            cyc3n_apply_b' h0b h0L hbL, cyc3n_apply_other h0L.symm haL.symm hbL.symm]
      · by_cases hxL : x = Fin.last n
        · subst hxL
          rw [cyc3n_apply_other h0L.symm haL.symm hbL.symm, cyc3n_apply_b' h0L h0a haL.symm,
              cyc3n_apply_c' h0b h0L hbL, cyc3n_apply_a h0a h0b hab']
        · rw [cyc3n_apply_other hx0 hxa hxb, cyc3n_apply_other hx0 hxL hxa,
              cyc3n_apply_other hx0 hxb hxL, cyc3n_apply_other hx0 hxa hxb]

lemma exists_alt_apply_zero {n : ℕ} (hn : 3 ≤ n) (y : Fin n) :
    ∃ h : Equiv.Perm (Fin n), h ∈ alternatingGroup (Fin n) ∧ h ⟨0, by omega⟩ = y := by
  let z0 : Fin n := ⟨0, by omega⟩
  by_cases hy : y = z0
  · exact ⟨1, Subgroup.one_mem _, hy.symm⟩
  · have hcc : ({z0, y}ᶜ : Finset (Fin n)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_compl, Finset.card_pair (Ne.symm hy), Fintype.card_fin]
      omega
    rcases hcc with ⟨z, hz⟩
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    refine ⟨cyc3n n z0 y z, ?_, cyc3n_apply_a (Ne.symm hy) (Ne.symm hz.1) (Ne.symm hz.2)⟩
    rw [Equiv.Perm.mem_alternatingGroup]
    exact cyc3n_sign (Ne.symm hy) (Ne.symm hz.1)

lemma exists_perm_fix_zero_map_pair {n : ℕ} (hn : 3 ≤ n) {a0 b0 a b : Fin n}
    (ha0 : a0 ≠ ⟨0, by omega⟩) (hb0 : b0 ≠ ⟨0, by omega⟩) (hab0 : a0 ≠ b0)
    (ha : a ≠ ⟨0, by omega⟩) (hb : b ≠ ⟨0, by omega⟩) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin n), σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ σ a0 = a ∧ σ b0 = b := by
  let z0 : Fin n := ⟨0, by omega⟩
  let σ1 : Equiv.Perm (Fin n) := Equiv.swap a0 a
  let σ2 : Equiv.Perm (Fin n) := Equiv.swap (σ1 b0) b
  have hσ1_0 : σ1 z0 = z0 := Equiv.swap_apply_of_ne_of_ne ha0.symm ha.symm
  have hσ1_a0 : σ1 a0 = a := Equiv.swap_apply_left a0 a
  have hσ1_b0_ne0 : σ1 b0 ≠ z0 := fun e => hb0 (σ1.injective (e.trans hσ1_0.symm))
  have hσ1_b0_nea : σ1 b0 ≠ a := fun e => hab0.symm (σ1.injective (e.trans hσ1_a0.symm))
  refine ⟨σ2 * σ1, ?_, ?_, ?_⟩
  · change σ2 (σ1 z0) = z0
    rw [hσ1_0]
    exact Equiv.swap_apply_of_ne_of_ne hσ1_b0_ne0.symm hb.symm
  · change σ2 (σ1 a0) = a
    rw [hσ1_a0]
    exact Equiv.swap_apply_of_ne_of_ne hσ1_b0_nea.symm hab
  · change σ2 (σ1 b0) = b
    exact Equiv.swap_apply_left (σ1 b0) b

/-! ### Base case `n = 3` and inductive step `n → n + 1` -/

lemma hasHamCycle_three : HasHamCycle 3 (by omega) := by
  let c : Equiv.Perm (Fin 3) := cyc3n 3 0 1 2
  let f : Fin (Nat.factorial 3 / 2) → Equiv.Perm (Fin 3) := fun i => c ^ i.val
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i j h
    have hf : ∀ u v : Fin (Nat.factorial 3 / 2), c ^ u.val = c ^ v.val → u = v := by decide
    exact hf i j h
  · intro i
    rw [Equiv.Perm.mem_alternatingGroup]
    have hf : ∀ u : Fin (Nat.factorial 3 / 2), Equiv.Perm.sign (c ^ u.val) = 1 := by decide
    exact hf i
  · intro g hg
    rw [Equiv.Perm.mem_alternatingGroup] at hg
    have hf : ∀ p : Equiv.Perm (Fin 3), Equiv.Perm.sign p = 1 →
        ∃ u : Fin (Nat.factorial 3 / 2), c ^ u.val = p := by decide
    exact hf g hg
  · intro i
    refine Finset.mem_image.mpr ⟨c, cyc3n_mem_genSet (by omega) (by decide) (by decide) (by decide), ?_⟩
    have hf : ∀ u : Fin (Nat.factorial 3 / 2),
        c ^ u.val * c = c ^ ((u.val + 1) % (Nat.factorial 3 / 2)) := by decide
    exact hf i

lemma nodup_of_toFinset_card_eq_length {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.toFinset.card = l.length → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have hnotmem : x ∉ xs := fun hmem => by
      have heq : (x :: xs).toFinset = xs.toFinset := by
        ext y; simp [List.mem_toFinset]; intro rfl; exact hmem
      have hle : xs.toFinset.card ≤ xs.length := xs.toFinset_card_le
      rw [heq] at h; simp at h; omega
    have hcard : (x :: xs).toFinset.card = xs.toFinset.card + 1 := by
      rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa [List.mem_toFinset])]
    simp only [List.length_cons] at h
    exact List.nodup_cons.mpr ⟨hnotmem, nodup_of_toFinset_card_eq_length xs (by omega)⟩

/-- Helper: cyclic chain property for the flattening of a list of nonempty lists. -/
lemma flatten_cyclic_step {α : Type} (R : α → α → Prop)
    (bs : List (List α)) (hne : ∀ b ∈ bs, b ≠ [])
    (hpos : 0 < bs.length)
    (hchain : ∀ (i : ℕ) (hi : i < bs.length) (j : ℕ) (hj : j + 1 < (bs[i]'hi).length),
      R ((bs[i]'hi)[j]'(by omega)) ((bs[i]'hi)[j + 1]'hj))
    (hlink : ∀ (i : ℕ) (hi : i < bs.length),
      R ((bs[i]'hi).getLast (hne _ (List.getElem_mem hi)))
        ((bs[(i + 1) % bs.length]'(Nat.mod_lt _ hpos)).head
          (hne _ (List.getElem_mem (Nat.mod_lt _ hpos))))) :
    ∀ (k : ℕ) (hk : k < bs.flatten.length),
      R (bs.flatten[k]'hk)
        (bs.flatten[(k + 1) % bs.flatten.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le k) hk))) := by
  have hlocate : ∀ (ls : List (List α)) (k : ℕ) (hk : k < ls.flatten.length),
      ∃ (i : ℕ) (hi : i < ls.length) (j : ℕ) (hj : j < (ls[i]'hi).length),
        ls.flatten[k]'hk = (ls[i]'hi)[j]'hj ∧
        k = (ls.take i).flatten.length + j := by
    intro ls
    induction ls with
    | nil => intro k hk; simp at hk
    | cons b rest ih =>
      intro k hk
      simp only [List.flatten_cons, List.length_append] at hk
      by_cases hkb : k < b.length
      · refine ⟨0, by simp, k, by simpa using hkb, ?_, by simp⟩
        simp [List.flatten_cons, List.getElem_append_left hkb]
      · have hk' : k - b.length < rest.flatten.length := by omega
        rcases ih (k - b.length) hk' with ⟨i, hi, j, hj, heq, hkeq⟩
        refine ⟨i + 1, by simp [hi], j, by simpa using hj, ?_, ?_⟩
        · simp only [List.flatten_cons]
          rw [List.getElem_append_right (by omega)]
          exact heq
        · simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
          omega
  have hget_at : ∀ (ls : List (List α)) (i : ℕ) (hi : i < ls.length) (j : ℕ)
      (hj : j < (ls[i]'hi).length),
      ∃ hk : (ls.take i).flatten.length + j < ls.flatten.length,
        ls.flatten[(ls.take i).flatten.length + j]'hk = (ls[i]'hi)[j]'hj := by
    intro ls
    induction ls with
    | nil => intro i hi; simp at hi
    | cons b rest ih =>
      intro i hi j hj
      cases i with
      | zero =>
        simp only [List.take_zero, List.flatten_nil, List.length_nil, zero_add] at hj ⊢
        have hjb : j < b.length := by simpa using hj
        refine ⟨by simp [List.flatten_cons]; omega, ?_⟩
        simp [List.flatten_cons, List.getElem_append_left hjb]
      | succ i' =>
        simp only [List.take_succ_cons, List.flatten_cons, List.length_append] at hj ⊢
        have hi' : i' < rest.length := by simpa using hi
        have hjr : j < (rest[i']'hi').length := by simpa using hj
        rcases ih i' hi' j hjr with ⟨hk', heq'⟩
        refine ⟨by omega, ?_⟩
        have hassoc : b.length + (rest.take i').flatten.length + j =
            b.length + ((rest.take i').flatten.length + j) := Nat.add_assoc _ _ _
        have hle : b.length ≤ b.length + (rest.take i').flatten.length + j := by omega
        have hlt_rest : (rest.take i').flatten.length + j < rest.flatten.length := hk'
        have hlt_app : b.length + (rest.take i').flatten.length + j < (b ++ rest.flatten).length := by
          rw [List.length_append]; omega
        calc (b ++ rest.flatten)[b.length + (rest.take i').flatten.length + j]'hlt_app
            = rest.flatten[(rest.take i').flatten.length + j]'hk' := by
              rw [List.getElem_append_right hle]; congr 1; omega
          _ = (rest[i']'hi')[j]'hjr := heq'
          _ = ((b :: rest)[i' + 1]'hi)[j]'hj := by simp
  intro k hk
  rcases hlocate bs k hk with ⟨i, hi, j, hj, hcur, hkeq⟩
  rw [hcur]
  by_cases hj1 : j + 1 < (bs[i]'hi).length
  · rcases hget_at bs i hi (j + 1) hj1 with ⟨hk1, hnext⟩
    have hlt_len : k + 1 < bs.flatten.length := by omega
    have hmod : (k + 1) % bs.flatten.length = (bs.take i).flatten.length + (j + 1) := by
      rw [Nat.mod_eq_of_lt hlt_len]; omega
    have heq_next : bs.flatten[(k + 1) % bs.flatten.length]'(Nat.mod_lt _ (by omega)) =
        (bs[i]'hi)[j + 1]'hj1 := by
      rw [← hnext]; congr 1
    rw [heq_next]
    exact hchain i hi j hj1
  · have hj_last : j = (bs[i]'hi).length - 1 := by omega
    have hlast_eq : (bs[i]'hi)[j]'hj = (bs[i]'hi).getLast (hne _ (List.getElem_mem hi)) := by
      rw [List.getLast_eq_getElem]; congr 1
    rw [hlast_eq]
    have htake_succ : (bs.take (i + 1)).flatten.length = (bs.take i).flatten.length + (bs[i]'hi).length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
          List.flatten_append, List.length_append, List.flatten_singleton]
    have hhead_eq :
        bs.flatten[(k + 1) % bs.flatten.length]'(Nat.mod_lt _ (by omega)) =
        (bs[(i + 1) % bs.length]'(Nat.mod_lt _ hpos)).head
          (hne _ (List.getElem_mem (Nat.mod_lt _ hpos))) := by
      by_cases hi1 : i + 1 < bs.length
      · have hmod_i : (i + 1) % bs.length = i + 1 := Nat.mod_eq_of_lt hi1
        have hpos_j0 : 0 < (bs[i + 1]'hi1).length := List.length_pos_of_ne_nil (hne _ (List.getElem_mem hi1))
        rcases hget_at bs (i + 1) hi1 0 hpos_j0 with ⟨hk1, hnext⟩
        have hidx : k + 1 = (bs.take (i + 1)).flatten.length + 0 := by omega
        have hlt_len : k + 1 < bs.flatten.length := by omega
        have hmod_k : (k + 1) % bs.flatten.length = (bs.take (i + 1)).flatten.length + 0 := by
          rw [Nat.mod_eq_of_lt hlt_len, hidx]
        have h1 : bs.flatten[(k + 1) % bs.flatten.length]'(Nat.mod_lt _ (by omega)) =
            (bs[i + 1]'hi1)[0]'hpos_j0 := by
          rw [← hnext]; congr 1
        rw [h1, List.head_eq_getElem]
        simp only [hmod_i]
      · have hi_last : i + 1 = bs.length := by omega
        have htake_all : (bs.take (i + 1)).flatten.length = bs.flatten.length := by
          rw [hi_last, List.take_length]
        have hmod_k : (k + 1) % bs.flatten.length = 0 := by
          have : k + 1 = bs.flatten.length := by omega
          rw [this, Nat.mod_self]
        have hmod_i : (i + 1) % bs.length = 0 := by rw [hi_last, Nat.mod_self]
        have hpos0 : 0 < (bs[0]'hpos).length := List.length_pos_of_ne_nil (hne _ (List.getElem_mem hpos))
        rcases hget_at bs 0 hpos 0 hpos0 with ⟨hk0, hnext⟩
        have h1 : bs.flatten[(k + 1) % bs.flatten.length]'(Nat.mod_lt _ (by omega)) =
            (bs[0]'hpos)[0]'hpos0 := by
          rw [← hnext]; congr 1
        rw [h1, List.head_eq_getElem]
        simp only [hmod_i]
    rw [hhead_eq]
    exact hlink i hi

lemma hasHamCycle_succ {n : ℕ} (hn : 3 ≤ n) (ih : HasHamCycle n hn) :
    HasHamCycle (n + 1) (by omega) := by
  let L := n.factorial / 2
  have hfact_ge6 : 6 ≤ n.factorial := by
    calc 6 = Nat.factorial 3 := by decide
      _ ≤ Nat.factorial n := Nat.factorial_le hn
  have hLpos : 0 < L := by omega
  have h2dvd : 2 ∣ n.factorial := Nat.dvd_factorial (by decide) (by omega)
  have hL_eq : (n + 1) * L = (n + 1).factorial / 2 := by
    rw [Nat.factorial_succ]
    have hmul : 2 * L = n.factorial := Nat.mul_div_cancel' h2dvd
    have : (n + 1) * n.factorial = 2 * ((n + 1) * L) := by
      rw [← hmul]; ring
    rw [this, Nat.mul_div_right _ (by decide)]
  rcases ih with ⟨f, hf_inj, hf_mem, hf_surj, hf_step⟩
  let nextIdx (i : Fin L) : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩
  have hstep_ab : ∀ i : Fin L, ∃ a b : Fin n,
      a ≠ ⟨0, by omega⟩ ∧ b ≠ ⟨0, by omega⟩ ∧ a ≠ b ∧
      f (nextIdx i) = f i * cyc3n n ⟨0, by omega⟩ a b := fun i => by
    rcases Finset.mem_image.mp (hf_step i) with ⟨s, hs, hfs⟩
    rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, hp, rfl⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨ha, hb, hab⟩
    exact ⟨a, b, ha, hb, hab, hfs.symm⟩
  choose a b ha hb hab hfeq using hstep_ab
  have hchoose_y : ∀ y : Fin n, ∃ i : Fin L, f (nextIdx i) ⟨0, by omega⟩ = y := fun y => by
    rcases exists_alt_apply_zero hn y with ⟨h, hh_mem, hh0⟩
    rcases hf_surj h hh_mem with ⟨k, hfk⟩
    let i : Fin L := ⟨(k.val + L - 1) % L, Nat.mod_lt _ hLpos⟩
    have hnext_i : nextIdx i = k := by
      apply Fin.ext
      change ((k.val + L - 1) % L + 1) % L = k.val
      have := k.isLt
      by_cases hk0 : k.val = 0
      · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
            show L - 1 + 1 = L by omega, Nat.mod_self]
      · rw [show k.val + L - 1 = (k.val - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : k.val - 1 < L),
            show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt this]
    refine ⟨i, ?_⟩
    rw [hnext_i, hfk, hh0]
  choose chosenIdx hchosen using hchoose_y
  have hchosen_inj : Function.Injective chosenIdx := fun y₁ y₂ h => by
    have := congrArg (fun i => f (nextIdx i) ⟨0, by omega⟩) h
    rwa [hchosen y₁, hchosen y₂] at this
  have hf_chosen_a : ∀ y : Fin n, f (chosenIdx y) (a (chosenIdx y)) = y := fun y => by
    have := congrArg (fun p : Equiv.Perm (Fin n) => p ⟨0, by omega⟩) (hfeq (chosenIdx y))
    rw [hchosen y, Equiv.Perm.mul_apply, cyc3n_apply_a (ha _).symm (hb _).symm (hab _)] at this
    exact this.symm
  have hσ_exists : ∀ i : Fin L, ∃ σ : Equiv.Perm (Fin n),
      σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      σ (a ⟨0, hLpos⟩) = a i ∧
      σ (b ⟨0, hLpos⟩) = b i := fun i =>
    exists_perm_fix_zero_map_pair hn (ha _) (hb _) (hab _) (ha i) (hb i) (hab i)
  choose σ hσ0 hσa hσb using hσ_exists
  let w (i k : Fin L) : Equiv.Perm (Fin n) := σ i * (f ⟨0, hLpos⟩)⁻¹ * f k * (σ i)⁻¹
  have hw0 : ∀ i : Fin L, w i ⟨0, hLpos⟩ = 1 := fun i => by
    simp [w, mul_assoc]
  have hw1 : ∀ i : Fin L, w i (nextIdx ⟨0, hLpos⟩) = cyc3n n ⟨0, by omega⟩ (a i) (b i) := fun i => by
    simp only [w, hfeq ⟨0, hLpos⟩]
    calc σ i * (f ⟨0, hLpos⟩)⁻¹ * (f ⟨0, hLpos⟩ * cyc3n n ⟨0, by omega⟩ (a ⟨0, hLpos⟩) (b ⟨0, hLpos⟩)) * (σ i)⁻¹
        = σ i * cyc3n n ⟨0, by omega⟩ (a ⟨0, hLpos⟩) (b ⟨0, hLpos⟩) * (σ i)⁻¹ := by
          simp [mul_assoc]
      _ = cyc3n n (σ i ⟨0, by omega⟩) (σ i (a ⟨0, hLpos⟩)) (σ i (b ⟨0, hLpos⟩)) :=
          cyc3n_conj (σ i) _ _ _
      _ = cyc3n n ⟨0, by omega⟩ (a i) (b i) := by rw [hσ0, hσa, hσb]
  have hw_step : ∀ (i k : Fin L),
      w i k = w i (nextIdx k) * cyc3n n ⟨0, by omega⟩ (σ i (b k)) (σ i (a k)) := fun i k => by
    have hinv : f k = f (nextIdx k) * cyc3n n ⟨0, by omega⟩ (b k) (a k) := by
      rw [hfeq k, mul_assoc, ← cyc3n_inv (ha k).symm (hb k).symm (hab k), mul_inv_cancel, mul_one]
    have hconj := cyc3n_conj (σ i) ⟨0, by omega⟩ (b k) (a k)
    rw [hσ0 i] at hconj
    rw [← hconj]
    simp only [w, hinv, mul_assoc]
    simp
  have hw_mem : ∀ (i k : Fin L), w i k ∈ alternatingGroup (Fin n) := fun i k => by
    rw [Equiv.Perm.mem_alternatingGroup]
    have h0 : Equiv.Perm.sign (f ⟨0, hLpos⟩) = 1 := Equiv.Perm.mem_alternatingGroup.mp (hf_mem _)
    have hk : Equiv.Perm.sign (f k) = 1 := Equiv.Perm.mem_alternatingGroup.mp (hf_mem k)
    simp [w, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, h0, hk, Int.units_mul_self]
  have hw_surj : ∀ (i : Fin L) (q : Equiv.Perm (Fin n)), q ∈ alternatingGroup (Fin n) →
      ∃ k : Fin L, w i k = q := fun i q hq => by
    let target := f ⟨0, hLpos⟩ * (σ i)⁻¹ * q * σ i
    have ht_mem : target ∈ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      have h0 : Equiv.Perm.sign (f ⟨0, hLpos⟩) = 1 := Equiv.Perm.mem_alternatingGroup.mp (hf_mem _)
      have hqs : Equiv.Perm.sign q = 1 := Equiv.Perm.mem_alternatingGroup.mp hq
      simp [target, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, h0, hqs, Int.units_mul_self]
    rcases hf_surj target ht_mem with ⟨k, hfk⟩
    refine ⟨k, ?_⟩
    simp [w, hfk, target, mul_assoc]
  let u1 (i : Fin L) : Equiv.Perm (Fin (n + 1)) :=
    liftPerm (f i) * cyc3n (n + 1) ⟨0, by omega⟩ (Fin.last n) (a i).castSucc
  have hu1_last : ∀ i : Fin L, u1 i (Fin.last n) = (f i (a i)).castSucc := fun i => by
    have h0a : (⟨0, by omega⟩ : Fin (n + 1)) ≠ (a i).castSucc := ne_zero_castSucc hn (ha i)
    have h0L : (⟨0, by omega⟩ : Fin (n + 1)) ≠ Fin.last n :=
      (Fin.castSucc_lt_last (⟨0, by omega⟩ : Fin n)).ne
    have haL : (a i).castSucc ≠ Fin.last n := (Fin.castSucc_lt_last (a i)).ne
    simp only [u1, Equiv.Perm.mul_apply, cyc3n_apply_b' h0L h0a haL.symm, liftPerm_castSucc]
  have hu1_mem : ∀ i : Fin L, u1 i ∈ alternatingGroup (Fin (n + 1)) := fun i => by
    rw [Equiv.Perm.mem_alternatingGroup]
    have h0L : (⟨0, by omega⟩ : Fin (n + 1)) ≠ Fin.last n :=
      (Fin.castSucc_lt_last (⟨0, by omega⟩ : Fin n)).ne
    have h0a : (⟨0, by omega⟩ : Fin (n + 1)) ≠ (a i).castSucc := ne_zero_castSucc hn (ha i)
    have hfs : Equiv.Perm.sign (f i) = 1 := Equiv.Perm.mem_alternatingGroup.mp (hf_mem i)
    rw [show u1 i = liftPerm (f i) * cyc3n (n + 1) ⟨0, by omega⟩ (Fin.last n) (a i).castSucc from rfl,
        Equiv.Perm.sign_mul, liftPerm_sign, hfs, cyc3n_sign h0L h0a, mul_one]
  let revIdx (t : Fin L) : Fin L := ⟨(L - t.val) % L, Nat.mod_lt _ hLpos⟩
  let isChosen (i : Fin L) : Prop := ∃ y : Fin n, chosenIdx y = i
  have : DecidablePred isChosen := Classical.decPred _
  let block (i : Fin L) : List (Equiv.Perm (Fin (n + 1))) :=
    if isChosen i then
      liftPerm (f i) :: List.ofFn (fun t : Fin L => u1 i * liftPerm (w i (revIdx t)))
    else
      [liftPerm (f i)]
  let bs : List (List (Equiv.Perm (Fin (n + 1)))) := List.ofFn block
  let allVerts : List (Equiv.Perm (Fin (n + 1))) := bs.flatten
  let R (p q : Equiv.Perm (Fin (n + 1))) : Prop :=
    q ∈ (genSet (n + 1) (by omega)).image (fun s => p * s)
  have hne : ∀ bl ∈ bs, bl ≠ [] := fun bl hbl => by
    rcases List.mem_ofFn.mp hbl with ⟨i, rfl⟩
    dsimp only [block]; split_ifs <;> simp
  have hbs_len : bs.length = L := List.length_ofFn
  have hpos_bs : 0 < bs.length := by omega
  have hhead : ∀ i : Fin L, (block i).head (by dsimp only [block]; split_ifs <;> simp) = liftPerm (f i) := by
    intro i; dsimp only [block]; split_ifs <;> rfl
  have hlast_nc : ∀ (i : Fin L) (hc : ¬ isChosen i),
      (block i).getLast (by dsimp only [block]; split_ifs <;> simp) = liftPerm (f i) := by
    intro i hc; simp [block, hc]
  have hlast_c : ∀ (i : Fin L) (hc : isChosen i),
      (block i).getLast (by dsimp only [block]; split_ifs <;> simp) =
        u1 i * liftPerm (cyc3n n ⟨0, by omega⟩ (a i) (b i)) := by
    intro i hc
    simp only [block, if_pos hc]
    have htail_ne : List.ofFn (fun t : Fin L => u1 i * liftPerm (w i (revIdx t))) ≠ [] := by
      simp [List.ofFn_eq_nil_iff]; omega
    rw [List.getLast_cons htail_ne, List.getLast_eq_getElem, List.getElem_ofFn]
    have hrev : revIdx ⟨(List.ofFn (fun t : Fin L => u1 i * liftPerm (w i (revIdx t)))).length - 1,
        by simp [List.length_ofFn]; omega⟩ = nextIdx ⟨0, hLpos⟩ := by
      apply Fin.ext
      change (L - ((List.ofFn (fun t : Fin L => u1 i * liftPerm (w i (revIdx t)))).length - 1)) % L =
        (0 + 1) % L
      rw [List.length_ofFn]
      have : L - (L - 1) = 1 := by omega
      rw [this]
    rw [hrev, hw1 i]
  have hchain : ∀ (i : ℕ) (hi : i < bs.length) (j : ℕ) (hj : j + 1 < (bs[i]'hi).length),
      R ((bs[i]'hi)[j]'(by omega)) ((bs[i]'hi)[j + 1]'hj) := by
    intro iv hiv j hj
    have hi : iv < L := by rwa [hbs_len] at hiv
    let idx : Fin L := ⟨iv, hi⟩
    have hbs_eq : bs[iv]'hiv = block idx := by simp [bs, idx]
    simp only [hbs_eq] at hj ⊢
    by_cases hc : isChosen idx
    · simp only [block, if_pos hc] at hj ⊢
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_ofFn]
        have hrev0 : revIdx ⟨0, by omega⟩ = ⟨0, hLpos⟩ := by
          apply Fin.ext; simp [revIdx]
        rw [hrev0, hw0 idx, liftPerm_one, mul_one]
        exact Finset.mem_image.mpr ⟨cyc3n (n + 1) ⟨0, by omega⟩ (Fin.last n) (a idx).castSucc,
          cyc3n_mem_genSet (by omega) (Fin.castSucc_lt_last (⟨0, by omega⟩ : Fin n)).ne'
            (ne_zero_castSucc hn (ha idx)).symm (Fin.castSucc_lt_last _).ne', rfl⟩
      | succ j' =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn]
        have hj'1 : j' + 1 < L := by
          have : (liftPerm (f idx) :: List.ofFn (fun t : Fin L => u1 idx * liftPerm (w idx (revIdx t)))).length = L + 1 := by
            simp [List.length_ofFn]
          omega
        let t1 : Fin L := ⟨j', by omega⟩
        let t2 : Fin L := ⟨j' + 1, hj'1⟩
        have hnext_rev : nextIdx (revIdx t2) = revIdx t1 := by
          apply Fin.ext
          change ((L - (j' + 1)) % L + 1) % L = (L - j') % L
          by_cases hj0 : j' = 0
          · subst hj0
            rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : L - 1 < L),
                show L - 1 + 1 = L by omega, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega : L - (j' + 1) < L),
                show L - (j' + 1) + 1 = L - j' by omega,
                Nat.mod_eq_of_lt (by omega : L - j' < L)]
        have hw_rel := hw_step idx (revIdx t2)
        rw [hnext_rev] at hw_rel
        have hσb_ne0 : σ idx (b (revIdx t2)) ≠ ⟨0, by omega⟩ := fun e =>
          hb (revIdx t2) ((σ idx).injective (e.trans (hσ0 idx).symm))
        have hσa_ne0 : σ idx (a (revIdx t2)) ≠ ⟨0, by omega⟩ := fun e =>
          ha (revIdx t2) ((σ idx).injective (e.trans (hσ0 idx).symm))
        have hσba_ne : σ idx (b (revIdx t2)) ≠ σ idx (a (revIdx t2)) := fun e =>
          (hab (revIdx t2)).symm ((σ idx).injective e)
        refine Finset.mem_image.mpr
          ⟨cyc3n (n + 1) ⟨0, by omega⟩ (σ idx (b (revIdx t2))).castSucc (σ idx (a (revIdx t2))).castSucc,
           cyc3n_mem_genSet (by omega)
             (ne_zero_castSucc hn hσb_ne0).symm
             (ne_zero_castSucc hn hσa_ne0).symm
             (fun e => hσba_ne (Fin.castSucc_inj.mp e)), ?_⟩
        change u1 idx * liftPerm (w idx (revIdx t1)) *
            cyc3n (n + 1) ⟨0, by omega⟩ ((σ idx) (b (revIdx t2))).castSucc ((σ idx) (a (revIdx t2))).castSucc =
          u1 idx * liftPerm (w idx (revIdx t2))
        have hz_eq : (⟨0, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc := rfl
        rw [hw_rel, hz_eq, ← liftPerm_cyc3n, mul_assoc, ← liftPerm_mul]
    · simp only [block, if_neg hc, List.length_singleton] at hj
      omega
  have hlink : ∀ (i : ℕ) (hi : i < bs.length),
      R ((bs[i]'hi).getLast (hne _ (List.getElem_mem hi)))
        ((bs[(i + 1) % bs.length]'(Nat.mod_lt _ hpos_bs)).head
          (hne _ (List.getElem_mem (Nat.mod_lt _ hpos_bs)))) := by
    intro iv hiv
    have hi : iv < L := by rwa [hbs_len] at hiv
    let idx : Fin L := ⟨iv, hi⟩
    have hbs_eq : bs[iv]'hiv = block idx := by simp [bs, idx]
    have hbs_next : bs[(iv + 1) % bs.length]'(Nat.mod_lt _ hpos_bs) = block (nextIdx idx) := by
      simp [bs, nextIdx, hbs_len, idx]
    have hhead_next :
        (bs[(iv + 1) % bs.length]'(Nat.mod_lt _ hpos_bs)).head
          (hne _ (List.getElem_mem (Nat.mod_lt _ hpos_bs))) =
        liftPerm (f (nextIdx idx)) := by
      have h1 : (bs[(iv + 1) % bs.length]'(Nat.mod_lt _ hpos_bs)).head
          (hne _ (List.getElem_mem (Nat.mod_lt _ hpos_bs))) =
          (block (nextIdx idx)).head (by dsimp only [block]; split_ifs <;> simp) := by
        simp [hbs_next]
      rw [h1]; exact hhead (nextIdx idx)
    rw [hhead_next]
    by_cases hc : isChosen idx
    · have hlast_eq :
          (bs[iv]'hiv).getLast (hne _ (List.getElem_mem hiv)) =
          u1 idx * liftPerm (cyc3n n ⟨0, by omega⟩ (a idx) (b idx)) := by
        have h1 : (bs[iv]'hiv).getLast (hne _ (List.getElem_mem hiv)) =
            (block idx).getLast (by dsimp only [block]; split_ifs <;> simp) := by
          simp [hbs_eq]
        rw [h1]; exact hlast_c idx hc
      rw [hlast_eq]
      refine Finset.mem_image.mpr
        ⟨cyc3n (n + 1) ⟨0, by omega⟩ (Fin.last n) (b idx).castSucc,
         cyc3n_mem_genSet (by omega)
           (Fin.castSucc_lt_last (⟨0, by omega⟩ : Fin n)).ne'
           (ne_zero_castSucc hn (hb idx)).symm
           (Fin.castSucc_lt_last _).ne', ?_⟩
      have hcomm := splice_comm' hn (ha idx) (hb idx) (hab idx)
      have h0b : (⟨0, by omega⟩ : Fin (n + 1)) ≠ (b idx).castSucc := ne_zero_castSucc hn (hb idx)
      have h0L : (⟨0, by omega⟩ : Fin (n + 1)) ≠ Fin.last n :=
        (Fin.castSucc_lt_last (⟨0, by omega⟩ : Fin n)).ne
      have hbL : (b idx).castSucc ≠ Fin.last n := (Fin.castSucc_lt_last (b idx)).ne
      calc u1 idx * liftPerm (cyc3n n ⟨0, by omega⟩ (a idx) (b idx)) *
            cyc3n (n + 1) ⟨0, by omega⟩ (Fin.last n) (b idx).castSucc
          = liftPerm (f idx) *
              (cyc3n (n + 1) ⟨0, by omega⟩ (Fin.last n) (a idx).castSucc *
                cyc3n (n + 1) ⟨0, by omega⟩ (a idx).castSucc (b idx).castSucc) *
              cyc3n (n + 1) ⟨0, by omega⟩ (Fin.last n) (b idx).castSucc := by
            simp [u1, liftPerm_cyc3n, mul_assoc]
        _ = liftPerm (f idx) *
              (cyc3n (n + 1) ⟨0, by omega⟩ (a idx).castSucc (b idx).castSucc *
                cyc3n (n + 1) ⟨0, by omega⟩ (b idx).castSucc (Fin.last n)) *
              cyc3n (n + 1) ⟨0, by omega⟩ (Fin.last n) (b idx).castSucc := by rw [hcomm]
        _ = liftPerm (f idx) * cyc3n (n + 1) ⟨0, by omega⟩ (a idx).castSucc (b idx).castSucc *
              (cyc3n (n + 1) ⟨0, by omega⟩ (b idx).castSucc (Fin.last n) *
                (cyc3n (n + 1) ⟨0, by omega⟩ (b idx).castSucc (Fin.last n))⁻¹) := by
            rw [cyc3n_inv h0b h0L hbL]; simp [mul_assoc]
        _ = liftPerm (f (nextIdx idx)) := by
            have hz_eq : (⟨0, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc := rfl
            rw [mul_inv_cancel, mul_one, hz_eq, ← liftPerm_cyc3n, ← liftPerm_mul, ← hfeq idx]
    · have hlast_eq :
          (bs[iv]'hiv).getLast (hne _ (List.getElem_mem hiv)) = liftPerm (f idx) := by
        have h1 : (bs[iv]'hiv).getLast (hne _ (List.getElem_mem hiv)) =
            (block idx).getLast (by dsimp only [block]; split_ifs <;> simp) := by
          simp [hbs_eq]
        rw [h1]; exact hlast_nc idx hc
      rw [hlast_eq, hfeq idx, liftPerm_mul, liftPerm_cyc3n]
      exact Finset.mem_image.mpr
        ⟨cyc3n (n + 1) ⟨0, by omega⟩ (a idx).castSucc (b idx).castSucc,
         cyc3n_mem_genSet (by omega)
           (ne_zero_castSucc hn (ha idx)).symm
           (ne_zero_castSucc hn (hb idx)).symm
           (fun e => hab idx (Fin.castSucc_inj.mp e)), rfl⟩
  have hall_len : allVerts.length = (n + 1).factorial / 2 := by
    rw [← hL_eq]
    have hsum_len : allVerts.length = ∑ i : Fin L, (block i).length := by
      simp only [allVerts, bs, List.length_flatten, Fin.sum_univ_def, List.ofFn_eq_map,
        List.map_map, Function.comp_def]
    have hbl_len : ∀ i : Fin L, (block i).length = 1 + if isChosen i then L else 0 := by
      intro i; dsimp only [block]; split_ifs <;> simp [List.length_ofFn] <;> omega
    rw [hsum_len, Finset.sum_congr rfl (fun i _ => hbl_len i), Finset.sum_add_distrib]
    have h1 : (∑ _i : Fin L, 1) = L := by simp
    have h2 : (∑ i : Fin L, if isChosen i then L else 0) = n * L := by
      have hfilt : (Finset.univ.filter isChosen) = Finset.univ.image chosenIdx := by
        ext i; simp [isChosen]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const,
          Finset.card_image_of_injective _ hchosen_inj, Finset.card_fin, smul_eq_mul]
    rw [h1, h2]; ring
  have hall_mem : ∀ p ∈ allVerts, p ∈ alternatingGroup (Fin (n + 1)) := by
    intro p hp
    rcases List.mem_flatten.mp hp with ⟨bl, hbl, hpbl⟩
    rcases List.mem_ofFn.mp hbl with ⟨i, rfl⟩
    dsimp only [block] at hpbl
    split_ifs at hpbl
    · rcases List.mem_cons.mp hpbl with rfl | htail
      · rw [Equiv.Perm.mem_alternatingGroup, liftPerm_sign]
        exact Equiv.Perm.mem_alternatingGroup.mp (hf_mem i)
      · rcases List.mem_ofFn.mp htail with ⟨t, rfl⟩
        exact Subgroup.mul_mem _ (hu1_mem i) (by
          rw [Equiv.Perm.mem_alternatingGroup, liftPerm_sign]
          exact Equiv.Perm.mem_alternatingGroup.mp (hw_mem i (revIdx t)))
    · simp only [List.mem_singleton] at hpbl
      subst hpbl
      rw [Equiv.Perm.mem_alternatingGroup, liftPerm_sign]
      exact Equiv.Perm.mem_alternatingGroup.mp (hf_mem i)
  have hall_surj : ∀ p : Equiv.Perm (Fin (n + 1)), p ∈ alternatingGroup (Fin (n + 1)) →
      p ∈ allVerts := by
    intro p hp
    by_cases hlast : p (Fin.last n) = Fin.last n
    · rcases exists_unlift p hlast with ⟨q, hqp⟩
      have hq_mem : q ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup, ← liftPerm_sign, hqp]
        exact Equiv.Perm.mem_alternatingGroup.mp hp
      rcases hf_surj q hq_mem with ⟨i, hfi⟩
      refine List.mem_flatten.mpr ⟨block i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
      rw [← hqp, ← hfi]
      dsimp only [block]; split_ifs <;> simp
    · have hlt : (p (Fin.last n)).val < n := by
        have := (p (Fin.last n)).isLt
        have hne : (p (Fin.last n)).val ≠ n := fun e => hlast (Fin.ext e)
        omega
      let y : Fin n := ⟨(p (Fin.last n)).val, hlt⟩
      let i : Fin L := chosenIdx y
      have hfix_last : ((u1 i)⁻¹ * p) (Fin.last n) = Fin.last n := by
        simp only [Equiv.Perm.mul_apply]
        have hu : u1 i (Fin.last n) = p (Fin.last n) := by
          rw [hu1_last i, hf_chosen_a y]; exact Fin.ext rfl
        rw [← hu]
        exact (u1 i).symm_apply_apply (Fin.last n)
      rcases exists_unlift ((u1 i)⁻¹ * p) hfix_last with ⟨q, hqp⟩
      have hq_mem : q ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup, ← liftPerm_sign, hqp]
        exact Equiv.Perm.mem_alternatingGroup.mp
          (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hu1_mem i)) hp)
      rcases hw_surj i q hq_mem with ⟨k, hwk⟩
      let t : Fin L := ⟨(L - k.val) % L, Nat.mod_lt _ hLpos⟩
      have hrev_t : revIdx t = k := by
        apply Fin.ext
        change (L - (L - k.val) % L) % L = k.val
        by_cases hk0 : k.val = 0
        · rw [hk0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega : L - k.val < L),
              show L - (L - k.val) = k.val by omega, Nat.mod_eq_of_lt k.isLt]
      have hpeq : p = u1 i * liftPerm (w i (revIdx t)) := by
        rw [hrev_t, hwk, hqp, mul_inv_cancel_left]
      have hc : isChosen i := ⟨y, rfl⟩
      refine List.mem_flatten.mpr ⟨block i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
      simp only [block, if_pos hc, hpeq]
      exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨t, rfl⟩)
  have : DecidablePred (fun p : Equiv.Perm (Fin (n + 1)) => p ∈ alternatingGroup (Fin (n + 1))) :=
    Classical.decPred _
  have : Nontrivial (Fin (n + 1)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hA_card : (Finset.univ.filter (fun p : Equiv.Perm (Fin (n + 1)) =>
      p ∈ alternatingGroup (Fin (n + 1)))).card = (n + 1).factorial / 2 := by
    have h1 : (Finset.univ.filter (fun p : Equiv.Perm (Fin (n + 1)) =>
        p ∈ alternatingGroup (Fin (n + 1)))).card = Fintype.card (alternatingGroup (Fin (n + 1))) := by
      rw [Fintype.card_subtype]
    rw [h1, card_alternatingGroup (α := Fin (n + 1)), Fintype.card_fin]
  have hsub : Finset.univ.filter (fun p : Equiv.Perm (Fin (n + 1)) =>
      p ∈ alternatingGroup (Fin (n + 1))) ⊆ allVerts.toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (hall_surj p (Finset.mem_filter.mp hp).2)
  have htoFin_eq : allVerts.toFinset.card = allVerts.length := by
    have hle1 : (n + 1).factorial / 2 ≤ allVerts.toFinset.card := by
      rw [← hA_card]; exact Finset.card_le_card hsub
    have hle2 : allVerts.toFinset.card ≤ allVerts.length := allVerts.toFinset_card_le
    omega
  have hnodup : allVerts.Nodup := nodup_of_toFinset_card_eq_length allVerts htoFin_eq
  let f' : Fin ((n + 1).factorial / 2) → Equiv.Perm (Fin (n + 1)) :=
    fun k => allVerts[k.val]'(by omega)
  refine ⟨f', ?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ h
    exact Fin.ext (List.Nodup.getElem_inj_iff hnodup |>.mp h)
  · intro k
    exact hall_mem _ (List.getElem_mem (by omega))
  · intro g hg
    rcases List.mem_iff_getElem.mp (hall_surj g hg) with ⟨k, hk, hkg⟩
    exact ⟨⟨k, by omega⟩, hkg⟩
  · intro k
    have hk_lt : k.val < allVerts.length := by rw [hall_len]; exact k.isLt
    have hstep_all := flatten_cyclic_step R bs hne hpos_bs hchain hlink k.val hk_lt
    dsimp only [R, f'] at hstep_all ⊢
    convert hstep_all using 2
    rw [hall_len]

lemma hasHamCycle_all (n : ℕ) (hn : 3 ≤ n) : HasHamCycle n hn := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 3 ≤ m
    · exact hasHamCycle_succ hm (ih hm)
    · have : m = 2 := by omega
      subst this
      exact hasHamCycle_three

/-! ### Fast 4-tuple verification for explicit `n = 4` cycles -/

abbrev T4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

def p4 (p : Equiv.Perm (Fin 4)) : T4 := (p 0, p 1, p 2, p 3)

lemma p4_inj : Function.Injective p4 := fun p q h =>
  Equiv.ext fun i => by
    simp only [p4, Prod.mk.injEq] at h
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

def p4App (t : T4) : Fin 4 → Fin 4
  | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2

def p4Mul (t u : T4) : T4 :=
  (p4App t u.1, p4App t u.2.1, p4App t u.2.2.1, p4App t u.2.2.2)

lemma p4_mul (p q : Equiv.Perm (Fin 4)) : p4 (p * q) = p4Mul (p4 p) (p4 q) := by
  have happ : ∀ x : Fin 4, p4App (p4 p) x = p x := fun x => by
    fin_cases x <;> rfl
  simp only [p4, p4Mul, Equiv.Perm.mul_apply]
  exact Prod.ext (happ _).symm (Prod.ext (happ _).symm (Prod.ext (happ _).symm (happ _).symm))

def p4Cyc (a b : Fin 4) : T4 := p4 (cyc3 0 a b)

def parentTup : List T4 :=
  [(0, 1, 2, 3), (1, 2, 0, 3), (2, 0, 1, 3), (0, 3, 1, 2),
   (3, 2, 1, 0), (1, 3, 2, 0), (2, 1, 3, 0), (0, 2, 3, 1),
   (1, 0, 3, 2), (3, 1, 0, 2), (2, 3, 0, 1), (3, 0, 2, 1),
   (0, 1, 2, 3)]

def dpTup : Fin 3 → List T4
  | 0 => [(0, 1, 2, 3), (2, 1, 3, 0), (3, 2, 1, 0), (0, 2, 3, 1),
          (1, 0, 3, 2), (0, 3, 1, 2), (3, 1, 0, 2), (1, 2, 0, 3),
          (2, 3, 0, 1), (1, 3, 2, 0), (3, 0, 2, 1), (2, 0, 1, 3),
          (0, 1, 2, 3)]
  | 1 => [(0, 1, 2, 3), (3, 1, 0, 2), (2, 1, 3, 0), (0, 2, 3, 1),
          (2, 3, 0, 1), (3, 0, 2, 1), (1, 0, 3, 2), (2, 0, 1, 3),
          (0, 3, 1, 2), (1, 3, 2, 0), (3, 2, 1, 0), (1, 2, 0, 3),
          (0, 1, 2, 3)]
  | 2 => [(0, 1, 2, 3), (3, 0, 2, 1), (0, 2, 3, 1), (1, 2, 0, 3),
          (2, 0, 1, 3), (3, 2, 1, 0), (0, 3, 1, 2), (2, 3, 0, 1),
          (3, 1, 0, 2), (1, 0, 3, 2), (2, 1, 3, 0), (1, 3, 2, 0),
          (0, 1, 2, 3)]

def a4Tups : List T4 :=
  [(0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2), (1, 0, 3, 2),
   (1, 2, 0, 3), (1, 3, 2, 0), (2, 0, 1, 3), (2, 1, 3, 0),
   (2, 3, 0, 1), (3, 0, 2, 1), (3, 1, 0, 2), (3, 2, 1, 0)]

lemma list_prod_take_succ {α : Type} [Monoid α] (l : List α) (k : ℕ) (hk : k < l.length) :
    (l.take (k + 1)).prod = (l.take k).prod * l[k]'hk := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
      List.prod_append, List.prod_singleton]

lemma p4_eval_of_steps (ps : List (Fin 4 × Fin 4)) (ts : List T4)
    (hlen_p : ps.length = 12) (hlen_t : ts.length = 13)
    (h0 : ts[0]'(by omega) = (0, 1, 2, 3))
    (hstep : ∀ k : Fin 12,
      p4Mul (ts[k.val]'(by omega)) (p4Cyc (ps[k.val]'(by omega)).1 (ps[k.val]'(by omega)).2) =
        ts[k.val + 1]'(by omega)) :
    ∀ k : Fin 13, p4 ((ps.map (fun q => cyc3 0 q.1 q.2)).take k.val).prod = ts[k.val]'(by omega) := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    simp [p4, h0]
  | succ k' ih =>
    have hk12 : k' < 12 := by omega
    have hkl : k' < (ps.map (fun q => cyc3 0 q.1 q.2)).length := by simp [hlen_p]; omega
    rw [list_prod_take_succ _ k' hkl, p4_mul, ih (by omega), List.getElem_map]
    exact hstep ⟨k', hk12⟩

lemma p4_partial (k : Fin 13) : p4 (partial_ k.val) = parentTup[k.val]'(by simp [parentTup]) :=
  p4_eval_of_steps pairs parentTup rfl rfl rfl (by decide) k

lemma p4_dpart (c : Fin 3) (k : Fin 13) :
    p4 (dpart c k.val) = (dpTup c)[k.val]'(by fin_cases c <;> simp [dpTup]) := by
  fin_cases c
  · exact p4_eval_of_steps (decompPairs 0) (dpTup 0) rfl rfl rfl (by decide) k
  · exact p4_eval_of_steps (decompPairs 1) (dpTup 1) rfl rfl rfl (by decide) k
  · exact p4_eval_of_steps (decompPairs 2) (dpTup 2) rfl rfl rfl (by decide) k

def parentAt (k : Fin 12) : T4 := parentTup.getD k.val (0, 1, 2, 3)

def dpAt (c : Fin 3) (k : Fin 12) : T4 := (dpTup c).getD k.val (0, 1, 2, 3)

lemma p4_partial_at (k : Fin 12) : p4 (partial_ k.val) = parentAt k := by
  rw [p4_partial ⟨k.val, by omega⟩, parentAt, List.getD_eq_getElem _ _ (by simp [parentTup]; omega)]

lemma p4_dpart_at (c : Fin 3) (k : Fin 12) : p4 (dpart c k.val) = dpAt c k := by
  rw [p4_dpart c ⟨k.val, by omega⟩, dpAt,
      List.getD_eq_getElem _ _ (by fin_cases c <;> simp [dpTup] <;> omega)]

lemma parentAt_inj : ∀ u v : Fin 12, parentAt u = parentAt v → u = v := by decide
lemma parentAt_mem_a4 : ∀ u : Fin 12, parentAt u ∈ a4Tups := by decide
lemma mem_a4_exists_parent : ∀ t ∈ a4Tups, ∃ k : Fin 12, parentAt k = t := by
  intro t ht
  simp only [a4Tups, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨4, by decide⟩
lemma dpAt_inj : ∀ (c : Fin 3) (u v : Fin 12), dpAt c u = dpAt c v → u = v := by decide
lemma mem_a4_exists_dp : ∀ (c : Fin 3) (t : T4), t ∈ a4Tups → ∃ k : Fin 12, dpAt c k = t := by
  intro c t ht
  simp only [a4Tups, List.mem_cons, List.not_mem_nil, or_false] at ht
  fin_cases c
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨9, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨8, by decide⟩
    · exact ⟨10, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨2, by decide⟩
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨8, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨9, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨10, by decide⟩
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨9, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨10, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨8, by decide⟩
    · exact ⟨5, by decide⟩

lemma sign_partial (k : Fin 13) : Equiv.Perm.sign (partial_ k.val) = 1 := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => simp [partial_]
  | succ k' ih =>
    have hkl : k' < mults.length := by simp [mults, pairs]; omega
    have hq : (pairs[k']'(by simp [pairs]; omega)).1 ≠ 0 ∧
              (pairs[k']'(by simp [pairs]; omega)).2 ≠ 0 := by
      have : ∀ i : Fin 12, (pairs[i.val]'(by simp [pairs])).1 ≠ 0 ∧
          (pairs[i.val]'(by simp [pairs])).2 ≠ 0 := by decide
      exact this ⟨k', by omega⟩
    have ih' : Equiv.Perm.sign ((mults.take k').prod) = 1 := ih (by omega)
    show Equiv.Perm.sign ((mults.take (k' + 1)).prod) = 1
    rw [list_prod_take_succ mults k' hkl, Equiv.Perm.sign_mul, ih', one_mul]
    simp only [mults, List.getElem_map]
    exact cyc3n_sign hq.1.symm hq.2.symm

lemma sign_dpart (c : Fin 3) (k : Fin 13) : Equiv.Perm.sign (dpart c k.val) = 1 := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => simp [dpart]
  | succ k' ih =>
    have hlen : (decompPairs c).length = 12 := by fin_cases c <;> rfl
    have hkl : k' < ((decompPairs c).map (fun q => cyc3 0 q.1 q.2)).length := by simp [hlen]; omega
    have hq : ((decompPairs c)[k']'(by omega)).1 ≠ 0 ∧
              ((decompPairs c)[k']'(by omega)).2 ≠ 0 := by
      have : ∀ (c' : Fin 3) (i : Fin 12),
          ((decompPairs c')[i.val]'(by fin_cases c' <;> simp [decompPairs])).1 ≠ 0 ∧
          ((decompPairs c')[i.val]'(by fin_cases c' <;> simp [decompPairs])).2 ≠ 0 := by
        intro c' i; fin_cases c' <;> fin_cases i <;> decide
      exact this c ⟨k', by omega⟩
    have ih' : Equiv.Perm.sign ((((decompPairs c).map (fun q => cyc3 0 q.1 q.2)).take k').prod) = 1 :=
      ih (by omega)
    show Equiv.Perm.sign ((((decompPairs c).map (fun q => cyc3 0 q.1 q.2)).take (k' + 1)).prod) = 1
    rw [list_prod_take_succ _ k' hkl, Equiv.Perm.sign_mul, ih', one_mul, List.getElem_map]
    exact cyc3n_sign hq.1.symm hq.2.symm

lemma card_A4_eq :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin 4) => Equiv.Perm.sign p = 1)).card = 12 := by
  have : DecidablePred (fun p : Equiv.Perm (Fin 4) => p ∈ alternatingGroup (Fin 4)) := Classical.decPred _
  have h1 : (Finset.univ.filter (fun p : Equiv.Perm (Fin 4) => Equiv.Perm.sign p = 1)).card =
      Fintype.card (alternatingGroup (Fin 4)) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun p => Equiv.Perm.mem_alternatingGroup.symm)
  rw [h1, card_alternatingGroup (α := Fin 4), Fintype.card_fin]
  decide

lemma sign_eq_one_iff_p4_mem (g : Equiv.Perm (Fin 4)) :
    Equiv.Perm.sign g = 1 ↔ p4 g ∈ a4Tups := by
  let A4 : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter (fun p => Equiv.Perm.sign p = 1)
  have hA4_card : A4.card = 12 := card_A4_eq
  let imgs : Finset (Equiv.Perm (Fin 4)) := Finset.univ.image (fun k : Fin 12 => partial_ k.val)
  have hsub : imgs ⊆ A4 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sign_partial ⟨k.val, by omega⟩⟩
  have hinj : Function.Injective (fun k : Fin 12 => partial_ k.val) := by
    intro i j h
    have ht := congrArg p4 h
    rw [p4_partial_at i, p4_partial_at j] at ht
    exact parentAt_inj i j ht
  have himgs_card : imgs.card = 12 := by
    simp [imgs, Finset.card_image_of_injective _ hinj]
  have heq_set : imgs = A4 := Finset.eq_of_subset_of_card_le hsub (by omega)
  constructor
  · intro hg
    have hmem : g ∈ imgs := heq_set.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
    rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
    rw [p4_partial_at k]
    exact parentAt_mem_a4 k
  · intro hg
    rcases mem_a4_exists_parent (p4 g) hg with ⟨k, hk⟩
    have heq : g = partial_ k.val := p4_inj (by rw [p4_partial_at k, hk])
    rw [heq]; exact sign_partial ⟨k.val, by omega⟩

lemma parent_mo_424086 :
    (∀ q ∈ pairs, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2) ∧
    (∀ i j : Fin 12, partial_ i = partial_ j → i = j) ∧
    (∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 → ∃ k : Fin 12, partial_ k = g) ∧
    (∀ k : Fin 12, Equiv.Perm.sign (partial_ k) = 1) ∧
    partial_ 12 = 1 := by
  refine ⟨by decide, ?_, ?_, fun k => sign_partial ⟨k.val, by omega⟩, ?_⟩
  · intro i j h
    have ht := congrArg p4 h
    rw [p4_partial_at i, p4_partial_at j] at ht
    exact parentAt_inj i j ht
  · intro g hg
    rcases mem_a4_exists_parent (p4 g) ((sign_eq_one_iff_p4_mem g).mp hg) with ⟨k, hk⟩
    exact ⟨k, p4_inj (by rw [p4_partial_at k, hk])⟩
  · exact p4_inj (by rw [p4_partial ⟨12, by omega⟩]; decide)

lemma cayEdges4_card : cayEdges4.card = 36 := by
  let A4 : Finset (Equiv.Perm (Fin 4)) :=
    Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => Equiv.Perm.sign g = 1)
  let dir := A4 ×ˢ genSet 4 (by omega)
  have hS4 : (genSet 4 (by omega)).card = 6 := (genSet_props 4 (by omega)).2.2.2
  have hdir_card : dir.card = 72 := by simp [dir, Finset.card_product, A4, card_A4_eq, hS4]
  have h2to1 : ∀ e ∈ cayEdges4, (dir.filter (fun p => s(p.1, p.1 * p.2) = e)).card = 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨g, s⟩, hgs, rfl⟩
    rcases Finset.mem_product.mp hgs with ⟨hg, hs⟩
    have hne_s : s ≠ 1 := fun h => (genSet_props 4 (by omega)).2.1 (h ▸ hs)
    have hsinv : s⁻¹ ∈ genSet 4 (by omega) := (genSet_props 4 (by omega)).2.2.1 s hs
    have hgs_mem : g * s ∈ A4 := by
      simp only [A4, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have hss : Equiv.Perm.sign s = 1 :=
        Equiv.Perm.mem_alternatingGroup.mp ((genSet_props 4 (by omega)).1 s hs)
      rw [Equiv.Perm.sign_mul, hg, hss, mul_one]
    have heq_f : dir.filter (fun p => s(p.1, p.1 * p.2) = s(g, g * s)) =
        {(g, s), (g * s, s⁻¹)} := by
      ext ⟨g', s'⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
      constructor
      · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · left; exact ⟨h1, mul_left_cancel (h1 ▸ h2)⟩
        · right; refine ⟨h1, ?_⟩
          have : g * s * s' = g := h1 ▸ h2
          calc s' = (g * s)⁻¹ * g := eq_inv_mul_of_mul_eq this
            _ = s⁻¹ * (g⁻¹ * g) := by simp [mul_assoc]
            _ = s⁻¹ := by simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hgs, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨Finset.mem_product.mpr ⟨hgs_mem, hsinv⟩, Or.inr ⟨rfl, by simp⟩⟩
    rw [heq_f, Finset.card_pair]
    intro h
    exact hne_s (mul_left_cancel ((Prod.mk.inj h).1.symm.trans (mul_one g).symm))
  have hsum : ∑ e ∈ cayEdges4, (dir.filter (fun p => s(p.1, p.1 * p.2) = e)).card = dir.card := by
    rw [← Finset.card_biUnion]
    · apply congrArg Finset.card
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hp, _⟩; exact hp
      · intro hp; exact ⟨s(p.1, p.1 * p.2), Finset.mem_image.mpr ⟨p, hp, rfl⟩, hp, rfl⟩
    · intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  rw [Finset.sum_congr rfl h2to1, Finset.sum_const, smul_eq_mul, hdir_card] at hsum
  omega

def dpEdge (c : Fin 3) (i : Fin 12) : Sym2 T4 :=
  s((dpTup c)[i.val]'(by fin_cases c <;> simp [dpTup] <;> omega),
    (dpTup c)[i.val + 1]'(by fin_cases c <;> simp [dpTup] <;> omega))

lemma p4_sym2_eq (c₁ c₂ : Fin 3) (i j : Fin 12)
    (h : s(dpart c₁ i.val, dpart c₁ (i.val + 1)) = s(dpart c₂ j.val, dpart c₂ (j.val + 1))) :
    dpEdge c₁ i = dpEdge c₂ j := by
  have hmap := congrArg (Sym2.map p4) h
  simp only [Sym2.map_mk, p4_dpart c₁ ⟨i.val, by omega⟩, p4_dpart c₁ ⟨i.val + 1, by omega⟩,
    p4_dpart c₂ ⟨j.val, by omega⟩, p4_dpart c₂ ⟨j.val + 1, by omega⟩] at hmap
  exact hmap

lemma dpEdge_inj : ∀ (c : Fin 3) (u v : Fin 12), dpEdge c u = dpEdge c v → u = v := by decide
lemma dpEdge_disj : ∀ (a b : Fin 3), a ≠ b → ∀ (u v : Fin 12), dpEdge a u ≠ dpEdge b v := by decide

lemma decomp_mo_424086 :
    (∀ c : Fin 3,
        (∀ q ∈ decompPairs c, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2) ∧
        (∀ i j : Fin 12, dpart c i = dpart c j → i = j) ∧
        (∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 → ∃ k : Fin 12, dpart c k = g) ∧
        (∀ k : Fin 12, Equiv.Perm.sign (dpart c k) = 1) ∧
        dpart c 12 = 1 ∧
        (cycleEdges c).card = 12) ∧
     cayEdges4.card = 36 ∧
     (∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → Disjoint (cycleEdges c₁) (cycleEdges c₂)) ∧
     cycleEdges 0 ∪ cycleEdges 1 ∪ cycleEdges 2 = cayEdges4 := by
  have hcard_c : ∀ c : Fin 3, (cycleEdges c).card = 12 := fun c => by
    have hinj : Function.Injective (fun i : Fin 12 => s(dpart c i.val, dpart c (i.val + 1))) :=
      fun i j h => dpEdge_inj c i j (p4_sym2_eq c c i j h)
    simp [cycleEdges, Finset.card_image_of_injective _ hinj]
  have hdisj_c : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → Disjoint (cycleEdges c₁) (cycleEdges c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨j, _, heq⟩
    exact dpEdge_disj c₁ c₂ hne i j (p4_sym2_eq c₁ c₂ i j heq.symm)
  refine ⟨?_, cayEdges4_card, hdisj_c, ?_⟩
  · intro c
    refine ⟨by fin_cases c <;> decide, ?_, ?_, fun k => sign_dpart c ⟨k.val, by omega⟩, ?_, hcard_c c⟩
    · intro i j h
      have ht := congrArg p4 h
      rw [p4_dpart_at c i, p4_dpart_at c j] at ht
      exact dpAt_inj c i j ht
    · intro g hg
      rcases mem_a4_exists_dp c (p4 g) ((sign_eq_one_iff_p4_mem g).mp hg) with ⟨k, hk⟩
      exact ⟨k, p4_inj (by rw [p4_dpart_at c k, hk])⟩
    · exact p4_inj (by rw [p4_dpart c ⟨12, by omega⟩]; fin_cases c <;> decide)
  · have hsub : ∀ c : Fin 3, cycleEdges c ⊆ cayEdges4 := by
      intro c e he
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      have hlen : (decompPairs c).length = 12 := by fin_cases c <;> rfl
      let q := (decompPairs c)[k.val]'(by omega)
      have hq : q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2 := by
        have : ∀ (c' : Fin 3) (i : Fin 12),
            let p := (decompPairs c')[i.val]'(by fin_cases c' <;> simp [decompPairs])
            p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
          intro c' i; fin_cases c' <;> fin_cases i <;> decide
        exact this c k
      have hkl : k.val < ((decompPairs c).map (fun r => cyc3 0 r.1 r.2)).length := by
        simp [hlen]
      have hstep : dpart c (k.val + 1) = dpart c k.val * cyc3 0 q.1 q.2 := by
        show (((decompPairs c).map (fun r => cyc3 0 r.1 r.2)).take (k.val + 1)).prod = _
        rw [list_prod_take_succ _ k.val hkl, List.getElem_map]
        rfl
      refine Finset.mem_image.mpr
        ⟨(dpart c k.val, cyc3 0 q.1 q.2),
         Finset.mem_product.mpr
           ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, sign_dpart c ⟨k.val, by omega⟩⟩,
            cyc3n_mem_genSet (by omega) hq.1 hq.2.1 hq.2.2⟩, ?_⟩
      rw [hstep]
    have hunion_sub : cycleEdges 0 ∪ cycleEdges 1 ∪ cycleEdges 2 ⊆ cayEdges4 :=
      Finset.union_subset (Finset.union_subset (hsub 0) (hsub 1)) (hsub 2)
    have hunion_card : (cycleEdges 0 ∪ cycleEdges 1 ∪ cycleEdges 2).card = 36 := by
      rw [Finset.card_union_of_disjoint
            (Finset.disjoint_union_left.mpr ⟨hdisj_c 0 2 (by decide), hdisj_c 1 2 (by decide)⟩),
          Finset.card_union_of_disjoint (hdisj_c 0 1 (by decide)),
          hcard_c 0, hcard_c 1, hcard_c 2]
    exact Finset.eq_of_subset_of_card_le hunion_sub (by rw [cayEdges4_card, hunion_card])

end OMA.P_mo_424086_c2

theorem OMA.solution : type_of% @OMA.S_mo_424086_c2.main :=
  ⟨OMA.P_mo_424086_c2.parent_mo_424086,
   OMA.P_mo_424086_c2.hasHamCycle_all,
   OMA.P_mo_424086_c2.genSet_props,
   OMA.P_mo_424086_c2.decomp_mo_424086⟩

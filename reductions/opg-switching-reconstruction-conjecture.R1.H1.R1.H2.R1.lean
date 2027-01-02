import OMAReductions.R_opg_switching_reconstruction_conjecture_R1_H1_R1
import Mathlib


namespace H2Mixed

private abbrev V6 := Fin 6

private lemma z2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma z2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl
private lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

-- Mixed graph on Fin 6 represented by `dir : V6 → V6 → Bool`
private def isKerSol (dir : V6 → V6 → Bool) (v s : V6 → ZMod 2) : Prop :=
  ∀ r t : V6, r ≠ t →
    (if dir r t then v r else if dir t r then v t else v r + v t) = s r + s t

-- Explicit Sylow 2-subgroup D4 × C2 of Equiv.Perm (Fin 6) (order 16)
private def permR4 : Equiv.Perm V6 :=
  Equiv.swap (0 : V6) 1 * Equiv.swap (1 : V6) 2 * Equiv.swap (2 : V6) 3
private def permS4 : Equiv.Perm V6 := Equiv.swap (0 : V6) 2
private def permT2 : Equiv.Perm V6 := Equiv.swap (4 : V6) 5

private lemma r4_pow4 : permR4 * permR4 * permR4 * permR4 = 1 := by ext i; fin_cases i <;> rfl
private lemma s4_sq : permS4 * permS4 = 1 := by ext i; fin_cases i <;> rfl
private lemma t2_sq : permT2 * permT2 = 1 := by ext i; fin_cases i <;> rfl
private lemma s4_r4 : permS4 * permR4 = permR4 * permR4 * permR4 * permS4 := by ext i; fin_cases i <;> rfl
private lemma t2_r4 : permT2 * permR4 = permR4 * permT2 := by ext i; fin_cases i <;> rfl
private lemma t2_s4 : permT2 * permS4 = permS4 * permT2 := by ext i; fin_cases i <;> rfl
private lemma s4_r4_sq : permS4 * (permR4 * permR4) = (permR4 * permR4) * permS4 := by ext i; fin_cases i <;> rfl
private lemma t2_r4_sq : permT2 * (permR4 * permR4) = (permR4 * permR4) * permT2 := by ext i; fin_cases i <;> rfl

-- Enumerate all 16 elements of D4 × C2 via (a, b, c, d) : Fin 2 × Fin 2 × Fin 2 × Fin 2
private def d4c2Elem (a b c d : Fin 2) : Equiv.Perm V6 :=
  (if d = 1 then permR4 * permR4 else 1) *
  (if a = 1 then permR4 else 1) *
  (if b = 1 then permS4 else 1) *
  (if c = 1 then permT2 else 1)

-- Concrete list of 16 functions V6 → V6 for fast decidability
private def d4c2Fun (a b c d : Fin 2) (i : V6) : V6 := d4c2Elem a b c d i

private lemma d4c2Elem_inj : Function.Injective (fun q : Fin 2 × Fin 2 × Fin 2 × Fin 2 => d4c2Elem q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ h
  have h0 : d4c2Elem a1 b1 c1 d1 0 = d4c2Elem a2 b2 c2 d2 0 := congr_arg (fun f => f 0) h
  have h1 : d4c2Elem a1 b1 c1 d1 1 = d4c2Elem a2 b2 c2 d2 1 := congr_arg (fun f => f 1) h
  have h4 : d4c2Elem a1 b1 c1 d1 4 = d4c2Elem a2 b2 c2 d2 4 := congr_arg (fun f => f 4) h
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;> fin_cases d1 <;>
  fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;> fin_cases d2 <;>
  first | rfl | (exfalso; revert h0 h1 h4; decide)

private lemma d4c2Elem_mul (a1 b1 c1 d1 a2 b2 c2 d2 : Fin 2) :
    ∃ a3 b3 c3 d3 : Fin 2,
      d4c2Elem a1 b1 c1 d1 * d4c2Elem a2 b2 c2 d2 = d4c2Elem a3 b3 c3 d3 := by
  refine ⟨⟨(a1.val + a2.val) % 2, by omega⟩, ⟨(b1.val + b2.val) % 2, by omega⟩,
    ⟨(c1.val + c2.val) % 2, by omega⟩,
    ⟨(d1.val + d2.val + (if a1.val = 1 ∧ a2.val = 1 then 1 else 0) + (if b1.val = 1 ∧ a2.val = 1 then 1 else 0)) % 2, by omega⟩, ?_⟩
  ext i
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;> fin_cases d1 <;>
  fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;> fin_cases d2 <;>
  fin_cases i <;> rfl

private lemma d4c2Elem_inv (a b c d : Fin 2) :
    ∃ a' b' c' d' : Fin 2, (d4c2Elem a b c d)⁻¹ = d4c2Elem a' b' c' d' := by
  refine ⟨a, b, c, ⟨(d.val + (if a.val = 1 ∧ b.val = 0 then 1 else 0)) % 2, by omega⟩, ?_⟩
  rw [inv_eq_iff_mul_eq_one]
  ext i
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;> rfl

private def d4c2Subgroup : Subgroup (Equiv.Perm V6) where
  carrier := {p | ∃ a b c d : Fin 2, p = d4c2Elem a b c d}
  one_mem' := ⟨0, 0, 0, 0, by simp [d4c2Elem]⟩
  mul_mem' := by
    rintro _ _ ⟨a1, b1, c1, d1, rfl⟩ ⟨a2, b2, c2, d2, rfl⟩
    exact d4c2Elem_mul a1 b1 c1 d1 a2 b2 c2 d2
  inv_mem' := by
    rintro _ ⟨a, b, c, d, rfl⟩
    exact d4c2Elem_inv a b c d

private lemma d4c2Subgroup_card : Nat.card d4c2Subgroup = 16 := by
  open scoped Classical in
  have hbij : (Finset.univ.image (fun q : Fin 2 × Fin 2 × Fin 2 × Fin 2 => d4c2Elem q.1 q.2.1 q.2.2.1 q.2.2.2)).card = 16 := by
    rw [Finset.card_image_of_injective _ d4c2Elem_inj, Finset.card_univ]
    decide
  rw [Nat.card_eq_fintype_card]
  have hset : (d4c2Subgroup : Set (Equiv.Perm V6)).toFinset =
      Finset.univ.image (fun q : Fin 2 × Fin 2 × Fin 2 × Fin 2 => d4c2Elem q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    ext p
    simp only [Set.mem_toFinset, SetLike.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, b, c, d, rfl⟩; exact ⟨(a, b, c, d), rfl⟩
    · rintro ⟨⟨a, b, c, d⟩, rfl⟩; exact ⟨a, b, c, d, rfl⟩
  have hc : Fintype.card d4c2Subgroup = (d4c2Subgroup : Set (Equiv.Perm V6)).toFinset.card := by
    simp [Set.toFinset_card]
  rw [hc, hset, hbij]

private lemma card_perm_V6 : Nat.card (Equiv.Perm V6) = 720 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide

private lemma fac720_2 : (720 : ℕ).factorization 2 = 4 := by
  have h : (720 : ℕ) = 2 ^ 4 * 45 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have h45 : (45 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  omega

private def d4c2Sylow : Sylow 2 (Equiv.Perm V6) :=
  ⟨d4c2Subgroup, (IsPGroup.iff_card).mpr ⟨4, by rw [d4c2Subgroup_card]; norm_num⟩,
    fun {Q} hQ hle => by
      open scoped Classical in
      have hcard : Nat.card Q ∣ 720 := by
        rw [← card_perm_V6]; exact Subgroup.card_subgroup_dvd_card Q
      rcases (IsPGroup.iff_card).mp hQ with ⟨k, hk⟩
      rw [hk] at hcard
      have hk4 : k ≤ 4 := by
        by_contra h
        have h32 : 32 ∣ 2 ^ k := ⟨2 ^ (k - 5), by
          have : 5 ≤ k := by omega
          calc 2 ^ k = 2 ^ (5 + (k - 5)) := by congr 1; omega
            _ = 2 ^ 5 * 2 ^ (k - 5) := pow_add _ _ _
            _ = 32 * 2 ^ (k - 5) := by norm_num⟩
        have : 32 ∣ 720 := dvd_trans h32 hcard
        omega
      have hQle : Nat.card Q ≤ 16 := by
        rw [hk]; exact Nat.pow_le_pow_right (by omega) hk4
      have hset : (d4c2Subgroup : Set (Equiv.Perm V6)).toFinset = (Q : Set (Equiv.Perm V6)).toFinset := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; exact Set.mem_toFinset.mpr (hle (Set.mem_toFinset.mp hx))
        · have h1 : (d4c2Subgroup : Set (Equiv.Perm V6)).toFinset.card = 16 := by
            rw [← d4c2Subgroup_card, Nat.card_eq_fintype_card]; simp [Set.toFinset_card]
          have h2 : (Q : Set (Equiv.Perm V6)).toFinset.card = Nat.card Q := by
            rw [Nat.card_eq_fintype_card]; simp [Set.toFinset_card]
          omega
      ext x
      exact ⟨fun hx => Set.mem_toFinset.mp (hset ▸ Set.mem_toFinset.mpr hx), fun hx => hle hx⟩⟩

private lemma exists_conj_eq_d4c2 {H : Subgroup (Equiv.Perm V6)} (hH : Nat.card H = 16) :
    ∃ g : Equiv.Perm V6, ∀ p ∈ d4c2Subgroup, g⁻¹ * p * g ∈ H := by
  open scoped Classical in
  have hP2 : IsPGroup 2 H := (IsPGroup.iff_card).mpr ⟨4, hH⟩
  rcases hP2.exists_le_sylow with ⟨Q, hHQ⟩
  have hQcard : Nat.card (Q : Subgroup (Equiv.Perm V6)) = 16 := by
    have h1 := Q.card_eq_multiplicity
    rw [card_perm_V6, fac720_2] at h1
    exact h1
  have hHQeq : (H : Set (Equiv.Perm V6)).toFinset = ((Q : Subgroup (Equiv.Perm V6)) : Set (Equiv.Perm V6)).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; exact Set.mem_toFinset.mpr (hHQ (Set.mem_toFinset.mp hx))
    · have h1 : (H : Set (Equiv.Perm V6)).toFinset.card = 16 := by
        rw [← hH, Nat.card_eq_fintype_card]; simp [Set.toFinset_card]
      have h2 : ((Q : Subgroup (Equiv.Perm V6)) : Set (Equiv.Perm V6)).toFinset.card = 16 := by
        rw [← hQcard, Nat.card_eq_fintype_card]; exact (Set.toFinset_card _).trans rfl
      omega
  rcases MulAction.exists_smul_eq (Equiv.Perm V6) Q d4c2Sylow with ⟨g, hg⟩
  refine ⟨g, fun p hp => ?_⟩
  have hmem : p ∈ ((g • Q : Sylow 2 (Equiv.Perm V6)) : Subgroup (Equiv.Perm V6)) := by
    rw [hg]; exact hp
  have hpQ : g⁻¹ * p * g ∈ (Q : Subgroup (Equiv.Perm V6)) := by
    have h1 := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hmem
    simpa [MulAut.conj_apply] using h1
  exact Set.mem_toFinset.mp (hHQeq ▸ Set.mem_toFinset.mpr hpQ)

private lemma exists_conj_le_d4c2 {H : Subgroup (Equiv.Perm V6)} (hH : Nat.card H = 8) :
    ∃ g : Equiv.Perm V6, ∃ K : Subgroup (Equiv.Perm V6),
      K ≤ d4c2Subgroup ∧ Nat.card K = 8 ∧ ∀ p ∈ K, g⁻¹ * p * g ∈ H := by
  open scoped Classical in
  have hP2 : IsPGroup 2 H := (IsPGroup.iff_card).mpr ⟨3, hH⟩
  rcases hP2.exists_le_sylow with ⟨Q, hHQ⟩
  rcases MulAction.exists_smul_eq (Equiv.Perm V6) Q d4c2Sylow with ⟨g, hg⟩
  let K : Subgroup (Equiv.Perm V6) := H.map (MulAut.conj g).toMonoidHom
  refine ⟨g, K, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    have hyQ : y ∈ (Q : Subgroup (Equiv.Perm V6)) := hHQ hy
    have hmem : (MulAut.conj g) y ∈ ((g • Q : Sylow 2 (Equiv.Perm V6)) : Subgroup (Equiv.Perm V6)) :=
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simpa [MulAut.conj_apply, mul_assoc] using hyQ)
    rw [hg] at hmem
    exact hmem
  · have heq : Nat.card K = Nat.card H :=
      Subgroup.card_map_of_injective (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective
    exact heq.trans hH
  · intro p hp
    rcases hp with ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy

-- Index-2 subgroups of d4c2Subgroup (mask = 0..6 representing m = mask + 1 in 1..7)
private def inIdx2 (mask : Fin 7) (a b c : Fin 2) : Bool :=
  let m := mask.val + 1
  ((a.val * (m % 2) + b.val * ((m / 2) % 2) + c.val * ((m / 4) % 2)) % 2) == 0

private lemma sq_mem_of_card8_le_d4c2 {K : Subgroup (Equiv.Perm V6)}
    (hKle : K ≤ d4c2Subgroup) (hKcard : Nat.card K = 8) (g : Equiv.Perm V6) (hg : g ∈ d4c2Subgroup) :
    g * g ∈ K := by
  open scoped Classical in
  by_cases hgK : g ∈ K
  · exact K.mul_mem hgK hgK
  · let Kf := (K : Set (Equiv.Perm V6)).toFinset
    let gKf := Kf.image (fun x => g * x)
    let Df := (d4c2Subgroup : Set (Equiv.Perm V6)).toFinset
    have hKfin : Kf.card = 8 := by
      have : Nat.card K = Kf.card := by rw [Nat.card_eq_fintype_card]; simp [Kf, Set.toFinset_card]
      omega
    have hDfin : Df.card = 16 := by
      have : Nat.card d4c2Subgroup = Df.card := by rw [Nat.card_eq_fintype_card]; simp [Df, Set.toFinset_card]
      rw [d4c2Subgroup_card] at this; omega
    have hdisj : Disjoint Kf gKf := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
      exact hgK (by simpa [mul_assoc] using K.mul_mem (Set.mem_toFinset.mp hx1) (K.inv_mem (Set.mem_toFinset.mp hy)))
    have hsub : Kf ∪ gKf ⊆ Df := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact Set.mem_toFinset.mpr (hKle (Set.mem_toFinset.mp h1))
      · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
        exact Set.mem_toFinset.mpr (d4c2Subgroup.mul_mem hg (hKle (Set.mem_toFinset.mp hy)))
    have heq : Kf ∪ gKf = Df := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (mul_right_injective g), hKfin, hDfin])
    have hgg : g * g ∈ Kf ∪ gKf := heq ▸ Set.mem_toFinset.mpr (d4c2Subgroup.mul_mem hg hg)
    rcases Finset.mem_union.mp hgg with h1 | h2
    · exact Set.mem_toFinset.mp h1
    · rcases Finset.mem_image.mp h2 with ⟨y, hy, hyEq⟩
      exact absurd ((mul_left_cancel hyEq.symm) ▸ Set.mem_toFinset.mp hy) hgK

private lemma eq_d4c2Idx2_of_card8 {K : Subgroup (Equiv.Perm V6)}
    (hKle : K ≤ d4c2Subgroup) (hKcard : Nat.card K = 8) :
    ∃ mask : Fin 7, ∀ a b c d : Fin 2, inIdx2 mask a b c = true → d4c2Elem a b c d ∈ K := by
  open scoped Classical in
  have hr4m : permR4 ∈ d4c2Subgroup := ⟨1, 0, 0, 0, by simp [d4c2Elem]⟩
  have hs4m : permS4 ∈ d4c2Subgroup := ⟨0, 1, 0, 0, by simp [d4c2Elem]⟩
  have ht2m : permT2 ∈ d4c2Subgroup := ⟨0, 0, 1, 0, by simp [d4c2Elem]⟩
  have hr2 : permR4 * permR4 ∈ K := sq_mem_of_card8_le_d4c2 hKle hKcard permR4 hr4m
  have hcoset : ∀ x y : Equiv.Perm V6, x ∈ d4c2Subgroup → y ∈ d4c2Subgroup →
      x ∉ K → y ∉ K → x * y ∈ K := by
    intro x y hx hy hnx hny
    let Kf := (K : Set (Equiv.Perm V6)).toFinset
    let xKf := Kf.image (fun z => x * z)
    let Df := (d4c2Subgroup : Set (Equiv.Perm V6)).toFinset
    have hKfin : Kf.card = 8 := by
      have : Nat.card K = Kf.card := by rw [Nat.card_eq_fintype_card]; simp [Kf, Set.toFinset_card]
      omega
    have hDfin : Df.card = 16 := by
      have : Nat.card d4c2Subgroup = Df.card := by rw [Nat.card_eq_fintype_card]; simp [Df, Set.toFinset_card]
      rw [d4c2Subgroup_card] at this; omega
    have hdisj : Disjoint Kf xKf := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz2 with ⟨w, hw, rfl⟩
      exact hnx (by simpa [mul_assoc] using K.mul_mem (Set.mem_toFinset.mp hz1) (K.inv_mem (Set.mem_toFinset.mp hw)))
    have hsub : Kf ∪ xKf ⊆ Df := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact Set.mem_toFinset.mpr (hKle (Set.mem_toFinset.mp h1))
      · rcases Finset.mem_image.mp h2 with ⟨w, hw, rfl⟩
        exact Set.mem_toFinset.mpr (d4c2Subgroup.mul_mem hx (hKle (Set.mem_toFinset.mp hw)))
    have heq : Kf ∪ xKf = Df := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (mul_right_injective x), hKfin, hDfin])
    have hyin : y ∈ Kf ∪ xKf := heq ▸ Set.mem_toFinset.mpr hy
    rcases Finset.mem_union.mp hyin with h3 | h4
    · exact absurd (Set.mem_toFinset.mp h3) hny
    · rcases Finset.mem_image.mp h4 with ⟨u, hu, rfl⟩
      have hxx : x * x ∈ K := sq_mem_of_card8_le_d4c2 hKle hKcard x hx
      simpa [mul_assoc] using K.mul_mem hxx (Set.mem_toFinset.mp hu)
  let b0 : ℕ := if permR4 ∈ K then 0 else 1
  let b1 : ℕ := if permS4 ∈ K then 0 else 1
  let b2 : ℕ := if permT2 ∈ K then 0 else 1
  have hnot0 : b0 + 2 * b1 + 4 * b2 ≠ 0 := by
    intro h0
    have hr4K : permR4 ∈ K := by by_contra h; simp [b0, h] at h0
    have hs4K : permS4 ∈ K := by by_contra h; simp [b1, h] at h0
    have ht2K : permT2 ∈ K := by by_contra h; simp [b2, h] at h0
    have hall : d4c2Subgroup ≤ K := by
      rintro _ ⟨a, b, c, d, rfl⟩
      simp only [d4c2Elem]
      apply K.mul_mem; apply K.mul_mem; apply K.mul_mem
      · fin_cases d <;> simp [hr2]
      · fin_cases a <;> simp [hr4K]
      · fin_cases b <;> simp [hs4K]
      · fin_cases c <;> simp [ht2K]
    have hle : (d4c2Subgroup : Set (Equiv.Perm V6)).toFinset.card ≤ (K : Set (Equiv.Perm V6)).toFinset.card :=
      Finset.card_le_card fun p hp => Set.mem_toFinset.mpr (hall (Set.mem_toFinset.mp hp))
    have h1 : (d4c2Subgroup : Set (Equiv.Perm V6)).toFinset.card = 16 := by
      rw [← d4c2Subgroup_card, Nat.card_eq_fintype_card]; simp [Set.toFinset_card]
    have h2 : (K : Set (Equiv.Perm V6)).toFinset.card = 8 := by
      rw [← hKcard, Nat.card_eq_fintype_card]; simp [Set.toFinset_card]
    omega
  have hb0 : b0 ≤ 1 := by simp only [b0]; split_ifs <;> omega
  have hb1 : b1 ≤ 1 := by simp only [b1]; split_ifs <;> omega
  have hb2 : b2 ≤ 1 := by simp only [b2]; split_ifs <;> omega
  refine ⟨⟨b0 + 2 * b1 + 4 * b2 - 1, by omega⟩, fun a b c d hq => ?_⟩
  simp only [inIdx2, beq_iff_eq] at hq
  have hm_eq : (b0 + 2 * b1 + 4 * b2 - 1) + 1 = b0 + 2 * b1 + 4 * b2 := by omega
  rw [hm_eq] at hq
  have hm0 : (b0 + 2 * b1 + 4 * b2) % 2 = b0 := by omega
  have hm1 : ((b0 + 2 * b1 + 4 * b2) / 2) % 2 = b1 := by omega
  have hm2 : ((b0 + 2 * b1 + 4 * b2) / 4) % 2 = b2 := by omega
  rw [hm0, hm1, hm2] at hq
  have hmul_par : ∀ x y : Equiv.Perm V6, x ∈ d4c2Subgroup → y ∈ d4c2Subgroup →
      ∀ px py : ℕ, (x ∈ K ↔ px % 2 = 0) → (y ∈ K ↔ py % 2 = 0) →
      (x * y ∈ K ↔ (px + py) % 2 = 0) := by
    intro x y hx hy px py hpx hpy
    by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
    · have h1 := hpx.mp hxK; have h2 := hpy.mp hyK
      exact ⟨fun _ => by omega, fun _ => K.mul_mem hxK hyK⟩
    · have h1 := hpx.mp hxK; have h2 : py % 2 ≠ 0 := fun h => hyK (hpy.mpr h)
      refine ⟨fun hxy => ?_, fun h => by omega⟩
      exact absurd (by simpa [mul_assoc] using K.mul_mem (K.inv_mem hxK) hxy) hyK
    · have h1 : px % 2 ≠ 0 := fun h => hxK (hpx.mpr h); have h2 := hpy.mp hyK
      refine ⟨fun hxy => ?_, fun h => by omega⟩
      exact absurd (by simpa [mul_assoc] using K.mul_mem hxy (K.inv_mem hyK)) hxK
    · have h1 : px % 2 ≠ 0 := fun h => hxK (hpx.mpr h)
      have h2 : py % 2 ≠ 0 := fun h => hyK (hpy.mpr h)
      exact ⟨fun _ => by omega, fun _ => hcoset x y hx hy hxK hyK⟩
  have hd_mem : (if d = 1 then permR4 * permR4 else 1) ∈ d4c2Subgroup := by
    fin_cases d <;> simp [d4c2Subgroup.one_mem, d4c2Subgroup.mul_mem, hr4m]
  have ha_mem : (if a = 1 then permR4 else 1) ∈ d4c2Subgroup := by
    fin_cases a <;> simp [d4c2Subgroup.one_mem, hr4m]
  have hb_mem : (if b = 1 then permS4 else 1) ∈ d4c2Subgroup := by
    fin_cases b <;> simp [d4c2Subgroup.one_mem, hs4m]
  have hc_mem : (if c = 1 then permT2 else 1) ∈ d4c2Subgroup := by
    fin_cases c <;> simp [d4c2Subgroup.one_mem, ht2m]
  have hd_p : (if d = 1 then permR4 * permR4 else 1) ∈ K ↔ 0 % 2 = 0 := by
    fin_cases d <;> simp [hr2]
  have ha_p : (if a = 1 then permR4 else 1) ∈ K ↔ (a.val * b0) % 2 = 0 := by
    fin_cases a
    · simp
    · change permR4 ∈ K ↔ (1 * b0) % 2 = 0
      simp only [one_mul, b0]; split_ifs with h <;> simp [h]
  have hb_p : (if b = 1 then permS4 else 1) ∈ K ↔ (b.val * b1) % 2 = 0 := by
    fin_cases b
    · simp
    · change permS4 ∈ K ↔ (1 * b1) % 2 = 0
      simp only [one_mul, b1]; split_ifs with h <;> simp [h]
  have hc_p : (if c = 1 then permT2 else 1) ∈ K ↔ (c.val * b2) % 2 = 0 := by
    fin_cases c
    · simp
    · change permT2 ∈ K ↔ (1 * b2) % 2 = 0
      simp only [one_mul, b2]; split_ifs with h <;> simp [h]
  have h1 := hmul_par _ _ hd_mem ha_mem _ _ hd_p ha_p
  have h2 := hmul_par _ _ (d4c2Subgroup.mul_mem hd_mem ha_mem) hb_mem _ _ h1 hb_p
  have h3 := hmul_par _ _ (d4c2Subgroup.mul_mem (d4c2Subgroup.mul_mem hd_mem ha_mem) hb_mem) hc_mem _ _ h2 hc_p
  exact h3.mpr (by simpa [Nat.zero_add] using hq)

-- 1. Kill 16 ∣ |Aut(M)| (d4c2Subgroup ≤ Aut(M))!
private lemma d4c2_aut_false (dir : V6 → V6 → Bool)
    (hasym : ∀ r t, dir r t = true → dir t r = false)
    (hindeg : ∀ t : V6, ∃ r : V6, r ≠ t ∧ dir r t = true)
    (hinv : ∀ a b c d : Fin 2, ∀ r t : V6, dir (d4c2Elem a b c d r) (d4c2Elem a b c d t) = dir r t) :
    False := by
  have hrev : ∀ r t : V6, (r.val < 4 ∧ t.val < 4) ∨ (4 ≤ r.val ∧ 4 ≤ t.val) → dir r t = false := by
    intro r t hrt
    have hex : ∃ a b c d : Fin 2, d4c2Elem a b c d r = t ∧ d4c2Elem a b c d t = r := by
      revert r t hrt; decide
    rcases hex with ⟨a, b, c, d, hpr, hpt⟩
    have heq := hinv a b c d r t
    rw [hpr, hpt] at heq
    cases h : dir r t
    · rfl
    · rw [h] at heq; exact absurd (hasym r t h) (by rw [heq]; decide)
  have htrans : ∀ r t : V6, r.val < 4 → 4 ≤ t.val →
      dir r t = dir 0 4 ∧ dir t r = dir 4 0 := by
    intro r t hr ht
    have hex : ∃ a b c d : Fin 2, d4c2Elem a b c d 0 = r ∧ d4c2Elem a b c d 4 = t := by
      revert r t hr ht; decide
    rcases hex with ⟨a, b, c, d, hp0, hp4⟩
    exact ⟨by simpa [hp0, hp4] using hinv a b c d 0 4, by simpa [hp0, hp4] using hinv a b c d 4 0⟩
  rcases hindeg 0 with ⟨r0, _, hr0⟩
  rcases hindeg 4 with ⟨r4, _, hr4⟩
  have hr0_ge : 4 ≤ r0.val := by
    by_contra h
    have := hrev r0 0 (Or.inl ⟨by omega, by decide⟩)
    rw [hr0] at this; exact Bool.noConfusion this
  have hr4_lt : r4.val < 4 := by
    by_contra h
    have := hrev r4 4 (Or.inr ⟨by omega, by decide⟩)
    rw [hr4] at this; exact Bool.noConfusion this
  have h40 : dir 4 0 = true := by rw [← (htrans 0 r0 (by decide) hr0_ge).2]; exact hr0
  have h04 : dir 0 4 = true := by rw [← (htrans r4 4 hr4_lt (by decide)).1]; exact hr4
  exact Bool.noConfusion ((hasym 0 4 h04).symm.trans h40)

-- 2. Classification of Ks ≥ 4 via the fast Fin 4 coloring check!
private def xor4 (a b : Fin 4) : Fin 4 := ⟨a.val ^^^ b.val, by fin_cases a <;> fin_cases b <;> decide⟩

private def get6 {α : Type} (x0 x1 x2 x3 x4 x5 : α) (i : V6) : α :=
  match i.val with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5

private def validDV6 (s : V6 → Fin 4) (d0 d1 d2 d3 d4 d5 : Fin 4) : Bool :=
  let dv := get6 d0 d1 d2 d3 d4 d5
  (List.finRange 6).all (fun r => (List.finRange 6).all fun t =>
    if r == t then true else
      let ds := xor4 (s r) (s t)
      (dv r == ds) || (dv t == ds) || (xor4 (dv r) (dv t) == ds)) &&
  (List.finRange 6).all (fun t => (List.finRange 6).any fun r =>
    (r != t) && (dv r == xor4 (s r) (s t)))

private def s3111 : V6 → Fin 4 := get6 0 0 0 1 2 3
private def s2220 : V6 → Fin 4 := get6 1 1 2 2 3 3

private lemma validDV6_3111_false :
    ∀ d0 d1 d2 d3 d4 d5 : Fin 4, validDV6 s3111 d0 d1 d2 d3 d4 d5 = false := by decide

private def check2220 (d0 d1 d2 d3 d4 d5 : Fin 4) : Bool :=
  !validDV6 s2220 d0 d1 d2 d3 d4 d5 ||
  ((d0 == 2) && (d1 == 2) && (d2 == 3) && (d3 == 3) && (d4 == 1) && (d5 == 1)) ||
  ((d0 == 3) && (d1 == 3) && (d2 == 1) && (d3 == 1) && (d4 == 2) && (d5 == 2))

private lemma check2220_all :
    ∀ d0 d1 d2 d3 d4 d5 : Fin 4, check2220 d0 d1 d2 d3 d4 d5 = true := by decide

private lemma validDV6_2220_eq (d0 d1 d2 d3 d4 d5 : Fin 4)
    (h : validDV6 s2220 d0 d1 d2 d3 d4 d5 = true) :
    (d0 = 2 ∧ d1 = 2 ∧ d2 = 3 ∧ d3 = 3 ∧ d4 = 1 ∧ d5 = 1) ∨
    (d0 = 3 ∧ d1 = 3 ∧ d2 = 1 ∧ d3 = 1 ∧ d4 = 2 ∧ d5 = 2) := by
  have hc := check2220_all d0 d1 d2 d3 d4 d5
  simp only [check2220, h, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ | ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  · exact Or.inl ⟨h0, h1, h2, h3, h4, h5⟩
  · exact Or.inr ⟨h0, h1, h2, h3, h4, h5⟩

-- Canonical target mixed graphs on V6:
private def dirCycle : V6 → V6 → Bool := fun i j => ((i.val / 2 + 1) % 3 == j.val / 2)
private def dirAut8 : V6 → V6 → Bool := fun i j =>
  ((i == 0 || i == 1) && j == 4) ||
  (i == 5 && (j == 0 || j == 1)) ||
  (i == 4 && (j == 2 || j == 3)) ||
  ((i == 2 || i == 3) && j == 5)

-- 3. Classification of ALL 7 index-2 subgroups of D4 × C2 via fast List-based decide!
-- Given mask ∈ Fin 7 and edge directions on the 3 candidate orbit reps (0,1), (0,4), (0,5), (1,4), (4,5):
-- Even cleaner: build dir directly from the 5 values (t01, t04, t05, t14, t45) ∈ Fin 3?
-- Wait: only 3 reps are needed per mask! Let reps of mask be:
private def maskReps (mask : Fin 7) : (V6 × V6) × (V6 × V6) × (V6 × V6) :=
  match mask.val with
  | 0 => ((0, 1), (0, 4), (1, 4)) -- mask m=1
  | 1 => ((0, 1), (0, 4), (0, 4)) -- mask m=2
  | 2 => ((0, 4), (0, 4), (0, 4)) -- mask m=3
  | 3 => ((0, 4), (0, 5), (4, 5)) -- mask m=4
  | 4 => ((0, 4), (0, 5), (0, 5)) -- mask m=5
  | 5 => ((0, 4), (0, 4), (0, 4)) -- mask m=6
  | _ => ((0, 4), (0, 4), (0, 4)) -- mask m=7

private def d4c2Idx2List (mask : Fin 7) : List (Equiv.Perm V6) :=
  ((List.finRange 2).flatMap fun a =>
   (List.finRange 2).flatMap fun b =>
   (List.finRange 2).flatMap fun c =>
   (List.finRange 2).filterMap fun d =>
     if inIdx2 mask a b c then some (d4c2Elem a b c d) else none)

-- Build the unique H_mask-invariant dir with given values (c0, c1, c2 : Fin 3) on maskReps mask
-- (c = 0 means undirected, c = 1 means rep.1 -> rep.2, c = 2 means rep.2 -> rep.1)!
private def dirFromMask (mask : Fin 7) (c0 c1 c2 : Fin 3) (r t : V6) : Bool :=
  let ((u0, v0), (u1, v1), (u2, v2)) := maskReps mask
  let H := d4c2Idx2List mask
  let checkRep (u v : V6) (c : Fin 3) : Bool :=
    if c == 0 then false
    else if c == 1 then H.any (fun p => p u == r && p v == t)
    else H.any (fun p => p v == r && p u == t)
  checkRep u0 v0 c0 || checkRep u1 v1 c1 || checkRep u2 v2 c2

-- Check that EVERY pair (r, t) with r ≠ t is either reversed by H_mask or in the orbit of one of the 3 reps!
private lemma maskReps_complete (mask : Fin 7) (r t : V6) (hrt : r ≠ t) :
    let ((u0, v0), (u1, v1), (u2, v2)) := maskReps mask
    let H := d4c2Idx2List mask
    H.any (fun p => p r == t && p t == r) = true ∨
    H.any (fun p => (p u0 == r && p v0 == t) || (p u0 == t && p v0 == r)) = true ∨
    H.any (fun p => (p u1 == r && p v1 == t) || (p u1 == t && p v1 == r)) = true ∨
    H.any (fun p => (p u2 == r && p v2 == t) || (p u2 == t && p v2 == r)) = true := by
  revert mask r t hrt; decide

-- Fast Boolean check for valid mixed graph with no odd kernel sol and at least one non-zero even kernel sol:
private def checkMaskValid (mask : Fin 7) (c0 c1 c2 : Fin 3) : Bool :=
  let dir := dirFromMask mask c0 c1 c2
  -- First check asymmetry & irreflexivity & indeg >= 1
  let asym := (List.finRange 6).all fun r => (List.finRange 6).all fun t =>
    !(dir r t && dir t r)
  let indeg := (List.finRange 6).all fun t => (List.finRange 6).any fun r =>
    (r != t) && dir r t
  if !(asym && indeg) then false else
  -- Check kernel solutions:
  let checkSol (v : Nat) (s : Nat) : Bool :=
    (List.finRange 6).all fun r => (List.finRange 6).all fun t =>
      if r == t then true else
        let vr := (v >>> r.val) % 2
        let vt := (v >>> t.val) % 2
        let sr := if r.val == 0 then 0 else (s >>> (r.val - 1)) % 2
        let st := if t.val == 0 then 0 else (s >>> (t.val - 1)) % 2
        let lhs := if dir r t then vr else if dir t r then vt else (vr + vt) % 2
        lhs == (sr + st) % 2
  let popEven (s : Nat) : Bool :=
    ((s % 2 + (s >>> 1) % 2 + (s >>> 2) % 2 + (s >>> 3) % 2 + (s >>> 4) % 2) % 2) == 0
  let noOdd := (List.range 32).all fun s =>
    if popEven s then true else (List.range 64).all fun v => !checkSol v s
  let hasNZ := (List.range 32).any fun s =>
    (s != 0) && (List.range 64).any fun v => checkSol v s
  noOdd && hasNZ

-- Check that ONLY (mask=0: 2 cycle graphs) and (mask=4: 2 aut8 graphs) pass!
private def matchesTarget (mask : Fin 7) (c0 c1 c2 : Fin 3) : Bool :=
  let dir := dirFromMask mask c0 c1 c2
  let eqPerm (target : V6 → V6 → Bool) (p : Equiv.Perm V6) : Bool :=
    (List.finRange 6).all fun r => (List.finRange 6).all fun t => dir (p r) (p t) == target r t
  let p12 : Equiv.Perm V6 := Equiv.swap 1 2
  let p12_rev : Equiv.Perm V6 := Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 5 -- swaps P1 <-> P2!
  let p12_45 : Equiv.Perm V6 := Equiv.swap 1 2 * Equiv.swap 4 5
  eqPerm dirCycle p12 || eqPerm dirCycle p12_rev || eqPerm dirAut8 p12 || eqPerm dirAut8 p12_45

private lemma idx2_classification :
    ∀ mask : Fin 7, ∀ c0 c1 c2 : Fin 3,
      checkMaskValid mask c0 c1 c2 = true → matchesTarget mask c0 c1 c2 = true := by decide

-- 4. Pure 10-line algebraic kill of dirAut8!
-- Suppose G : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2 has dirAut8 as its mixed graph,
-- and EVERY even s : V6 → ZMod 2 is realized by some p : Equiv.Perm (V6 × Fin 2) preserving blocks and dirAut8!
-- We prove s 0 + s 1 + s 2 + s 3 = 0 for EVERY realized s, contradicting s = ![0, 0, 0, 1, 0, 1]!
private lemma kill_dirAut8
    (G : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2)
    (hdir : ∀ r t : V6, r ≠ t →
      (dirAut8 r t = true →
        (G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
         G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1)))
    (hreal : ∀ s : V6 → ZMod 2, ∑ r : V6, s r = 0 →
      ∃ (π : Equiv.Perm V6) (v : V6 → Fin 2),
        (∀ r t, dirAut8 (π r) (π t) = dirAut8 r t) ∧
        (∀ r t : V6, ∀ a b : Fin 2,
          G (π r, a + v r) (π t, b + v t) = G (r, a) (t, b) + s r + s t)) :
    False := by
  let s0 : V6 → ZMod 2 := get6 0 0 0 1 0 1
  have hs0_even : ∑ r : V6, s0 r = 0 := by decide
  rcases hreal s0 hs0_even with ⟨π, v, hπdir, hG⟩
  -- Helper: for any r -> t (dirAut8 r t = true), G (π r, 0 + v r) (π t, 0 + v t) = G (π r, 0) (π t, 0) + (v r).val!
  have hflip : ∀ r t : V6, r ≠ t → dirAut8 r t = true →
      G (π r, 0) (π t, 0) + (if v r = 0 then (0 : ZMod 2) else 1) = G (r, 0) (t, 0) + s0 r + s0 t := by
    intro r t hrt hdt
    have hπne : π r ≠ π t := fun h => hrt (π.injective h)
    have hπdt : dirAut8 (π r) (π t) = true := by rw [hπdir, hdt]
    have h1 := hG r t 0 0
    have hprop := hdir (π r) (π t) hπne hπdt
    simp only [zero_add] at h1
    have hvr : v r = 0 ∨ v r = 1 := by generalize v r = x; fin_cases x <;> simp
    have hvt : v t = 0 ∨ v t = 1 := by generalize v t = x; fin_cases x <;> simp
    rcases hvr with hr | hr <;> rcases hvt with ht | ht
    · rw [hr, ht] at h1; simpa [hr] using h1
    · rw [hr, ht] at h1; rw [← hprop.1] at h1; simpa [hr] using h1
    · rw [hr, ht] at h1; rw [hprop.2.2] at h1; simpa [hr] using h1
    · rw [hr, ht] at h1; rw [← hprop.2.1, hprop.2.2] at h1; simpa [hr] using h1
  have hπ_cases :
      (π 5 = 5 ∧ π 4 = 4 ∧ ((π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0)) ∧
        ((π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2))) ∨
      (π 5 = 4 ∧ π 4 = 5 ∧ ((π 0 = 2 ∧ π 1 = 3) ∨ (π 0 = 3 ∧ π 1 = 2)) ∧
        ((π 2 = 0 ∧ π 3 = 1) ∨ (π 2 = 1 ∧ π 3 = 0))) := by
    have h50 : dirAut8 (π 5) (π 0) = true := by rw [hπdir]; decide
    have h51 : dirAut8 (π 5) (π 1) = true := by rw [hπdir]; decide
    have h42 : dirAut8 (π 4) (π 2) = true := by rw [hπdir]; decide
    have h43 : dirAut8 (π 4) (π 3) = true := by rw [hπdir]; decide
    have hne01 : π 0 ≠ π 1 := fun h => by have := π.injective h; exact absurd this (by decide)
    have hne23 : π 2 ≠ π 3 := fun h => by have := π.injective h; exact absurd this (by decide)
    have hne45 : π 4 ≠ π 5 := fun h => by have := π.injective h; exact absurd this (by decide)
    have hout2 : ∀ x y z : V6, y ≠ z → dirAut8 x y = true → dirAut8 x z = true → x = 4 ∨ x = 5 := by decide
    have h4_45 : π 4 = 4 ∨ π 4 = 5 := hout2 (π 4) (π 2) (π 3) hne23 h42 h43
    have h5_45 : π 5 = 4 ∨ π 5 = 5 := hout2 (π 5) (π 0) (π 1) hne01 h50 h51
    have hpair4 : ∀ y z : V6, y ≠ z → dirAut8 4 y = true → dirAut8 4 z = true →
        (y = 2 ∧ z = 3) ∨ (y = 3 ∧ z = 2) := by decide
    have hpair5 : ∀ y z : V6, y ≠ z → dirAut8 5 y = true → dirAut8 5 z = true →
        (y = 0 ∧ z = 1) ∨ (y = 1 ∧ z = 0) := by decide
    rcases h4_45 with h4 | h4 <;> rcases h5_45 with h5 | h5
    · exact absurd (h4.trans h5.symm) hne45
    · rw [h4] at h42 h43; rw [h5] at h50 h51
      exact Or.inl ⟨h5, h4, hpair5 _ _ hne01 h50 h51, hpair4 _ _ hne23 h42 h43⟩
    · rw [h4] at h42 h43; rw [h5] at h50 h51
      exact Or.inr ⟨h5, h4, hpair4 _ _ hne01 h50 h51, hpair5 _ _ hne23 h42 h43⟩
    · exact absurd (h4.trans h5.symm) hne45
  have e50 := hflip 5 0 (by decide) (by decide)
  have e51 := hflip 5 1 (by decide) (by decide)
  have e42 := hflip 4 2 (by decide) (by decide)
  have e43 := hflip 4 3 (by decide) (by decide)
  -- In ALL 8 cases, adding e50 + e51 + e42 + e43 cancels EVERYTHING on LHS and gives s0 0 + s0 1 + s0 2 + s0 3 = 0!
  have hsum_zero : s0 0 + s0 1 + s0 2 + s0 3 = 0 := by
    have hadd : (G (π 5, 0) (π 0, 0) + (if v 5 = 0 then (0 : ZMod 2) else 1)) +
        (G (π 5, 0) (π 1, 0) + (if v 5 = 0 then 0 else 1)) +
        (G (π 4, 0) (π 2, 0) + (if v 4 = 0 then 0 else 1)) +
        (G (π 4, 0) (π 3, 0) + (if v 4 = 0 then 0 else 1)) =
        (G (5, 0) (0, 0) + s0 5 + s0 0) + (G (5, 0) (1, 0) + s0 5 + s0 1) +
        (G (4, 0) (2, 0) + s0 4 + s0 2) + (G (4, 0) (3, 0) + s0 4 + s0 3) := by
      rw [e50, e51, e42, e43]
    have hlhs : G (π 5, 0) (π 0, 0) + G (π 5, 0) (π 1, 0) + G (π 4, 0) (π 2, 0) + G (π 4, 0) (π 3, 0) =
        G (5, 0) (0, 0) + G (5, 0) (1, 0) + G (4, 0) (2, 0) + G (4, 0) (3, 0) := by
      rcases hπ_cases with ⟨h5, h4, h01 | h01, h23 | h23⟩ | ⟨h5, h4, h01 | h01, h23 | h23⟩ <;>
        (rw [h5, h4, h01.1, h01.2, h23.1, h23.2]; try ring)
    have h1 : G (π 5, 0) (π 0, 0) + G (π 5, 0) (π 1, 0) + G (π 4, 0) (π 2, 0) + G (π 4, 0) (π 3, 0) =
        (G (5, 0) (0, 0) + G (5, 0) (1, 0) + G (4, 0) (2, 0) + G (4, 0) (3, 0)) + (s0 0 + s0 1 + s0 2 + s0 3) := by
      calc G (π 5, 0) (π 0, 0) + G (π 5, 0) (π 1, 0) + G (π 4, 0) (π 2, 0) + G (π 4, 0) (π 3, 0)
          = (G (π 5, 0) (π 0, 0) + (if v 5 = 0 then (0 : ZMod 2) else 1)) +
            (G (π 5, 0) (π 1, 0) + (if v 5 = 0 then 0 else 1)) +
            (G (π 4, 0) (π 2, 0) + (if v 4 = 0 then 0 else 1)) +
            (G (π 4, 0) (π 3, 0) + (if v 4 = 0 then 0 else 1)) := by
              have h5a := z2_add_self (if v 5 = 0 then (0 : ZMod 2) else 1)
              have h4a := z2_add_self (if v 4 = 0 then (0 : ZMod 2) else 1)
              calc _ = _ + ((if v 5 = 0 then (0 : ZMod 2) else 1) + (if v 5 = 0 then 0 else 1)) +
                    ((if v 4 = 0 then (0 : ZMod 2) else 1) + (if v 4 = 0 then 0 else 1)) := by
                      rw [h5a, h4a, add_zero, add_zero]
                _ = _ := by ring
        _ = (G (5, 0) (0, 0) + s0 5 + s0 0) + (G (5, 0) (1, 0) + s0 5 + s0 1) +
            (G (4, 0) (2, 0) + s0 4 + s0 2) + (G (4, 0) (3, 0) + s0 4 + s0 3) := hadd
        _ = (G (5, 0) (0, 0) + G (5, 0) (1, 0) + G (4, 0) (2, 0) + G (4, 0) (3, 0)) +
            (s0 0 + s0 1 + s0 2 + s0 3) + (s0 5 + s0 5) + (s0 4 + s0 4) := by ring
        _ = _ := by rw [z2_add_self, z2_add_self, add_zero, add_zero]
    rw [hlhs] at h1
    exact add_left_cancel (h1.symm.trans (add_zero _).symm)
  have hsum_one : s0 0 + s0 1 + s0 2 + s0 3 = 1 := by decide
  rw [hsum_one] at hsum_zero
  exact absurd hsum_zero (by decide)

-- Helper combinators for dirCycle at top level so `decide` has zero free variables!
private def cycB1 (r : V6) : V6 := match r.val / 2 with | 0 => 2 | 1 => 4 | _ => 0
private def cycB2 (r : V6) : V6 := match r.val / 2 with | 0 => 3 | 1 => 5 | _ => 1
private def cycMate (r : V6) : V6 := match r.val with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4
private def cycC0 (k : Fin 3) : V6 := ⟨2 * k.val, by omega⟩
private def cycC1 (k : Fin 3) : V6 := ⟨2 * k.val + 1, by omega⟩
private def cycNxt (k : Fin 3) : Fin 3 := ⟨(k.val + 1) % 3, Nat.mod_lt _ (by omega)⟩

private lemma cycB1_ne : ∀ r : V6, r ≠ cycB1 r := by decide
private lemma cycB2_ne : ∀ r : V6, r ≠ cycB2 r := by decide
private lemma cycB1_dir : ∀ r : V6, dirCycle r (cycB1 r) = true := by decide
private lemma cycB2_dir : ∀ r : V6, dirCycle r (cycB2 r) = true := by decide
private lemma cycB1_ne_B2 : ∀ r : V6, cycB1 r ≠ cycB2 r := by decide
private lemma cycC0_ne_C1 : ∀ i : Fin 3, cycC0 i ≠ cycC1 i := by decide
private lemma cycC0_dir_f : ∀ i : Fin 3, dirCycle (cycC0 i) (cycC1 i) = false := by decide
private lemma cycC1_dir_f : ∀ i : Fin 3, dirCycle (cycC1 i) (cycC0 i) = false := by decide
private lemma cycC0_ne_nxt : ∀ i : Fin 3, cycC0 i ≠ cycC0 (cycNxt i) := by decide
private lemma cycC1_ne_nxt : ∀ i : Fin 3, cycC1 i ≠ cycC0 (cycNxt i) := by decide
private lemma cycC0_dir_nxt : ∀ i : Fin 3, dirCycle (cycC0 i) (cycC0 (cycNxt i)) = true := by decide
private lemma cycC1_dir_nxt : ∀ i : Fin 3, dirCycle (cycC1 i) (cycC0 (cycNxt i)) = true := by decide
private lemma cycB12_C0 : ∀ r : Fin 3, cycB1 (cycC0 r) = cycC0 (cycNxt r) ∧ cycB2 (cycC0 r) = cycC1 (cycNxt r) := by decide
private lemma cycB12_C1 : ∀ r : Fin 3, cycB1 (cycC1 r) = cycC0 (cycNxt r) ∧ cycB2 (cycC1 r) = cycC1 (cycNxt r) := by decide

private lemma cyc_blocks_eq (π : Equiv.Perm V6) (hπ : ∀ r t, dirCycle (π r) (π t) = dirCycle r t) (r : V6) :
    ({π (cycB1 r), π (cycB2 r)} : Finset V6) = {cycB1 (π r), cycB2 (π r)} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hiff : ∀ u y : V6, dirCycle u y = true ↔ y = cycB1 u ∨ y = cycB2 u := by decide
  have hx : x = π (cycB1 r) ∨ x = π (cycB2 r) ↔ dirCycle (π r) x = true := by
    have h1 : dirCycle (π r) x = dirCycle r (π⁻¹ x) := by
      simpa [Equiv.apply_symm_apply] using hπ r (π⁻¹ x)
    rw [h1, hiff]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro (h | h) <;> [left; right] <;> exact (Equiv.symm_apply_eq π).mp h
  exact hx.trans (hiff (π r) x)

private lemma cyc_shift_eq (π : Equiv.Perm V6) (hπ : ∀ r t, dirCycle (π r) (π t) = dirCycle r t) (i : Fin 3) :
    ({π (cycC0 i), π (cycC1 i)} : Finset V6) =
      {cycC0 ⟨(i.val + (π 0).val / 2) % 3, Nat.mod_lt _ (by omega)⟩,
       cycC1 ⟨(i.val + (π 0).val / 2) % 3, Nat.mod_lt _ (by omega)⟩} := by
  have h01 : dirCycle (π 0) (π 2) = true := by rw [hπ]; decide
  have h12 : dirCycle (π 2) (π 4) = true := by rw [hπ]; decide
  have hmate : ∀ a b : V6, a ≠ b → dirCycle a b = false → dirCycle b a = false → b = cycMate a := by decide
  have h0m : π 1 = cycMate (π 0) :=
    hmate _ _ (fun h => absurd (π.injective h) (by decide)) (by rw [hπ]; decide) (by rw [hπ]; decide)
  have h2m : π 3 = cycMate (π 2) :=
    hmate _ _ (fun h => absurd (π.injective h) (by decide)) (by rw [hπ]; decide) (by rw [hπ]; decide)
  have h4m : π 5 = cycMate (π 4) :=
    hmate _ _ (fun h => absurd (π.injective h) (by decide)) (by rw [hπ]; decide) (by rw [hπ]; decide)
  have hpair : ∀ x : V6, ({x, cycMate x} : Finset V6) = {cycC0 ⟨x.val / 2, by omega⟩, cycC1 ⟨x.val / 2, by omega⟩} := by
    intro x; fin_cases x <;> decide
  have hstep1 : ∀ a b : V6, dirCycle a b = true → b.val / 2 = (1 + a.val / 2) % 3 := by decide
  have hstep2 : ∀ a b c : V6, dirCycle a b = true → dirCycle b c = true → c.val / 2 = (2 + a.val / 2) % 3 := by decide
  fin_cases i
  · change ({π 0, π 1} : Finset V6) = _
    rw [h0m, hpair (π 0)]
    have hfin : (⟨(π 0).val / 2, by omega⟩ : Fin 3) = ⟨(0 + (π 0).val / 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
      ext; simp; omega
    rw [hfin]
  · change ({π 2, π 3} : Finset V6) = _
    rw [h2m, hpair (π 2)]
    have hfin : (⟨(π 2).val / 2, by omega⟩ : Fin 3) = ⟨(1 + (π 0).val / 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
      ext; exact hstep1 (π 0) (π 2) h01
    rw [hfin]
  · change ({π 4, π 5} : Finset V6) = _
    rw [h4m, hpair (π 4)]
    have hfin : (⟨(π 4).val / 2, by omega⟩ : Fin 3) = ⟨(2 + (π 0).val / 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
      ext; exact hstep2 (π 0) (π 2) (π 4) h01 h12
    rw [hfin]

private lemma cyc_dir_edge
    (G : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2)
    (hdir : ∀ r t : V6, r ≠ t →
      (dirCycle r t = true →
        (G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
         G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1)) ∧
      (dirCycle r t = false → dirCycle t r = false →
        (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
         G (r, 1) (t, 1) = G (r, 0) (t, 0))))
    (s0 : V6 → ZMod 2) (p : Equiv.Perm V6) (u : V6 → Fin 2)
    (hp : ∀ r t, dirCycle (p r) (p t) = dirCycle r t)
    (hGp : ∀ r t : V6, ∀ a b : Fin 2, G (p r, a + u r) (p t, b + u t) = G (r, a) (t, b) + s0 r + s0 t)
    (r t : V6) (hrt : r ≠ t) (hdt : dirCycle r t = true) :
    G (p r, 0) (p t, 0) + (if u r = 0 then (0 : ZMod 2) else 1) = G (r, 0) (t, 0) + s0 r + s0 t := by
  have h1 := hGp r t 0 0
  have hprop := (hdir (p r) (p t) (fun h => hrt (p.injective h))).1 (by rw [hp, hdt])
  simp only [zero_add] at h1
  have hur : u r = 0 ∨ u r = 1 := by generalize u r = x; fin_cases x <;> simp
  have hut : u t = 0 ∨ u t = 1 := by generalize u t = x; fin_cases x <;> simp
  rcases hur with hr | hr <;> rcases hut with ht | ht
  · rw [hr, ht] at h1; simpa [hr] using h1
  · rw [hr, ht] at h1; rw [← hprop.1] at h1; simpa [hr] using h1
  · rw [hr, ht] at h1; rw [hprop.2.2] at h1; simpa [hr] using h1
  · rw [hr, ht] at h1; rw [← hprop.2.1, hprop.2.2] at h1; simpa [hr] using h1

private lemma cyc_peq
    (G : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2)
    (hdir : ∀ r t : V6, r ≠ t →
      (dirCycle r t = true →
        (G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
         G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1)) ∧
      (dirCycle r t = false → dirCycle t r = false →
        (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
         G (r, 1) (t, 1) = G (r, 0) (t, 0))))
    (s0 : V6 → ZMod 2) (p : Equiv.Perm V6) (u : V6 → Fin 2)
    (hp : ∀ r t, dirCycle (p r) (p t) = dirCycle r t)
    (hGp : ∀ r t : V6, ∀ a b : Fin 2, G (p r, a + u r) (p t, b + u t) = G (r, a) (t, b) + s0 r + s0 t)
    (r : V6) :
    s0 (cycB1 r) + s0 (cycB2 r) =
      (G (r, 0) (cycB1 r, 0) + G (r, 0) (cycB2 r, 0)) +
      (G (p r, 0) (cycB1 (p r), 0) + G (p r, 0) (cycB2 (p r), 0)) := by
  have e1 := cyc_dir_edge G hdir s0 p u hp hGp r (cycB1 r) (cycB1_ne r) (cycB1_dir r)
  have e2 := cyc_dir_edge G hdir s0 p u hp hGp r (cycB2 r) (cycB2_ne r) (cycB2_dir r)
  have hbl := cyc_blocks_eq p hp r
  have hpne : p (cycB1 r) ≠ p (cycB2 r) := fun h => cycB1_ne_B2 r (p.injective h)
  have hsum_G : G (p r, 0) (p (cycB1 r), 0) + G (p r, 0) (p (cycB2 r), 0) =
      G (p r, 0) (cycB1 (p r), 0) + G (p r, 0) (cycB2 (p r), 0) := by
    have hm1 : p (cycB1 r) ∈ ({cycB1 (p r), cycB2 (p r)} : Finset V6) := hbl ▸ Finset.mem_insert_self _ _
    have hm2 : p (cycB2 r) ∈ ({cycB1 (p r), cycB2 (p r)} : Finset V6) := hbl ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hpne
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
    · exact absurd (h1.trans h2.symm) hpne
  set f := if u r = 0 then (0 : ZMod 2) else 1
  set g1 := G (p r, 0) (p (cycB1 r), 0)
  set g2 := G (p r, 0) (p (cycB2 r), 0)
  set a1 := G (r, 0) (cycB1 r, 0)
  set a2 := G (r, 0) (cycB2 r, 0)
  have hadd : (g1 + f) + (g2 + f) = (a1 + s0 r + s0 (cycB1 r)) + (a2 + s0 r + s0 (cycB2 r)) := by
    rw [e1, e2]
  have hL : (g1 + f) + (g2 + f) = g1 + g2 := by
    calc (g1 + f) + (g2 + f) = (g1 + g2) + (f + f) := by ring
      _ = g1 + g2 := by rw [z2_add_self, add_zero]
  have hR : (a1 + s0 r + s0 (cycB1 r)) + (a2 + s0 r + s0 (cycB2 r)) =
      (a1 + a2) + (s0 (cycB1 r) + s0 (cycB2 r)) := by
    calc _ = (a1 + a2) + (s0 (cycB1 r) + s0 (cycB2 r)) + (s0 r + s0 r) := by ring
      _ = _ := by rw [z2_add_self, add_zero]
  rw [hL, hsum_G, hR] at hadd
  calc s0 (cycB1 r) + s0 (cycB2 r)
      = ((a1 + a2) + (a1 + a2)) + (s0 (cycB1 r) + s0 (cycB2 r)) := by rw [z2_add_self, zero_add]
    _ = (a1 + a2) + ((a1 + a2) + (s0 (cycB1 r) + s0 (cycB2 r))) := by ring
    _ = (a1 + a2) + (G (p r, 0) (cycB1 (p r), 0) + G (p r, 0) (cycB2 (p r), 0)) := by rw [← hadd]

private lemma cyc_tau_eq
    (G : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2)
    (hGsym : ∀ a b, G a b = G b a)
    (hdir : ∀ r t : V6, r ≠ t →
      (dirCycle r t = true →
        (G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
         G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1)) ∧
      (dirCycle r t = false → dirCycle t r = false →
        (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
         G (r, 1) (t, 1) = G (r, 0) (t, 0))))
    (s0 : V6 → ZMod 2) (p : Equiv.Perm V6) (u : V6 → Fin 2)
    (hp : ∀ r t, dirCycle (p r) (p t) = dirCycle r t)
    (hGp : ∀ r t : V6, ∀ a b : Fin 2, G (p r, a + u r) (p t, b + u t) = G (r, a) (t, b) + s0 r + s0 t)
    (i : Fin 3) :
    let j : Fin 3 := ⟨(i.val + (p 0).val / 2) % 3, Nat.mod_lt _ (by omega)⟩
    let w := cycC0 (cycNxt i)
    G (cycC0 j, 0) (p w, 0) + G (cycC1 j, 0) (p w, 0) =
      (G (cycC0 i, 0) (w, 0) + G (cycC1 i, 0) (w, 0)) +
      G (cycC0 i, 0) (cycC1 i, 0) + G (cycC0 j, 0) (cycC1 j, 0) := by
  intro j w
  have hsh := cyc_shift_eq p hp i
  have hpne_i : p (cycC0 i) ≠ p (cycC1 i) := fun h => cycC0_ne_C1 i (p.injective h)
  have hm0 : p (cycC0 i) ∈ ({cycC0 j, cycC1 j} : Finset V6) := hsh ▸ Finset.mem_insert_self _ _
  have hm1 : p (cycC1 i) ∈ ({cycC0 j, cycC1 j} : Finset V6) := hsh ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  set f0 := if u (cycC0 i) = 0 then (0 : ZMod 2) else 1
  set f1 := if u (cycC1 i) = 0 then (0 : ZMod 2) else 1
  set Gi := G (cycC0 i, 0) (cycC1 i, 0)
  set Gj := G (cycC0 j, 0) (cycC1 j, 0)
  have hund : f0 + f1 + Gj = Gi + s0 (cycC0 i) + s0 (cycC1 i) := by
    have h1 := hGp (cycC0 i) (cycC1 i) 0 0
    have hf1 : dirCycle (p (cycC0 i)) (p (cycC1 i)) = false := by rw [hp]; exact cycC0_dir_f i
    have hf2 : dirCycle (p (cycC1 i)) (p (cycC0 i)) = false := by rw [hp]; exact cycC1_dir_f i
    have hprop := (hdir (p (cycC0 i)) (p (cycC1 i)) hpne_i).2 hf1 hf2
    have hGpair : G (p (cycC0 i), 0) (p (cycC1 i), 0) = Gj := by
      rcases hm0 with h0 | h0 <;> rcases hm1 with h1' | h1'
      · exact absurd (h0.trans h1'.symm) hpne_i
      · rw [h0, h1']
      · rw [h0, h1', hGsym]
      · exact absurd (h0.trans h1'.symm) hpne_i
    simp only [zero_add] at h1
    have hu0c : u (cycC0 i) = 0 ∨ u (cycC0 i) = 1 := by generalize u (cycC0 i) = x; fin_cases x <;> simp
    have hu1c : u (cycC1 i) = 0 ∨ u (cycC1 i) = 1 := by generalize u (cycC1 i) = x; fin_cases x <;> simp
    rcases hu0c with ha | ha <;> rcases hu1c with hb | hb
    · have hf0 : f0 = 0 := if_pos ha
      have hf1' : f1 = 0 := if_pos hb
      rw [ha, hb, hGpair] at h1; rw [hf0, hf1', zero_add, zero_add]; exact h1
    · have hf0 : f0 = 0 := if_pos ha
      have hf1' : f1 = 1 := if_neg (by rw [hb]; decide)
      rw [ha, hb, hprop.1, hGpair] at h1; rw [hf0, hf1', zero_add, add_comm]; exact h1
    · have hf0 : f0 = 1 := if_neg (by rw [ha]; decide)
      have hf1' : f1 = 0 := if_pos hb
      rw [ha, hb, hprop.2.1, hGpair] at h1; rw [hf0, hf1', add_zero, add_comm]; exact h1
    · have hf0 : f0 = 1 := if_neg (by rw [ha]; decide)
      have hf1' : f1 = 1 := if_neg (by rw [hb]; decide)
      rw [ha, hb, hprop.2.2, hGpair] at h1; rw [hf0, hf1', z2_one_add_one, zero_add]; exact h1
  have e0 := cyc_dir_edge G hdir s0 p u hp hGp (cycC0 i) w (cycC0_ne_nxt i) (cycC0_dir_nxt i)
  have e1 := cyc_dir_edge G hdir s0 p u hp hGp (cycC1 i) w (cycC1_ne_nxt i) (cycC1_dir_nxt i)
  have htau_p : G (p (cycC0 i), 0) (p w, 0) + G (p (cycC1 i), 0) (p w, 0) =
      G (cycC0 j, 0) (p w, 0) + G (cycC1 j, 0) (p w, 0) := by
    rcases hm0 with h0 | h0 <;> rcases hm1 with h1' | h1'
    · exact absurd (h0.trans h1'.symm) hpne_i
    · rw [h0, h1']
    · rw [h0, h1', add_comm]
    · exact absurd (h0.trans h1'.symm) hpne_i
  set p0 := G (p (cycC0 i), 0) (p w, 0)
  set p1 := G (p (cycC1 i), 0) (p w, 0)
  set a0 := G (cycC0 i, 0) (w, 0)
  set a1 := G (cycC1 i, 0) (w, 0)
  have hsum_e : (p0 + f0) + (p1 + f1) = (a0 + s0 (cycC0 i) + s0 w) + (a1 + s0 (cycC1 i) + s0 w) := by
    rw [e0, e1]
  have hadd_all : (p0 + f0) + (p1 + f1) + (f0 + f1 + Gj) =
      (a0 + s0 (cycC0 i) + s0 w) + (a1 + s0 (cycC1 i) + s0 w) + (Gi + s0 (cycC0 i) + s0 (cycC1 i)) := by
    rw [hsum_e, hund]
  have hL : (p0 + f0) + (p1 + f1) + (f0 + f1 + Gj) = (p0 + p1) + Gj := by
    calc _ = (p0 + p1) + Gj + (f0 + f0) + (f1 + f1) := by ring
      _ = (p0 + p1) + Gj := by rw [z2_add_self, z2_add_self, add_zero, add_zero]
  have hR : (a0 + s0 (cycC0 i) + s0 w) + (a1 + s0 (cycC1 i) + s0 w) + (Gi + s0 (cycC0 i) + s0 (cycC1 i)) =
      (a0 + a1) + Gi := by
    calc _ = (a0 + a1) + Gi + (s0 (cycC0 i) + s0 (cycC0 i)) + (s0 (cycC1 i) + s0 (cycC1 i)) + (s0 w + s0 w) := by ring
      _ = (a0 + a1) + Gi := by rw [z2_add_self, z2_add_self, z2_add_self, add_zero, add_zero, add_zero]
  rw [hL, hR, htau_p] at hadd_all
  calc G (cycC0 j, 0) (p w, 0) + G (cycC1 j, 0) (p w, 0)
      = (G (cycC0 j, 0) (p w, 0) + G (cycC1 j, 0) (p w, 0)) + (Gj + Gj) := by rw [z2_add_self, add_zero]
    _ = ((G (cycC0 j, 0) (p w, 0) + G (cycC1 j, 0) (p w, 0)) + Gj) + Gj := by ring
    _ = ((a0 + a1) + Gi) + Gj := by rw [hadd_all]
    _ = (a0 + a1) + Gi + Gj := by ring

-- 5. Pure unified algebraic kill of dirCycle (P0 -> P1 -> P2 -> P0)!
private lemma kill_dirCycle
    (G : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2)
    (hGsym : ∀ a b, G a b = G b a)
    (hdir : ∀ r t : V6, r ≠ t →
      (dirCycle r t = true →
        (G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
         G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1)) ∧
      (dirCycle r t = false → dirCycle t r = false →
        (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
         G (r, 1) (t, 1) = G (r, 0) (t, 0))))
    (hreal : ∀ s : V6 → ZMod 2, ∑ r : V6, s r = 0 →
      ∃ (π : Equiv.Perm V6) (v : V6 → Fin 2),
        (∀ r t, dirCycle (π r) (π t) = dirCycle r t) ∧
        (∀ r t : V6, ∀ a b : Fin 2,
          G (π r, a + v r) (π t, b + v t) = G (r, a) (t, b) + s r + s t)) :
    False := by
  let sig (r : V6) : ZMod 2 := G (r, 0) (cycB1 r, 0) + G (r, 0) (cycB2 r, 0)
  let tau (k : Fin 3) (w : V6) : ZMod 2 := G (cycC0 k, 0) (w, 0) + G (cycC1 k, 0) (w, 0)
  have hsame_triple : ∀ (s s' : V6 → ZMod 2) (π π' : Equiv.Perm V6) (v v' : V6 → Fin 2),
      ∑ r : V6, s r = 0 → ∑ r : V6, s' r = 0 →
      (∀ r t, dirCycle (π r) (π t) = dirCycle r t) →
      (∀ r t, dirCycle (π' r) (π' t) = dirCycle r t) →
      (∀ r t : V6, ∀ a b : Fin 2, G (π r, a + v r) (π t, b + v t) = G (r, a) (t, b) + s r + s t) →
      (∀ r t : V6, ∀ a b : Fin 2, G (π' r, a + v' r) (π' t, b + v' t) = G (r, a) (t, b) + s' r + s' t) →
      (π 0).val / 2 = (π' 0).val / 2 →
      (s 0 + s 1 = s' 0 + s' 1 ∧ s 2 + s 3 = s' 2 + s' 3 ∧ s 4 + s 5 = s' 4 + s' 5) := by
    intro s s' π π' v v' hse hs'e hπ hπ' hG hG' hk
    have hstep_i : ∀ i : Fin 3,
        (s (cycC0 (cycNxt i)) + s (cycC1 (cycNxt i)) = s' (cycC0 (cycNxt i)) + s' (cycC1 (cycNxt i))) ∨
        (s (cycC0 (cycNxt (cycNxt i))) + s (cycC1 (cycNxt (cycNxt i))) = s' (cycC0 (cycNxt (cycNxt i))) + s' (cycC1 (cycNxt (cycNxt i)))) := by
      intro i
      let j : Fin 3 := ⟨(i.val + (π 0).val / 2) % 3, Nat.mod_lt _ (by omega)⟩
      have hsh1 := cyc_shift_eq π hπ i
      have hsh2 := cyc_shift_eq π' hπ' i
      have hjn : (⟨(i.val + (π' 0).val / 2) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = j := by
        ext; simp [j, hk]
      rw [hjn] at hsh2
      by_cases hsig : sig (cycC0 j) = sig (cycC1 j)
      · left
        have hm1 : π (cycC0 i) ∈ ({cycC0 j, cycC1 j} : Finset V6) := hsh1 ▸ Finset.mem_insert_self _ _
        have hm2 : π' (cycC0 i) ∈ ({cycC0 j, cycC1 j} : Finset V6) := hsh2 ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        have hseq : sig (π (cycC0 i)) = sig (π' (cycC0 i)) := by
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> simp [h1, h2, hsig]
        have he1 := cyc_peq G hdir s π v hπ hG (cycC0 i)
        have he2 := cyc_peq G hdir s' π' v' hπ' hG' (cycC0 i)
        rw [(cycB12_C0 i).1, (cycB12_C0 i).2] at he1 he2
        exact he1.trans (by change _ + sig (π (cycC0 i)) = _; rw [hseq]; exact he2.symm)
      · right
        have htau_ne : tau j (cycC0 (cycNxt j)) ≠ tau j (cycC1 (cycNxt j)) := by
          intro heq
          have hsum : tau j (cycC0 (cycNxt j)) + tau j (cycC1 (cycNxt j)) = sig (cycC0 j) + sig (cycC1 j) := by
            simp only [tau, sig, (cycB12_C0 j).1, (cycB12_C0 j).2, (cycB12_C1 j).1, (cycB12_C1 j).2]; ring
          rw [heq, z2_add_self] at hsum
          apply hsig
          calc sig (cycC0 j) = (sig (cycC0 j) + sig (cycC1 j)) + sig (cycC1 j) := by rw [add_assoc, z2_add_self, add_zero]
            _ = sig (cycC1 j) := by rw [← hsum, zero_add]
        have hsh_n1 := cyc_shift_eq π hπ (cycNxt i)
        have hsh_n2 := cyc_shift_eq π' hπ' (cycNxt i)
        have hnxtj : (⟨((cycNxt i).val + (π 0).val / 2) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = cycNxt j := by
          ext; simp [cycNxt, j]; omega
        have hnxtj' : (⟨((cycNxt i).val + (π' 0).val / 2) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = cycNxt j := by
          rw [← hk]; exact hnxtj
        rw [hnxtj] at hsh_n1; rw [hnxtj'] at hsh_n2
        have hm1 : π (cycC0 (cycNxt i)) ∈ ({cycC0 (cycNxt j), cycC1 (cycNxt j)} : Finset V6) := hsh_n1 ▸ Finset.mem_insert_self _ _
        have hm2 : π' (cycC0 (cycNxt i)) ∈ ({cycC0 (cycNxt j), cycC1 (cycNxt j)} : Finset V6) := hsh_n2 ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        have ht1 := cyc_tau_eq G hGsym hdir s π v hπ hG i
        have ht2 := cyc_tau_eq G hGsym hdir s' π' v' hπ' hG' i
        dsimp only at ht1 ht2
        rw [hjn] at ht2
        have hteq : tau j (π (cycC0 (cycNxt i))) = tau j (π' (cycC0 (cycNxt i))) := ht1.trans ht2.symm
        have hpeq_v : π (cycC0 (cycNxt i)) = π' (cycC0 (cycNxt i)) := by
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          · rw [h1, h2]
          · rw [h1, h2] at hteq; exact absurd hteq htau_ne
          · rw [h1, h2] at hteq; exact absurd hteq.symm htau_ne
          · rw [h1, h2]
        have he1 := cyc_peq G hdir s π v hπ hG (cycC0 (cycNxt i))
        have he2 := cyc_peq G hdir s' π' v' hπ' hG' (cycC0 (cycNxt i))
        rw [(cycB12_C0 (cycNxt i)).1, (cycB12_C0 (cycNxt i)).2] at he1 he2
        rw [he1, he2, hpeq_v]
    have h0 := hstep_i 0
    have h1 := hstep_i 1
    have h2 := hstep_i 2
    change (s 2 + s 3 = s' 2 + s' 3) ∨ (s 4 + s 5 = s' 4 + s' 5) at h0
    change (s 4 + s 5 = s' 4 + s' 5) ∨ (s 0 + s 1 = s' 0 + s' 1) at h1
    change (s 0 + s 1 = s' 0 + s' 1) ∨ (s 2 + s 3 = s' 2 + s' 3) at h2
    have htot1 : (s 0 + s 1) + (s 2 + s 3) + (s 4 + s 5) = 0 := by
      have : ∑ r : V6, s r = (s 0 + s 1) + (s 2 + s 3) + (s 4 + s 5) := by
        rw [Fin.sum_univ_six]; ring
      rw [← this, hse]
    have htot2 : (s' 0 + s' 1) + (s' 2 + s' 3) + (s' 4 + s' 5) = 0 := by
      have : ∑ r : V6, s' r = (s' 0 + s' 1) + (s' 2 + s' 3) + (s' 4 + s' 5) := by
        rw [Fin.sum_univ_six]; ring
      rw [← this, hs'e]
    have hthird : ∀ a b c a' b' c' : ZMod 2, a + b + c = 0 → a' + b' + c' = 0 →
        a = a' → b = b' → c = c' := fun a b c a' b' c' h1 h2 ha hb => by
      subst ha; subst hb
      exact add_left_cancel (h1.trans h2.symm)
    rcases h0 with p1 | p2 <;> rcases h1 with p2' | p0 <;> rcases h2 with p0' | p1'
    · exact ⟨hthird _ _ _ _ _ _ (by rw [← htot1]; ring) (by rw [← htot2]; ring) p1 p2', p1, p2'⟩
    · exact ⟨hthird _ _ _ _ _ _ (by rw [← htot1]; ring) (by rw [← htot2]; ring) p1 p2', p1, p2'⟩
    · exact ⟨p0, p1, hthird _ _ _ _ _ _ htot1 htot2 p0 p1⟩
    · exact ⟨p0, p1, hthird _ _ _ _ _ _ htot1 htot2 p0 p1⟩
    · exact ⟨p0', hthird _ _ _ _ _ _ (by rw [← htot1]; ring) (by rw [← htot2]; ring) p0' p2, p2⟩
    · exact ⟨hthird _ _ _ _ _ _ (by rw [← htot1]; ring) (by rw [← htot2]; ring) p1' p2, p1', p2⟩
    · exact ⟨p0, hthird _ _ _ _ _ _ (by rw [← htot1]; ring) (by rw [← htot2]; ring) p0 p2, p2⟩
    · exact ⟨p0, p1', p2⟩
  let sA : V6 → ZMod 2 := get6 0 0 0 0 0 0
  let sB : V6 → ZMod 2 := get6 1 0 1 0 0 0
  let sC : V6 → ZMod 2 := get6 1 0 0 0 1 0
  let sD : V6 → ZMod 2 := get6 0 0 1 0 1 0
  rcases hreal sA (by decide) with ⟨πA, vA, hπA, hGA⟩
  rcases hreal sB (by decide) with ⟨πB, vB, hπB, hGB⟩
  rcases hreal sC (by decide) with ⟨πC, vC, hπC, hGC⟩
  rcases hreal sD (by decide) with ⟨πD, vD, hπD, hGD⟩
  have hkA : (πA 0).val / 2 < 3 := by omega
  have hkB : (πB 0).val / 2 < 3 := by omega
  have hkC : (πC 0).val / 2 < 3 := by omega
  have hkD : (πD 0).val / 2 < 3 := by omega
  have hpig :
      (πA 0).val / 2 = (πB 0).val / 2 ∨ (πA 0).val / 2 = (πC 0).val / 2 ∨
      (πA 0).val / 2 = (πD 0).val / 2 ∨ (πB 0).val / 2 = (πC 0).val / 2 ∨
      (πB 0).val / 2 = (πD 0).val / 2 ∨ (πC 0).val / 2 = (πD 0).val / 2 := by omega
  rcases hpig with h | h | h | h | h | h
  · have := hsame_triple sA sB πA πB vA vB (by decide) (by decide) hπA hπB hGA hGB h; revert this; decide
  · have := hsame_triple sA sC πA πC vA vC (by decide) (by decide) hπA hπC hGA hGC h; revert this; decide
  · have := hsame_triple sA sD πA πD vA vD (by decide) (by decide) hπA hπD hGA hGD h; revert this; decide
  · have := hsame_triple sB sC πB πC vB vC (by decide) (by decide) hπB hπC hGB hGC h; revert this; decide
  · have := hsame_triple sB sD πB πD vB vD (by decide) (by decide) hπB hπD hGB hGD h; revert this; decide
  · have := hsame_triple sC sD πC πD vC vD (by decide) (by decide) hπC hπD hGC hGD h; revert this; decide

private def encode4 (a b : ZMod 2) : Fin 4 :=
  ⟨a.val + 2 * b.val, by have := a.val_lt; have := b.val_lt; omega⟩

private lemma z2_ne_add_one (a : ZMod 2) : a ≠ a + 1 := by
  rcases z2_cases a with rfl | rfl <;> decide
private lemma z2_six_smul (c : ZMod 2) : (6 : ℕ) • c = 0 := by
  rcases z2_cases c with rfl | rfl <;> decide
private lemma perm6_apply_inv (p : Equiv.Perm V6) (x : V6) : p (p⁻¹ x) = x := p.apply_symm_apply x
private lemma perm6_inv_apply (p : Equiv.Perm V6) (x : V6) : p⁻¹ (p x) = x := p.symm_apply_apply x
private lemma perm62_apply_inv (p : Equiv.Perm (V6 × Fin 2)) (x : V6 × Fin 2) : p (p⁻¹ x) = x := p.apply_symm_apply x
private lemma perm62_inv_apply (p : Equiv.Perm (V6 × Fin 2)) (x : V6 × Fin 2) : p⁻¹ (p x) = x := p.symm_apply_apply x
private lemma dirCycle_diag (r : V6) : dirCycle r r = false := by revert r; decide
private lemma sum_pow2_6 : ∑ r : V6, 1 * 2 ^ r.val = 63 := by decide
private lemma sum_pow2_5 : ∑ i : Fin 5, 1 * 2 ^ i.val = 31 := by decide
private lemma z2_val_le_one (a : ZMod 2) : a.val ≤ 1 := by rcases z2_cases a with rfl | rfl <;> decide
private lemma fin4_xor_encode4 (a1 a2 b1 b2 : ZMod 2) :
    xor4 (encode4 a1 a2) (encode4 b1 b2) = encode4 (a1 + b1) (a2 + b2) := by
  rcases z2_cases a1 with rfl | rfl <;> rcases z2_cases a2 with rfl | rfl <;>
  rcases z2_cases b1 with rfl | rfl <;> rcases z2_cases b2 with rfl | rfl <;> rfl
private lemma fin4_s1_iff (a b : ZMod 2) :
    a = 1 ↔ encode4 a b = 1 ∨ encode4 a b = 3 := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;> decide
private lemma fin4_s2_iff (a b : ZMod 2) :
    b = 1 ↔ encode4 a b = 2 ∨ encode4 a b = 3 := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;> decide
private lemma fin4_s12_iff (a b : ZMod 2) :
    a + b = 1 ↔ encode4 a b = 1 ∨ encode4 a b = 2 := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;> decide
private lemma fin4_shift_iff (a b c1 c2 : ZMod 2) (k : Fin 4) :
    encode4 (a + c1) (b + c2) = k ↔ encode4 a b = xor4 k (encode4 c1 c2) := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
  rcases z2_cases c1 with rfl | rfl <;> rcases z2_cases c2 with rfl | rfl <;>
  fin_cases k <;> decide
private lemma s3111_cnt0 : (Finset.univ.filter (fun r : V6 => s3111 r = 0)).card = 3 := by decide
private lemma s3111_cnt1 : (Finset.univ.filter (fun r : V6 => s3111 r = 1)).card = 1 := by decide
private lemma s3111_cnt2 : (Finset.univ.filter (fun r : V6 => s3111 r = 2)).card = 1 := by decide
private lemma s3111_cnt3 : (Finset.univ.filter (fun r : V6 => s3111 r = 3)).card = 1 := by decide
private lemma s2220_cnt0 : (Finset.univ.filter (fun r : V6 => s2220 r = 0)).card = 0 := by decide
private lemma s2220_cnt1 : (Finset.univ.filter (fun r : V6 => s2220 r = 1)).card = 2 := by decide
private lemma s2220_cnt2 : (Finset.univ.filter (fun r : V6 => s2220 r = 2)).card = 2 := by decide
private lemma s2220_cnt3 : (Finset.univ.filter (fun r : V6 => s2220 r = 3)).card = 2 := by decide
private lemma dir_of_dv223311 : ∀ a b : V6, a ≠ b →
    ∀ x y : Bool, (x = true → y = false) →
    (let τ : Equiv.Perm V6 := Equiv.swap (2 : V6) 4 * Equiv.swap (3 : V6) 5
     if x then get6 (2 : Fin 4) 2 3 3 1 1 (τ a) else if y then get6 2 2 3 3 1 1 (τ b)
       else xor4 (get6 2 2 3 3 1 1 (τ a)) (get6 2 2 3 3 1 1 (τ b))) =
      xor4 (s2220 ((Equiv.swap (2 : V6) 4 * Equiv.swap (3 : V6) 5) a))
           (s2220 ((Equiv.swap (2 : V6) 4 * Equiv.swap (3 : V6) 5) b)) →
    x = dirCycle a b := by decide
private lemma dir_of_dv331122 : ∀ a b : V6, a ≠ b →
    ∀ x y : Bool, (x = true → y = false) →
    (if x then get6 (3 : Fin 4) 3 1 1 2 2 a else if y then get6 3 3 1 1 2 2 b
      else xor4 (get6 3 3 1 1 2 2 a) (get6 3 3 1 1 2 2 b)) =
      xor4 (s2220 a) (s2220 b) →
    x = dirCycle a b := by decide

private lemma nat_counts_6 (a0 a1 a2 a3 : ℕ)
    (hsum : a0 + a1 + a2 + a3 = 6) (h0 : 1 ≤ a0)
    (he1 : (a1 + a3) % 2 = 0) (he2 : (a2 + a3) % 2 = 0) (he12 : (a1 + a2) % 2 = 0)
    (hp1 : 1 ≤ a1 + a3) (hp2 : 1 ≤ a2 + a3) (hp12 : 1 ≤ a1 + a2) :
    (a0 = 3 ∧ a1 = 1 ∧ a2 = 1 ∧ a3 = 1) ∨
    (a0 = 1 ∧ a1 = 3 ∧ a2 = 1 ∧ a3 = 1) ∨
    (a0 = 1 ∧ a1 = 1 ∧ a2 = 3 ∧ a3 = 1) ∨
    (a0 = 1 ∧ a1 = 1 ∧ a2 = 1 ∧ a3 = 3) ∨
    (a0 = 2 ∧ a1 = 2 ∧ a2 = 2 ∧ a3 = 0) ∨
    (a0 = 2 ∧ a1 = 2 ∧ a2 = 0 ∧ a3 = 2) ∨
    (a0 = 2 ∧ a1 = 0 ∧ a2 = 2 ∧ a3 = 2) := by
  rcases Nat.mod_two_eq_zero_or_one a1 with h1p | h1p
  · have h2p : a2 % 2 = 0 := by omega
    have h3p : a3 % 2 = 0 := by omega
    have h0p : a0 % 2 = 0 := by omega
    have ha0_eq : a0 = 2 := by omega
    by_cases h30 : a3 = 0
    · right; right; right; right; left; omega
    · by_cases h20 : a2 = 0
      · right; right; right; right; right; left; omega
      · right; right; right; right; right; right; omega
  · have h2p : a2 % 2 = 1 := by omega
    have h3p : a3 % 2 = 1 := by omega
    have h0p : a0 % 2 = 1 := by omega
    by_cases h03 : a0 = 3
    · left; omega
    · by_cases h13 : a1 = 3
      · right; left; omega
      · by_cases h23 : a2 = 3
        · right; right; left; omega
        · right; right; right; left; omega

private lemma nat_bit6 (b0 b1 b2 b3 b4 b5 : ℕ)
    (h0 : b0 < 2) (h1 : b1 < 2) (h2 : b2 < 2) (h3 : b3 < 2) (h4 : b4 < 2) (h5 : b5 < 2) (r : V6) :
    ((b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) >>> r.val) % 2 = get6 b0 b1 b2 b3 b4 b5 r := by
  fin_cases r <;> simp only [get6, Nat.shiftRight_eq_div_pow] <;> change (_ / _) % 2 = _ <;> omega

private lemma nat_bit5 (b1 b2 b3 b4 b5 : ℕ)
    (h1 : b1 < 2) (h2 : b2 < 2) (h3 : b3 < 2) (h4 : b4 < 2) (h5 : b5 < 2) (r : V6) :
    (if r.val == 0 then 0 else ((b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5) >>> (r.val - 1)) % 2) =
      get6 0 b1 b2 b3 b4 b5 r := by
  fin_cases r
  · rfl
  all_goals (simp only [get6, Nat.shiftRight_eq_div_pow]; change (_ / _) % 2 = _; omega)

private lemma dir_eq_dirFromMask (mask : Fin 7) (dir' : V6 → V6 → Bool)
    (hirr : ∀ r, dir' r r = false)
    (hasym : ∀ r t, dir' r t = true → dir' t r = false)
    (hinv : ∀ p ∈ d4c2Idx2List mask, ∀ r t, dir' (p r) (p t) = dir' r t) :
    let valOf (u v : V6) : Fin 3 := if dir' u v then 1 else if dir' v u then 2 else 0
    dir' = dirFromMask mask
      (valOf (maskReps mask).1.1 (maskReps mask).1.2)
      (valOf (maskReps mask).2.1.1 (maskReps mask).2.1.2)
      (valOf (maskReps mask).2.2.1 (maskReps mask).2.2.2) := by
  intro valOf
  rcases hreps : maskReps mask with ⟨⟨u0, v0⟩, ⟨u1, v1⟩, ⟨u2, v2⟩⟩
  change dir' = dirFromMask mask (valOf u0 v0) (valOf u1 v1) (valOf u2 v2)
  have hcheck : ∀ r t u v : V6,
      ((if valOf u v == 0 then false
        else if valOf u v == 1 then (d4c2Idx2List mask).any (fun p => p u == r && p v == t)
        else (d4c2Idx2List mask).any (fun p => p v == r && p u == t)) = true) → dir' r t = true := by
    intro r t u v hc
    dsimp only [valOf] at hc
    cases h1 : dir' u v
    · cases h2 : dir' v u
      · simp [h1, h2] at hc
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hc
        change (d4c2Idx2List mask).any (fun p => p v == r && p u == t) = true at hc
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨p, hp, hpv, hpu⟩
        rw [← hpv, ← hpu, hinv p hp, h2]
    · simp only [h1, ↓reduceIte] at hc
      change (d4c2Idx2List mask).any (fun p => p u == r && p v == t) = true at hc
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨p, hp, hpu, hpv⟩
      rw [← hpu, ← hpv, hinv p hp, h1]
  have hrep_hit : ∀ r t u v : V6, dir' r t = true →
      (d4c2Idx2List mask).any (fun p => (p u == r && p v == t) || (p u == t && p v == r)) = true →
      (if valOf u v == 0 then false
       else if valOf u v == 1 then (d4c2Idx2List mask).any (fun p => p u == r && p v == t)
       else (d4c2Idx2List mask).any (fun p => p v == r && p u == t)) = true := by
    intro r t u v hrt_true hany
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
    rcases hany with ⟨p, hp, ⟨hpu, hpv⟩ | ⟨hpu, hpv⟩⟩
    · have huv : dir' u v = true := by rw [← hinv p hp u v, hpu, hpv, hrt_true]
      have hval : valOf u v = 1 := by simp [valOf, huv]
      rw [hval]
      change (d4c2Idx2List mask).any (fun p => p u == r && p v == t) = true
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨p, hp, hpu, hpv⟩
    · have hvu : dir' v u = true := by rw [← hinv p hp v u, hpv, hpu, hrt_true]
      have huv : dir' u v = false := hasym v u hvu
      have hval : valOf u v = 2 := by simp [valOf, huv, hvu]
      rw [hval]
      change (d4c2Idx2List mask).any (fun p => p v == r && p u == t) = true
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨p, hp, hpv, hpu⟩
  ext r t
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hrt_true
    have hrt : r ≠ t := by intro he; subst he; rw [hirr] at hrt_true; exact Bool.noConfusion hrt_true
    have hmc := maskReps_complete mask r t hrt
    rw [hreps] at hmc
    simp only [dirFromMask, hreps, Bool.or_eq_true]
    rcases hmc with hrev | h0 | h1 | h2
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrev
      rcases hrev with ⟨p, hp, hpr, hpt⟩
      have htr : dir' t r = true := by
        have := hinv p hp r t
        rw [hpr, hpt, hrt_true] at this; exact this
      exact Bool.noConfusion ((hasym r t hrt_true).symm.trans htr)
    · exact Or.inl (Or.inl (hrep_hit r t u0 v0 hrt_true h0))
    · exact Or.inl (Or.inr (hrep_hit r t u1 v1 hrt_true h1))
    · exact Or.inr (hrep_hit r t u2 v2 hrt_true h2)
  · intro hfm
    simp only [dirFromMask, hreps, Bool.or_eq_true] at hfm
    rcases hfm with (h0 | h1) | h2
    · exact hcheck r t u0 v0 h0
    · exact hcheck r t u1 v1 h1
    · exact hcheck r t u2 v2 h2

-- 6. Wreath-product helper and the complete `six_pairs_false` glue theorem!
private def wrPerm (π : Equiv.Perm V6) (v : V6 → Fin 2) : Equiv.Perm (V6 × Fin 2) where
  toFun p := (π p.1, p.2 + v p.1)
  invFun p := (π⁻¹ p.1, p.2 + v (π⁻¹ p.1))
  left_inv p := Prod.ext (π.symm_apply_apply p.1) (by
    dsimp; rw [π.symm_apply_apply]; generalize p.2 = a; generalize v p.1 = b; fin_cases a <;> fin_cases b <;> rfl)
  right_inv p := Prod.ext (π.apply_symm_apply p.1) (by
    dsimp; generalize p.2 = a; generalize v (π⁻¹ p.1) = b; fin_cases a <;> fin_cases b <;> rfl)

private lemma wrPerm_mul (π₁ π₂ : Equiv.Perm V6) (v₁ v₂ : V6 → Fin 2) :
    wrPerm π₁ v₁ * wrPerm π₂ v₂ = wrPerm (π₁ * π₂) (fun r => v₂ r + v₁ (π₂ r)) := by
  ext ⟨r, a⟩
  · rfl
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, wrPerm, Equiv.coe_fn_mk]
    generalize a = x; generalize v₂ r = y; generalize v₁ (π₂ r) = z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl

private lemma wrPerm_inv (π : Equiv.Perm V6) (v : V6 → Fin 2) :
    (wrPerm π v)⁻¹ = wrPerm π⁻¹ (fun r => v (π⁻¹ r)) := by
  ext ⟨r, a⟩ <;> rfl

private lemma wrPerm_one : wrPerm 1 (fun _ => 0) = 1 := by
  ext ⟨r, a⟩
  · rfl
  · simp [wrPerm]

private lemma wrPerm_inj {π₁ π₂ : Equiv.Perm V6} {v₁ v₂ : V6 → Fin 2}
    (h : wrPerm π₁ v₁ = wrPerm π₂ v₂) : π₁ = π₂ ∧ v₁ = v₂ := by
  have h1 : ∀ r, π₁ r = π₂ r ∧ v₁ r = v₂ r := fun r => by
    have h0 := congr_arg (fun f => f (r, 0)) h
    simp only [wrPerm, Equiv.coe_fn_mk, zero_add, Prod.mk.injEq] at h0
    exact h0
  exact ⟨Equiv.ext (fun r => (h1 r).1), funext (fun r => (h1 r).2)⟩

private lemma fin4_xor_encode (a1 a2 b1 b2 : ZMod 2) :
    xor4 ⟨a1.val + 2 * a2.val, by fin_cases a1 <;> fin_cases a2 <;> decide⟩
         ⟨b1.val + 2 * b2.val, by fin_cases b1 <;> fin_cases b2 <;> decide⟩ =
    ⟨(a1 + b1).val + 2 * (a2 + b2).val, by fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> decide⟩ := by
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> rfl

private lemma fin6_perm_of_counts (s : V6 → Fin 4) (c0 c1 c2 c3 : ℕ)
    (h0 : (Finset.univ.filter (fun r : V6 => s r = 0)).card = c0)
    (h1 : (Finset.univ.filter (fun r : V6 => s r = 1)).card = c1)
    (h2 : (Finset.univ.filter (fun r : V6 => s r = 2)).card = c2)
    (h3 : (Finset.univ.filter (fun r : V6 => s r = 3)).card = c3)
    (t : V6 → Fin 4)
    (ht0 : (Finset.univ.filter (fun r : V6 => t r = 0)).card = c0)
    (ht1 : (Finset.univ.filter (fun r : V6 => t r = 1)).card = c1)
    (ht2 : (Finset.univ.filter (fun r : V6 => t r = 2)).card = c2)
    (ht3 : (Finset.univ.filter (fun r : V6 => t r = 3)).card = c3) :
    ∃ σ : Equiv.Perm V6, ∀ r : V6, s (σ r) = t r := by
  open scoped Classical in
  have hcard : ∀ a : Fin 4,
      (Finset.univ.filter (fun r : V6 => t r = a)).card =
      (Finset.univ.filter (fun r : V6 => s r = a)).card := fun a => by
    fin_cases a
    · exact ht0.trans h0.symm
    · exact ht1.trans h1.symm
    · exact ht2.trans h2.symm
    · exact ht3.trans h3.symm
  have heq : ∀ a : Fin 4,
      Nonempty ({r : V6 // t r = a} ≃ {r : V6 // s r = a}) := fun a =>
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_subtype]; exact hcard a)⟩
  let eAll : (Σ a : Fin 4, {r : V6 // t r = a}) ≃ (Σ a : Fin 4, {r : V6 // s r = a}) :=
    Equiv.sigmaCongrRight (fun a => Classical.choice (heq a))
  let toSigT : V6 ≃ Σ a : Fin 4, {r : V6 // t r = a} :=
    { toFun := fun r => ⟨t r, ⟨r, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨a, ⟨r, hr⟩⟩ => by subst hr; rfl }
  let toSigS : V6 ≃ Σ a : Fin 4, {r : V6 // s r = a} :=
    { toFun := fun r => ⟨s r, ⟨r, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨a, ⟨r, hr⟩⟩ => by subst hr; rfl }
  refine ⟨(toSigT.trans eAll).trans toSigS.symm, fun r => ?_⟩
  simp only [Equiv.trans_apply, toSigT, toSigS, eAll, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    Equiv.sigmaCongrRight_apply]
  exact ((Classical.choice (heq (t r))) ⟨r, rfl⟩).2

private lemma exists_perm_for_2220 (s1 s2 : V6 → ZMod 2)
    (h1e : ∑ r : V6, s1 r = 0) (h2e : ∑ r : V6, s2 r = 0)
    (h10 : s1 0 = 0) (h20 : s2 0 = 0)
    (h1ne : s1 ≠ 0) (h2ne : s2 ≠ 0) (h12ne : s1 ≠ s2) :
    (∃ (σ : Equiv.Perm V6) (c1 c2 : ZMod 2), ∀ r : V6, encode4 (s1 (σ r) + c1) (s2 (σ r) + c2) = s3111 r) ∨
    (∃ (σ : Equiv.Perm V6) (c1 c2 : ZMod 2), ∀ r : V6, encode4 (s1 (σ r) + c1) (s2 (σ r) + c2) = s2220 r) := by
  open scoped Classical in
  let f : V6 → Fin 4 := fun r => encode4 (s1 r) (s2 r)
  let cnt (a : Fin 4) : ℕ := (Finset.univ.filter (fun r : V6 => f r = a)).card
  have hsum6 : cnt 0 + cnt 1 + cnt 2 + cnt 3 = 6 := by
    have hdisj : ∀ a b : Fin 4, a ≠ b →
        Disjoint (Finset.univ.filter (fun r : V6 => f r = a)) (Finset.univ.filter (fun r : V6 => f r = b)) := by
      intro a b hab
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      exact hab (hr1.symm.trans hr2)
    have hunion : (Finset.univ : Finset (Fin 4)).biUnion (fun a => Finset.univ.filter (fun r : V6 => f r = a)) = Finset.univ := by
      ext r; simp
    have hc := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 4)))
      (t := fun a => Finset.univ.filter (fun r : V6 => f r = a)) (fun a _ b _ hab => hdisj a b hab)
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
    rw [Fin.sum_univ_four] at hc
    simpa [cnt, add_assoc] using hc.symm
  have hc0_pos : 1 ≤ cnt 0 := by
    apply Finset.card_pos.mpr
    refine ⟨0, ?_⟩
    simp [f, encode4, h10, h20]
  have hwt_s1 : (Finset.univ.filter (fun r : V6 => s1 r = 1)).card = cnt 1 + cnt 3 := by
    have hdisj : Disjoint (Finset.univ.filter (fun r : V6 => f r = 1)) (Finset.univ.filter (fun r : V6 => f r = 3)) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp at h1 h2; rw [h1] at h2; have := congr_arg Fin.val h2; simp at this
    have heq : Finset.univ.filter (fun r : V6 => s1 r = 1) =
        Finset.univ.filter (fun r : V6 => f r = 1) ∪ Finset.univ.filter (fun r : V6 => f r = 3) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, f]
      exact fin4_s1_iff (s1 r) (s2 r)
    rw [heq, Finset.card_union_of_disjoint hdisj]
  have hwt_s2 : (Finset.univ.filter (fun r : V6 => s2 r = 1)).card = cnt 2 + cnt 3 := by
    have hdisj : Disjoint (Finset.univ.filter (fun r : V6 => f r = 2)) (Finset.univ.filter (fun r : V6 => f r = 3)) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp at h1 h2; rw [h1] at h2; have := congr_arg Fin.val h2; simp at this
    have heq : Finset.univ.filter (fun r : V6 => s2 r = 1) =
        Finset.univ.filter (fun r : V6 => f r = 2) ∪ Finset.univ.filter (fun r : V6 => f r = 3) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, f]
      exact fin4_s2_iff (s1 r) (s2 r)
    rw [heq, Finset.card_union_of_disjoint hdisj]
  have hwt_s12 : (Finset.univ.filter (fun r : V6 => s1 r + s2 r = 1)).card = cnt 1 + cnt 2 := by
    have hdisj : Disjoint (Finset.univ.filter (fun r : V6 => f r = 1)) (Finset.univ.filter (fun r : V6 => f r = 2)) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp at h1 h2; rw [h1] at h2; have := congr_arg Fin.val h2; simp at this
    have heq : Finset.univ.filter (fun r : V6 => s1 r + s2 r = 1) =
        Finset.univ.filter (fun r : V6 => f r = 1) ∪ Finset.univ.filter (fun r : V6 => f r = 2) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, f]
      exact fin4_s12_iff (s1 r) (s2 r)
    rw [heq, Finset.card_union_of_disjoint hdisj]
  have heven_wt : ∀ g : V6 → ZMod 2, ∑ r : V6, g r = 0 →
      (Finset.univ.filter (fun r : V6 => g r = 1)).card % 2 = 0 := fun g hg => by
    have hs : ((Finset.univ.filter (fun r : V6 => g r = 1)).card : ZMod 2) = 0 := by
      have : ∑ r : V6, g r = ∑ r : V6, if g r = 1 then (1 : ZMod 2) else 0 :=
        Finset.sum_congr rfl fun r _ => by rcases z2_cases (g r) with h | h <;> simp [h]
      rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hg
      exact hg
    have h0 := (ZMod.natCast_eq_zero_iff _ 2).mp hs
    omega
  have hpos_wt : ∀ g : V6 → ZMod 2, g ≠ 0 → 1 ≤ (Finset.univ.filter (fun r : V6 => g r = 1)).card := fun g hg => by
    apply Finset.card_pos.mpr
    by_contra hempty
    apply hg; ext r
    have hnr : r ∉ Finset.univ.filter (fun r : V6 => g r = 1) := fun h => hempty ⟨r, h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnr
    rcases z2_cases (g r) with h | h; exact h; exact absurd h hnr
  have h1_ev : (cnt 1 + cnt 3) % 2 = 0 := hwt_s1 ▸ heven_wt s1 h1e
  have h2_ev : (cnt 2 + cnt 3) % 2 = 0 := hwt_s2 ▸ heven_wt s2 h2e
  have h12_ev : (cnt 1 + cnt 2) % 2 = 0 := hwt_s12 ▸ heven_wt (fun r => s1 r + s2 r) (by rw [Finset.sum_add_distrib, h1e, h2e, add_zero])
  have h1_pos : 1 ≤ cnt 1 + cnt 3 := hwt_s1 ▸ hpos_wt s1 h1ne
  have h2_pos : 1 ≤ cnt 2 + cnt 3 := hwt_s2 ▸ hpos_wt s2 h2ne
  have h12_pos : 1 ≤ cnt 1 + cnt 2 := hwt_s12 ▸ hpos_wt (fun r => s1 r + s2 r) (fun h => h12ne (by
    ext r
    have hr : s1 r + s2 r = 0 := congr_fun h r
    calc s1 r = (s1 r + s2 r) + s2 r := by rw [add_assoc, z2_add_self, add_zero]
      _ = s2 r := by rw [hr, zero_add]))
  have hshift : ∀ (c1 c2 : ZMod 2) (k : Fin 4),
      (Finset.univ.filter (fun r : V6 => encode4 (s1 r + c1) (s2 r + c2) = k)).card =
      cnt (xor4 k (encode4 c1 c2)) := by
    intro c1 c2 k
    congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    exact fin4_shift_iff (s1 r) (s2 r) c1 c2 k
  have hcases := nat_counts_6 (cnt 0) (cnt 1) (cnt 2) (cnt 3) hsum6 hc0_pos h1_ev h2_ev h12_ev h1_pos h2_pos h12_pos
  rcases hcases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · left
    rcases fin6_perm_of_counts _ 3 1 1 1
      ((hshift 0 0 0).trans h0) ((hshift 0 0 1).trans h1) ((hshift 0 0 2).trans h2) ((hshift 0 0 3).trans h3)
      s3111 s3111_cnt0 s3111_cnt1 s3111_cnt2 s3111_cnt3 with ⟨σ, hσ⟩
    exact ⟨σ, 0, 0, hσ⟩
  · left
    rcases fin6_perm_of_counts _ 3 1 1 1
      ((hshift 1 0 0).trans h1) ((hshift 1 0 1).trans h0) ((hshift 1 0 2).trans h3) ((hshift 1 0 3).trans h2)
      s3111 s3111_cnt0 s3111_cnt1 s3111_cnt2 s3111_cnt3 with ⟨σ, hσ⟩
    exact ⟨σ, 1, 0, hσ⟩
  · left
    rcases fin6_perm_of_counts _ 3 1 1 1
      ((hshift 0 1 0).trans h2) ((hshift 0 1 1).trans h3) ((hshift 0 1 2).trans h0) ((hshift 0 1 3).trans h1)
      s3111 s3111_cnt0 s3111_cnt1 s3111_cnt2 s3111_cnt3 with ⟨σ, hσ⟩
    exact ⟨σ, 0, 1, hσ⟩
  · left
    rcases fin6_perm_of_counts _ 3 1 1 1
      ((hshift 1 1 0).trans h3) ((hshift 1 1 1).trans h2) ((hshift 1 1 2).trans h1) ((hshift 1 1 3).trans h0)
      s3111 s3111_cnt0 s3111_cnt1 s3111_cnt2 s3111_cnt3 with ⟨σ, hσ⟩
    exact ⟨σ, 1, 1, hσ⟩
  · right
    rcases fin6_perm_of_counts _ 0 2 2 2
      ((hshift 1 1 0).trans h3) ((hshift 1 1 1).trans h2) ((hshift 1 1 2).trans h1) ((hshift 1 1 3).trans h0)
      s2220 s2220_cnt0 s2220_cnt1 s2220_cnt2 s2220_cnt3 with ⟨σ, hσ⟩
    exact ⟨σ, 1, 1, hσ⟩
  · right
    rcases fin6_perm_of_counts _ 0 2 2 2
      ((hshift 0 1 0).trans h2) ((hshift 0 1 1).trans h3) ((hshift 0 1 2).trans h0) ((hshift 0 1 3).trans h1)
      s2220 s2220_cnt0 s2220_cnt1 s2220_cnt2 s2220_cnt3 with ⟨σ, hσ⟩
    exact ⟨σ, 0, 1, hσ⟩
  · right
    rcases fin6_perm_of_counts _ 0 2 2 2
      ((hshift 1 0 0).trans h1) ((hshift 1 0 1).trans h0) ((hshift 1 0 2).trans h3) ((hshift 1 0 3).trans h2)
      s2220 s2220_cnt0 s2220_cnt1 s2220_cnt2 s2220_cnt3 with ⟨σ, hσ⟩
    exact ⟨σ, 1, 0, hσ⟩

private lemma dir_from_G_props
    (G : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2)
    (hGsym : ∀ a b, G a b = G b a)
    (hw2 : ∀ r t : V6, r ≠ t →
      ((G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
        G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1) ∨
       (G (r, 0) (t, 0) = G (r, 1) (t, 0) ∧ G (r, 0) (t, 1) = G (r, 1) (t, 1) ∧
        G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1) ∨
       (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
        G (r, 1) (t, 1) = G (r, 0) (t, 0)))) :
    let dir : V6 → V6 → Bool := fun r t => (r != t) && decide (G (r, 0) (t, 0) = G (r, 0) (t, 1))
    (∀ r t, dir r t = true → dir t r = false) ∧
    (∀ r t : V6, r ≠ t →
      (dir r t = true →
        (G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
         G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1)) ∧
      (dir r t = false → dir t r = false →
        (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
         G (r, 1) (t, 1) = G (r, 0) (t, 0)))) := by
  intro dir
  have hmain : ∀ r t : V6, r ≠ t →
      (dir r t = true → dir t r = false ∧
        (G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
         G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1)) ∧
      (dir r t = false → dir t r = false →
        (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
         G (r, 1) (t, 1) = G (r, 0) (t, 0))) := by
    intro r t hrt
    have htr : t ≠ r := hrt.symm
    have hrtb : (r != t) = true := bne_iff_ne.mpr hrt
    have htrb : (t != r) = true := bne_iff_ne.mpr htr
    rcases hw2 r t hrt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨fun _ => ⟨?_, h1, h2, h3⟩, fun hf _ => ?_⟩
      · simp only [dir, htrb, Bool.true_and, decide_eq_false_iff_not]
        rw [hGsym (t, 0) (r, 0), hGsym (t, 0) (r, 1), h3]
        exact z2_ne_add_one _
      · simp only [dir, hrtb, Bool.true_and, h1, decide_true] at hf
        exact Bool.noConfusion hf
    · refine ⟨fun ht => ?_, fun _ hft => ?_⟩
      · simp only [dir, hrtb, Bool.true_and, decide_eq_true_eq, h3] at ht
        exact absurd ht (z2_ne_add_one _)
      · simp only [dir, htrb, Bool.true_and, decide_eq_false_iff_not] at hft
        rw [hGsym (t, 0) (r, 0), hGsym (t, 0) (r, 1)] at hft
        exact absurd h1 hft
    · refine ⟨fun ht => ?_, fun _ _ => ⟨h1, h2, h3⟩⟩
      · simp only [dir, hrtb, Bool.true_and, decide_eq_true_eq, h1] at ht
        exact absurd ht (z2_ne_add_one _)
  refine ⟨fun r t hdt => ?_, fun r t hrt => ⟨fun h => (hmain r t hrt).1 h |>.2, (hmain r t hrt).2⟩⟩
  have hrt : r ≠ t := by
    intro h; subst h; simp [dir] at hdt
  exact ((hmain r t hrt).1 hdt).1

private lemma kerSol_iff_wrPerm
    (G : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2)
    (hGsym : ∀ a b, G a b = G b a)
    (hG0 : ∀ a, G a a = 0)
    (hw2 : ∀ r t : V6, r ≠ t →
      ((G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
        G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1) ∨
       (G (r, 0) (t, 0) = G (r, 1) (t, 0) ∧ G (r, 0) (t, 1) = G (r, 1) (t, 1) ∧
        G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1) ∨
       (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
        G (r, 1) (t, 1) = G (r, 0) (t, 0))))
    (v : V6 → Fin 2) (s : V6 → ZMod 2) :
    let dir : V6 → V6 → Bool := fun r t => (r != t) && decide (G (r, 0) (t, 0) = G (r, 0) (t, 1))
    isKerSol dir (fun r => if v r = 0 then 0 else 1) s ↔
      (∀ r t : V6, ∀ a b : Fin 2, G (r, a + v r) (t, b + v t) = G (r, a) (t, b) + s r + s t) := by
  intro dir
  have hdp := dir_from_G_props G hGsym hw2
  have hdelta : ∀ r t : V6, r ≠ t → ∀ a b : Fin 2,
      G (r, a + v r) (t, b + v t) =
        G (r, a) (t, b) + (if dir r t then (if v r = 0 then (0 : ZMod 2) else 1)
          else if dir t r then (if v t = 0 then 0 else 1)
          else (if v r = 0 then 0 else 1) + (if v t = 0 then 0 else 1)) := by
    intro r t hrt a b
    have htr : t ≠ r := hrt.symm
    cases h1 : dir r t
    · cases h2 : dir t r
      · have hprop := (hdp.2 r t hrt).2 h1 h2
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep : ∀ x y : Fin 2, G (r, x) (t, y) = G (r, 0) (t, 0) + (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1) := by
          intro x y; fin_cases x <;> fin_cases y
          · simp
          · simp [hprop.1]
          · simp [hprop.2.1]
          · simp [hprop.2.2, add_assoc, z2_one_add_one]
        rw [hstep (a + v r) (b + v t), hstep a b]
        have hadd2 : ∀ x y : Fin 2, (if x + y = 0 then (0 : ZMod 2) else 1) =
            (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1) := by
          intro x y; fin_cases x <;> fin_cases y <;> decide
        rw [hadd2 a (v r), hadd2 b (v t)]; ring
      · have hprop := (hdp.2 t r htr).1 h2
        simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
        have hstep : ∀ x y : Fin 2, G (r, x) (t, y) = G (t, 0) (r, 0) + (if y = 0 then 0 else 1) := by
          intro x y; rw [hGsym (r, x) (t, y)]; fin_cases x <;> fin_cases y
          · simp
          · simp [hprop.2.2]
          · simp [← hprop.1]
          · simp [← hprop.2.1, hprop.2.2]
        rw [hstep (a + v r) (b + v t), hstep a b]
        have hadd2 : ∀ x y : Fin 2, (if x + y = 0 then (0 : ZMod 2) else 1) =
            (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1) := by
          intro x y; fin_cases x <;> fin_cases y <;> decide
        rw [hadd2 b (v t)]; ring
    · have hprop := (hdp.2 r t hrt).1 h1
      simp only [↓reduceIte]
      have hstep : ∀ x y : Fin 2, G (r, x) (t, y) = G (r, 0) (t, 0) + (if x = 0 then 0 else 1) := by
        intro x y; fin_cases x <;> fin_cases y
        · simp
        · simp [← hprop.1]
        · simp [hprop.2.2]
        · simp [← hprop.2.1, hprop.2.2]
      rw [hstep (a + v r) (b + v t), hstep a b]
      have hadd2 : ∀ x y : Fin 2, (if x + y = 0 then (0 : ZMod 2) else 1) =
          (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1) := by
        intro x y; fin_cases x <;> fin_cases y <;> decide
      rw [hadd2 a (v r)]; ring
  constructor
  · intro hker r t a b
    by_cases hrt : r = t
    · subst hrt
      rw [add_assoc, z2_add_self, add_zero]
      have hvr : v r = 0 ∨ v r = 1 := by generalize v r = x; fin_cases x <;> simp
      rcases hvr with hv | hv
      · simp [hv]
      · rw [hv]; fin_cases a <;> fin_cases b
        · simp [hG0]
        · exact hGsym _ _
        · exact hGsym _ _
        · simp [hG0]
    · rw [hdelta r t hrt a b, hker r t hrt]; ring
  · intro hG r t hrt
    have h0 := hG r t 0 0
    rw [hdelta r t hrt 0 0] at h0
    have h1 : G (r, 0) (t, 0) + (if dir r t then (if v r = 0 then (0 : ZMod 2) else 1)
          else if dir t r then (if v t = 0 then 0 else 1)
          else (if v r = 0 then 0 else 1) + (if v t = 0 then 0 else 1)) =
        G (r, 0) (t, 0) + (s r + s t) := by rw [h0]; ring
    exact add_left_cancel h1

private lemma six_pairs_false
    (G : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2)
    (hGsym : ∀ a b, G a b = G b a)
    (hG0 : ∀ a, G a a = 0)
    (hw2 : ∀ r t : V6, r ≠ t →
      ((G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
        G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1) ∨
       (G (r, 0) (t, 0) = G (r, 1) (t, 0) ∧ G (r, 0) (t, 1) = G (r, 1) (t, 1) ∧
        G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1) ∨
       (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
        G (r, 1) (t, 1) = G (r, 0) (t, 0))))
    (hreal : ∀ s : V6 → ZMod 2, ∑ r : V6, s r = 0 →
      ∃ (π : Equiv.Perm V6) (v : V6 → Fin 2),
        ∀ r t : V6, ∀ a b : Fin 2,
          G (π r, a + v r) (π t, b + v t) = G (r, a) (t, b) + s r + s t)
    (heven_ker : ∀ (v s : V6 → ZMod 2),
      (∀ r t : V6, ∀ a b : Fin 2,
        G (r, a + (if v r = 0 then 0 else 1)) (t, b + (if v t = 0 then 0 else 1)) =
          G (r, a) (t, b) + s r + s t) →
      ∑ r : V6, s r = 0) :
    False := by
  open scoped Classical in
  let dir : V6 → V6 → Bool := fun r t => (r != t) && decide (G (r, 0) (t, 0) = G (r, 0) (t, 1))
  have hdp := dir_from_G_props G hGsym hw2
  have hasym : ∀ r t, dir r t = true → dir t r = false := hdp.1
  have hdir_G : ∀ r t : V6, r ≠ t →
      (dir r t = true →
        (G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
         G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1)) ∧
      (dir r t = false → dir t r = false →
        (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
         G (r, 1) (t, 1) = G (r, 0) (t, 0))) := hdp.2
  have hker_even : ∀ v s : V6 → ZMod 2, isKerSol dir v s → ∑ r : V6, s r = 0 := by
    intro v s hks
    let vf : V6 → Fin 2 := fun r => if v r = 0 then 0 else 1
    have hvf : (fun r => if vf r = 0 then (0 : ZMod 2) else 1) = v := by
      ext r; simp only [vf]; rcases z2_cases (v r) with h | h <;> simp [h]
    have hG := (kerSol_iff_wrPerm G hGsym hG0 hw2 vf s).mp (hvf ▸ hks)
    exact heven_ker v s (by simpa [vf] using hG)
  -- Step 1: Every vertex has in-degree >= 1 in dir!
  have hindeg : ∀ t : V6, ∃ r : V6, r ≠ t ∧ dir r t = true := by
    intro t
    by_contra hno
    push Not at hno
    let vt : V6 → ZMod 2 := fun r => if r = t then 1 else 0
    have hks : isKerSol dir vt vt := by
      intro r u hru
      by_cases hrt : r = t
      · subst hrt
        have hut : u ≠ r := hru.symm
        have hdu : dir u r = false := by cases h : dir u r; rfl; exact absurd h (hno u hut)
        cases hdr : dir r u <;> simp [vt, hru.symm, hdr, hdu]
      · by_cases hut : u = t
        · subst hut
          have hdu : dir r u = false := by cases h : dir r u; rfl; exact absurd h (hno r hrt)
          cases hru2 : dir u r <;> simp [vt, hrt, hdu, hru2]
        · cases h1 : dir r u <;> cases h2 : dir u r <;> simp [vt, hrt, hut, h1, h2]
    have hsum := hker_even vt vt hks
    have hsum1 : ∑ r : V6, vt r = 1 := by simp [vt]
    rw [hsum1] at hsum; exact absurd hsum (by decide)
  -- Step 2: Every block-preserving switching automorphism preserves dir!
  have hpres_dir : ∀ (π : Equiv.Perm V6) (v : V6 → Fin 2) (s : V6 → ZMod 2),
      (∀ r t : V6, ∀ a b : Fin 2, G (π r, a + v r) (π t, b + v t) = G (r, a) (t, b) + s r + s t) →
      ∀ r t : V6, dir (π r) (π t) = dir r t := by
    intro π v s hG r t
    by_cases hrt : r = t
    · subst hrt; simp [dir]
    · have hπne : π r ≠ π t := fun h => hrt (π.injective h)
      have heq0 := hG r t 0 0
      have heq1 := hG r t 0 1
      simp only [zero_add] at heq0 heq1
      have hiff : G (π r, 0) (π t, 0) = G (π r, 0) (π t, 1) ↔ G (r, 0) (t, 0) = G (r, 0) (t, 1) := by
        have hrow : G (π r, 0) (π t, 0) = G (π r, 0) (π t, 1) ↔
            G (π r, v r) (π t, v t) = G (π r, v r) (π t, 1 + v t) := by
          rcases hw2 (π r) (π t) hπne with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · generalize v r = a; generalize v t = b; fin_cases a <;> fin_cases b <;> simp [h1, h2]
          · have hne : G (π r, 0) (π t, 0) ≠ G (π r, 0) (π t, 1) := by rw [h3]; exact z2_ne_add_one _
            have hne' : G (π r, 1) (π t, 0) ≠ G (π r, 1) (π t, 1) := by rw [← h1, ← h2]; exact hne
            generalize v r = a; generalize v t = b; fin_cases a <;> fin_cases b <;>
              simp [hne, hne.symm, hne', hne'.symm]
          · have hne : G (π r, 0) (π t, 0) ≠ G (π r, 0) (π t, 1) := by rw [h1]; exact z2_ne_add_one _
            have hne' : G (π r, 1) (π t, 0) ≠ G (π r, 1) (π t, 1) := by rw [h2, h3]; exact (z2_ne_add_one _).symm
            generalize v r = a; generalize v t = b; fin_cases a <;> fin_cases b <;>
              simp [hne, hne.symm, hne', hne'.symm]
        rw [hrow, heq0, heq1]
        exact ⟨fun h => add_right_cancel (add_right_cancel h), fun h => by rw [h]⟩
      simp only [dir, bne_iff_ne, ne_eq, hπne, hrt, not_false_eq_true, decide_true, Bool.true_and]
      exact Bool.eq_iff_iff.mpr (by simp [decide_eq_true_eq, hiff])
  -- Helper to apply kill_dirCycle or kill_dirAut8 after conjugating G by any σ : Equiv.Perm V6!
  have hkill_cycle : ∀ σ : Equiv.Perm V6, (∀ r t, dir (σ r) (σ t) = dirCycle r t) → False := by
    intro σ hσ
    let G' : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2 := fun a b => G (σ a.1, a.2) (σ b.1, b.2)
    apply kill_dirCycle G' (fun a b => hGsym _ _)
    · intro r t hrt
      have hσne : σ r ≠ σ t := fun h => hrt (σ.injective h)
      have h1 := hdir_G (σ r) (σ t) hσne
      refine ⟨fun hc => h1.1 (by rw [hσ, hc]), fun hc1 hc2 => h1.2 (by rw [hσ, hc1]) (by rw [hσ, hc2])⟩
    · intro s hs
      have hs' : ∑ r : V6, s (σ⁻¹ r) = 0 := by
        simpa [Equiv.sum_comp] using hs
      rcases hreal (fun r => s (σ⁻¹ r)) hs' with ⟨π, v, hG⟩
      refine ⟨σ⁻¹ * π * σ, fun r => v (σ r), fun r t => ?_, fun r t a b => ?_⟩
      · have hp := hpres_dir π v (fun r => s (σ⁻¹ r)) hG
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        rw [← hσ, ← hσ, perm6_apply_inv, perm6_apply_inv, hp, hσ]
      · simp only [G', Equiv.Perm.coe_mul, Function.comp_apply, perm6_apply_inv]
        simpa [perm6_inv_apply] using hG (σ r) (σ t) a b
  have hkill_aut8 : ∀ σ : Equiv.Perm V6, (∀ r t, dir (σ r) (σ t) = dirAut8 r t) → False := by
    intro σ hσ
    let G' : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2 := fun a b => G (σ a.1, a.2) (σ b.1, b.2)
    apply kill_dirAut8 G'
    · intro r t hrt hc
      have hσne : σ r ≠ σ t := fun h => hrt (σ.injective h)
      exact (hdir_G (σ r) (σ t) hσne).1 (by rw [hσ, hc])
    · intro s hs
      have hs' : ∑ r : V6, s (σ⁻¹ r) = 0 := by
        simpa [Equiv.sum_comp] using hs
      rcases hreal (fun r => s (σ⁻¹ r)) hs' with ⟨π, v, hG⟩
      refine ⟨σ⁻¹ * π * σ, fun r => v (σ r), fun r t => ?_, fun r t a b => ?_⟩
      · have hp := hpres_dir π v (fun r => s (σ⁻¹ r)) hG
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        rw [← hσ, ← hσ, perm6_apply_inv, perm6_apply_inv, hp, hσ]
      · simp only [G', Equiv.Perm.coe_mul, Function.comp_apply, perm6_apply_inv]
        simpa [perm6_inv_apply] using hG (σ r) (σ t) a b
  -- Step 3: Build G_tot, Aut_M, K_M and prove 16 ∣ |Aut_M| * |K_M|!
  let S_even : Finset (V6 → ZMod 2) := Finset.univ.filter (fun s => s 0 = 0 ∧ ∑ r : V6, s r = 0)
  have hS_even_card : S_even.card = 16 := by
    let mkS : (Fin 4 → ZMod 2) → (V6 → ZMod 2) := fun f r =>
      if h0 : r.val = 0 then 0
      else if h5 : r.val = 5 then ∑ i : Fin 4, f i
      else f ⟨r.val - 1, by have := r.isLt; omega⟩
    have hbij : Finset.univ.image mkS = S_even := by
      ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and, S_even, Finset.mem_filter]
      constructor
      · rintro ⟨f, rfl⟩
        refine ⟨by simp [mkS], ?_⟩
        rw [Fin.sum_univ_six]
        simp only [mkS, Fin.val_zero, ↓reduceDIte, Fin.val_one, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 5 by omega,
          Fin.val_two, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 5 by omega,
          show (3 : V6).val = 3 from rfl, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 5 by omega,
          show (4 : V6).val = 4 from rfl, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 5 by omega,
          show (5 : V6).val = 5 from rfl, show (5 : ℕ) ≠ 0 by omega, Fin.sum_univ_four]
        change (0 : ZMod 2) + f 0 + f 1 + f 2 + f 3 + (f 0 + f 1 + f 2 + f 3) = 0
        have := z2_add_self (f 0 + f 1 + f 2 + f 3)
        calc (0 : ZMod 2) + f 0 + f 1 + f 2 + f 3 + (f 0 + f 1 + f 2 + f 3)
            = (f 0 + f 1 + f 2 + f 3) + (f 0 + f 1 + f 2 + f 3) := by ring
          _ = 0 := this
      · rintro ⟨hs0, hsum⟩
        refine ⟨fun i => s ⟨i.val + 1, by omega⟩, ?_⟩
        ext r
        fin_cases r
        · simpa [mkS] using hs0.symm
        · rfl
        · rfl
        · rfl
        · rfl
        · rw [Fin.sum_univ_six, hs0, zero_add] at hsum
          change ∑ i : Fin 4, s ⟨i.val + 1, by omega⟩ = s 5
          rw [Fin.sum_univ_four]
          change s 1 + s 2 + s 3 + s 4 = s 5
          have h1 : (s 1 + s 2 + s 3 + s 4) + s 5 = 0 := by
            simpa [add_assoc] using hsum
          calc s 1 + s 2 + s 3 + s 4 = (s 1 + s 2 + s 3 + s 4) + (s 5 + s 5) := by rw [z2_add_self, add_zero]
            _ = ((s 1 + s 2 + s 3 + s 4) + s 5) + s 5 := by ring
            _ = s 5 := by rw [h1, zero_add]
    have hinj : Function.Injective mkS := by
      intro f1 f2 h
      ext i
      have hi := congr_fun h ⟨i.val + 1, by omega⟩
      have hne0 : (⟨i.val + 1, by omega⟩ : V6).val ≠ 0 := by simp
      have hne5 : (⟨i.val + 1, by omega⟩ : V6).val ≠ 5 := by simp; omega
      simpa [mkS, hne0, hne5] using hi
    rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  let K_M : Finset (V6 → ZMod 2) := S_even.filter (fun s => ∃ v : V6 → ZMod 2, isKerSol dir v s)
  -- Case split on K_M.card!
  by_cases hKM_ge4 : 3 ≤ K_M.card
  · -- At least 3 elements in K_M (0 and two distinct nonzero s1, s2)!
    have h0_mem : (0 : V6 → ZMod 2) ∈ K_M := by
      simp only [K_M, S_even, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, Finset.sum_const_zero, and_self]
      exact ⟨0, fun r t _ => by cases dir r t <;> cases dir t r <;> simp⟩
    have hgt : 2 ≤ (K_M.erase 0).card := by rw [Finset.card_erase_of_mem h0_mem]; omega
    rcases Finset.one_lt_card.mp (by omega : 1 < (K_M.erase 0).card) with ⟨s1, hs1, s2, hs2, hs12⟩
    have hs1_ne : s1 ≠ 0 := (Finset.mem_erase.mp hs1).1
    have hs2_ne : s2 ≠ 0 := (Finset.mem_erase.mp hs2).1
    have hs1_in := Finset.mem_filter.mp (Finset.mem_erase.mp hs1).2
    have hs2_in := Finset.mem_filter.mp (Finset.mem_erase.mp hs2).2
    have hs1_ev := (Finset.mem_filter.mp hs1_in.1).2
    have hs2_ev := (Finset.mem_filter.mp hs2_in.1).2
    rcases hs1_in.2 with ⟨v1, hv1⟩
    rcases hs2_in.2 with ⟨v2, hv2⟩
    rcases exists_perm_for_2220 s1 s2 hs1_ev.2 hs2_ev.2 hs1_ev.1 hs2_ev.1 hs1_ne hs2_ne hs12 with
      ⟨σ, c1, c2, hσ⟩ | ⟨σ, c1, c2, hσ⟩
    · -- Shape (3,1,1,1): contradicted by validDV6_3111_false!
      let dv : V6 → Fin 4 := fun r => encode4 (v1 (σ r)) (v2 (σ r))
      have hds_eq : ∀ r t : V6, xor4 (s3111 r) (s3111 t) = encode4 (s1 (σ r) + s1 (σ t)) (s2 (σ r) + s2 (σ t)) := fun r t => by
        rw [← hσ r, ← hσ t, fin4_xor_encode4]
        have hc1 : (s1 (σ r) + c1) + (s1 (σ t) + c1) = s1 (σ r) + s1 (σ t) := by
          calc _ = (s1 (σ r) + s1 (σ t)) + (c1 + c1) := by ring
            _ = _ := by rw [z2_add_self, add_zero]
        have hc2 : (s2 (σ r) + c2) + (s2 (σ t) + c2) = s2 (σ r) + s2 (σ t) := by
          calc _ = (s2 (σ r) + s2 (σ t)) + (c2 + c2) := by ring
            _ = _ := by rw [z2_add_self, add_zero]
        rw [hc1, hc2]
      have hval : validDV6 s3111 (dv 0) (dv 1) (dv 2) (dv 3) (dv 4) (dv 5) = true := by
        have hdv_eq : get6 (dv 0) (dv 1) (dv 2) (dv 3) (dv 4) (dv 5) = dv := by
          ext r; fin_cases r <;> rfl
        simp only [validDV6, hdv_eq, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
          List.mem_finRange, true_implies, true_and, beq_iff_eq, bne_iff_ne]
        refine ⟨fun r t => ?_, fun t => ?_⟩
        · by_cases hrt : r = t
          · subst hrt; simp
          · simp only [hrt, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
            have hσne : σ r ≠ σ t := fun h => hrt (σ.injective h)
            have e1 := hv1 (σ r) (σ t) hσne
            have e2 := hv2 (σ r) (σ t) hσne
            cases hd1 : dir (σ r) (σ t)
            · cases hd2 : dir (σ t) (σ r)
              · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte] at e1 e2
                right
                rw [hds_eq r t, ← e1, ← e2]; exact fin4_xor_encode4 _ _ _ _
              · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte] at e1 e2
                left; right; rw [hds_eq r t, ← e1, ← e2]
            · simp only [hd1, ↓reduceIte] at e1 e2
              left; left; rw [hds_eq r t, ← e1, ← e2]
        · rcases hindeg (σ t) with ⟨r', hr'ne, hr'dir⟩
          refine ⟨σ⁻¹ r', ⟨fun h => hr'ne (by rw [← h, perm6_apply_inv]), ?_⟩⟩
          have hσr : σ (σ⁻¹ r') = r' := perm6_apply_inv σ r'
          have e1 := hv1 r' (σ t) hr'ne
          have e2 := hv2 r' (σ t) hr'ne
          simp only [hr'dir, ↓reduceIte] at e1 e2
          have hds := hds_eq (σ⁻¹ r') t
          rw [hσr] at hds
          rw [hds, ← e1, ← e2]; simp [dv, hσr]
      rw [validDV6_3111_false] at hval; exact Bool.noConfusion hval
    · -- Shape (2,2,2,0): validDV6_2220_eq forces dir to be conjugate to dirCycle!
      let dv : V6 → Fin 4 := fun r => encode4 (v1 (σ r)) (v2 (σ r))
      have hds_eq : ∀ r t : V6, xor4 (s2220 r) (s2220 t) = encode4 (s1 (σ r) + s1 (σ t)) (s2 (σ r) + s2 (σ t)) := fun r t => by
        rw [← hσ r, ← hσ t, fin4_xor_encode4]
        have hc1 : (s1 (σ r) + c1) + (s1 (σ t) + c1) = s1 (σ r) + s1 (σ t) := by
          calc _ = (s1 (σ r) + s1 (σ t)) + (c1 + c1) := by ring
            _ = _ := by rw [z2_add_self, add_zero]
        have hc2 : (s2 (σ r) + c2) + (s2 (σ t) + c2) = s2 (σ r) + s2 (σ t) := by
          calc _ = (s2 (σ r) + s2 (σ t)) + (c2 + c2) := by ring
            _ = _ := by rw [z2_add_self, add_zero]
        rw [hc1, hc2]
      have hval : validDV6 s2220 (dv 0) (dv 1) (dv 2) (dv 3) (dv 4) (dv 5) = true := by
        have hdv_eq : get6 (dv 0) (dv 1) (dv 2) (dv 3) (dv 4) (dv 5) = dv := by
          ext r; fin_cases r <;> rfl
        simp only [validDV6, hdv_eq, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
          List.mem_finRange, true_implies, true_and, beq_iff_eq, bne_iff_ne]
        refine ⟨fun r t => ?_, fun t => ?_⟩
        · by_cases hrt : r = t
          · subst hrt; simp
          · simp only [hrt, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
            have hσne : σ r ≠ σ t := fun h => hrt (σ.injective h)
            have e1 := hv1 (σ r) (σ t) hσne
            have e2 := hv2 (σ r) (σ t) hσne
            cases hd1 : dir (σ r) (σ t)
            · cases hd2 : dir (σ t) (σ r)
              · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte] at e1 e2
                right; rw [hds_eq r t, ← e1, ← e2]; exact fin4_xor_encode4 _ _ _ _
              · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte] at e1 e2
                left; right; rw [hds_eq r t, ← e1, ← e2]
            · simp only [hd1, ↓reduceIte] at e1 e2
              left; left; rw [hds_eq r t, ← e1, ← e2]
        · rcases hindeg (σ t) with ⟨r', hr'ne, hr'dir⟩
          refine ⟨σ⁻¹ r', ⟨fun h => hr'ne (by rw [← h, perm6_apply_inv]), ?_⟩⟩
          have hσr : σ (σ⁻¹ r') = r' := perm6_apply_inv σ r'
          have e1 := hv1 r' (σ t) hr'ne
          have e2 := hv2 r' (σ t) hr'ne
          simp only [hr'dir, ↓reduceIte] at e1 e2
          have hds := hds_eq (σ⁻¹ r') t
          rw [hσr] at hds
          rw [hds, ← e1, ← e2]; simp [dv, hσr]
      have hdv_sol := validDV6_2220_eq _ _ _ _ _ _ hval
      have hker_dv : ∀ r t : V6, r ≠ t →
          (if dir (σ r) (σ t) then dv r else if dir (σ t) (σ r) then dv t else xor4 (dv r) (dv t)) =
          xor4 (s2220 r) (s2220 t) := by
        intro r t hrt
        have hσne : σ r ≠ σ t := fun h => hrt (σ.injective h)
        have e1 := hv1 (σ r) (σ t) hσne
        have e2 := hv2 (σ r) (σ t) hσne
        cases hd1 : dir (σ r) (σ t)
        · cases hd2 : dir (σ t) (σ r)
          · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte] at e1 e2 ⊢
            rw [hds_eq r t, ← e1, ← e2]; exact fin4_xor_encode4 _ _ _ _
          · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte] at e1 e2 ⊢
            rw [hds_eq r t, ← e1, ← e2]
        · simp only [hd1, ↓reduceIte] at e1 e2 ⊢
          rw [hds_eq r t, ← e1, ← e2]
      rcases hdv_sol with ⟨d0, d1, d2, d3, d4, d5⟩ | ⟨d0, d1, d2, d3, d4, d5⟩
      · have hdv_fn : dv = get6 2 2 3 3 1 1 := by
          ext r; fin_cases r <;> first | exact congr_arg Fin.val d0 | exact congr_arg Fin.val d1 |
            exact congr_arg Fin.val d2 | exact congr_arg Fin.val d3 | exact congr_arg Fin.val d4 | exact congr_arg Fin.val d5
        let τ : Equiv.Perm V6 := Equiv.swap 2 4 * Equiv.swap 3 5
        apply hkill_cycle (σ * τ)
        intro r t
        by_cases hrt : r = t
        · subst hrt; simp [dir, dirCycle_diag]
        · have hτne : τ r ≠ τ t := fun h => hrt (τ.injective h)
          have hk := hker_dv (τ r) (τ t) hτne
          rw [hdv_fn] at hk
          have has := hasym (σ (τ r)) (σ (τ t))
          exact dir_of_dv223311 r t hrt (dir (σ (τ r)) (σ (τ t))) (dir (σ (τ t)) (σ (τ r))) has hk
      · have hdv_fn : dv = get6 3 3 1 1 2 2 := by
          ext r; fin_cases r <;> first | exact congr_arg Fin.val d0 | exact congr_arg Fin.val d1 |
            exact congr_arg Fin.val d2 | exact congr_arg Fin.val d3 | exact congr_arg Fin.val d4 | exact congr_arg Fin.val d5
        apply hkill_cycle σ
        intro r t
        by_cases hrt : r = t
        · subst hrt; simp [dir, dirCycle_diag]
        · have hk := hker_dv r t hrt
          rw [hdv_fn] at hk
          have has := hasym (σ r) (σ t)
          exact dir_of_dv331122 r t hrt (dir (σ r) (σ t)) (dir (σ t) (σ r)) has hk
  · -- K_M.card ≤ 2! Now prove 16 ∣ |Aut_M| * K_M.card!
    have hKM_le2 : K_M.card ≤ 2 := by omega
    let G_tot : Subgroup (Equiv.Perm (V6 × Fin 2)) :=
      { carrier := {g | ∃ (π : Equiv.Perm V6) (v : V6 → Fin 2) (s : V6 → ZMod 2),
          g = wrPerm π v ∧ s ∈ S_even ∧
          ∀ r t : V6, ∀ a b : Fin 2, G (π r, a + v r) (π t, b + v t) = G (r, a) (t, b) + s r + s t}
        one_mem' := ⟨1, fun _ => 0, 0, wrPerm_one.symm, by simp [S_even], fun r t a b => by simp⟩
        mul_mem' := by
          rintro g1 g2 ⟨π1, v1, s1, rfl, hs1, hG1⟩ ⟨π2, v2, s2, rfl, hs2, hG2⟩
          let s3 : V6 → ZMod 2 := fun r => s2 r + s1 (π2 r) + s1 (π2 0)
          have hs1e := (Finset.mem_filter.mp hs1).2
          have hs2e := (Finset.mem_filter.mp hs2).2
          refine ⟨π1 * π2, fun r => v2 r + v1 (π2 r), s3, wrPerm_mul π1 π2 v1 v2, ?_, ?_⟩
          · simp only [S_even, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by simp [s3, hs2e.1, z2_add_self], ?_⟩
            have hsum_c : ∑ _r : V6, s1 (π2 0) = 0 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; exact z2_six_smul _
            have hsum_p : ∑ r : V6, s1 (π2 r) = 0 := by rw [Equiv.sum_comp π2 s1]; exact hs1e.2
            simp only [s3, Finset.sum_add_distrib, hs2e.2, hsum_p, hsum_c, add_zero]
          · intro r t a b
            have h1 := hG1 (π2 r) (π2 t) (a + v2 r) (b + v2 t)
            have h2 := hG2 r t a b
            have hfa : a + (v2 r + v1 (π2 r)) = (a + v2 r) + v1 (π2 r) := (add_assoc _ _ _).symm
            have hfb : b + (v2 t + v1 (π2 t)) = (b + v2 t) + v1 (π2 t) := (add_assoc _ _ _).symm
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfa, hfb, h1, h2, s3]
            calc G (r, a) (t, b) + s2 r + s2 t + s1 (π2 r) + s1 (π2 t)
                = G (r, a) (t, b) + s2 r + s2 t + s1 (π2 r) + s1 (π2 t) + (s1 (π2 0) + s1 (π2 0)) := by
                  rw [z2_add_self, add_zero]
              _ = G (r, a) (t, b) + (s2 r + s1 (π2 r) + s1 (π2 0)) + (s2 t + s1 (π2 t) + s1 (π2 0)) := by ring
        inv_mem' := by
          rintro g ⟨π, v, s, rfl, hs, hG⟩
          let s' : V6 → ZMod 2 := fun r => s (π⁻¹ r) + s (π⁻¹ 0)
          have hse := (Finset.mem_filter.mp hs).2
          refine ⟨π⁻¹, fun r => v (π⁻¹ r), s', wrPerm_inv π v, ?_, ?_⟩
          · simp only [S_even, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by simp [s', z2_add_self], ?_⟩
            have hsum_c : ∑ _r : V6, s (π⁻¹ 0) = 0 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; exact z2_six_smul _
            have hsum_p : ∑ r : V6, s (π⁻¹ r) = 0 := by rw [Equiv.sum_comp π⁻¹ s]; exact hse.2
            simp only [s', Finset.sum_add_distrib, hsum_p, hsum_c, add_zero]
          · intro r t a b
            have h1 := hG (π⁻¹ r) (π⁻¹ t) (a + v (π⁻¹ r)) (b + v (π⁻¹ t))
            have hfa : a + v (π⁻¹ r) + v (π⁻¹ r) = a := by
              generalize a = x; generalize v (π⁻¹ r) = y; fin_cases x <;> fin_cases y <;> rfl
            have hfb : b + v (π⁻¹ t) + v (π⁻¹ t) = b := by
              generalize b = x; generalize v (π⁻¹ t) = y; fin_cases x <;> fin_cases y <;> rfl
            rw [perm6_apply_inv, perm6_apply_inv, hfa, hfb] at h1
            simp only [s']
            calc G (π⁻¹ r, a + v (π⁻¹ r)) (π⁻¹ t, b + v (π⁻¹ t))
                = G (π⁻¹ r, a + v (π⁻¹ r)) (π⁻¹ t, b + v (π⁻¹ t)) + (s (π⁻¹ r) + s (π⁻¹ r)) +
                  (s (π⁻¹ t) + s (π⁻¹ t)) + (s (π⁻¹ 0) + s (π⁻¹ 0)) := by
                    rw [z2_add_self, z2_add_self, z2_add_self, add_zero, add_zero, add_zero]
              _ = (G (π⁻¹ r, a + v (π⁻¹ r)) (π⁻¹ t, b + v (π⁻¹ t)) + s (π⁻¹ r) + s (π⁻¹ t)) +
                  (s (π⁻¹ r) + s (π⁻¹ 0)) + (s (π⁻¹ t) + s (π⁻¹ 0)) := by ring
              _ = G (r, a) (t, b) + (s (π⁻¹ r) + s (π⁻¹ 0)) + (s (π⁻¹ t) + s (π⁻¹ 0)) := by rw [← h1] }
    let H_stab : Subgroup G_tot :=
      { carrier := {g | ∀ a b : V6 × Fin 2, G (g.val a) (g.val b) = G a b}
        one_mem' := fun _ _ => rfl
        mul_mem' := fun ha hb x y => by simpa [Equiv.Perm.coe_mul] using (ha _ _).trans (hb x y)
        inv_mem' := fun {g} ha x y => by
          have := ha (g.val⁻¹ x) (g.val⁻¹ y)
          simpa [perm62_apply_inv] using this.symm }
    -- Every g ∈ G_tot realizes a UNIQUE s ∈ S_even!
    have huniq_s : ∀ g : G_tot, ∀ s1 s2 : V6 → ZMod 2, s1 ∈ S_even → s2 ∈ S_even →
        (∀ x y : V6 × Fin 2, G (g.val x) (g.val y) = G x y + s1 x.1 + s1 y.1) →
        (∀ x y : V6 × Fin 2, G (g.val x) (g.val y) = G x y + s2 x.1 + s2 y.1) → s1 = s2 := by
      intro g s1 s2 hs1 hs2 h1 h2
      ext r
      have hr := (h1 (r, 0) (0, 0)).symm.trans (h2 (r, 0) (0, 0))
      have h10 := (Finset.mem_filter.mp hs1).2.1
      have h20 := (Finset.mem_filter.mp hs2).2.1
      simp only [h10, h20, add_zero] at hr
      exact add_left_cancel hr
    let phiS : G_tot → V6 → ZMod 2 := fun g =>
      (g.property.choose_spec.choose_spec).choose
    have hphiS_mem : ∀ g : G_tot, phiS g ∈ S_even := fun g =>
      (g.property.choose_spec.choose_spec.choose_spec).2.1
    have hphiS_eq : ∀ g : G_tot, ∀ x y : V6 × Fin 2,
        G (g.val x) (g.val y) = G x y + phiS g x.1 + phiS g y.1 := fun g ⟨r, a⟩ ⟨t, b⟩ => by
      have h := g.property.choose_spec.choose_spec.choose_spec
      rw [h.1]; exact h.2.2 r t a b
    have hphiS_surj : ∀ s ∈ S_even, ∃ g : G_tot, phiS g = s := by
      intro s hs
      have hse := (Finset.mem_filter.mp hs).2
      rcases hreal s hse.2 with ⟨π, v, hG⟩
      let g : G_tot := ⟨wrPerm π v, ⟨π, v, s, rfl, hs, hG⟩⟩
      refine ⟨g, huniq_s g (phiS g) s (hphiS_mem g) hs (hphiS_eq g) ?_⟩
      rintro ⟨r, a⟩ ⟨t, b⟩; exact hG r t a b
    have hphiS_fiber : ∀ g1 g2 : G_tot, phiS g1 = phiS g2 ↔ g1 * g2⁻¹ ∈ H_stab := by
      intro g1 g2
      constructor
      · intro heq x y
        change G (g1.val (g2.val⁻¹ x)) (g1.val (g2.val⁻¹ y)) = G x y
        have h1 := hphiS_eq g1 (g2.val⁻¹ x) (g2.val⁻¹ y)
        have h2 := hphiS_eq g2 (g2.val⁻¹ x) (g2.val⁻¹ y)
        rw [perm62_apply_inv, perm62_apply_inv] at h2
        rw [h1, heq]
        exact h2.symm
      · intro hmem
        exact huniq_s g1 (phiS g1) (phiS g2) (hphiS_mem g1) (hphiS_mem g2) (hphiS_eq g1) fun x y => by
          have hm := hmem (g2.val x) (g2.val y)
          change G (g1.val (g2.val⁻¹ (g2.val x))) (g1.val (g2.val⁻¹ (g2.val y))) = G (g2.val x) (g2.val y) at hm
          rw [perm62_inv_apply, perm62_inv_apply] at hm
          exact hm.trans (hphiS_eq g2 x y)
    -- Therefore Nat.card G_tot = 16 * Nat.card H_stab!
    have hGtot_card : Nat.card G_tot = 16 * Nat.card H_stab := by
      have hpart : (Finset.univ : Finset G_tot) = S_even.biUnion (fun s => Finset.univ.filter (fun g : G_tot => phiS g = s)) := by
        ext g; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨phiS g, hphiS_mem g, rfl⟩
      have hdisj : Set.PairwiseDisjoint (S_even : Set (V6 → ZMod 2))
          (fun s => Finset.univ.filter (fun g : G_tot => phiS g = s)) := by
        intro s1 _ s2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro g h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
      have hfib_card : ∀ s ∈ S_even, (Finset.univ.filter (fun g : G_tot => phiS g = s)).card = Nat.card H_stab := by
        intro s hs
        rcases hphiS_surj s hs with ⟨g0, hg0⟩
        rw [Nat.card_eq_fintype_card]
        refine Finset.card_bij (fun (g : G_tot) hg => (⟨g * g0⁻¹, (hphiS_fiber g g0).mp ((Finset.mem_filter.mp hg).2.trans hg0.symm)⟩ : H_stab)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab
          have h1 : a * g0⁻¹ = b * g0⁻¹ := congr_arg Subtype.val hab
          exact mul_right_cancel h1
        · intro ⟨h, hh⟩ _
          refine ⟨h * g0, ?_, by apply Subtype.ext; simp [mul_assoc]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hg0]
          exact (hphiS_fiber (h * g0) g0).mpr (by simpa [mul_assoc] using hh)
      have hc := congr_arg Finset.card hpart
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, hS_even_card] at hc
      rw [Nat.card_eq_fintype_card]; exact hc
    -- Homomorphism Ψ : G_tot →* Aut_M
    let Aut_M : Subgroup (Equiv.Perm V6) :=
      { carrier := {π | ∀ r t, dir (π r) (π t) = dir r t}
        one_mem' := fun _ _ => rfl
        mul_mem' := fun h1 h2 r t => (h1 _ _).trans (h2 r t)
        inv_mem' := fun {π} h r t => by
          have := h (π⁻¹ r) (π⁻¹ t)
          simpa [perm6_apply_inv] using this.symm }
    let psiVal (g : G_tot) : Equiv.Perm V6 := g.property.choose
    have hpsi_eq : ∀ g : G_tot, ∃ v : V6 → Fin 2, g.val = wrPerm (psiVal g) v := fun g =>
      ⟨g.property.choose_spec.choose, g.property.choose_spec.choose_spec.choose_spec.1⟩
    have hpsi_aut : ∀ g : G_tot, psiVal g ∈ Aut_M := fun g => by
      have h := g.property.choose_spec.choose_spec.choose_spec
      exact hpres_dir (psiVal g) g.property.choose_spec.choose (phiS g) h.2.2
    let Psi : G_tot →* Aut_M :=
      { toFun := fun g => ⟨psiVal g, hpsi_aut g⟩
        map_one' := by
          apply Subtype.ext
          rcases hpsi_eq 1 with ⟨v, hv⟩
          have h1 : wrPerm (psiVal 1) v = wrPerm 1 (fun _ => 0) := hv.symm.trans wrPerm_one.symm
          exact (wrPerm_inj h1).1
        map_mul' := fun g1 g2 => by
          apply Subtype.ext
          rcases hpsi_eq g1 with ⟨v1, hv1⟩
          rcases hpsi_eq g2 with ⟨v2, hv2⟩
          rcases hpsi_eq (g1 * g2) with ⟨v3, hv3⟩
          have hmul : wrPerm (psiVal (g1 * g2)) v3 = wrPerm (psiVal g1 * psiVal g2) (fun i => v2 i + v1 (psiVal g2 i)) := by
            calc wrPerm (psiVal (g1 * g2)) v3 = (g1 * g2).val := hv3.symm
              _ = g1.val * g2.val := rfl
              _ = wrPerm (psiVal g1) v1 * wrPerm (psiVal g2) v2 := by rw [hv1, hv2]
              _ = _ := wrPerm_mul _ _ _ _
          exact (wrPerm_inj hmul).1 }
    -- K0_sub ≤ G_tot is Psi.ker ⊓ H_stab!
    let K0_sub : Subgroup G_tot := Psi.ker ⊓ H_stab
    have hK0_dvd_H : Nat.card K0_sub ∣ Nat.card H_stab := by
      have hle : K0_sub ≤ H_stab := inf_le_right
      exact Subgroup.card_dvd_of_le hle
    have hker_card : Nat.card Psi.ker = K_M.card * Nat.card K0_sub := by
      have hmem_KM : ∀ g : Psi.ker, phiS g.val ∈ K_M := by
        intro ⟨g, hg⟩
        have hπ1 : psiVal g = 1 := congr_arg Subtype.val hg
        rcases hpsi_eq g with ⟨v, hv⟩
        rw [hπ1] at hv
        simp only [K_M, Finset.mem_filter]
        refine ⟨hphiS_mem g, fun r => if v r = 0 then 0 else 1, ?_⟩
        exact (kerSol_iff_wrPerm G hGsym hG0 hw2 v (phiS g)).mpr (fun r t a b => by
          have := hphiS_eq g (r, a) (t, b)
          rw [hv] at this; exact this)
      have hsurj_KM : ∀ s ∈ K_M, ∃ g : Psi.ker, phiS g.val = s := by
        intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsE, v, hv⟩
        let vf : V6 → Fin 2 := fun r => if v r = 0 then 0 else 1
        have hvf : (fun r => if vf r = 0 then (0 : ZMod 2) else 1) = v := by
          ext r; simp only [vf]; rcases z2_cases (v r) with h | h <;> simp [h]
        have hG := (kerSol_iff_wrPerm G hGsym hG0 hw2 vf s).mp (hvf ▸ hv)
        let g : G_tot := ⟨wrPerm 1 vf, ⟨1, vf, s, rfl, hsE, hG⟩⟩
        have hg_ker : g ∈ Psi.ker := by
          change Psi g = 1
          apply Subtype.ext
          rcases hpsi_eq g with ⟨v', hv'⟩
          exact (wrPerm_inj hv'.symm).1
        refine ⟨⟨g, hg_ker⟩, huniq_s g (phiS g) s (hphiS_mem g) hsE (hphiS_eq g) ?_⟩
        rintro ⟨r, a⟩ ⟨t, b⟩; exact hG r t a b
      have hpart : (Finset.univ : Finset Psi.ker) = K_M.biUnion (fun s => Finset.univ.filter (fun g : Psi.ker => phiS g.val = s)) := by
        ext g; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨phiS g.val, hmem_KM g, rfl⟩
      have hdisj : Set.PairwiseDisjoint (K_M : Set (V6 → ZMod 2))
          (fun s => Finset.univ.filter (fun g : Psi.ker => phiS g.val = s)) := by
        intro s1 _ s2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro g h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
      have hfib : ∀ s ∈ K_M, (Finset.univ.filter (fun g : Psi.ker => phiS g.val = s)).card = Nat.card K0_sub := by
        intro s hs
        rcases hsurj_KM s hs with ⟨g0, hg0⟩
        rw [Nat.card_eq_fintype_card]
        refine Finset.card_bij (fun (g : Psi.ker) hg =>
            (⟨g.val * g0.val⁻¹, ⟨Psi.ker.mul_mem g.property (Psi.ker.inv_mem g0.property),
              (hphiS_fiber g.val g0.val).mp ((Finset.mem_filter.mp hg).2.trans hg0.symm)⟩⟩ : K0_sub)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab
          have h1 : a.val * g0.val⁻¹ = b.val * g0.val⁻¹ := congr_arg Subtype.val hab
          exact Subtype.ext (mul_right_cancel h1)
        · intro ⟨k, hk⟩ _
          refine ⟨⟨k * g0.val, Psi.ker.mul_mem hk.1 g0.property⟩, ?_, by apply Subtype.ext; simp [mul_assoc]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hg0]
          exact (hphiS_fiber (k * g0.val) g0.val).mpr (by simpa [mul_assoc] using hk.2)
      have hc := congr_arg Finset.card hpart
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hc
      rw [Nat.card_eq_fintype_card]; exact hc
    have hPsi_card : Nat.card G_tot = Nat.card Psi.range * Nat.card Psi.ker := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup Psi.ker
      have heq : Nat.card (G_tot ⧸ Psi.ker) = Nat.card Psi.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange Psi).toEquiv
      rw [heq] at h1; exact h1
    have hdvd_range : Nat.card Psi.range ∣ Nat.card Aut_M := Subgroup.card_subgroup_dvd_card Psi.range
    have hdvd16 : 16 ∣ Nat.card Aut_M * K_M.card := by
      rcases hK0_dvd_H with ⟨m, hm⟩
      rcases hdvd_range with ⟨q, hq⟩
      have hK0_pos : 0 < Nat.card K0_sub := Nat.card_pos
      have heq : 16 * (Nat.card K0_sub * m) = (Nat.card Psi.range * K_M.card) * Nat.card K0_sub := by
        calc 16 * (Nat.card K0_sub * m) = 16 * Nat.card H_stab := by rw [← hm]
          _ = Nat.card G_tot := hGtot_card.symm
          _ = Nat.card Psi.range * Nat.card Psi.ker := hPsi_card
          _ = Nat.card Psi.range * (K_M.card * Nat.card K0_sub) := by rw [hker_card]
          _ = (Nat.card Psi.range * K_M.card) * Nat.card K0_sub := by ring
      have heq2 : 16 * m = Nat.card Psi.range * K_M.card :=
        Nat.eq_of_mul_eq_mul_right hK0_pos (by linear_combination heq)
      refine ⟨m * q, ?_⟩
      calc Nat.card Aut_M * K_M.card = (Nat.card Psi.range * q) * K_M.card := by rw [hq]
        _ = (Nat.card Psi.range * K_M.card) * q := by ring
        _ = (16 * m) * q := by rw [← heq2]
        _ = 16 * (m * q) := by ring
    have h0_mem_KM : (0 : V6 → ZMod 2) ∈ K_M := by
      simp only [K_M, S_even, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, Finset.sum_const_zero, and_self]
      exact ⟨0, fun r t _ => by cases dir r t <;> cases dir t r <;> simp⟩
    have hKM_pos : 1 ≤ K_M.card := Finset.card_pos.mpr ⟨0, h0_mem_KM⟩
    have hKM_cases : K_M.card = 1 ∨ K_M.card = 2 := by omega
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rcases hKM_cases with hKM1 | hKM2
    · -- Ks = 1 => 16 ∣ |Aut_M| => conjugate contains d4c2Subgroup => d4c2_aut_false!
      rw [hKM1, mul_one] at hdvd16
      rcases Sylow.exists_subgroup_card_pow_prime (p := 2) (G := Aut_M) (n := 4) (by simpa using hdvd16) with ⟨H16, hH16⟩
      let H16' : Subgroup (Equiv.Perm V6) := H16.map Aut_M.subtype
      have hH16'_card : Nat.card H16' = 16 := by
        rw [Subgroup.card_map_of_injective Aut_M.subtype_injective, hH16]; norm_num
      rcases exists_conj_eq_d4c2 hH16'_card with ⟨g, hg⟩
      let dir' : V6 → V6 → Bool := fun r t => dir (g⁻¹ r) (g⁻¹ t)
      apply d4c2_aut_false dir'
      · intro r t h; exact hasym _ _ h
      · intro t
        rcases hindeg (g⁻¹ t) with ⟨r', hr'ne, hr'dir⟩
        exact ⟨g r', fun h => hr'ne (by rw [← h, perm6_inv_apply]), by simpa [dir', perm6_inv_apply] using hr'dir⟩
      · intro a b c d r t
        have hmem : g⁻¹ * d4c2Elem a b c d * g ∈ H16' := hg _ ⟨a, b, c, d, rfl⟩
        rcases hmem with ⟨⟨p, hpAut⟩, _, hpEq⟩
        have hact : ∀ x : V6, g⁻¹ (d4c2Elem a b c d x) = p (g⁻¹ x) := fun x => by
          have := congr_arg (fun q : Equiv.Perm V6 => q (g⁻¹ x)) hpEq
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, perm6_apply_inv] at this
          exact this.symm
        dsimp only [dir']
        rw [hact r, hact t]
        exact hpAut (g⁻¹ r) (g⁻¹ t)
    · -- Ks = 2 => 8 ∣ |Aut_M| => conjugate contains H_mask => idx2_classification => kill_dirCycle / kill_dirAut8!
      have hdvd8 : 8 ∣ Nat.card Aut_M := by
        rw [hKM2] at hdvd16
        rcases hdvd16 with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      rcases Sylow.exists_subgroup_card_pow_prime (p := 2) (G := Aut_M) (n := 3) (by simpa using hdvd8) with ⟨H8, hH8⟩
      let H8' : Subgroup (Equiv.Perm V6) := H8.map Aut_M.subtype
      have hH8'_card : Nat.card H8' = 8 := by
        rw [Subgroup.card_map_of_injective Aut_M.subtype_injective, hH8]; norm_num
      rcases exists_conj_le_d4c2 hH8'_card with ⟨g, K, hKle, hKcard, hKconj⟩
      rcases eq_d4c2Idx2_of_card8 hKle hKcard with ⟨mask, hmask⟩
      let dir' : V6 → V6 → Bool := fun r t => dir (g⁻¹ r) (g⁻¹ t)
      have hdir'_irr : ∀ r, dir' r r = false := fun r => by simp [dir', dir]
      have hdir'_asym : ∀ r t, dir' r t = true → dir' t r = false := fun r t h => hasym _ _ h
      have hdir'_indeg : ∀ t : V6, ∃ r : V6, r ≠ t ∧ dir' r t = true := fun t => by
        rcases hindeg (g⁻¹ t) with ⟨r', hr'ne, hr'dir⟩
        exact ⟨g r', fun h => hr'ne (by rw [← h, perm6_inv_apply]), by simpa [dir', perm6_inv_apply] using hr'dir⟩
      have hdir'_inv : ∀ p ∈ d4c2Idx2List mask, ∀ r t, dir' (p r) (p t) = dir' r t := by
        intro p hp r t
        have hpK : p ∈ K := by
          simp only [d4c2Idx2List, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hp
          rcases hp with ⟨a, b, c, d, hd⟩
          split_ifs at hd with hin
          · simp only [Option.some.injEq] at hd; rw [← hd]; exact hmask a b c d hin
        rcases hKconj p hpK with ⟨⟨q, hqAut⟩, _, hqEq⟩
        have hact : ∀ x : V6, g⁻¹ (p x) = q (g⁻¹ x) := fun x => by
          have := congr_arg (fun f : Equiv.Perm V6 => f (g⁻¹ x)) hqEq
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, perm6_apply_inv] at this
          exact this.symm
        dsimp only [dir']
        rw [hact r, hact t]
        exact hqAut (g⁻¹ r) (g⁻¹ t)
      let valOf (u v : V6) : Fin 3 := if dir' u v then 1 else if dir' v u then 2 else 0
      let c0 := valOf (maskReps mask).1.1 (maskReps mask).1.2
      let c1 := valOf (maskReps mask).2.1.1 (maskReps mask).2.1.2
      let c2 := valOf (maskReps mask).2.2.1 (maskReps mask).2.2.2
      have hdir'_eq : dir' = dirFromMask mask c0 c1 c2 :=
        dir_eq_dirFromMask mask dir' hdir'_irr hdir'_asym hdir'_inv
      -- Prove checkMaskValid mask c0 c1 c2 = true!
      have hker'_even : ∀ v s : V6 → ZMod 2, isKerSol dir' v s → ∑ r : V6, s r = 0 := by
        intro v s hks
        have hks0 : isKerSol dir (fun r => v (g r)) (fun r => s (g r)) := fun r t hrt => by
          have h := hks (g r) (g t) (fun he => hrt (g.injective he))
          simpa [dir', perm6_inv_apply] using h
        have hs := hker_even _ _ hks0
        rwa [Equiv.sum_comp g s] at hs
      have hvalid : checkMaskValid mask c0 c1 c2 = true := by
        let checkSol' (vn sn : Nat) : Bool :=
          (List.finRange 6).all fun r => (List.finRange 6).all fun t =>
            if r == t then true else
              let vr := (vn >>> r.val) % 2
              let vt := (vn >>> t.val) % 2
              let sr := if r.val == 0 then 0 else (sn >>> (r.val - 1)) % 2
              let st := if t.val == 0 then 0 else (sn >>> (t.val - 1)) % 2
              let lhs := if dir' r t then vr else if dir' t r then vt else (vr + vt) % 2
              lhs == (sr + st) % 2
        have hcheckSol_imp : ∀ vn sn : Nat, checkSol' vn sn = true →
            isKerSol dir' (fun r => (((vn >>> r.val) % 2 : Nat) : ZMod 2))
              (fun r => ((if r.val == 0 then 0 else (sn >>> (r.val - 1)) % 2 : Nat) : ZMod 2)) := by
          intro vn sn hcs r t hrt
          simp only [checkSol', List.all_eq_true, List.mem_finRange, true_implies] at hcs
          have h := hcs r t
          have hbeq : (r == t) = false := beq_false_of_ne hrt
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
          have heq := congr_arg (fun n : Nat => (n : ZMod 2)) h
          cases hd1 : dir' r t
          · cases hd2 : dir' t r
            · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte] at heq ⊢
              simpa [ZMod.natCast_mod] using heq
            · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte] at heq ⊢
              simpa [ZMod.natCast_mod] using heq
          · simp only [hd1, ↓reduceIte] at heq ⊢
            simpa [ZMod.natCast_mod] using heq
        have hpop : ∀ sn : Nat,
            (((sn % 2 + (sn >>> 1) % 2 + (sn >>> 2) % 2 + (sn >>> 3) % 2 + (sn >>> 4) % 2) % 2) == 0) = false →
            ∑ r : V6, ((if r.val == 0 then 0 else (sn >>> (r.val - 1)) % 2 : Nat) : ZMod 2) ≠ 0 := by
          intro sn hf heq
          rw [Fin.sum_univ_six] at heq
          have hsum_nat : ((((sn % 2 + (sn >>> 1) % 2 + (sn >>> 2) % 2 + (sn >>> 3) % 2 + (sn >>> 4) % 2) : Nat) : ZMod 2)) = 0 := by
            simpa [Nat.cast_add, add_assoc] using heq
          have hdvd := (ZMod.natCast_eq_zero_iff _ 2).mp hsum_nat
          have hmod : (sn % 2 + (sn >>> 1) % 2 + (sn >>> 2) % 2 + (sn >>> 3) % 2 + (sn >>> 4) % 2) % 2 = 0 := by omega
          simp [hmod] at hf
        have hex_nz : ∃ s ∈ K_M, s ≠ 0 := by
          have hpos : 0 < (K_M.erase 0).card := by rw [Finset.card_erase_of_mem h0_mem_KM, hKM2]; omega
          rcases Finset.card_pos.mp hpos with ⟨s, hs⟩
          exact ⟨s, (Finset.mem_erase.mp hs).2, (Finset.mem_erase.mp hs).1⟩
        rcases hex_nz with ⟨sNZ, hsNZ_mem, hsNZ_ne⟩
        rcases (Finset.mem_filter.mp hsNZ_mem).2 with ⟨vNZ, hvNZ⟩
        let v' : V6 → ZMod 2 := fun r => vNZ (g⁻¹ r)
        let s' : V6 → ZMod 2 := fun r => sNZ (g⁻¹ r) + sNZ (g⁻¹ 0)
        have hks' : isKerSol dir' v' s' := fun r t hrt => by
          have h := hvNZ (g⁻¹ r) (g⁻¹ t) (fun he => hrt (g⁻¹.injective he))
          have hadd : s' r + s' t = sNZ (g⁻¹ r) + sNZ (g⁻¹ t) := by
            simp only [s']; calc _ = (sNZ (g⁻¹ r) + sNZ (g⁻¹ t)) + (sNZ (g⁻¹ 0) + sNZ (g⁻¹ 0)) := by ring
              _ = _ := by rw [z2_add_self, add_zero]
          rw [hadd]; exact h
        have hs'_ne : ∃ r : V6, r ≠ 0 ∧ s' r = 1 := by
          by_contra hall
          push Not at hall
          have hconst : ∀ r : V6, sNZ (g⁻¹ r) = sNZ (g⁻¹ 0) := fun r => by
            by_cases hr0 : r = 0
            · rw [hr0]
            · have hne1 := hall r hr0
              have hs'0 : s' r = 0 := by rcases z2_cases (s' r) with h | h; exact h; exact absurd h hne1
              calc sNZ (g⁻¹ r) = s' r + sNZ (g⁻¹ 0) := by simp only [s', add_assoc, z2_add_self, add_zero]
                _ = sNZ (g⁻¹ 0) := by rw [hs'0, zero_add]
          have hsNZ0 : sNZ 0 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hsNZ_mem).1).2.1
          have hzero : sNZ = 0 := by
            ext r
            have h1 := hconst (g r); have h2 := hconst (g 0)
            rw [perm6_inv_apply] at h1; rw [perm6_inv_apply] at h2
            rw [h1, ← h2, hsNZ0]; rfl
          exact hsNZ_ne hzero
        let vn : Nat := ∑ r : V6, (v' r).val * 2 ^ r.val
        let sn : Nat := ∑ i : Fin 5, (s' ⟨i.val + 1, by omega⟩).val * 2 ^ i.val
        have hvn_lt : vn < 64 := by
          calc vn = ∑ r : V6, (v' r).val * 2 ^ r.val := rfl
            _ ≤ ∑ r : V6, 1 * 2 ^ r.val := Finset.sum_le_sum fun r _ => Nat.mul_le_mul_right _ (z2_val_le_one (v' r))
            _ = 63 := sum_pow2_6
            _ < 64 := by omega
        have hsn_lt : sn < 32 := by
          calc sn = ∑ i : Fin 5, (s' ⟨i.val + 1, by omega⟩).val * 2 ^ i.val := rfl
            _ ≤ ∑ i : Fin 5, 1 * 2 ^ i.val := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (z2_val_le_one _)
            _ = 31 := sum_pow2_5
            _ < 32 := by omega
        have hvn_bit : ∀ r : V6, (vn >>> r.val) % 2 = (v' r).val := by
          intro r
          have hsum6 : vn = (v' 0).val + 2 * (v' 1).val + 4 * (v' 2).val + 8 * (v' 3).val + 16 * (v' 4).val + 32 * (v' 5).val := by
            simp only [vn, Fin.sum_univ_six]
            change (v' 0).val * 1 + (v' 1).val * 2 + (v' 2).val * 4 + (v' 3).val * 8 + (v' 4).val * 16 + (v' 5).val * 32 = _
            ring
          rw [hsum6, nat_bit6 _ _ _ _ _ _ (v' 0).val_lt (v' 1).val_lt (v' 2).val_lt (v' 3).val_lt (v' 4).val_lt (v' 5).val_lt r]
          fin_cases r <;> rfl
        have hsn_bit : ∀ r : V6, (if r.val == 0 then 0 else (sn >>> (r.val - 1)) % 2) = (s' r).val := by
          intro r
          have hsum5 : sn = (s' 1).val + 2 * (s' 2).val + 4 * (s' 3).val + 8 * (s' 4).val + 16 * (s' 5).val := by
            simp only [sn, Fin.sum_univ_five]
            change (s' 1).val * 1 + (s' 2).val * 2 + (s' 3).val * 4 + (s' 4).val * 8 + (s' 5).val * 16 = _
            ring
          have hs'0 : (s' 0).val = 0 := by
            have : s' 0 = 0 := by simp [s', z2_add_self]
            rw [this]; rfl
          rw [hsum5, nat_bit5 _ _ _ _ _ (s' 1).val_lt (s' 2).val_lt (s' 3).val_lt (s' 4).val_lt (s' 5).val_lt r]
          fin_cases r
          · exact hs'0.symm
          all_goals rfl
        have hsn_nz : sn ≠ 0 := by
          rcases hs'_ne with ⟨r, hr0, hr1⟩
          intro h0
          have hb := hsn_bit r
          rw [h0, hr1] at hb
          have hrval : (r.val == 0) = false := beq_false_of_ne (fun h => hr0 (Fin.ext h))
          rw [hrval] at hb
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftRight, Nat.zero_mod] at hb
          exact absurd hb (by change (0 : ℕ) ≠ 1; omega)
        simp only [checkMaskValid, ← hdir'_eq]
        have hasym_b : ((List.finRange 6).all fun r => (List.finRange 6).all fun t => !(dir' r t && dir' t r)) = true := by
          simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true', Bool.and_eq_false_iff]
          intro r t; cases h : dir' r t; exact Or.inl rfl; exact Or.inr (hdir'_asym r t h)
        have hindeg_b : ((List.finRange 6).all fun t => (List.finRange 6).any fun r => (r != t) && dir' r t) = true := by
          simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange, true_implies, true_and, Bool.and_eq_true, bne_iff_ne]
          intro t; rcases hdir'_indeg t with ⟨r, hne, hd⟩; exact ⟨r, hne, hd⟩
        simp only [hasym_b, hindeg_b, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range]
        refine ⟨fun s _ => ?_, ⟨sn, hsn_lt, by simp [hsn_nz], ⟨vn, hvn_lt, ?_⟩⟩⟩
        · cases hp : (((s % 2 + (s >>> 1) % 2 + (s >>> 2) % 2 + (s >>> 3) % 2 + (s >>> 4) % 2) % 2) == 0)
          · simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range, Bool.not_eq_true']
            intro v _
            change checkSol' v s = false
            cases htr : checkSol' v s
            · rfl
            · exact absurd (hker'_even _ _ (hcheckSol_imp v s htr)) (hpop s hp)
          · simp
        · simp only [List.mem_finRange, true_implies]
          intro r t
          by_cases hrt : r = t
          · subst hrt; simp only [beq_self_eq_true, ↓reduceIte]
          · have hbeq : (r == t) = false := beq_false_of_ne hrt
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            rw [hvn_bit r, hvn_bit t, hsn_bit r, hsn_bit t]
            simp only [beq_iff_eq]
            have hk := hks' r t hrt
            cases hd1 : dir' r t
            · cases hd2 : dir' t r
              · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte] at hk ⊢
                have := congr_arg ZMod.val hk
                simpa [ZMod.val_add] using this
              · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte] at hk ⊢
                have := congr_arg ZMod.val hk
                simpa [ZMod.val_add] using this
            · simp only [hd1, ↓reduceIte] at hk ⊢
              have := congr_arg ZMod.val hk
              simpa [ZMod.val_add] using this
      have hmt := idx2_classification mask c0 c1 c2 hvalid
      simp only [matchesTarget, ← hdir'_eq, Bool.or_eq_true, List.all_eq_true, List.mem_finRange,
        true_implies, beq_iff_eq] at hmt
      rcases hmt with ((h1 | h2) | h3) | h4
      · exact hkill_cycle (g⁻¹ * Equiv.swap 1 2) h1
      · exact hkill_cycle (g⁻¹ * (Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 5)) h2
      · exact hkill_aut8 (g⁻¹ * Equiv.swap 1 2) h3
      · exact hkill_aut8 (g⁻¹ * (Equiv.swap 1 2 * Equiv.swap 4 5)) h4

end H2Mixed


namespace H2CaseC

private abbrev V := Fin 12
private abbrev Mat := V → V → ZMod 2
private def mkT (A : Mat) (i j k : V) : ZMod 2 := A i j + A i k + A j k

private lemma z2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma z2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl
private lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma mkT_symm12 {A : Mat} (hAsym : ∀ i j, A i j = A j i) (i j k : V) :
    mkT A i j k = mkT A j i k := by simp only [mkT, hAsym i j]; ring

private lemma mkT_symm13 {A : Mat} (hAsym : ∀ i j, A i j = A j i) (i j k : V) :
    mkT A i j k = mkT A k j i := by simp only [mkT, hAsym i j, hAsym i k, hAsym j k]; ring

private lemma mkT_symm23 {A : Mat} (hAsym : ∀ i j, A i j = A j i) (i j k : V) :
    mkT A i j k = mkT A i k j := by simp only [mkT, hAsym j k]; ring

private lemma mkT_diag12 {A : Mat} (hA0 : ∀ i, A i i = 0) (i k : V) :
    mkT A i i k = 0 := by simp only [mkT, hA0, zero_add, z2_add_self]

private lemma mkT_diag13 {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0) (i j : V) :
    mkT A i j i = 0 := by rw [mkT_symm23 hAsym, mkT_diag12 hA0]

private lemma mkT_diag23 {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0) (i j : V) :
    mkT A i j j = 0 := by rw [mkT_symm13 hAsym, mkT_diag12 hA0]

private lemma mkT_cocycle {A : Mat} (a b c d : V) :
    mkT A a b c + mkT A a b d + mkT A a c d + mkT A b c d = 0 := by
  simp only [mkT]
  calc (A a b + A a c + A b c) + (A a b + A a d + A b d) + (A a c + A a d + A c d) + (A b c + A b d + A c d)
      = (A a b + A a b) + (A a c + A a c) + (A a d + A a d) + (A b c + A b c) + (A b d + A b d) + (A c d + A c d) := by ring
    _ = 0 := by simp only [z2_add_self, add_zero]

private lemma mkT_eq_sum_three {A : Mat} (a b c d : V) :
    mkT A a b c = mkT A a b d + mkT A a c d + mkT A b c d := by
  have hc := mkT_cocycle (A := A) a b c d
  calc mkT A a b c = (mkT A a b c + mkT A a b d + mkT A a c d + mkT A b c d) +
        (mkT A a b d + mkT A a c d + mkT A b c d) := by
          have := z2_add_self (mkT A a b d + mkT A a c d + mkT A b c d)
          calc _ = mkT A a b c + ((mkT A a b d + mkT A a c d + mkT A b c d) +
                (mkT A a b d + mkT A a c d + mkT A b c d)) := by rw [this, add_zero]
            _ = _ := by ring
    _ = mkT A a b d + mkT A a c d + mkT A b c d := by rw [hc, zero_add]

private lemma swap_mem_of_T_eq {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {a b : V}
    (hT : ∀ u v : V, u ≠ a → u ≠ b → v ≠ a → v ≠ b → mkT A a u v = mkT A b u v) :
    Equiv.swap a b ∈ P := by
  rw [hP]
  intro i j k
  let s := Equiv.swap a b
  have h1 : ∀ u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b → mkT A (s a) (s u) (s v) = mkT A a u v := by
    intro u v hua hub hva hvb
    simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hua hub,
      Equiv.swap_apply_of_ne_of_ne hva hvb]
    exact (hT u v hua hub hva hvb).symm
  have h2 : ∀ u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b → mkT A (s b) (s u) (s v) = mkT A b u v := by
    intro u v hua hub hva hvb
    simp only [s, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hua hub,
      Equiv.swap_apply_of_ne_of_ne hva hvb]
    exact hT u v hua hub hva hvb
  by_cases hi : i = a ∨ i = b <;> by_cases hj : j = a ∨ j = b <;> by_cases hk : k = a ∨ k = b
  · rcases hi with hi | hi <;> rcases hj with hj | hj <;> rcases hk with hk | hk <;>
      rw [hi, hj, hk] <;> simp [mkT_diag12 hA0, mkT_diag13 hAsym hA0, mkT_diag23 hAsym hA0]
  · push Not at hk
    have hsk : s k = k := Equiv.swap_apply_of_ne_of_ne hk.1 hk.2
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj]
    · simp [mkT_diag12 hA0]
    · change mkT A (s a) (s b) (s k) = _; simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right, hsk]; exact mkT_symm12 hAsym b a k
    · change mkT A (s b) (s a) (s k) = _; simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right, hsk]; exact mkT_symm12 hAsym a b k
    · simp [mkT_diag12 hA0]
  · push Not at hj
    have hsj : s j = j := Equiv.swap_apply_of_ne_of_ne hj.1 hj.2
    rcases hi with hi | hi <;> rcases hk with hk | hk <;> rw [hi, hk]
    · simp [mkT_diag13 hAsym hA0]
    · change mkT A (s a) (s j) (s b) = _; simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right, hsj]; exact mkT_symm13 hAsym b j a
    · change mkT A (s b) (s j) (s a) = _; simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right, hsj]; exact mkT_symm13 hAsym a j b
    · simp [mkT_diag13 hAsym hA0]
  · push Not at hj hk
    rcases hi with hi | hi <;> rw [hi]
    · exact h1 j k hj.1 hj.2 hk.1 hk.2
    · exact h2 j k hj.1 hj.2 hk.1 hk.2
  · push Not at hi
    have hsi : s i = i := Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
    rcases hj with hj | hj <;> rcases hk with hk | hk <;> rw [hj, hk]
    · simp [mkT_diag23 hAsym hA0]
    · change mkT A (s i) (s a) (s b) = _; simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right, hsi]; exact mkT_symm23 hAsym i b a
    · change mkT A (s i) (s b) (s a) = _; simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right, hsi]; exact mkT_symm23 hAsym i a b
    · simp [mkT_diag23 hAsym hA0]
  · push Not at hi hk
    change mkT A (s i) (s j) (s k) = mkT A i j k
    rw [mkT_symm12 hAsym (s i) (s j) (s k), mkT_symm12 hAsym i j k]
    rcases hj with hj | hj <;> rw [hj]
    · exact h1 i k hi.1 hi.2 hk.1 hk.2
    · exact h2 i k hi.1 hi.2 hk.1 hk.2
  · push Not at hi hj
    change mkT A (s i) (s j) (s k) = mkT A i j k
    rw [mkT_symm13 hAsym (s i) (s j) (s k), mkT_symm13 hAsym i j k]
    rcases hk with hk | hk <;> rw [hk]
    · exact h1 j i hj.1 hj.2 hi.1 hi.2
    · exact h2 j i hj.1 hj.2 hi.1 hi.2
  · push Not at hi hj hk
    simp only [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2,
      Equiv.swap_apply_of_ne_of_ne hj.1 hj.2, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]

-- 1. Two-Automorphisms Swap Generation Lemma
private lemma two_auts_swap_gen {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {a b q : V}
    {g1 g2 : Equiv.Perm V} (hg1 : g1 ∈ P) (hg2 : g2 ∈ P)
    (hg1a : g1 a = b) (hg2a : g2 a = b)
    (hcover : ∀ w : V, w ≠ a → w ≠ b → g1 w = w ∨ g2 w = w)
    (hq1 : g1 q = q) (hq2 : g2 q = q) :
    Equiv.swap a b ∈ P := by
  apply swap_mem_of_T_eq hAsym hA0 hP
  intro u v hua hub hva hvb
  have hg1T := (hP g1).mp hg1
  have hg2T := (hP g2).mp hg2
  have h1 : ∀ w, g1 w = w → mkT A a w q = mkT A b w q := fun w hw => by
    have := hg1T a w q; rw [hg1a, hw, hq1] at this; exact this.symm
  have h2 : ∀ w, g2 w = w → mkT A a w q = mkT A b w q := fun w hw => by
    have := hg2T a w q; rw [hg2a, hw, hq2] at this; exact this.symm
  have huq : mkT A a u q = mkT A b u q := by
    rcases hcover u hua hub with h | h; exact h1 u h; exact h2 u h
  have hvq : mkT A a v q = mkT A b v q := by
    rcases hcover v hva hvb with h | h; exact h1 v h; exact h2 v h
  rw [mkT_eq_sum_three a u v q, mkT_eq_sum_three b u v q, huq, hvq]

-- 2. Isolated-V4 Lemma
private lemma isolated_V4_false {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (hComm : ∀ p ∈ P, ∀ q ∈ P, p * q = q * p)
    {q0 q1 q2 q3 : V}
    (h01 : q0 ≠ q1) (h02 : q0 ≠ q2) (h03 : q0 ≠ q3)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
    (hg1 : Equiv.swap q0 q1 * Equiv.swap q2 q3 ∈ P)
    (hg2 : Equiv.swap q0 q2 * Equiv.swap q1 q3 ∈ P) :
    False := by
  let g1 := Equiv.swap q0 q1 * Equiv.swap q2 q3
  let g2 := Equiv.swap q0 q2 * Equiv.swap q1 q3
  let g3 := g1 * g2
  have hg3 : g3 ∈ P := P.mul_mem hg1 hg2
  have hg1T := (hP g1).mp hg1
  have hg2T := (hP g2).mp hg2
  have hg3T := (hP g3).mp hg3
  have hg1_0 : g1 q0 = q1 := by simp [g1, Equiv.swap_apply_of_ne_of_ne h02 h03]
  have hg1_1 : g1 q1 = q0 := by simp [g1, Equiv.swap_apply_of_ne_of_ne h12 h13]
  have hg1_2 : g1 q2 = q3 := by simp [g1, Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm]
  have hg1_3 : g1 q3 = q2 := by simp [g1, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hg2_0 : g2 q0 = q2 := by simp [g2, Equiv.swap_apply_of_ne_of_ne h01 h03]
  have hg2_1 : g2 q1 = q3 := by simp [g2, Equiv.swap_apply_of_ne_of_ne h03.symm h23.symm]
  have hg2_2 : g2 q2 = q0 := by simp [g2, Equiv.swap_apply_of_ne_of_ne h12.symm h23]
  have hg2_3 : g2 q3 = q1 := by simp [g2, Equiv.swap_apply_of_ne_of_ne h01.symm h12]
  have hg3_0 : g3 q0 = q3 := by simp [g3, hg2_0, hg1_2]
  have hg3_1 : g3 q1 = q2 := by simp [g3, hg2_1, hg1_3]
  have hg3_2 : g3 q2 = q1 := by simp [g3, hg2_2, hg1_0]
  have hg3_3 : g3 q3 = q0 := by simp [g3, hg2_3, hg1_1]
  have hfix : ∀ w : V, w ≠ q0 → w ≠ q1 → w ≠ q2 → w ≠ q3 →
      g1 w = w ∧ g2 w = w ∧ g3 w = w := fun w h0 h1 h2 h3 => by
    have f1 : g1 w = w := by simp [g1, Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h0 h1]
    have f2 : g2 w = w := by simp [g2, Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h0 h2]
    exact ⟨f1, f2, by simp [g3, f2, f1]⟩
  have hout_eq : ∀ w1 w2 : V, w1 ≠ q0 → w1 ≠ q1 → w1 ≠ q2 → w1 ≠ q3 →
      w2 ≠ q0 → w2 ≠ q1 → w2 ≠ q2 → w2 ≠ q3 →
      mkT A q1 w1 w2 = mkT A q0 w1 w2 ∧ mkT A q2 w1 w2 = mkT A q0 w1 w2 ∧ mkT A q3 w1 w2 = mkT A q0 w1 w2 := by
    intro w1 w2 a0 a1 a2 a3 b0 b1 b2 b3
    have f1 := hfix w1 a0 a1 a2 a3
    have f2 := hfix w2 b0 b1 b2 b3
    refine ⟨?_, ?_, ?_⟩
    · have := hg1T q0 w1 w2; rw [hg1_0, f1.1, f2.1] at this; exact this
    · have := hg2T q0 w1 w2; rw [hg2_0, f1.2.1, f2.2.1] at this; exact this
    · have := hg3T q0 w1 w2; rw [hg3_0, f1.2.2, f2.2.2] at this; exact this
  have hex_w : ∃ w0 : V, w0 ≠ q0 ∧ w0 ≠ q1 ∧ w0 ≠ q2 ∧ w0 ≠ q3 := by
    have hlt : ({q0, q1, q2, q3} : Finset V).card < (Finset.univ : Finset V).card := by
      have hle : ({q0, q1, q2, q3} : Finset V).card ≤ 4 := by
        calc ({q0, q1, q2, q3} : Finset V).card ≤ ({q1, q2, q3} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({q2, q3} : Finset V).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({q3} : Finset V).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp
      rw [Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w0, _, hw0⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw0
    exact ⟨w0, hw0.1, hw0.2.1, hw0.2.2.1, hw0.2.2.2⟩
  rcases hex_w with ⟨w0, hw0, hw1, hw2, hw3⟩
  have hconst : ∀ i j : V, (i = q0 ∨ i = q1 ∨ i = q2 ∨ i = q3) → (j = q0 ∨ j = q1 ∨ j = q2 ∨ j = q3) →
      ∀ w : V, w ≠ q0 → w ≠ q1 → w ≠ q2 → w ≠ q3 → mkT A i j w = mkT A i j w0 := by
    intro i j hi hj w a0 a1 a2 a3
    have ho := hout_eq w w0 a0 a1 a2 a3 hw0 hw1 hw2 hw3
    have hi0 : mkT A i w w0 = mkT A q0 w w0 := by
      rcases hi with rfl | rfl | rfl | rfl
      · rfl
      · exact ho.1
      · exact ho.2.1
      · exact ho.2.2
    have hj0 : mkT A j w w0 = mkT A q0 w w0 := by
      rcases hj with rfl | rfl | rfl | rfl
      · rfl
      · exact ho.1
      · exact ho.2.1
      · exact ho.2.2
    rw [mkT_eq_sum_three i j w w0, hi0, hj0, add_assoc, z2_add_self, add_zero]
  have hkill12 : Equiv.swap q1 q2 ∈ P → False := fun hsw => by
    have hc := congr_arg (fun p => p q0) (hComm _ hsw _ hg1)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hc
    change (Equiv.swap q1 q2) (g1 q0) = g1 ((Equiv.swap q1 q2) q0) at hc
    rw [hg1_0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01 h02, hg1_0] at hc
    exact h12 hc.symm
  have hkill13 : Equiv.swap q1 q3 ∈ P → False := fun hsw => by
    have hc := congr_arg (fun p => p q0) (hComm _ hsw _ hg1)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hc
    change (Equiv.swap q1 q3) (g1 q0) = g1 ((Equiv.swap q1 q3) q0) at hc
    rw [hg1_0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01 h03, hg1_0] at hc
    exact h13 hc.symm
  have hkill23 : Equiv.swap q2 q3 ∈ P → False := fun hsw => by
    have hc := congr_arg (fun p => p q0) (hComm _ hsw _ hg2)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hc
    change (Equiv.swap q2 q3) (g2 q0) = g2 ((Equiv.swap q2 q3) q0) at hc
    rw [hg2_0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02 h03, hg2_0] at hc
    exact h23 hc.symm
  have hT_Q : mkT A q0 q1 q2 = mkT A q0 q1 q3 ∧ mkT A q0 q1 q2 = mkT A q0 q2 q3 ∧ mkT A q0 q1 q2 = mkT A q1 q2 q3 := by
    refine ⟨?_, ?_, ?_⟩
    · have := hg1T q0 q1 q2; rw [hg1_0, hg1_1, hg1_2, mkT_symm12 hAsym] at this; exact this.symm
    · have := hg2T q0 q1 q2; rw [hg2_0, hg2_1, hg2_2, mkT_symm13 hAsym, mkT_symm23 hAsym] at this; exact this.symm
    · have := hg3T q0 q1 q2; rw [hg3_0, hg3_1, hg3_2, mkT_symm13 hAsym] at this; exact this.symm
  have hpig : mkT A q0 q1 w0 = mkT A q0 q2 w0 ∨ mkT A q0 q1 w0 = mkT A q0 q3 w0 ∨ mkT A q0 q2 w0 = mkT A q0 q3 w0 := by
    rcases z2_cases (mkT A q0 q1 w0) with c1 | c1 <;>
    rcases z2_cases (mkT A q0 q2 w0) with c2 | c2 <;>
    rcases z2_cases (mkT A q0 q3 w0) with c3 | c3 <;> simp [c1, c2, c3]
  have hV4_w0 : mkT A q1 q3 w0 = mkT A q0 q2 w0 ∧ mkT A q2 q3 w0 = mkT A q0 q1 w0 ∧ mkT A q1 q2 w0 = mkT A q0 q3 w0 := by
    have f0 := hfix w0 hw0 hw1 hw2 hw3
    refine ⟨?_, ?_, ?_⟩
    · have := hg1T q0 q2 w0; rw [hg1_0, hg1_2, f0.1] at this; exact this
    · have := hg2T q0 q1 w0; rw [hg2_0, hg2_1, f0.2.1] at this; exact this
    · have := hg1T q0 q3 w0; rw [hg1_0, hg1_3, f0.1] at this; exact this
  rcases hpig with h12eq | h13eq | h23eq
  · apply hkill12
    apply swap_mem_of_T_eq hAsym hA0 hP
    intro u v hu1 hu2 hv1 hv2
    by_cases hu0 : u = q0 <;> by_cases hv0 : v = q0
    · rw [hu0, hv0]; simp [mkT_diag23 hAsym hA0]
    · rw [hu0]
      by_cases hv3 : v = q3
      · rw [hv3, mkT_symm12 hAsym q1 q0 q3, mkT_symm12 hAsym q2 q0 q3, ← hT_Q.1, hT_Q.2.1]
      · rw [mkT_symm12 hAsym q1 q0 v, mkT_symm12 hAsym q2 q0 v,
          hconst q0 q1 (Or.inl rfl) (Or.inr (Or.inl rfl)) v hv0 hv1 hv2 hv3,
          hconst q0 q2 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) v hv0 hv1 hv2 hv3, h12eq]
    · rw [hv0]
      by_cases hu3 : u = q3
      · rw [hu3, mkT_symm13 hAsym q1 q3 q0, mkT_symm13 hAsym q2 q3 q0,
          mkT_symm23 hAsym q0 q3 q1, mkT_symm23 hAsym q0 q3 q2, ← hT_Q.1, hT_Q.2.1]
      · rw [mkT_symm13 hAsym q1 u q0, mkT_symm13 hAsym q2 u q0,
          mkT_symm23 hAsym q0 u q1, mkT_symm23 hAsym q0 u q2,
          hconst q0 q1 (Or.inl rfl) (Or.inr (Or.inl rfl)) u hu0 hu1 hu2 hu3,
          hconst q0 q2 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) u hu0 hu1 hu2 hu3, h12eq]
    · by_cases hu3 : u = q3 <;> by_cases hv3 : v = q3
      · rw [hu3, hv3]; simp [mkT_diag23 hAsym hA0]
      · rw [hu3, hconst q1 q3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) v hv0 hv1 hv2 hv3,
          hconst q2 q3 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) v hv0 hv1 hv2 hv3,
          hV4_w0.1, hV4_w0.2.1, h12eq]
      · rw [hv3, mkT_symm23 hAsym q1 u q3, mkT_symm23 hAsym q2 u q3,
          hconst q1 q3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) u hu0 hu1 hu2 hu3,
          hconst q2 q3 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) u hu0 hu1 hu2 hu3,
          hV4_w0.1, hV4_w0.2.1, h12eq]
      · have ho := hout_eq u v hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
        rw [ho.1, ho.2.1]
  · apply hkill13
    apply swap_mem_of_T_eq hAsym hA0 hP
    intro u v hu1 hu3 hv1 hv3
    by_cases hu0 : u = q0 <;> by_cases hv0 : v = q0
    · rw [hu0, hv0]; simp [mkT_diag23 hAsym hA0]
    · rw [hu0]
      by_cases hv2 : v = q2
      · rw [hv2, mkT_symm12 hAsym q1 q0 q2, mkT_symm12 hAsym q3 q0 q2,
          mkT_symm23 hAsym q0 q3 q2, hT_Q.2.1]
      · rw [mkT_symm12 hAsym q1 q0 v, mkT_symm12 hAsym q3 q0 v,
          hconst q0 q1 (Or.inl rfl) (Or.inr (Or.inl rfl)) v hv0 hv1 hv2 hv3,
          hconst q0 q3 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) v hv0 hv1 hv2 hv3, h13eq]
    · rw [hv0]
      by_cases hu2 : u = q2
      · rw [hu2, mkT_symm13 hAsym q1 q2 q0, mkT_symm13 hAsym q3 q2 q0,
          mkT_symm23 hAsym q0 q2 q1, hT_Q.2.1]
      · rw [mkT_symm13 hAsym q1 u q0, mkT_symm13 hAsym q3 u q0,
          mkT_symm23 hAsym q0 u q1, mkT_symm23 hAsym q0 u q3,
          hconst q0 q1 (Or.inl rfl) (Or.inr (Or.inl rfl)) u hu0 hu1 hu2 hu3,
          hconst q0 q3 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) u hu0 hu1 hu2 hu3, h13eq]
    · by_cases hu2 : u = q2 <;> by_cases hv2 : v = q2
      · rw [hu2, hv2]; simp [mkT_diag23 hAsym hA0]
      · rw [hu2, mkT_symm12 hAsym q3 q2 v,
          hconst q1 q2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) v hv0 hv1 hv2 hv3,
          hconst q2 q3 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) v hv0 hv1 hv2 hv3,
          hV4_w0.2.2, hV4_w0.2.1, h13eq]
      · rw [hv2, mkT_symm23 hAsym q1 u q2, mkT_symm23 hAsym q3 u q2, mkT_symm12 hAsym q3 q2 u,
          hconst q1 q2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) u hu0 hu1 hu2 hu3,
          hconst q2 q3 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) u hu0 hu1 hu2 hu3,
          hV4_w0.2.2, hV4_w0.2.1, h13eq]
      · have ho := hout_eq u v hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
        rw [ho.1, ho.2.2]
  · apply hkill23
    apply swap_mem_of_T_eq hAsym hA0 hP
    intro u v hu2 hu3 hv2 hv3
    by_cases hu0 : u = q0 <;> by_cases hv0 : v = q0
    · rw [hu0, hv0]; simp [mkT_diag23 hAsym hA0]
    · rw [hu0]
      by_cases hv1 : v = q1
      · rw [hv1, mkT_symm12 hAsym q2 q0 q1, mkT_symm12 hAsym q3 q0 q1,
          mkT_symm23 hAsym q0 q2 q1, mkT_symm23 hAsym q0 q3 q1, hT_Q.1]
      · rw [mkT_symm12 hAsym q2 q0 v, mkT_symm12 hAsym q3 q0 v,
          hconst q0 q2 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) v hv0 hv1 hv2 hv3,
          hconst q0 q3 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) v hv0 hv1 hv2 hv3, h23eq]
    · rw [hv0]
      by_cases hu1 : u = q1
      · rw [hu1, mkT_symm13 hAsym q2 q1 q0, mkT_symm13 hAsym q3 q1 q0, hT_Q.1]
      · rw [mkT_symm13 hAsym q2 u q0, mkT_symm13 hAsym q3 u q0,
          mkT_symm23 hAsym q0 u q2, mkT_symm23 hAsym q0 u q3,
          hconst q0 q2 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) u hu0 hu1 hu2 hu3,
          hconst q0 q3 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) u hu0 hu1 hu2 hu3, h23eq]
    · by_cases hu1 : u = q1 <;> by_cases hv1 : v = q1
      · rw [hu1, hv1]; simp [mkT_diag23 hAsym hA0]
      · rw [hu1, mkT_symm12 hAsym q2 q1 v, mkT_symm12 hAsym q3 q1 v,
          hconst q1 q2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) v hv0 hv1 hv2 hv3,
          hconst q1 q3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) v hv0 hv1 hv2 hv3,
          hV4_w0.2.2, hV4_w0.1, h23eq]
      · rw [hv1, mkT_symm23 hAsym q2 u q1, mkT_symm23 hAsym q3 u q1,
          mkT_symm12 hAsym q2 q1 u, mkT_symm12 hAsym q3 q1 u,
          hconst q1 q2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) u hu0 hu1 hu2 hu3,
          hconst q1 q3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) u hu0 hu1 hu2 hu3,
          hV4_w0.2.2, hV4_w0.1, h23eq]
      · have ho := hout_eq u v hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
        rw [ho.2.1, ho.2.2]

-- 3. Codimension-1 [4, 4, 4] Lemma (`P` abelian with order-32 codim-1 subgroup of V4^3 is impossible!)
private def c444A0 : Equiv.Perm V := Equiv.swap 0 1 * Equiv.swap 2 3
private def c444A1 : Equiv.Perm V := Equiv.swap 4 5 * Equiv.swap 6 7
private def c444A2 : Equiv.Perm V := Equiv.swap 8 9 * Equiv.swap 10 11
private def c444B01 : Equiv.Perm V := Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 4 6 * Equiv.swap 5 7
private def c444B02 : Equiv.Perm V := Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 8 10 * Equiv.swap 9 11

private def c444Elem (m : Fin 32) : Equiv.Perm V :=
  (if (m.val &&& 1) != 0 then c444A0 else 1) *
  (if (m.val &&& 2) != 0 then c444A1 else 1) *
  (if (m.val &&& 4) != 0 then c444A2 else 1) *
  (if (m.val &&& 8) != 0 then c444B01 else 1) *
  (if (m.val &&& 16) != 0 then c444B02 else 1)

private def c444Rep (k : Fin 15) : V × V :=
  match k.val with
  | 0 => (1, 2) | 1 => (1, 4) | 2 => (1, 8) | 3 => (2, 4) | 4 => (2, 8)
  | 5 => (3, 4) | 6 => (3, 8) | 7 => (4, 5) | 8 => (4, 6) | 9 => (4, 7)
  | 10 => (4, 8) | 11 => (4, 10) | 12 => (8, 9) | 13 => (8, 10) | _ => (8, 11)

private def c444RepMask (k : Fin 15) : Nat :=
  match k.val with
  | 0 => 1          -- v0
  | 1 => 2          -- v1
  | 2 => 2          -- v1
  | 3 => 4          -- v2
  | 4 => 8          -- v3
  | 5 => 1 + 2 + 4  -- v0 + v1 + v2
  | 6 => 1 + 2 + 8  -- v0 + v1 + v3
  | 7 => 16         -- v4
  | 8 => 32         -- v5
  | 9 => 64         -- v6
  | 10 => 128       -- v7
  | 11 => 4 + 8 + 128 -- v2 + v3 + v7
  | 12 => 256       -- v8
  | 13 => 512       -- v9
  | _ => 1024       -- v10

private def sameTriple3 (a b c x y z : V) : Bool :=
  (a == x && ((b == y && c == z) || (b == z && c == y))) ||
  (a == y && ((b == x && c == z) || (b == z && c == x))) ||
  (a == z && ((b == x && c == y) || (b == y && c == x)))

private lemma mkT_eq_of_sameTriple3 {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {a b c x y z : V} (h : sameTriple3 a b c x y z = true) :
    mkT A a b c = mkT A x y z := by
  simp only [sameTriple3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rfl
  · exact mkT_symm23 hAsym _ _ _
  · exact mkT_symm12 hAsym _ _ _
  · rw [mkT_symm13 hAsym, mkT_symm23 hAsym]
  · rw [mkT_symm12 hAsym, mkT_symm23 hAsym]
  · exact mkT_symm13 hAsym _ _ _

private def c444Orb (i j : V) : Option (Fin 15) :=
  if i == 0 || j == 0 || i == j then none
  else
    let a := min i.val j.val
    let b := max i.val j.val
    if b < 4 then some 0
    else if a == 1 then (if b < 8 then some 1 else some 2)
    else if a == 2 then (if b < 8 then some 3 else some 4)
    else if a == 3 then (if b < 8 then some 5 else some 6)
    else if b < 8 then
      if a / 2 == b / 2 then some 7
      else if a % 2 == b % 2 then some 8
      else some 9
    else if a < 8 then
      if (a < 6 && b < 10) || (6 <= a && 10 <= b) then some 10 else some 11
    else
      if a / 2 == b / 2 then some 12
      else if a % 2 == b % 2 then some 13
      else some 14

private def c444Mask (i j : V) : Nat :=
  match c444Orb i j with
  | none => 0
  | some k => c444RepMask k

private lemma c444Orb_complete :
    ∀ i j : V, i ≠ 0 → j ≠ 0 → i ≠ j →
      (match c444Orb i j with
       | none => false
       | some k =>
           let (u, w) := c444Rep k
           (List.finRange 32).any fun m =>
             let p := c444Elem m
             sameTriple3 (p 0) (p i) (p j) 0 u w) = true := by decide

private def evalMask11 (mask : Nat) (v : Fin 11 → ZMod 2) : ZMod 2 :=
  ∑ r : Fin 11, if mask.testBit r.val then v r else 0

private lemma evalMask11_bit (i : Fin 11) (v : Fin 11 → ZMod 2) :
    evalMask11 (2 ^ i.val) v = v i := by
  simp only [evalMask11]
  have hterm : ∀ r : Fin 11, (if (2 ^ i.val).testBit r.val then v r else 0) = if r = i then v i else 0 := by
    intro r
    have htb : (2 ^ i.val).testBit r.val = decide (i.val = r.val) := Nat.testBit_two_pow
    rw [htb]
    by_cases h : r = i
    · subst h; simp
    · have hne : i.val ≠ r.val := fun he => h (Fin.ext he.symm)
      simp [h, hne]
  simp [hterm]

private lemma evalMask11_xor (m1 m2 : Nat) (v : Fin 11 → ZMod 2) :
    evalMask11 (m1 ^^^ m2) v = evalMask11 m1 v + evalMask11 m2 v := by
  simp only [evalMask11, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Nat.testBit_xor]
  cases m1.testBit r.val <;> cases m2.testBit r.val <;> simp [z2_add_self]

private lemma evalMask11_2 (i j : Fin 11) (v : Fin 11 → ZMod 2) :
    evalMask11 (2 ^ i.val ^^^ 2 ^ j.val) v = v i + v j := by
  rw [evalMask11_xor, evalMask11_bit, evalMask11_bit]

private lemma evalMask11_3 (i j k : Fin 11) (v : Fin 11 → ZMod 2) :
    evalMask11 (2 ^ i.val ^^^ 2 ^ j.val ^^^ 2 ^ k.val) v = v i + v j + v k := by
  rw [evalMask11_xor, evalMask11_xor, evalMask11_bit, evalMask11_bit, evalMask11_bit]

private lemma evalMask11_4 (i j k l : Fin 11) (v : Fin 11 → ZMod 2) :
    evalMask11 (2 ^ i.val ^^^ 2 ^ j.val ^^^ 2 ^ k.val ^^^ 2 ^ l.val) v = v i + v j + v k + v l := by
  rw [evalMask11_xor, evalMask11_xor, evalMask11_xor, evalMask11_bit, evalMask11_bit, evalMask11_bit, evalMask11_bit]

private def inSpan4 (e0 e1 e2 e3 x : Nat) : Bool :=
  (List.finRange 2).any fun a =>
  (List.finRange 2).any fun b =>
  (List.finRange 2).any fun c =>
  (List.finRange 2).any fun d =>
    x == ((if a == 1 then e0 else 0) ^^^ (if b == 1 then e1 else 0) ^^^
          (if c == 1 then e2 else 0) ^^^ (if d == 1 then e3 else 0))

private lemma evalMask11_zero_of_inSpan4 {e0 e1 e2 e3 x : Nat} {v : Fin 11 → ZMod 2}
    (h0 : evalMask11 e0 v = 0) (h1 : evalMask11 e1 v = 0)
    (h2 : evalMask11 e2 v = 0) (h3 : evalMask11 e3 v = 0)
    (hx : inSpan4 e0 e1 e2 e3 x = true) :
    evalMask11 x v = 0 := by
  simp only [inSpan4, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq] at hx
  rcases hx with ⟨a, b, c, d, rfl⟩
  rw [evalMask11_xor, evalMask11_xor, evalMask11_xor]
  have hzero : evalMask11 0 v = 0 := by simp [evalMask11]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [h0, h1, h2, h3, hzero]

private def diffInSpan (q : Equiv.Perm V) (e0 e1 e2 e3 : Nat) : Bool :=
  (List.finRange 12).all fun i => (List.finRange 12).all fun j =>
    inSpan4 e0 e1 e2 e3 (c444Mask (q 0) (q i) ^^^ c444Mask (q 0) (q j) ^^^ c444Mask (q i) (q j) ^^^ c444Mask i j)

private def c444B0 : Equiv.Perm V := Equiv.swap 0 2 * Equiv.swap 1 3
private def c444Q23_0 : Equiv.Perm V := Equiv.swap 2 3 * Equiv.swap 4 8 * Equiv.swap 5 9 * Equiv.swap 6 10 * Equiv.swap 7 11
private def c444Q23_1 : Equiv.Perm V := Equiv.swap 2 3 * Equiv.swap 4 8 * Equiv.swap 5 9 * Equiv.swap 6 11 * Equiv.swap 7 10
private def c444Q12_0 : Equiv.Perm V := Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 6 * Equiv.swap 3 7 * Equiv.swap 10 11
private def c444Q12_1 : Equiv.Perm V := Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 7 * Equiv.swap 3 6 * Equiv.swap 10 11
private def c444Q13_0 : Equiv.Perm V := Equiv.swap 0 8 * Equiv.swap 1 9 * Equiv.swap 2 10 * Equiv.swap 3 11 * Equiv.swap 6 7
private def c444Q13_1 : Equiv.Perm V := Equiv.swap 0 8 * Equiv.swap 1 9 * Equiv.swap 2 11 * Equiv.swap 3 10 * Equiv.swap 6 7

private lemma span_swap01 : diffInSpan (Equiv.swap 0 1) 3 0 0 0 = true := by decide
private lemma span_swap45 : diffInSpan (Equiv.swap 4 5) 96 0 0 0 = true := by decide
private lemma span_swap89 : diffInSpan (Equiv.swap 8 9) 1536 0 0 0 = true := by decide
private lemma span_b0 : diffInSpan c444B0 12 0 0 0 = true := by decide
private lemma span_q23_0 : diffInSpan c444Q23_0 15 272 544 1088 = true := by decide
private lemma span_q23_1 : diffInSpan c444Q23_1 15 272 1056 576 = true := by decide
private lemma span_q12_0 : diffInSpan c444Q12_0 113 18 36 1548 = true := by decide
private lemma span_q12_1 : diffInSpan c444Q12_1 113 18 68 1548 = true := by decide
private lemma span_q13_0 : diffInSpan c444Q13_0 1793 258 520 108 = true := by decide
private lemma span_q13_1 : diffInSpan c444Q13_1 1793 258 1032 108 = true := by decide

private lemma codim1_444_false {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (hComm : ∀ p ∈ P, ∀ q ∈ P, p * q = q * p)
    (hA0_mem : c444A0 ∈ P) (hA1_mem : c444A1 ∈ P) (hA2_mem : c444A2 ∈ P)
    (hB01_mem : c444B01 ∈ P) (hB02_mem : c444B02 ∈ P) :
    False := by
  have hElem_mem : ∀ m : Fin 32, c444Elem m ∈ P := fun m => by
    simp only [c444Elem]
    apply P.mul_mem; apply P.mul_mem; apply P.mul_mem; apply P.mul_mem
    · split_ifs; exact hA0_mem; exact P.one_mem
    · split_ifs; exact hA1_mem; exact P.one_mem
    · split_ifs; exact hA2_mem; exact P.one_mem
    · split_ifs; exact hB01_mem; exact P.one_mem
    · split_ifs; exact hB02_mem; exact P.one_mem
  have hElemT : ∀ (m : Fin 32) (i j k : V), mkT A (c444Elem m i) (c444Elem m j) (c444Elem m k) = mkT A i j k :=
    fun m => (hP _).mp (hElem_mem m)
  let v : Fin 11 → ZMod 2 := fun r =>
    match r.val with
    | 0 => mkT A 0 1 2 | 1 => mkT A 0 1 4 | 2 => mkT A 0 2 4 | 3 => mkT A 0 2 8
    | 4 => mkT A 0 4 5 | 5 => mkT A 0 4 6 | 6 => mkT A 0 4 7 | 7 => mkT A 0 4 8
    | 8 => mkT A 0 8 9 | 9 => mkT A 0 8 10 | _ => mkT A 0 8 11
  -- The 4 1-line cocycle identities!
  have h018 : mkT A 0 1 8 = mkT A 0 1 4 := by
    have h1 := (hP c444A0).mp hA0_mem 0 4 8
    have hval : c444A0 0 = 1 ∧ c444A0 4 = 4 ∧ c444A0 8 = 8 := by decide
    rw [hval.1, hval.2.1, hval.2.2, mkT_eq_sum_three 1 4 8 0,
      mkT_symm13 hAsym 1 4 0, mkT_symm23 hAsym 0 4 1,
      mkT_symm13 hAsym 1 8 0, mkT_symm23 hAsym 0 8 1,
      mkT_symm13 hAsym 4 8 0, mkT_symm23 hAsym 0 8 4] at h1
    have h2 : (mkT A 0 1 4 + mkT A 0 1 8) + mkT A 0 4 8 = 0 + mkT A 0 4 8 := by rw [zero_add]; exact h1
    have h3 : mkT A 0 1 4 + mkT A 0 1 8 = 0 := add_right_cancel h2
    calc mkT A 0 1 8 = mkT A 0 1 4 + (mkT A 0 1 4 + mkT A 0 1 8) := by
          calc _ = (mkT A 0 1 4 + mkT A 0 1 4) + mkT A 0 1 8 := by rw [z2_add_self, zero_add]
            _ = _ := by ring
      _ = mkT A 0 1 4 := by rw [h3, add_zero]
  have h034 : mkT A 0 3 4 = mkT A 0 1 2 + mkT A 0 1 4 + mkT A 0 2 4 := by
    have h1 := (hP c444A0).mp hA0_mem 0 3 4
    have hval : c444A0 0 = 1 ∧ c444A0 3 = 2 ∧ c444A0 4 = 4 := by decide
    rw [hval.1, hval.2.1, hval.2.2, mkT_eq_sum_three 1 2 4 0,
      mkT_symm13 hAsym 1 2 0, mkT_symm23 hAsym 0 2 1,
      mkT_symm13 hAsym 1 4 0, mkT_symm23 hAsym 0 4 1,
      mkT_symm13 hAsym 2 4 0, mkT_symm23 hAsym 0 4 2] at h1
    exact h1.symm
  have h038 : mkT A 0 3 8 = mkT A 0 1 2 + mkT A 0 1 4 + mkT A 0 2 8 := by
    have h1 := (hP c444A0).mp hA0_mem 0 3 8
    have hval : c444A0 0 = 1 ∧ c444A0 3 = 2 ∧ c444A0 8 = 8 := by decide
    rw [hval.1, hval.2.1, hval.2.2, mkT_eq_sum_three 1 2 8 0,
      mkT_symm13 hAsym 1 2 0, mkT_symm23 hAsym 0 2 1,
      mkT_symm13 hAsym 1 8 0, mkT_symm23 hAsym 0 8 1,
      mkT_symm13 hAsym 2 8 0, mkT_symm23 hAsym 0 8 2, h018] at h1
    exact h1.symm
  have h0410 : mkT A 0 4 10 = mkT A 0 2 4 + mkT A 0 2 8 + mkT A 0 4 8 := by
    have h1 := (hP c444B01).mp hB01_mem 0 4 8
    have hv1 : c444B01 0 = 2 ∧ c444B01 4 = 6 ∧ c444B01 8 = 8 := by decide
    rw [hv1.1, hv1.2.1, hv1.2.2, mkT_eq_sum_three 2 6 8 0,
      mkT_symm13 hAsym 2 6 0, mkT_symm23 hAsym 0 6 2,
      mkT_symm13 hAsym 2 8 0, mkT_symm23 hAsym 0 8 2,
      mkT_symm13 hAsym 6 8 0, mkT_symm23 hAsym 0 8 6] at h1
    have h026 : mkT A 0 2 6 = mkT A 0 2 4 := by
      have h2 := (hP c444B01).mp hB01_mem 0 2 6
      have hv2 : c444B01 0 = 2 ∧ c444B01 2 = 0 ∧ c444B01 6 = 4 := by decide
      rw [hv2.1, hv2.2.1, hv2.2.2, mkT_symm12 hAsym 2 0 4] at h2
      exact h2.symm
    have h068 : mkT A 0 6 8 = mkT A 0 4 10 := by
      have h2 := (hP (c444B01 * c444B02)).mp (P.mul_mem hB01_mem hB02_mem) 0 6 8
      have hv2 : (c444B01 * c444B02) 0 = 0 ∧ (c444B01 * c444B02) 6 = 4 ∧ (c444B01 * c444B02) 8 = 10 := by decide
      rw [hv2.1, hv2.2.1, hv2.2.2] at h2
      exact h2.symm
    rw [h026, h068] at h1
    calc mkT A 0 4 10 = (mkT A 0 2 4 + mkT A 0 2 8) + ((mkT A 0 2 4 + mkT A 0 2 8) + mkT A 0 4 10) := by
          calc _ = ((mkT A 0 2 4 + mkT A 0 2 8) + (mkT A 0 2 4 + mkT A 0 2 8)) + mkT A 0 4 10 := by rw [z2_add_self, zero_add]
            _ = _ := by ring
      _ = mkT A 0 2 4 + mkT A 0 2 8 + mkT A 0 4 8 := by rw [h1]
  have hRep_eval : ∀ k : Fin 15,
      mkT A 0 (c444Rep k).1 (c444Rep k).2 = evalMask11 (c444RepMask k) v := by
    intro k
    fin_cases k
    · exact (evalMask11_bit 0 v).symm
    · exact (evalMask11_bit 1 v).symm
    · exact h018.trans (evalMask11_bit 1 v).symm
    · exact (evalMask11_bit 2 v).symm
    · exact (evalMask11_bit 3 v).symm
    · exact h034.trans (evalMask11_3 0 1 2 v).symm
    · exact h038.trans (evalMask11_3 0 1 3 v).symm
    · exact (evalMask11_bit 4 v).symm
    · exact (evalMask11_bit 5 v).symm
    · exact (evalMask11_bit 6 v).symm
    · exact (evalMask11_bit 7 v).symm
    · exact h0410.trans (evalMask11_3 2 3 7 v).symm
    · exact (evalMask11_bit 8 v).symm
    · exact (evalMask11_bit 9 v).symm
    · exact (evalMask11_bit 10 v).symm
  have hT0_eval : ∀ i j : V, mkT A 0 i j = evalMask11 (c444Mask i j) v := by
    intro i j
    by_cases h0 : i = 0 ∨ j = 0 ∨ i = j
    · have hnone : c444Orb i j = none := by
        simp only [c444Orb]; rcases h0 with rfl | rfl | rfl <;> simp
      simp only [c444Mask, hnone, evalMask11, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte,
        Finset.sum_const_zero]
      rcases h0 with rfl | rfl | rfl
      · exact mkT_diag12 hA0 _ _
      · exact mkT_diag13 hAsym hA0 _ _
      · exact mkT_diag23 hAsym hA0 _ _
    · push Not at h0
      have hc := c444Orb_complete i j h0.1 h0.2.1 h0.2.2
      cases ho : c444Orb i j
      · rw [ho] at hc; exact Bool.noConfusion hc
      · rename_i k
        rw [ho] at hc
        simp only [List.any_eq_true, List.mem_finRange, true_and] at hc
        rcases hc with ⟨m, hm⟩
        simp only [c444Mask, ho, ← hRep_eval k]
        exact (hElemT m 0 i j).symm.trans (mkT_eq_of_sameTriple3 hAsym hm)
  have hmem_P_of_span : ∀ (q : Equiv.Perm V) (e0 e1 e2 e3 : Nat),
      diffInSpan q e0 e1 e2 e3 = true →
      evalMask11 e0 v = 0 → evalMask11 e1 v = 0 → evalMask11 e2 v = 0 → evalMask11 e3 v = 0 →
      q ∈ P := by
    intro q e0 e1 e2 e3 hsp he0 he1 he2 he3
    have h0 : ∀ i j : V, mkT A (q 0) (q i) (q j) = mkT A 0 i j := fun i j => by
      simp only [diffInSpan, List.all_eq_true, List.mem_finRange, true_implies] at hsp
      have hzero := evalMask11_zero_of_inSpan4 he0 he1 he2 he3 (hsp i j)
      rw [evalMask11_xor, evalMask11_xor, evalMask11_xor, ← hT0_eval, ← hT0_eval, ← hT0_eval, ← hT0_eval] at hzero
      have hcoc : mkT A (q 0) (q i) (q j) = mkT A 0 (q 0) (q i) + mkT A 0 (q 0) (q j) + mkT A 0 (q i) (q j) := by
        rw [mkT_eq_sum_three (q 0) (q i) (q j) 0,
          mkT_symm13 hAsym (q 0) (q i) 0, mkT_symm23 hAsym 0 (q i) (q 0),
          mkT_symm13 hAsym (q 0) (q j) 0, mkT_symm23 hAsym 0 (q j) (q 0),
          mkT_symm13 hAsym (q i) (q j) 0, mkT_symm23 hAsym 0 (q j) (q i)]
      rw [hcoc]
      calc mkT A 0 (q 0) (q i) + mkT A 0 (q 0) (q j) + mkT A 0 (q i) (q j)
          = (mkT A 0 (q 0) (q i) + mkT A 0 (q 0) (q j) + mkT A 0 (q i) (q j)) + (mkT A 0 i j + mkT A 0 i j) := by
            rw [z2_add_self, add_zero]
        _ = (mkT A 0 (q 0) (q i) + mkT A 0 (q 0) (q j) + mkT A 0 (q i) (q j) + mkT A 0 i j) + mkT A 0 i j := by ring
        _ = mkT A 0 i j := by rw [hzero, zero_add]
    rw [hP]
    intro i j k
    rw [mkT_eq_sum_three (q i) (q j) (q k) (q 0), mkT_eq_sum_three i j k 0,
      mkT_symm13 hAsym (q i) (q j) (q 0), mkT_symm23 hAsym (q 0) (q j) (q i),
      mkT_symm13 hAsym (q i) (q k) (q 0), mkT_symm23 hAsym (q 0) (q k) (q i),
      mkT_symm13 hAsym (q j) (q k) (q 0), mkT_symm23 hAsym (q 0) (q k) (q j),
      mkT_symm13 hAsym i j 0, mkT_symm23 hAsym 0 j i,
      mkT_symm13 hAsym i k 0, mkT_symm23 hAsym 0 k i,
      mkT_symm13 hAsym j k 0, mkT_symm23 hAsym 0 k j, h0 i j, h0 i k, h0 j k]
  have hnot_comm : ∀ q g : Equiv.Perm V, g ∈ P → q * g ≠ g * q → q ∈ P → False :=
    fun q g hg hne hq => hne (hComm q hq g hg)
  have hev0 : evalMask11 0 v = 0 := by simp [evalMask11]
  -- 1. Kill v0 + v1 = 0, v5 + v6 = 0, v9 + v10 = 0, v2 + v3 = 0!
  have h01 : v 0 + v 1 = 1 := by
    rcases z2_cases (v 0 + v 1) with h | h; swap; exact h
    exfalso
    apply hnot_comm (Equiv.swap 0 1) c444B01 hB01_mem (by decide)
    exact hmem_P_of_span _ _ _ _ _ span_swap01 ((evalMask11_2 0 1 v).trans h) hev0 hev0 hev0
  have h56 : v 5 + v 6 = 1 := by
    rcases z2_cases (v 5 + v 6) with h | h; swap; exact h
    exfalso
    apply hnot_comm (Equiv.swap 4 5) c444B01 hB01_mem (by decide)
    exact hmem_P_of_span _ _ _ _ _ span_swap45 ((evalMask11_2 5 6 v).trans h) hev0 hev0 hev0
  have h910 : v 9 + v 10 = 1 := by
    rcases z2_cases (v 9 + v 10) with h | h; swap; exact h
    exfalso
    apply hnot_comm (Equiv.swap 8 9) c444B02 hB02_mem (by decide)
    exact hmem_P_of_span _ _ _ _ _ span_swap89 ((evalMask11_2 9 10 v).trans h) hev0 hev0 hev0
  have h23 : v 2 + v 3 = 1 := by
    rcases z2_cases (v 2 + v 3) with h | h; swap; exact h
    exfalso
    have hb0 : c444B0 ∈ P :=
      hmem_P_of_span _ _ _ _ _ span_b0 ((evalMask11_2 2 3 v).trans h) hev0 hev0 hev0
    exact isolated_V4_false hAsym hA0 hP hComm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hA0_mem hb0
  -- 2. Pigeonhole on v 1, v 4, v 8 ∈ ZMod 2!
  have hpig : v 4 = v 8 ∨ v 1 = v 4 ∨ v 1 = v 8 := by
    rcases z2_cases (v 1) with a | a <;> rcases z2_cases (v 4) with b | b <;>
    rcases z2_cases (v 8) with c | c <;> simp [a, b, c]
  have hpair : ∀ x y z : ZMod 2, y + z = 1 → x = y ∨ x = z := fun x y z hyz => by
    rcases z2_cases x with hx | hx <;> rcases z2_cases y with hy | hy <;>
    rcases z2_cases z with hz | hz <;> simp [hx, hy, hz] at hyz ⊢
  rcases hpig with h48 | h14 | h18
  · rcases hpair (v 5) (v 9) (v 10) h910 with h59 | h510
    · apply hnot_comm c444Q23_0 c444A1 hA1_mem (by decide)
      apply hmem_P_of_span _ _ _ _ _ span_q23_0
      · exact (evalMask11_4 0 1 2 3 v).trans (by
          calc v 0 + v 1 + v 2 + v 3 = (v 0 + v 1) + (v 2 + v 3) := by ring
            _ = 0 := by rw [h01, h23, z2_one_add_one])
      · exact (evalMask11_2 4 8 v).trans (by rw [h48, z2_add_self])
      · exact (evalMask11_2 5 9 v).trans (by rw [h59, z2_add_self])
      · exact (evalMask11_2 6 10 v).trans (by
          have h610 : v 6 + v 10 = (v 5 + v 6) + (v 9 + v 10) + (v 5 + v 9) := by
            calc v 6 + v 10 = v 6 + v 10 + (v 5 + v 5) + (v 9 + v 9) := by rw [z2_add_self, z2_add_self, add_zero, add_zero]
              _ = _ := by ring
          rw [h610, h56, h910, h59, z2_one_add_one, z2_add_self, add_zero])
    · apply hnot_comm c444Q23_1 c444A1 hA1_mem (by decide)
      apply hmem_P_of_span _ _ _ _ _ span_q23_1
      · exact (evalMask11_4 0 1 2 3 v).trans (by
          calc v 0 + v 1 + v 2 + v 3 = (v 0 + v 1) + (v 2 + v 3) := by ring
            _ = 0 := by rw [h01, h23, z2_one_add_one])
      · exact (evalMask11_2 4 8 v).trans (by rw [h48, z2_add_self])
      · exact (evalMask11_2 5 10 v).trans (by rw [h510, z2_add_self])
      · exact (evalMask11_2 6 9 v).trans (by
          have h69 : v 6 + v 9 = (v 5 + v 6) + (v 9 + v 10) + (v 5 + v 10) := by
            calc v 6 + v 9 = v 6 + v 9 + (v 5 + v 5) + (v 10 + v 10) := by rw [z2_add_self, z2_add_self, add_zero, add_zero]
              _ = _ := by ring
          rw [h69, h56, h910, h510, z2_one_add_one, z2_add_self, add_zero])
  · rcases hpair (v 2) (v 5) (v 6) h56 with h25 | h26
    · apply hnot_comm c444Q12_0 c444A0 hA0_mem (by decide)
      apply hmem_P_of_span _ _ _ _ _ span_q12_0
      · exact (evalMask11_4 0 4 5 6 v).trans (by
          calc v 0 + v 4 + v 5 + v 6 = v 0 + v 4 + v 5 + v 6 + (v 1 + v 1) := by rw [z2_add_self, add_zero]
            _ = (v 0 + v 1) + (v 5 + v 6) + (v 1 + v 4) := by ring
            _ = 0 := by rw [h01, h56, h14, z2_one_add_one, z2_add_self, add_zero])
      · exact (evalMask11_2 1 4 v).trans (by rw [h14, z2_add_self])
      · exact (evalMask11_2 2 5 v).trans (by rw [h25, z2_add_self])
      · exact (evalMask11_4 2 3 9 10 v).trans (by
          calc v 2 + v 3 + v 9 + v 10 = (v 2 + v 3) + (v 9 + v 10) := by ring
            _ = 0 := by rw [h23, h910, z2_one_add_one])
    · apply hnot_comm c444Q12_1 c444A0 hA0_mem (by decide)
      apply hmem_P_of_span _ _ _ _ _ span_q12_1
      · exact (evalMask11_4 0 4 5 6 v).trans (by
          calc v 0 + v 4 + v 5 + v 6 = v 0 + v 4 + v 5 + v 6 + (v 1 + v 1) := by rw [z2_add_self, add_zero]
            _ = (v 0 + v 1) + (v 5 + v 6) + (v 1 + v 4) := by ring
            _ = 0 := by rw [h01, h56, h14, z2_one_add_one, z2_add_self, add_zero])
      · exact (evalMask11_2 1 4 v).trans (by rw [h14, z2_add_self])
      · exact (evalMask11_2 2 6 v).trans (by rw [h26, z2_add_self])
      · exact (evalMask11_4 2 3 9 10 v).trans (by
          calc v 2 + v 3 + v 9 + v 10 = (v 2 + v 3) + (v 9 + v 10) := by ring
            _ = 0 := by rw [h23, h910, z2_one_add_one])
  · rcases hpair (v 3) (v 9) (v 10) h910 with h39 | h310
    · apply hnot_comm c444Q13_0 c444A0 hA0_mem (by decide)
      apply hmem_P_of_span _ _ _ _ _ span_q13_0
      · exact (evalMask11_4 0 8 9 10 v).trans (by
          calc v 0 + v 8 + v 9 + v 10 = v 0 + v 8 + v 9 + v 10 + (v 1 + v 1) := by rw [z2_add_self, add_zero]
            _ = (v 0 + v 1) + (v 9 + v 10) + (v 1 + v 8) := by ring
            _ = 0 := by rw [h01, h910, h18, z2_one_add_one, z2_add_self, add_zero])
      · exact (evalMask11_2 1 8 v).trans (by rw [h18, z2_add_self])
      · exact (evalMask11_2 3 9 v).trans (by rw [h39, z2_add_self])
      · exact (evalMask11_4 2 3 5 6 v).trans (by
          calc v 2 + v 3 + v 5 + v 6 = (v 2 + v 3) + (v 5 + v 6) := by ring
            _ = 0 := by rw [h23, h56, z2_one_add_one])
    · apply hnot_comm c444Q13_1 c444A0 hA0_mem (by decide)
      apply hmem_P_of_span _ _ _ _ _ span_q13_1
      · exact (evalMask11_4 0 8 9 10 v).trans (by
          calc v 0 + v 8 + v 9 + v 10 = v 0 + v 8 + v 9 + v 10 + (v 1 + v 1) := by rw [z2_add_self, add_zero]
            _ = (v 0 + v 1) + (v 9 + v 10) + (v 1 + v 8) := by ring
            _ = 0 := by rw [h01, h910, h18, z2_one_add_one, z2_add_self, add_zero])
      · exact (evalMask11_2 1 8 v).trans (by rw [h18, z2_add_self])
      · exact (evalMask11_2 3 10 v).trans (by rw [h310, z2_add_self])
      · exact (evalMask11_4 2 3 5 6 v).trans (by
          calc v 2 + v 3 + v 5 + v 6 = (v 2 + v 3) + (v 5 + v 6) := by ring
            _ = 0 := by rw [h23, h56, z2_one_add_one])

-- 4. Full Case C Annihilation (ALL elementary abelian 2-groups P with |Fix(P)| ≤ 2 and 34 ≤ |O_x|)!
private abbrev Vec := V → ZMod 2
private def mkB (A : Mat) (x : Vec) (i j : V) : ZMod 2 := A i j + x i + x j
private def mkOrb (A : Mat) (P : Subgroup (Equiv.Perm V)) (x y : Vec) : Prop :=
  ∃ p : P, ∀ i j, mkB A x i j = mkB A y (p.val i) (p.val j)

open scoped Classical in
private noncomputable def orbSet (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) : Finset Vec :=
  Finset.univ.filter (fun z => mkOrb A P x z)

open scoped Classical in
private lemma caseC_false {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (hSq : ∀ p ∈ P, p ^ 2 = 1)
    (hComm : ∀ p ∈ P, ∀ q ∈ P, p * q = q * p)
    (_hFix : ∀ F : Finset V, (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2)
    {x : Vec}
    (hOx34 : 34 ≤ (orbSet A P x).card)
    (hcentral_swap : ∀ a b : V, a ≠ b → Equiv.swap a b ∈ P →
      (∀ p ∈ P, ∀ i ∈ ({a, b} : Finset V), p i ∈ ({a, b} : Finset V)) →
      ∀ i j, mkB A x (Equiv.swap a b i) (Equiv.swap a b j) = mkB A x i j) :
    False := by
  have hP_invol : ∀ p ∈ P, ∀ i : V, p (p i) = i := fun p hp i => by
    have h := congr_arg (fun q : Equiv.Perm V => q i) (hSq p hp)
    simpa [sq] using h
  have hP_inv_eq : ∀ p ∈ P, p⁻¹ = p := fun p hp =>
    Equiv.ext fun i => (p.symm_apply_eq).mpr (hP_invol p hp i).symm
  -- Step 1: Orbits of P on V and regularity on each orbit!
  let orbV (v : V) : Finset V := Finset.univ.filter (fun w => ∃ p : P, p.val v = w)
  have hmem_orbV_self : ∀ v : V, v ∈ orbV v := fun v =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨1, rfl⟩⟩
  have horbV_eq_of_mem : ∀ {v w : V}, w ∈ orbV v → orbV w = orbV v := by
    intro v w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨p, rfl⟩
    ext u; simp only [orbV, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨q * p, rfl⟩
    · rintro ⟨q, rfl⟩; exact ⟨q * p⁻¹, by change q.val (p.val⁻¹ (p.val v)) = _; simp⟩
  have horbV_inv : ∀ (v : V) (p : P), ∀ i ∈ orbV v, p.val i ∈ orbV v := by
    intro v p i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨q, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p * q, rfl⟩⟩
  have hreg : ∀ {v : V} {p q : P}, p.val v = q.val v → ∀ i ∈ orbV v, p.val i = q.val i := by
    intro v p q hpq i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨r, rfl⟩
    have hc1 := congr_arg (fun f : Equiv.Perm V => f v) (hComm p.val p.prop r.val r.prop)
    have hc2 := congr_arg (fun f : Equiv.Perm V => f v) (hComm q.val q.prop r.val r.prop)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hc1 hc2
    rw [hc1, hc2, hpq]
  let Orbs : Finset (Finset V) := Finset.univ.image orbV
  have hOrbs_disj : ∀ O1 ∈ Orbs, ∀ O2 ∈ Orbs, O1 ≠ O2 → Disjoint O1 O2 := by
    intro O1 h1 O2 h2 hne
    rcases Finset.mem_image.mp h1 with ⟨v1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v2, _, rfl⟩
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => hne ?_
    rw [← horbV_eq_of_mem hu1, horbV_eq_of_mem hu2]
  have hOrbs_inv : ∀ O ∈ Orbs, ∀ p ∈ P, ∀ i ∈ O, p i ∈ O := by
    intro O hO p hp i hi
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
    exact horbV_inv v ⟨p, hp⟩ i hi
  have hOrbs_nonempty : ∀ O ∈ Orbs, O.Nonempty := by
    intro O hO; rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact ⟨v, hmem_orbV_self v⟩
  have hOrbs_mem : ∀ i : V, orbV i ∈ Orbs := fun i => Finset.mem_image_of_mem orbV (Finset.mem_univ i)
  have hOrbs_unique : ∀ O ∈ Orbs, ∀ i ∈ O, orbV i = O := by
    intro O hO i hi; rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horbV_eq_of_mem hi
  have hsum_Orbs : ∑ O ∈ Orbs, O.card = 12 := by
    have hunion : Orbs.biUnion id = Finset.univ := by
      ext i; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨orbV i, hOrbs_mem i, hmem_orbV_self i⟩
    have hpw : (Orbs : Set (Finset V)).PairwiseDisjoint id := fun O1 h1 O2 h2 hne =>
      hOrbs_disj O1 h1 O2 h2 hne
    have hcard := Finset.card_biUnion hpw
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  -- Step 2: Orbit restriction permutation `restrictO O p` and orbit size ∈ {1, 2, 4, 8}!
  let restrictO (O : Finset V) (hO : O ∈ Orbs) (p : P) : Equiv.Perm V :=
    { toFun := fun i => if i ∈ O then p.val i else i
      invFun := fun i => if i ∈ O then p.val i else i
      left_inv := fun i => by
        by_cases hi : i ∈ O
        · simp [hi, hOrbs_inv O hO p.val p.prop i hi, hP_invol p.val p.prop i]
        · simp [hi]
      right_inv := fun i => by
        by_cases hi : i ∈ O
        · simp [hi, hOrbs_inv O hO p.val p.prop i hi, hP_invol p.val p.prop i]
        · simp [hi] }
  let restrictHom (O : Finset V) (hO : O ∈ Orbs) : P →* Equiv.Perm V :=
    { toFun := restrictO O hO
      map_one' := by ext i; simp [restrictO]
      map_mul' := fun p q => by
        ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, restrictO, Equiv.coe_fn_mk]
        by_cases hi : i ∈ O
        · simp [hi, hOrbs_inv O hO q.val q.prop i hi]
        · simp [hi] }
  have hrestrictO_sq : ∀ (O : Finset V) (hO : O ∈ Orbs) (p : P), (restrictHom O hO p) ^ 2 = 1 := fun O hO p => by
    ext i; simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq,
      restrictHom, MonoidHom.coe_mk, OneHom.coe_mk, restrictO, Equiv.coe_fn_mk]
    by_cases hi : i ∈ O
    · simp [hi, hOrbs_inv O hO p.val p.prop i hi, hP_invol p.val p.prop i]
    · simp [hi]
  have hcard_range_eq : ∀ O (hO : O ∈ Orbs), Nat.card (restrictHom O hO).range = O.card := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
    have hbij : Function.Bijective (fun g : (restrictHom (orbV v) hO).range =>
        (⟨g.val v, by
          rcases g.prop with ⟨p, hp⟩
          rw [← hp]; change (if v ∈ orbV v then p.val v else v) ∈ orbV v
          simp [hmem_orbV_self v, horbV_inv v p v (hmem_orbV_self v)]⟩ : orbV v)) := by
      constructor
      · intro ⟨g1, ⟨p1, hp1⟩⟩ ⟨g2, ⟨p2, hp2⟩⟩ heq
        apply Subtype.ext; dsimp only; rw [← hp1, ← hp2]
        have hv : p1.val v = p2.val v := by
          have := congr_arg Subtype.val heq
          simpa [← hp1, ← hp2, restrictHom, restrictO, hmem_orbV_self v] using this
        apply Equiv.ext; intro i; simp only [restrictHom, MonoidHom.coe_mk, OneHom.coe_mk, restrictO, Equiv.coe_fn_mk]
        by_cases hi : i ∈ orbV v
        · simp [hi, hreg hv i hi]
        · simp [hi]
      · intro ⟨w, hw⟩
        rcases (Finset.mem_filter.mp hw).2 with ⟨p, rfl⟩
        refine ⟨⟨restrictHom (orbV v) hO p, ⟨p, rfl⟩⟩, Subtype.ext ?_⟩
        simp [restrictHom, restrictO, hmem_orbV_self v]
    rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective hbij, Fintype.card_coe]
  have horb_card_pow2 : ∀ O ∈ Orbs, O.card = 1 ∨ O.card = 2 ∨ O.card = 4 ∨ O.card = 8 := by
    intro O hO
    have hpos : 1 ≤ O.card := Finset.card_pos.mpr (hOrbs_nonempty O hO)
    have hle12 : O.card ≤ 12 := (Finset.card_le_univ O).trans (by simp)
    have hno_odd_prime : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → ¬ (q ∣ O.card) := fun q hqp hq2 hdvd => by
      have : Fact (Nat.Prime q) := ⟨hqp⟩
      rw [← hcard_range_eq O hO] at hdvd
      rcases exists_prime_orderOf_dvd_card' q hdvd with ⟨g, hg⟩
      rcases g.prop with ⟨p, hp⟩
      have hg2 : g ^ 2 = 1 := Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one, ← hp]; exact hrestrictO_sq O hO p)
      have hqd2 : q ∣ 2 := by rw [← hg]; exact orderOf_dvd_of_pow_eq_one hg2
      have hqle2 : q ≤ 2 := Nat.le_of_dvd (by decide) hqd2
      have hqge2 : 2 ≤ q := hqp.two_le
      omega
    have h3 := hno_odd_prime 3 (by decide) (by decide)
    have h5 := hno_odd_prime 5 (by decide) (by decide)
    have h7 := hno_odd_prime 7 (by decide) (by decide)
    have h11 := hno_odd_prime 11 (by decide) (by decide)
    omega
  -- Step 3: Product group G_prod = { g | ∀ O ∈ Orbs, ∃ p : P, ∀ i ∈ O, g i = p i }!
  let G_prod : Subgroup (Equiv.Perm V) :=
    { carrier := { g | ∀ O ∈ Orbs, ∃ p : P, ∀ i ∈ O, g i = p.val i }
      one_mem' := fun _ _ => ⟨1, fun _ _ => rfl⟩
      mul_mem' := fun {g h} hg hh O hO => by
        rcases hg O hO with ⟨p, hp⟩
        rcases hh O hO with ⟨q, hq⟩
        exact ⟨p * q, fun i hi => by
          change g (h i) = p.val (q.val i)
          rw [hq i hi, hp (q.val i) (hOrbs_inv O hO q.val q.prop i hi)]⟩
      inv_mem' := fun {g} hg O hO => by
        rcases hg O hO with ⟨p, hp⟩
        refine ⟨p, fun i hi => ?_⟩
        exact (g.symm_apply_eq).mpr (by rw [hp (p.val i) (hOrbs_inv O hO p.val p.prop i hi), hP_invol p.val p.prop i]) }
  have hP_le_G : P ≤ G_prod := fun p hp _ _ => ⟨⟨p, hp⟩, fun _ _ => rfl⟩
  have hG_invol : ∀ g ∈ G_prod, ∀ i : V, g (g i) = i := fun g hg i => by
    rcases hg (orbV i) (hOrbs_mem i) with ⟨p, hp⟩
    have hi : i ∈ orbV i := hmem_orbV_self i
    rw [hp i hi, hp (p.val i) (hOrbs_inv (orbV i) (hOrbs_mem i) p.val p.prop i hi), hP_invol p.val p.prop i]
  have hG_sq : ∀ g ∈ G_prod, g * g = 1 := fun g hg => Equiv.ext fun i => hG_invol g hg i
  have hG_comm : ∀ g1 ∈ G_prod, ∀ g2 ∈ G_prod, g1 * g2 = g2 * g1 := fun g1 h1 g2 h2 => by
    apply Equiv.ext; intro i
    rcases h1 (orbV i) (hOrbs_mem i) with ⟨p1, hp1⟩
    rcases h2 (orbV i) (hOrbs_mem i) with ⟨p2, hp2⟩
    have hi := hmem_orbV_self i
    change g1 (g2 i) = g2 (g1 i)
    rw [hp2 i hi, hp1 (p2.val i) (horbV_inv i p2 i hi), hp1 i hi, hp2 (p1.val i) (horbV_inv i p1 i hi)]
    exact congr_arg (fun f : Equiv.Perm V => f i) (hComm p1.val p1.prop p2.val p2.prop)
  have hrestrict_mem_G : ∀ (O : Finset V) (hO : O ∈ Orbs) (p : P), restrictHom O hO p ∈ G_prod := by
    intro O hO p O' hO'
    by_cases heq : O' = O
    · subst heq; exact ⟨p, fun i hi => by simp [restrictHom, restrictO, hi]⟩
    · refine ⟨1, fun i hi => ?_⟩
      have hni : i ∉ O := Finset.disjoint_right.mp (hOrbs_disj O hO O' hO' (Ne.symm heq)) hi
      simp [restrictHom, restrictO, hni]
  -- Compute Nat.card G_prod = ∏ O ∈ Orbs, O.card!
  let rep : (O : Orbs) → V := fun O => (hOrbs_nonempty O.val O.prop).choose
  have hrep_mem : ∀ O : Orbs, rep O ∈ O.val := fun O => (hOrbs_nonempty O.val O.prop).choose_spec
  have hG_card : Nat.card G_prod = ∏ O ∈ Orbs, O.card := by
    let Φ : G_prod → ((O : Orbs) → O.val) := fun g O =>
      ⟨g.val (rep O), by
        rcases g.prop O.val O.prop with ⟨p, hp⟩
        rw [hp (rep O) (hrep_mem O)]
        exact hOrbs_inv O.val O.prop p.val p.prop (rep O) (hrep_mem O)⟩
    have hΦ_bij : Function.Bijective Φ := by
      constructor
      · intro g1 g2 heq
        apply Subtype.ext; apply Equiv.ext; intro i
        let O : Orbs := ⟨orbV i, hOrbs_mem i⟩
        rcases g1.prop O.val O.prop with ⟨p1, hp1⟩
        rcases g2.prop O.val O.prop with ⟨p2, hp2⟩
        have hrep_eq : p1.val (rep O) = p2.val (rep O) := by
          have := congr_arg Subtype.val (congr_fun heq O)
          change g1.val (rep O) = g2.val (rep O) at this
          rwa [hp1 (rep O) (hrep_mem O), hp2 (rep O) (hrep_mem O)] at this
        have hiO : i ∈ O.val := hmem_orbV_self i
        have horb_rep : orbV (rep O) = O.val := hOrbs_unique O.val O.prop (rep O) (hrep_mem O)
        rw [hp1 i hiO, hp2 i hiO]
        exact hreg hrep_eq i (horb_rep.symm ▸ hiO)
      · intro f
        have hex_p : ∀ O : Orbs, ∃ p : P, p.val (rep O) = (f O).val := fun O => by
          have hmem : (f O).val ∈ orbV (rep O) := by
            rw [hOrbs_unique O.val O.prop (rep O) (hrep_mem O)]; exact (f O).prop
          exact (Finset.mem_filter.mp hmem).2
        let pO (O : Orbs) : P := (hex_p O).choose
        have hpO : ∀ O : Orbs, (pO O).val (rep O) = (f O).val := fun O => (hex_p O).choose_spec
        let gFun : V → V := fun i => (pO ⟨orbV i, hOrbs_mem i⟩).val i
        have hg_inv : ∀ i : V, gFun (gFun i) = i := fun i => by
          let O : Orbs := ⟨orbV i, hOrbs_mem i⟩
          have him : gFun i ∈ orbV i := horbV_inv i (pO O) i (hmem_orbV_self i)
          have hOeq : (⟨orbV (gFun i), hOrbs_mem (gFun i)⟩ : Orbs) = O :=
            Subtype.ext (horbV_eq_of_mem him)
          change (pO ⟨orbV (gFun i), hOrbs_mem (gFun i)⟩).val (gFun i) = i
          rw [hOeq]
          exact hP_invol (pO O).val (pO O).prop i
        let g : Equiv.Perm V := { toFun := gFun, invFun := gFun, left_inv := hg_inv, right_inv := hg_inv }
        have hg_mem : g ∈ G_prod := fun O hO => ⟨pO ⟨O, hO⟩, fun i hi => by
          change (pO ⟨orbV i, hOrbs_mem i⟩).val i = (pO ⟨O, hO⟩).val i
          have hOeq : (⟨orbV i, hOrbs_mem i⟩ : Orbs) = ⟨O, hO⟩ := Subtype.ext (hOrbs_unique O hO i hi)
          rw [hOeq]⟩
        refine ⟨⟨g, hg_mem⟩, funext fun O => Subtype.ext ?_⟩
        change (pO ⟨orbV (rep O), hOrbs_mem (rep O)⟩).val (rep O) = (f O).val
        have hOeq : (⟨orbV (rep O), hOrbs_mem (rep O)⟩ : Orbs) = O :=
          Subtype.ext (hOrbs_unique O.val O.prop (rep O) (hrep_mem O))
        rw [hOeq, hpO O]
    rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective hΦ_bij, Fintype.card_pi]
    simp only [Fintype.card_coe]
    exact Finset.prod_coe_sort Orbs (fun O => O.card)
  -- Step 4: Exponent sum bound: ∑ eOf O.card ≤ 6, so Nat.card G_prod = 2 ^ E ≤ 64!
  let eOf (n : ℕ) : ℕ := if n = 1 then 0 else if n = 2 then 1 else if n = 4 then 2 else 3
  have heOf_pow : ∀ O ∈ Orbs, O.card = 2 ^ eOf O.card := fun O hO => by
    rcases horb_card_pow2 O hO with h | h | h | h <;> simp [eOf, h]
  have heOf_le : ∀ O ∈ Orbs, 2 * eOf O.card ≤ O.card := fun O hO => by
    rcases horb_card_pow2 O hO with h | h | h | h <;> simp [eOf, h]
  let E_sum : ℕ := ∑ O ∈ Orbs, eOf O.card
  have hE_le6 : E_sum ≤ 6 := by
    have h1 : 2 * E_sum = ∑ O ∈ Orbs, 2 * eOf O.card := Finset.mul_sum Orbs (fun O => eOf O.card) 2
    have h2 : ∑ O ∈ Orbs, 2 * eOf O.card ≤ ∑ O ∈ Orbs, O.card := Finset.sum_le_sum heOf_le
    rw [hsum_Orbs] at h2; omega
  have hG_pow : Nat.card G_prod = 2 ^ E_sum := by
    rw [hG_card, Finset.prod_congr rfl heOf_pow, Finset.prod_pow_eq_pow_sum]
  have hG_le64 : Nat.card G_prod ≤ 64 := by
    rw [hG_pow]; exact (Nat.pow_le_pow_right (by decide) hE_le6).trans (by norm_num)
  have hG_dvd64 : Nat.card G_prod ∣ 64 := by
    rw [hG_pow]; exact (Nat.pow_dvd_pow 2 hE_le6).trans (by norm_num)
  have hP_dvd_G : Nat.card P ∣ Nat.card G_prod := Subgroup.card_dvd_of_le hP_le_G
  have hP_dvd64 : Nat.card P ∣ 64 := hP_dvd_G.trans hG_dvd64
  -- Step 5: Stabilizer T_P of B(x) in P satisfies |O_x| * |T_P| ≤ 2 * |P| => 32 * |T_P| ≤ |P|!
  let T_P : Subgroup P :=
    { carrier := { p : P | ∀ i j, mkB A x (p.val i) (p.val j) = mkB A x i j }
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {p q} hp hq i j => (hp (q.val i) (q.val j)).trans (hq i j)
      inv_mem' := fun {p} hp i j => by
        have h := hp (p.val⁻¹ i) (p.val⁻¹ j)
        change mkB A x (p.val (p.val⁻¹ i)) (p.val (p.val⁻¹ j)) = _ at h
        simpa using h.symm }
  have hT_dvd_P : Nat.card T_P ∣ Nat.card P := Subgroup.card_subgroup_dvd_card T_P
  have hOrb_T_le : (orbSet A P x).card * Nat.card T_P ≤ 2 * Nat.card P := by
    have hex_pz : ∀ z : orbSet A P x, ∃ p : P, ∀ i j, mkB A z.val i j = mkB A x (p.val i) (p.val j) := fun z => by
      have hz : mkOrb A P x z.val := (Finset.mem_filter.mp z.prop).2
      rcases hz with ⟨p, hp⟩
      refine ⟨p⁻¹, fun i j => ?_⟩
      have h := hp (p.val⁻¹ i) (p.val⁻¹ j)
      simpa using h.symm
    let pz (z : orbSet A P x) : P := (hex_pz z).choose
    have hpz : ∀ z : orbSet A P x, ∀ i j, mkB A z.val i j = mkB A x ((pz z).val i) ((pz z).val j) :=
      fun z => (hex_pz z).choose_spec
    let φ : (orbSet A P x) × T_P → P := fun ⟨z, t⟩ => t.val * pz z
    have hfiber_le2 : ∀ p : P, (Finset.univ.filter (fun u : (orbSet A P x) × T_P => φ u = p)).card ≤ 2 := by
      intro p
      let F := Finset.univ.filter (fun u : (orbSet A P x) × T_P => φ u = p)
      by_cases hne : F.Nonempty
      · rcases hne with ⟨⟨z0, t0⟩, h0⟩
        have hφ0 : t0.val * pz z0 = p := (Finset.mem_filter.mp h0).2
        have hsub : F.image Prod.fst ⊆ {z0, ⟨fun i => z0.val i + 1, by
            have hz0 : mkOrb A P x z0.val := (Finset.mem_filter.mp z0.prop).2
            rcases hz0 with ⟨q, hq⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, fun i j => ?_⟩⟩
            rw [hq i j]; simp only [mkB]
            calc A (q.val i) (q.val j) + z0.val (q.val i) + z0.val (q.val j)
                = A (q.val i) (q.val j) + z0.val (q.val i) + z0.val (q.val j) + ((1 : ZMod 2) + 1) := by
                  rw [z2_one_add_one, add_zero]
              _ = A (q.val i) (q.val j) + (z0.val (q.val i) + 1) + (z0.val (q.val j) + 1) := by ring⟩} := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨⟨z', t'⟩, hmem, rfl⟩
          have hφ' : t'.val * pz z' = p := (Finset.mem_filter.mp hmem).2
          have hBeq : ∀ i j, mkB A z'.val i j = mkB A z0.val i j := fun i j => by
            rw [hpz z' i j, hpz z0 i j, ← t'.prop ((pz z').val i) ((pz z').val j),
              ← t0.prop ((pz z0).val i) ((pz z0).val j)]
            change mkB A x ((t'.val * pz z').val i) ((t'.val * pz z').val j) =
              mkB A x ((t0.val * pz z0).val i) ((t0.val * pz z0).val j)
            rw [hφ', hφ0]
          have hdiff : ∀ j : V, z'.val j + z0.val j = z'.val 0 + z0.val 0 := fun j => by
            have h0j := hBeq 0 j
            simp only [mkB] at h0j
            have h1 : A 0 j + (z'.val 0 + z'.val j) = A 0 j + (z0.val 0 + z0.val j) := by
              simpa [add_assoc] using h0j
            have h2 : z'.val 0 + z'.val j = z0.val 0 + z0.val j := add_left_cancel h1
            calc z'.val j + z0.val j = (z'.val 0 + z'.val j) + z'.val 0 + z0.val j := by
                  calc _ = (z'.val 0 + z'.val 0) + (z'.val j + z0.val j) := by rw [z2_add_self, zero_add]
                    _ = _ := by ring
              _ = (z0.val 0 + z0.val j) + z'.val 0 + z0.val j := by rw [h2]
              _ = (z'.val 0 + z0.val 0) + (z0.val j + z0.val j) := by ring
              _ = z'.val 0 + z0.val 0 := by rw [z2_add_self, add_zero]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases z2_cases (z'.val 0 + z0.val 0) with hc | hc
          · left; apply Subtype.ext; ext j
            have hj := (hdiff j).trans hc
            calc z'.val j = (z'.val j + z0.val j) + z0.val j := by rw [add_assoc, z2_add_self, add_zero]
              _ = z0.val j := by rw [hj, zero_add]
          · right; apply Subtype.ext; ext j
            have hj := (hdiff j).trans hc
            calc z'.val j = (z'.val j + z0.val j) + z0.val j := by rw [add_assoc, z2_add_self, add_zero]
              _ = z0.val j + 1 := by rw [hj, add_comm]
        have hinj_fst : Set.InjOn Prod.fst (F : Set ((orbSet A P x) × T_P)) := by
          intro ⟨z1, t1⟩ h1 ⟨z2, t2⟩ h2 hzeq
          dsimp at hzeq; subst hzeq
          have hφ1 : t1.val * pz z1 = p := (Finset.mem_filter.mp h1).2
          have hφ2 : t2.val * pz z1 = p := (Finset.mem_filter.mp h2).2
          have ht : t1.val = t2.val := mul_right_cancel (hφ1.trans hφ2.symm)
          exact Prod.ext rfl (Subtype.ext ht)
        calc F.card = (F.image Prod.fst).card := (Finset.card_image_of_injOn hinj_fst).symm
          _ ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      · change F.card ≤ 2; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hsum_fib := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hle := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset P)) => hfiber_le2 p
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, ← Nat.card_eq_fintype_card] at hsum_fib
    omega
  have hT_bound : 32 * Nat.card T_P ≤ Nat.card P := by
    have hT_pos : 0 < Nat.card T_P := Nat.card_pos
    rcases hT_dvd_P with ⟨q, hq⟩
    have hq_dvd64 : q ∣ 64 := by
      rcases hP_dvd64 with ⟨r, hr⟩
      exact ⟨Nat.card T_P * r, by rw [hr, hq]; ring⟩
    have hq17 : 17 ≤ q := by
      have : 34 * Nat.card T_P ≤ 2 * (Nat.card T_P * q) := by
        calc 34 * Nat.card T_P ≤ (orbSet A P x).card * Nat.card T_P := Nat.mul_le_mul_right _ hOx34
          _ ≤ 2 * Nat.card P := hOrb_T_le
          _ = 2 * (Nat.card T_P * q) := by rw [hq]
      nlinarith
    have hq_le64 : q ≤ 64 := Nat.le_of_dvd (by decide) hq_dvd64
    have hq32 : 32 ≤ q := by
      rcases hq_dvd64 with ⟨m, hm⟩
      have hm_le : m ≤ 3 := by nlinarith
      interval_cases m <;> omega
    rw [hq]; nlinarith
  have hT_pos : 1 ≤ Nat.card T_P := Nat.card_pos
  have hP_ge32 : 32 ≤ Nat.card P := by nlinarith
  have hG_ge32 : 32 ≤ Nat.card G_prod := hP_ge32.trans (Nat.le_of_dvd Nat.card_pos hP_dvd_G)
  -- Helper: Every 2-orbit {a, b} has swap a b ∈ G_prod; if swap a b ∈ P, then swap a b ∈ T_P!
  have h2orb_swap_G : ∀ O ∈ Orbs, ∀ a b : V, a ≠ b → O = {a, b} → Equiv.swap a b ∈ G_prod := by
    intro O hO a b hab hOab
    have haO : a ∈ O := by rw [hOab]; simp
    have hbO : b ∈ O := by rw [hOab]; simp
    have hba : b ∈ orbV a := by rw [hOrbs_unique O hO a haO]; exact hbO
    rcases (Finset.mem_filter.mp hba).2 with ⟨p, hp⟩
    have hpb : p.val b = a := by rw [← hp]; exact hP_invol p.val p.prop a
    have heq : restrictHom O hO p = Equiv.swap a b := by
      ext i; simp only [restrictHom, MonoidHom.coe_mk, OneHom.coe_mk, restrictO, Equiv.coe_fn_mk, hOab]
      by_cases hia : i = a
      · subst hia; simp [hp]
      · by_cases hib : i = b
        · subst hib; simp [hpb, Equiv.swap_apply_right]
        · simp [hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]
    rw [← heq]; exact hrestrict_mem_G O hO p
  have h2orb_swap_T : ∀ O ∈ Orbs, ∀ a b : V, a ≠ b → O = {a, b} → (hsw : Equiv.swap a b ∈ P) →
      (⟨Equiv.swap a b, hsw⟩ : P) ∈ T_P := fun O hO a b hab hOab hsw =>
    hcentral_swap a b hab hsw (fun p hp i hi => hOab ▸ hOrbs_inv O hO p hp i (hOab.symm ▸ hi))
  -- Helper: If ALL elements of restrictHom O hO are in P for a 4-orbit O, then isolated_V4_false!
  have h4orb_not_all_P : ∀ O (hO : O ∈ Orbs), O.card = 4 →
      (∀ p : P, restrictHom O hO p ∈ P) → False := by
    intro O hO hO4 hallP
    rcases Finset.card_eq_four.mp hO4 with ⟨q0, q1, q2, q3, h01, h02, h03, h12, h13, h23, hOeq⟩
    have hq0O : q0 ∈ O := by rw [hOeq]; simp
    have hq1O : q1 ∈ O := by rw [hOeq]; simp
    have hq2O : q2 ∈ O := by rw [hOeq]; simp
    have hq3O : q3 ∈ O := by rw [hOeq]; simp
    have hO_orb : orbV q0 = O := hOrbs_unique O hO q0 hq0O
    rcases (Finset.mem_filter.mp (hO_orb.symm ▸ hq1O)).2 with ⟨p1, hp1⟩
    rcases (Finset.mem_filter.mp (hO_orb.symm ▸ hq2O)).2 with ⟨p2, hp2⟩
    have hp1_1 : p1.val q1 = q0 := by rw [← hp1]; exact hP_invol p1.val p1.prop q0
    have hp2_2 : p2.val q2 = q0 := by rw [← hp2]; exact hP_invol p2.val p2.prop q0
    have hp1_2 : p1.val q2 = q3 := by
      have hm := hOrbs_inv O hO p1.val p1.prop q2 hq2O
      rw [hOeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hne0 : p1.val q2 ≠ q0 := fun h => h12 (p1.val.injective (hp1_1.trans h.symm))
      have hne1 : p1.val q2 ≠ q1 := fun h => h02 (p1.val.injective (hp1.trans h.symm))
      have hne2 : p1.val q2 ≠ q2 := fun h => by
        have := hreg (v := q2) (p := p1) (q := 1) h q0 (by rw [hOrbs_unique O hO q2 hq2O]; exact hq0O)
        exact h01 (by simpa [hp1] using this.symm)
      rcases hm with h | h | h | h
      · exact absurd h hne0
      · exact absurd h hne1
      · exact absurd h hne2
      · exact h
    have hp1_3 : p1.val q3 = q2 := by rw [← hp1_2]; exact hP_invol p1.val p1.prop q2
    have hp2_1 : p2.val q1 = q3 := by
      have hm := hOrbs_inv O hO p2.val p2.prop q1 hq1O
      rw [hOeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hne0 : p2.val q1 ≠ q0 := fun h => h12 (p2.val.injective (h.trans hp2_2.symm))
      have hne2 : p2.val q1 ≠ q2 := fun h => h01 (p2.val.injective (hp2.trans h.symm))
      have hne1 : p2.val q1 ≠ q1 := fun h => by
        have := hreg (v := q1) (p := p2) (q := 1) h q0 (by rw [hOrbs_unique O hO q1 hq1O]; exact hq0O)
        exact h02 (by simpa [hp2] using this.symm)
      rcases hm with h | h | h | h
      · exact absurd h hne0
      · exact absurd h hne1
      · exact absurd h hne2
      · exact h
    have hp2_3 : p2.val q3 = q1 := by rw [← hp2_1]; exact hP_invol p2.val p2.prop q1
    have hg1_eq : restrictHom O hO p1 = Equiv.swap q0 q1 * Equiv.swap q2 q3 := by
      ext i; simp only [restrictHom, MonoidHom.coe_mk, OneHom.coe_mk, restrictO, Equiv.coe_fn_mk,
        Equiv.Perm.coe_mul, Function.comp_apply, hOeq]
      by_cases i0 : i = q0
      · subst i0; simp [hp1, Equiv.swap_apply_of_ne_of_ne h02 h03]
      · by_cases i1 : i = q1
        · subst i1; simp [hp1_1, Equiv.swap_apply_of_ne_of_ne h12 h13]
        · by_cases i2 : i = q2
          · subst i2; simp [hp1_2, Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm]
          · by_cases i3 : i = q3
            · subst i3; simp [hp1_3, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
            · simp [i0, i1, i2, i3, Equiv.swap_apply_of_ne_of_ne i2 i3, Equiv.swap_apply_of_ne_of_ne i0 i1]
    have hg2_eq : restrictHom O hO p2 = Equiv.swap q0 q2 * Equiv.swap q1 q3 := by
      ext i; simp only [restrictHom, MonoidHom.coe_mk, OneHom.coe_mk, restrictO, Equiv.coe_fn_mk,
        Equiv.Perm.coe_mul, Function.comp_apply, hOeq]
      by_cases i0 : i = q0
      · subst i0; simp [hp2, Equiv.swap_apply_of_ne_of_ne h01 h03]
      · by_cases i1 : i = q1
        · subst i1; simp [hp2_1, Equiv.swap_apply_of_ne_of_ne h03.symm h23.symm]
        · by_cases i2 : i = q2
          · subst i2; simp [hp2_2, Equiv.swap_apply_of_ne_of_ne h12.symm h23]
          · by_cases i3 : i = q3
            · subst i3; simp [hp2_3, Equiv.swap_apply_of_ne_of_ne h01.symm h12]
            · simp [i0, i1, i2, i3, Equiv.swap_apply_of_ne_of_ne i1 i3, Equiv.swap_apply_of_ne_of_ne i0 i2]
    exact isolated_V4_false hAsym hA0 hP hComm h01 h02 h03 h12 h13 h23
      (hg1_eq ▸ hallP p1) (hg2_eq ▸ hallP p2)
  -- Step 6: Split into the ONLY TWO CASES: P = G_prod vs [G_prod : P] = 2!
  have hcases : P = G_prod ∨ (Nat.card P = 32 ∧ Nat.card G_prod = 64) := by
    have hG3264 : Nat.card G_prod = 32 ∨ Nat.card G_prod = 64 := by
      rw [hG_pow] at hG_ge32 hG_le64 ⊢
      have : E_sum = 5 ∨ E_sum = 6 := by
        have hlt5 : ¬ E_sum ≤ 4 := fun h => by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h; omega
        omega
      rcases this with h | h <;> simp [h]
    have hP3264 : Nat.card P = 32 ∨ Nat.card P = 64 := by
      rcases hP_dvd64 with ⟨m, hm⟩
      have hm_le : m ≤ 2 := by nlinarith
      interval_cases m <;> omega
    rcases hG3264 with hG32 | hG64
    · left
      have hP32 : Nat.card P = 32 := by
        have := Nat.le_of_dvd Nat.card_pos hP_dvd_G; omega
      exact Subgroup.eq_of_le_of_card_ge hP_le_G (by rw [hG32, hP32])
    · rcases hP3264 with hP32 | hP64
      · exact Or.inr ⟨hP32, hG64⟩
      · left; exact Subgroup.eq_of_le_of_card_ge hP_le_G (by rw [hG64, hP64])
  rcases hcases with hPG | ⟨hP32, hG64⟩
  · -- CASE 1: P = G_prod!
    by_cases h4 : ∃ O ∈ Orbs, O.card = 4
    · rcases h4 with ⟨O, hO, hO4⟩
      exact h4orb_not_all_P O hO hO4 (fun p => (Subgroup.ext_iff.mp hPG _).mpr (hrestrict_mem_G O hO p))
    · push Not at h4
      -- No 4-orbits! Count orbits of sizes 1, 2, 8: k1 + 2*k2 + 8*k8 = 12, k1 ≤ 2, k2 + 3*k8 ≥ 5 => k2 ≥ 2!
      let O1s := Orbs.filter (fun O => O.card = 1)
      let O2s := Orbs.filter (fun O => O.card = 2)
      let O8s := Orbs.filter (fun O => O.card = 8)
      have hpart : ∀ O ∈ Orbs, O.card = 1 ∨ O.card = 2 ∨ O.card = 8 := fun O hO => by
        rcases horb_card_pow2 O hO with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd h (h4 O hO)
        · exact Or.inr (Or.inr h)
      have hsum_split : O1s.card + 2 * O2s.card + 8 * O8s.card = 12 := by
        have h1 : ∀ O ∈ Orbs, O.card = (if O.card = 1 then 1 else 0) + (if O.card = 2 then 2 else 0) + (if O.card = 8 then 8 else 0) :=
          fun O hO => by rcases hpart O hO with h | h | h <;> simp [h]
        have hs := Finset.sum_congr rfl h1
        rw [hsum_Orbs] at hs
        simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, smul_eq_mul] at hs
        change 12 = O1s.card * 1 + O2s.card * 2 + O8s.card * 8 at hs
        omega
      have hE_split : O2s.card + 3 * O8s.card = E_sum := by
        have h1 : ∀ O ∈ Orbs, eOf O.card = (if O.card = 2 then 1 else 0) + (if O.card = 8 then 3 else 0) :=
          fun O hO => by rcases hpart O hO with h | h | h <;> simp [eOf, h]
        have hs := Finset.sum_congr rfl h1
        simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, smul_eq_mul] at hs
        change E_sum = O2s.card * 1 + O8s.card * 3 at hs
        omega
      have hE_ge5 : 5 ≤ E_sum := by
        rw [hG_pow] at hG_ge32
        by_contra hlt; push Not at hlt
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show E_sum ≤ 4 by omega)
        omega
      have hO2_ge2 : 2 ≤ O2s.card := by omega
      rcases Finset.one_lt_card.mp (by omega : 1 < O2s.card) with ⟨O_a, hOa, O_b, hOb, hOab_ne⟩
      have hOa_mem : O_a ∈ Orbs := (Finset.mem_filter.mp hOa).1
      have hOb_mem : O_b ∈ Orbs := (Finset.mem_filter.mp hOb).1
      rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hOa).2 with ⟨a1, a2, ha12, hOa_eq⟩
      rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hOb).2 with ⟨b1, b2, hb12, hOb_eq⟩
      have hdisj_ab : Disjoint O_a O_b := hOrbs_disj O_a hOa_mem O_b hOb_mem hOab_ne
      have hab_ne : a1 ≠ b1 ∧ a1 ≠ b2 ∧ a2 ≠ b1 ∧ a2 ≠ b2 := by
        have ha1b : a1 ∉ O_b := Finset.disjoint_left.mp hdisj_ab (by rw [hOa_eq]; simp)
        have ha2b : a2 ∉ O_b := Finset.disjoint_left.mp hdisj_ab (by rw [hOa_eq]; simp)
        rw [hOb_eq] at ha1b ha2b
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha1b ha2b
        exact ⟨ha1b.1, ha1b.2, ha2b.1, ha2b.2⟩
      have hs1_P : Equiv.swap a1 a2 ∈ P := by rw [hPG]; exact h2orb_swap_G O_a hOa_mem a1 a2 ha12 hOa_eq
      have hs2_P : Equiv.swap b1 b2 ∈ P := by rw [hPG]; exact h2orb_swap_G O_b hOb_mem b1 b2 hb12 hOb_eq
      let t1 : T_P := ⟨⟨Equiv.swap a1 a2, hs1_P⟩, h2orb_swap_T O_a hOa_mem a1 a2 ha12 hOa_eq hs1_P⟩
      let t2 : T_P := ⟨⟨Equiv.swap b1 b2, hs2_P⟩, h2orb_swap_T O_b hOb_mem b1 b2 hb12 hOb_eq hs2_P⟩
      have ht_card4 : ({(1 : T_P), t1, t2, t1 * t2} : Finset T_P).card = 4 := by
        have hne1 : (1 : T_P) ≠ t1 := fun h => ha12 (by
          have := congr_arg (fun t : T_P => t.val.val a1) h; simpa [t1] using this)
        have hne2 : (1 : T_P) ≠ t2 := fun h => hb12 (by
          have := congr_arg (fun t : T_P => t.val.val b1) h; simpa [t2] using this)
        have hne3 : (1 : T_P) ≠ t1 * t2 := fun h => ha12 (by
          have := congr_arg (fun t : T_P => t.val.val a1) h
          simp [t1, t2, Equiv.swap_apply_of_ne_of_ne hab_ne.1 hab_ne.2.1] at this; exact this)
        have hne12 : t1 ≠ t2 := fun h => ha12 (by
          have := congr_arg (fun t : T_P => t.val.val a1) h
          simp [t1, t2, Equiv.swap_apply_of_ne_of_ne hab_ne.1 hab_ne.2.1] at this; exact this.symm)
        have hne13 : t1 ≠ t1 * t2 := fun h => hb12 (by
          have := congr_arg (fun t : T_P => t.val.val b1) h
          simp [t1, t2, Equiv.swap_apply_of_ne_of_ne hab_ne.1.symm hab_ne.2.2.1.symm,
            Equiv.swap_apply_of_ne_of_ne hab_ne.2.1.symm hab_ne.2.2.2.symm] at this; exact this)
        have hne23 : t2 ≠ t1 * t2 := fun h => ha12 (by
          have := congr_arg (fun t : T_P => t.val.val a1) h
          simp [t1, t2, Equiv.swap_apply_of_ne_of_ne hab_ne.1 hab_ne.2.1] at this; exact this)
        simp [hne1, hne2, hne3, hne12, hne13, hne23]
      have hT_ge4 : 4 ≤ Nat.card T_P := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← ht_card4]
        exact Finset.card_le_univ _
      have hP_le64 : Nat.card P ≤ 64 := (Nat.le_of_dvd Nat.card_pos hP_dvd_G).trans hG_le64
      omega
  · -- CASE 2: Nat.card P = 32 and Nat.card G_prod = 64 (index 2)!
    have hT_eq1 : Nat.card T_P = 1 := by omega
    have hno_2swap : ∀ O ∈ Orbs, ∀ a b : V, a ≠ b → O = {a, b} → Equiv.swap a b ∉ P := by
      intro O hO a b hab hOab hsw
      let t1 : T_P := ⟨⟨Equiv.swap a b, hsw⟩, h2orb_swap_T O hO a b hab hOab hsw⟩
      have hne : (1 : T_P) ≠ t1 := fun h => hab (by
        have := congr_arg (fun t : T_P => t.val.val a) h; simpa [t1] using this)
      have h2 : 2 ≤ Nat.card T_P := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        calc 2 = ({(1 : T_P), t1} : Finset T_P).card := (Finset.card_pair hne).symm
          _ ≤ Finset.univ.card := Finset.card_le_univ _
      omega
    -- Every orbit has size 2 or 4 (since E_sum = 6 forces 2 * eOf O.card = O.card for all O)!
    have hE6 : E_sum = 6 := by
      rw [hG_pow] at hG64
      have hlt5 : ¬ E_sum ≤ 5 := fun h => by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h; omega
      omega
    have horb_2or4 : ∀ O ∈ Orbs, O.card = 2 ∨ O.card = 4 := by
      intro O hO
      have hsum_eq : ∑ O' ∈ Orbs, 2 * eOf O'.card = ∑ O' ∈ Orbs, O'.card := by
        rw [← Finset.mul_sum, hsum_Orbs]; change 2 * E_sum = 12; omega
      have heq_all : ∀ O' ∈ Orbs, 2 * eOf O'.card = O'.card := fun O' hO' => by
        by_contra hlt
        have hstrict : 2 * eOf O'.card < O'.card := lt_of_le_of_ne (heOf_le O' hO') hlt
        have hlt_sum := Finset.sum_lt_sum heOf_le ⟨O', hO', hstrict⟩
        omega
      have h := heq_all O hO
      rcases horb_card_pow2 O hO with h' | h' | h' | h' <;> simp [eOf, h'] at h ⊢
    -- Index-2 property: g1 ∈ G_prod \ P, g2 ∈ G_prod \ P => g1 * g2 ∈ P!
    have hidx2 : ∀ g1 ∈ G_prod, ∀ g2 ∈ G_prod, g1 ∉ P → g2 ∉ P → g1 * g2 ∈ P := by
      intro g1 hg1 g2 hg2 hn1 hn2
      let Psub : Finset G_prod := Finset.univ.filter (fun g : G_prod => g.val ∈ P)
      have hPsub_card : Psub.card = 32 := by
        have hbij : Psub.card = Nat.card P := by
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
          refine Finset.card_bij (fun g hg => ⟨g.val, (Finset.mem_filter.mp (show g ∈ Finset.univ.filter (fun g : G_prod => g.val ∈ P) from hg)).2⟩) ?_ ?_ ?_
          · intro g hg; exact Finset.mem_univ _
          · intro g1 _ g2 _ h; exact Subtype.ext (congr_arg (fun p : P => p.val) h)
          · intro p _; exact ⟨⟨p.val, hP_le_G p.prop⟩, by simp [Psub, p.prop], rfl⟩
        omega
      let g1G : G_prod := ⟨g1, hg1⟩
      let Qsub : Finset G_prod := Psub.image (fun p => g1G * p)
      have hQsub_card : Qsub.card = 32 := by
        rw [Finset.card_image_of_injective _ (fun a b h => mul_left_cancel h), hPsub_card]
      have hdisj : Disjoint Psub Qsub := Finset.disjoint_left.mpr fun x hxP hxQ => by
        rcases Finset.mem_image.mp hxQ with ⟨p, hp, rfl⟩
        have hx : g1 * p.val ∈ P := (Finset.mem_filter.mp hxP).2
        have hpP : p.val ∈ P := (Finset.mem_filter.mp hp).2
        have hg1P : g1 ∈ P := by
          have := P.mul_mem hx (P.inv_mem hpP)
          simpa [mul_assoc] using this
        exact hn1 hg1P
      have hfull : Psub ∪ Qsub = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_union_of_disjoint hdisj, hPsub_card, hQsub_card, Finset.card_univ, ← Nat.card_eq_fintype_card, hG64])
      have hg2_mem : (⟨g2, hg2⟩ : G_prod) ∈ Psub ∪ Qsub := hfull.symm ▸ Finset.mem_univ _
      rcases Finset.mem_union.mp hg2_mem with hP2 | hQ2
      · exact absurd (Finset.mem_filter.mp hP2).2 hn2
      · rcases Finset.mem_image.mp hQ2 with ⟨p, hp, heq⟩
        have hg2_eq : g2 = g1 * p.val := (congr_arg Subtype.val heq).symm
        rw [hg2_eq, ← mul_assoc, hG_sq g1 hg1, one_mul]
        exact (Finset.mem_filter.mp hp).2
    -- Every orbit O ∈ Orbs has some p : P with restrictHom O hO p ∉ P!
    have hex_notP : ∀ O (hO : O ∈ Orbs), ∃ p : P, restrictHom O hO p ∉ P := by
      intro O hO
      rcases horb_2or4 O hO with h2 | h4
      · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hOeq⟩
        have hba : b ∈ orbV a := by rw [hOrbs_unique O hO a (by rw [hOeq]; simp), hOeq]; simp
        rcases (Finset.mem_filter.mp hba).2 with ⟨p, hp⟩
        have hpb : p.val b = a := by rw [← hp]; exact hP_invol p.val p.prop a
        have heq : restrictHom O hO p = Equiv.swap a b := by
          ext i; simp only [restrictHom, MonoidHom.coe_mk, OneHom.coe_mk, restrictO, Equiv.coe_fn_mk, hOeq]
          by_cases hia : i = a
          · subst hia; simp [hp]
          · by_cases hib : i = b
            · subst hib; simp [hpb, Equiv.swap_apply_right]
            · simp [hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]
        exact ⟨p, heq.symm ▸ hno_2swap O hO a b hab hOeq⟩
      · by_contra hall; push Not at hall
        exact h4orb_not_all_P O hO h4 hall
    -- Split Case 2 into Subcase 2a (∃ 2-orbit) vs Subcase 2b (ALL orbits have size 4: [4,4,4])!
    by_cases h2ex : ∃ O ∈ Orbs, O.card = 2
    · -- Subcase 2a: O1 = {a, b} is a 2-orbit! Remaining sum = 10 with parts ≤ 4 => ≥ 3 other orbits!
      rcases h2ex with ⟨O1, hO1, hO1_card⟩
      rcases Finset.card_eq_two.mp hO1_card with ⟨a, b, hab, hO1_eq⟩
      have herase_sum : ∑ O ∈ Orbs.erase O1, O.card = 10 := by
        have h := Finset.add_sum_erase Orbs (fun O => O.card) hO1
        rw [hsum_Orbs, hO1_card] at h; omega
      have herase_ge3 : 3 ≤ (Orbs.erase O1).card := by
        have hle : ∑ O ∈ Orbs.erase O1, O.card ≤ ∑ _O ∈ Orbs.erase O1, 4 :=
          Finset.sum_le_sum fun O hO => by
            rcases horb_2or4 O (Finset.mem_of_mem_erase hO) with h | h <;> omega
        rw [herase_sum, Finset.sum_const, smul_eq_mul] at hle; omega
      rcases Finset.two_lt_card.mp (by omega : 2 < (Orbs.erase O1).card) with
        ⟨O2, hO2e, O3, hO3e, O4, hO4e, h23, h24, h34⟩
      have hO2 : O2 ∈ Orbs := Finset.mem_of_mem_erase hO2e
      have hO3 : O3 ∈ Orbs := Finset.mem_of_mem_erase hO3e
      have hO4 : O4 ∈ Orbs := Finset.mem_of_mem_erase hO4e
      have h12 : O1 ≠ O2 := (Finset.ne_of_mem_erase hO2e).symm
      have h13 : O1 ≠ O3 := (Finset.ne_of_mem_erase hO3e).symm
      have h14 : O1 ≠ O4 := (Finset.ne_of_mem_erase hO4e).symm
      rcases hex_notP O2 hO2 with ⟨p2, hp2_notP⟩
      rcases hex_notP O3 hO3 with ⟨p3, hp3_notP⟩
      rcases hOrbs_nonempty O4 hO4 with ⟨q, hq4⟩
      let s1 := Equiv.swap a b
      let g2 := restrictHom O2 hO2 p2
      let g3 := restrictHom O3 hO3 p3
      have hs1_G : s1 ∈ G_prod := h2orb_swap_G O1 hO1 a b hab hO1_eq
      have hs1_notP : s1 ∉ P := hno_2swap O1 hO1 a b hab hO1_eq
      have hh1_P : s1 * g2 ∈ P := hidx2 s1 hs1_G g2 (hrestrict_mem_G O2 hO2 p2) hs1_notP hp2_notP
      have hh2_P : s1 * g3 ∈ P := hidx2 s1 hs1_G g3 (hrestrict_mem_G O3 hO3 p3) hs1_notP hp3_notP
      have ha1 : a ∈ O1 := by rw [hO1_eq]; simp
      have ha_not2 : a ∉ O2 := Finset.disjoint_left.mp (hOrbs_disj O1 hO1 O2 hO2 h12) ha1
      have ha_not3 : a ∉ O3 := Finset.disjoint_left.mp (hOrbs_disj O1 hO1 O3 hO3 h13) ha1
      have hq_not1 : q ∉ O1 := Finset.disjoint_right.mp (hOrbs_disj O1 hO1 O4 hO4 h14) hq4
      have hq_not2 : q ∉ O2 := Finset.disjoint_right.mp (hOrbs_disj O2 hO2 O4 hO4 h24) hq4
      have hq_not3 : q ∉ O3 := Finset.disjoint_right.mp (hOrbs_disj O3 hO3 O4 hO4 h34) hq4
      have hqa : q ≠ a := fun h => hq_not1 (h ▸ ha1)
      have hqb : q ≠ b := fun h => hq_not1 (by rw [h, hO1_eq]; simp)
      have hsw_in_P : Equiv.swap a b ∈ P :=
        two_auts_swap_gen hAsym hA0 hP (q := q) hh1_P hh2_P
          (by change s1 (g2 a) = b; simp [g2, restrictHom, restrictO, ha_not2, s1])
          (by change s1 (g3 a) = b; simp [g3, restrictHom, restrictO, ha_not3, s1])
          (fun w hwa hwb => by
            by_cases hw2 : w ∈ O2
            · right
              have hw3 : w ∉ O3 := Finset.disjoint_left.mp (hOrbs_disj O2 hO2 O3 hO3 h23) hw2
              change s1 (g3 w) = w
              simp [g3, restrictHom, restrictO, hw3, s1, Equiv.swap_apply_of_ne_of_ne hwa hwb]
            · left
              change s1 (g2 w) = w
              simp [g2, restrictHom, restrictO, hw2, s1, Equiv.swap_apply_of_ne_of_ne hwa hwb])
          (by change s1 (g2 q) = q; simp [g2, restrictHom, restrictO, hq_not2, s1, Equiv.swap_apply_of_ne_of_ne hqa hqb])
          (by change s1 (g3 q) = q; simp [g3, restrictHom, restrictO, hq_not3, s1, Equiv.swap_apply_of_ne_of_ne hqa hqb])
      exact hs1_notP hsw_in_P
    · -- Subcase 2b: NO 2-orbits => ALL orbits have size 4 => Orbs = {O0, O1, O2} => codim1_444_false!
      push Not at h2ex
      have hall4 : ∀ O ∈ Orbs, O.card = 4 := fun O hO =>
        (horb_2or4 O hO).resolve_left (h2ex O hO)
      have hOrbs3 : Orbs.card = 3 := by
        have h := Finset.sum_congr rfl hall4
        rw [hsum_Orbs, Finset.sum_const, smul_eq_mul] at h; omega
      rcases Finset.card_eq_three.mp hOrbs3 with ⟨O0, O1, O2, h01, h02, h12, hOrbs_eq⟩
      have hO0 : O0 ∈ Orbs := by rw [hOrbs_eq]; simp
      have hO1 : O1 ∈ Orbs := by rw [hOrbs_eq]; simp
      have hO2 : O2 ∈ Orbs := by rw [hOrbs_eq]; simp
      -- For each 4-orbit O, extract r ∈ O and a, b ∈ range(restrictHom O) with a ≠ 1, a ∈ P, b ∉ P!
      have hex_ab : ∀ O (hO : O ∈ Orbs), ∃ (r : V) (a b : Equiv.Perm V),
          r ∈ O ∧ a ∈ G_prod ∧ b ∈ G_prod ∧ a ∈ P ∧ b ∉ P ∧
          (∀ i ∉ O, a i = i) ∧ (∀ i ∉ O, b i = i) ∧
          a r ≠ r ∧ b r ≠ r ∧ a r ≠ b r ∧
          O = {r, a r, b r, a (b r)} := by
        intro O hO
        rcases hOrbs_nonempty O hO with ⟨r, hrO⟩
        have hO_orb : orbV r = O := hOrbs_unique O hO r hrO
        have hO4 : O.card = 4 := hall4 O hO
        -- Pick b = restrictHom O pb ∉ P
        rcases hex_notP O hO with ⟨pb, hpb_notP⟩
        let b := restrictHom O hO pb
        have hbG : b ∈ G_prod := hrestrict_mem_G O hO pb
        have hbfix : ∀ i ∉ O, b i = i := fun i hi => by simp [b, restrictHom, restrictO, hi]
        have hbr_ne : b r ≠ r := fun h => by
          have hpbr : pb.val r = r := by simpa [b, restrictHom, restrictO, hrO] using h
          have hb1 : b = 1 := by
            ext i; simp only [b, restrictHom, MonoidHom.coe_mk, OneHom.coe_mk, restrictO, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
            by_cases hi : i ∈ O
            · simp [hi, hreg (v := r) (p := pb) (q := 1) hpbr i (hO_orb.symm ▸ hi)]
            · simp [hi]
          change b ∉ P at hpb_notP
          exact hpb_notP (hb1 ▸ P.one_mem)
        have hbrO : b r ∈ O := by
          have := hOrbs_inv O hO pb.val pb.prop r hrO; simpa [b, restrictHom, restrictO, hrO] using this
        -- Pick u ∈ O \ {r, b r}
        have hex_u : ∃ u ∈ O, u ≠ r ∧ u ≠ b r := by
          have hlt : ({r, b r} : Finset V).card < O.card := by
            rw [Finset.card_pair hbr_ne.symm, hO4]; decide
          rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨u, huO, hunot⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hunot
          exact ⟨u, huO, hunot.1, hunot.2⟩
        rcases hex_u with ⟨u, huO, hur, hubr⟩
        rcases (Finset.mem_filter.mp (hO_orb.symm ▸ huO)).2 with ⟨pu, hpu⟩
        let c := restrictHom O hO pu
        have hcG : c ∈ G_prod := hrestrict_mem_G O hO pu
        have hcfix : ∀ i ∉ O, c i = i := fun i hi => by simp [c, restrictHom, restrictO, hi]
        have hcr : c r = u := by simp [c, restrictHom, restrictO, hrO, hpu]
        -- Either c ∈ P (take a = c) or c ∉ P (take a = c * b ∈ P)!
        by_cases hcP : c ∈ P
        · refine ⟨r, c, b, hrO, hcG, hbG, hcP, hpb_notP, hcfix, hbfix, hcr.symm ▸ hur, hbr_ne, hcr.symm ▸ hubr, ?_⟩
          have hcbO : c (b r) ∈ O := by
            have := hOrbs_inv O hO pu.val pu.prop (b r) hbrO; simpa [c, restrictHom, restrictO, hbrO] using this
          have hcb_ne_r : c (b r) ≠ r := fun h => by
            have h1 := congr_arg c h
            rw [hG_invol c hcG (b r)] at h1
            exact hubr (hcr ▸ h1.symm)
          have hcb_ne_cr : c (b r) ≠ c r := fun h => hbr_ne (c.injective h)
          have hcb_ne_br : c (b r) ≠ b r := fun h => by
            have h1 : c (b r) = b r := h
            have h2 := congr_arg b h1
            have hcomm_cb := congr_arg (fun f : Equiv.Perm V => f r) (hG_comm c hcG b hbG)
            simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hcomm_cb
            rw [hcomm_cb, hG_invol b hbG, hG_invol b hbG] at h2
            exact hur (hcr ▸ h2)
          exact (Finset.eq_of_subset_of_card_le
            (by simp [Finset.insert_subset_iff, hrO, hcr ▸ huO, hbrO, hcbO])
            (by
              rw [hO4]; rw [hcr] at hcb_ne_cr ⊢
              simp [hur.symm, hbr_ne.symm, hubr, hcb_ne_r.symm, hcb_ne_cr.symm, hcb_ne_br.symm])).symm
        · let a := c * b
          have haG : a ∈ G_prod := G_prod.mul_mem hcG hbG
          have haP : a ∈ P := hidx2 c hcG b hbG hcP hpb_notP
          have hafix : ∀ i ∉ O, a i = i := fun i hi => by change c (b i) = i; rw [hbfix i hi, hcfix i hi]
          have habr : a (b r) = u := by change c (b (b r)) = u; rw [hG_invol b hbG r, hcr]
          have harO : a r ∈ O := by
            change c (b r) ∈ O
            rw [show c (b r) = pu.val (b r) by simp [c, restrictHom, restrictO, hbrO]]
            exact hOrbs_inv O hO pu.val pu.prop (b r) hbrO
          have har_ne_r : a r ≠ r := fun h => by
            have h1 := congr_arg c h
            change c (c (b r)) = c r at h1
            rw [hG_invol c hcG (b r), hcr] at h1
            exact hubr h1.symm
          have har_ne_br : a r ≠ b r := fun h => by
            have h1 := congr_arg (fun f : Equiv.Perm V => f r) (hG_comm c hcG b hbG)
            simp only [Equiv.Perm.coe_mul, Function.comp_apply] at h1
            have h2 : b (c r) = b r := h1.symm.trans h
            exact hur (hcr ▸ b.injective h2)
          have har_ne_u : a r ≠ u := fun h => hbr_ne (a.injective (h.trans habr.symm)).symm
          refine ⟨r, a, b, hrO, haG, hbG, haP, hpb_notP, hafix, hbfix, har_ne_r, hbr_ne, har_ne_br, ?_⟩
          exact (Finset.eq_of_subset_of_card_le
            (by simp [Finset.insert_subset_iff, hrO, harO, hbrO, habr ▸ huO])
            (by rw [hO4, habr]; simp [har_ne_r.symm, hbr_ne.symm, hur.symm, har_ne_br, har_ne_u, hubr.symm])).symm
      rcases hex_ab O0 hO0 with ⟨r0, a0, b0, hr0, ha0G, hb0G, ha0P, hb0nP, ha0f, hb0f, ha0r, hb0r, ha0b0, hO0eq⟩
      rcases hex_ab O1 hO1 with ⟨r1, a1, b1, hr1, ha1G, hb1G, ha1P, hb1nP, ha1f, hb1f, ha1r, hb1r, ha1b1, hO1eq⟩
      rcases hex_ab O2 hO2 with ⟨r2, a2, b2, hr2, ha2G, hb2G, ha2P, hb2nP, ha2f, hb2f, ha2r, hb2r, ha2b2, hO2eq⟩
      -- Build the bijection e : V ≃ V mapping block k to O_k = {r_k, a_k r_k, b_k r_k, a_k (b_k r_k)}!
      let eFun : V → V := fun i =>
        match i.val with
        | 0 => r0 | 1 => a0 r0 | 2 => b0 r0 | 3 => a0 (b0 r0)
        | 4 => r1 | 5 => a1 r1 | 6 => b1 r1 | 7 => a1 (b1 r1)
        | 8 => r2 | 9 => a2 r2 | 10 => b2 r2 | _ => a2 (b2 r2)
      have he_surj : Function.Surjective eFun := fun v => by
        have hv : v ∈ O0 ∪ O1 ∪ O2 := by
          have hmem : orbV v ∈ Orbs := hOrbs_mem v
          rw [hOrbs_eq] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          have hvv := hmem_orbV_self v
          rcases hmem with h | h | h
          · rw [h] at hvv; simp [hvv]
          · rw [h] at hvv; simp [hvv]
          · rw [h] at hvv; simp [hvv]
        simp only [Finset.mem_union, hO0eq, hO1eq, hO2eq, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl))
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨8, rfl⟩
        · exact ⟨9, rfl⟩
        · exact ⟨10, rfl⟩
        · exact ⟨11, rfl⟩
      let e : Equiv.Perm V := Equiv.ofBijective eFun (Finite.surjective_iff_bijective.mp he_surj)
      let A' : Mat := fun i j => A (e i) (e j)
      let P' : Subgroup (Equiv.Perm V) :=
        { carrier := { p | e * p * e⁻¹ ∈ P }
          one_mem' := by simp [P.one_mem]
          mul_mem' := fun {p q} hp hq => by
            change e * (p * q) * e⁻¹ ∈ P
            have heq : e * (p * q) * e⁻¹ = (e * p * e⁻¹) * (e * q * e⁻¹) := by group
            rw [heq]; exact P.mul_mem hp hq
          inv_mem' := fun {p} hp => by
            change e * p⁻¹ * e⁻¹ ∈ P
            have heq : e * p⁻¹ * e⁻¹ = (e * p * e⁻¹)⁻¹ := by group
            rw [heq]; exact P.inv_mem hp }
      have hP' : ∀ p : Equiv.Perm V, p ∈ P' ↔ ∀ i j k, mkT A' (p i) (p j) (p k) = mkT A' i j k := fun p => by
        change e * p * e⁻¹ ∈ P ↔ _
        rw [hP]
        constructor
        · intro h i j k
          have := h (e i) (e j) (e k)
          simpa [mkT, A', Equiv.Perm.coe_mul] using this
        · intro h i j k
          have := h (e⁻¹ i) (e⁻¹ j) (e⁻¹ k)
          simpa [mkT, A', Equiv.Perm.coe_mul] using this
      have hComm' : ∀ p ∈ P', ∀ q ∈ P', p * q = q * p := fun p hp q hq => by
        have hc := hComm (e * p * e⁻¹) hp (e * q * e⁻¹) hq
        have h1 : (e * p * e⁻¹) * (e * q * e⁻¹) = e * (p * q) * e⁻¹ := by group
        have h2 : (e * q * e⁻¹) * (e * p * e⁻¹) = e * (q * p) * e⁻¹ := by group
        rw [h1, h2] at hc
        exact mul_left_cancel (mul_right_cancel hc)
      -- Helper to prove p ∈ P' from g ∈ P and ∀ i, g (e i) = e (p i)!
      have hconj_mem : ∀ (p g : Equiv.Perm V), g ∈ P → (∀ i : V, g (e i) = e (p i)) → p ∈ P' := fun p g hg hact => by
        change e * p * e⁻¹ ∈ P
        have heq : e * p * e⁻¹ = g := by
          apply Equiv.ext; intro v; change e (p (e⁻¹ v)) = g v
          have := (hact (e⁻¹ v)).symm
          simpa using this
        rwa [heq]
      -- Disjointness helpers for fixing other orbits
      have hd01 := hOrbs_disj O0 hO0 O1 hO1 h01
      have hd02 := hOrbs_disj O0 hO0 O2 hO2 h02
      have hd12 := hOrbs_disj O1 hO1 O2 hO2 h12
      have he_eq : ∀ i : V, e i = eFun i := fun _ => rfl
      have hmem0 : ∀ i : V, i.val < 4 → e i ∈ O0 := fun i hi => by
        rw [hO0eq]; fin_cases i <;> dsimp only at hi ⊢ <;> first | (exfalso; omega) | (rw [he_eq]; simp [eFun])
      have hmem1 : ∀ i : V, 4 ≤ i.val ∧ i.val < 8 → e i ∈ O1 := fun i hi => by
        rw [hO1eq]; fin_cases i <;> dsimp only at hi ⊢ <;> first | (exfalso; omega) | (rw [he_eq]; simp [eFun])
      have hmem2 : ∀ i : V, 8 ≤ i.val → e i ∈ O2 := fun i hi => by
        rw [hO2eq]; fin_cases i <;> dsimp only at hi ⊢ <;> first | (exfalso; omega) | (rw [he_eq]; simp [eFun])
      have hact_a0 : ∀ i : V, a0 (e i) = e (c444A0 i) := fun i => by
        fin_cases i
        · exact congr_arg a0 rfl |>.trans (congr_arg e (by decide : (1 : V) = c444A0 0))
        · exact (hG_invol a0 ha0G r0).trans (congr_arg e (by decide : (0 : V) = c444A0 1))
        · exact congr_arg a0 rfl |>.trans (congr_arg e (by decide : (3 : V) = c444A0 2))
        · exact (hG_invol a0 ha0G (b0 r0)).trans (congr_arg e (by decide : (2 : V) = c444A0 3))
        · exact (ha0f _ (Finset.disjoint_right.mp hd01 (hmem1 4 (by decide)))).trans (congr_arg e (by decide : (4 : V) = c444A0 4))
        · exact (ha0f _ (Finset.disjoint_right.mp hd01 (hmem1 5 (by decide)))).trans (congr_arg e (by decide : (5 : V) = c444A0 5))
        · exact (ha0f _ (Finset.disjoint_right.mp hd01 (hmem1 6 (by decide)))).trans (congr_arg e (by decide : (6 : V) = c444A0 6))
        · exact (ha0f _ (Finset.disjoint_right.mp hd01 (hmem1 7 (by decide)))).trans (congr_arg e (by decide : (7 : V) = c444A0 7))
        · exact (ha0f _ (Finset.disjoint_right.mp hd02 (hmem2 8 (by decide)))).trans (congr_arg e (by decide : (8 : V) = c444A0 8))
        · exact (ha0f _ (Finset.disjoint_right.mp hd02 (hmem2 9 (by decide)))).trans (congr_arg e (by decide : (9 : V) = c444A0 9))
        · exact (ha0f _ (Finset.disjoint_right.mp hd02 (hmem2 10 (by decide)))).trans (congr_arg e (by decide : (10 : V) = c444A0 10))
        · exact (ha0f _ (Finset.disjoint_right.mp hd02 (hmem2 11 (by decide)))).trans (congr_arg e (by decide : (11 : V) = c444A0 11))
      have hact_a1 : ∀ i : V, a1 (e i) = e (c444A1 i) := fun i => by
        fin_cases i
        · exact (ha1f _ (Finset.disjoint_left.mp hd01 (hmem0 0 (by decide)))).trans (congr_arg e (by decide : (0 : V) = c444A1 0))
        · exact (ha1f _ (Finset.disjoint_left.mp hd01 (hmem0 1 (by decide)))).trans (congr_arg e (by decide : (1 : V) = c444A1 1))
        · exact (ha1f _ (Finset.disjoint_left.mp hd01 (hmem0 2 (by decide)))).trans (congr_arg e (by decide : (2 : V) = c444A1 2))
        · exact (ha1f _ (Finset.disjoint_left.mp hd01 (hmem0 3 (by decide)))).trans (congr_arg e (by decide : (3 : V) = c444A1 3))
        · exact congr_arg a1 rfl |>.trans (congr_arg e (by decide : (5 : V) = c444A1 4))
        · exact (hG_invol a1 ha1G r1).trans (congr_arg e (by decide : (4 : V) = c444A1 5))
        · exact congr_arg a1 rfl |>.trans (congr_arg e (by decide : (7 : V) = c444A1 6))
        · exact (hG_invol a1 ha1G (b1 r1)).trans (congr_arg e (by decide : (6 : V) = c444A1 7))
        · exact (ha1f _ (Finset.disjoint_right.mp hd12 (hmem2 8 (by decide)))).trans (congr_arg e (by decide : (8 : V) = c444A1 8))
        · exact (ha1f _ (Finset.disjoint_right.mp hd12 (hmem2 9 (by decide)))).trans (congr_arg e (by decide : (9 : V) = c444A1 9))
        · exact (ha1f _ (Finset.disjoint_right.mp hd12 (hmem2 10 (by decide)))).trans (congr_arg e (by decide : (10 : V) = c444A1 10))
        · exact (ha1f _ (Finset.disjoint_right.mp hd12 (hmem2 11 (by decide)))).trans (congr_arg e (by decide : (11 : V) = c444A1 11))
      have hact_a2 : ∀ i : V, a2 (e i) = e (c444A2 i) := fun i => by
        fin_cases i
        · exact (ha2f _ (Finset.disjoint_left.mp hd02 (hmem0 0 (by decide)))).trans (congr_arg e (by decide : (0 : V) = c444A2 0))
        · exact (ha2f _ (Finset.disjoint_left.mp hd02 (hmem0 1 (by decide)))).trans (congr_arg e (by decide : (1 : V) = c444A2 1))
        · exact (ha2f _ (Finset.disjoint_left.mp hd02 (hmem0 2 (by decide)))).trans (congr_arg e (by decide : (2 : V) = c444A2 2))
        · exact (ha2f _ (Finset.disjoint_left.mp hd02 (hmem0 3 (by decide)))).trans (congr_arg e (by decide : (3 : V) = c444A2 3))
        · exact (ha2f _ (Finset.disjoint_left.mp hd12 (hmem1 4 (by decide)))).trans (congr_arg e (by decide : (4 : V) = c444A2 4))
        · exact (ha2f _ (Finset.disjoint_left.mp hd12 (hmem1 5 (by decide)))).trans (congr_arg e (by decide : (5 : V) = c444A2 5))
        · exact (ha2f _ (Finset.disjoint_left.mp hd12 (hmem1 6 (by decide)))).trans (congr_arg e (by decide : (6 : V) = c444A2 6))
        · exact (ha2f _ (Finset.disjoint_left.mp hd12 (hmem1 7 (by decide)))).trans (congr_arg e (by decide : (7 : V) = c444A2 7))
        · exact congr_arg a2 rfl |>.trans (congr_arg e (by decide : (9 : V) = c444A2 8))
        · exact (hG_invol a2 ha2G r2).trans (congr_arg e (by decide : (8 : V) = c444A2 9))
        · exact congr_arg a2 rfl |>.trans (congr_arg e (by decide : (11 : V) = c444A2 10))
        · exact (hG_invol a2 ha2G (b2 r2)).trans (congr_arg e (by decide : (10 : V) = c444A2 11))
      have hcomm_ab0 : b0 (a0 r0) = a0 (b0 r0) :=
        congr_arg (fun f : Equiv.Perm V => f r0) (hG_comm b0 hb0G a0 ha0G)
      have hcomm_ab1 : b1 (a1 r1) = a1 (b1 r1) :=
        congr_arg (fun f : Equiv.Perm V => f r1) (hG_comm b1 hb1G a1 ha1G)
      have hcomm_ab2 : b2 (a2 r2) = a2 (b2 r2) :=
        congr_arg (fun f : Equiv.Perm V => f r2) (hG_comm b2 hb2G a2 ha2G)
      have hact_b01 : ∀ i : V, (b0 * b1) (e i) = e (c444B01 i) := fun i => by
        change b0 (b1 (e i)) = e (c444B01 i)
        fin_cases i <;> dsimp only
        · rw [hb1f _ (Finset.disjoint_left.mp hd01 (hmem0 _ (by decide)))]; exact congr_arg e (by decide : (2 : V) = c444B01 0)
        · rw [hb1f _ (Finset.disjoint_left.mp hd01 (hmem0 _ (by decide)))]; exact hcomm_ab0.trans (congr_arg e (by decide : (3 : V) = c444B01 1))
        · rw [hb1f _ (Finset.disjoint_left.mp hd01 (hmem0 _ (by decide)))]; exact (hG_invol b0 hb0G r0).trans (congr_arg e (by decide : (0 : V) = c444B01 2))
        · rw [hb1f _ (Finset.disjoint_left.mp hd01 (hmem0 _ (by decide))), show e ⟨3, by decide⟩ = a0 (b0 r0) from rfl,
            ← hcomm_ab0, hG_invol b0 hb0G (a0 r0)]; exact congr_arg e (by decide : (1 : V) = c444B01 3)
        · rw [show b1 (e ⟨4, by decide⟩) = b1 r1 from rfl, hb0f (b1 r1) (Finset.disjoint_right.mp hd01 (hmem1 6 (by decide)))]; exact congr_arg e (by decide : (6 : V) = c444B01 4)
        · rw [show b1 (e ⟨5, by decide⟩) = a1 (b1 r1) from by rw [he_eq]; exact hcomm_ab1, hb0f (a1 (b1 r1)) (Finset.disjoint_right.mp hd01 (hmem1 7 (by decide)))]; exact congr_arg e (by decide : (7 : V) = c444B01 5)
        · rw [show b1 (e ⟨6, by decide⟩) = r1 from by rw [he_eq]; exact hG_invol b1 hb1G r1, hb0f r1 (Finset.disjoint_right.mp hd01 (hmem1 4 (by decide)))]; exact congr_arg e (by decide : (4 : V) = c444B01 6)
        · rw [show b1 (e ⟨7, by decide⟩) = a1 r1 from by change b1 (a1 (b1 r1)) = a1 r1; rw [← hcomm_ab1, hG_invol b1 hb1G],
            hb0f (a1 r1) (Finset.disjoint_right.mp hd01 (hmem1 5 (by decide)))]; exact congr_arg e (by decide : (5 : V) = c444B01 7)
        · rw [hb1f _ (Finset.disjoint_right.mp hd12 (hmem2 _ (by decide))),
            hb0f _ (Finset.disjoint_right.mp hd02 (hmem2 _ (by decide)))]; exact congr_arg e (by decide : (8 : V) = c444B01 8)
        · rw [hb1f _ (Finset.disjoint_right.mp hd12 (hmem2 _ (by decide))),
            hb0f _ (Finset.disjoint_right.mp hd02 (hmem2 _ (by decide)))]; exact congr_arg e (by decide : (9 : V) = c444B01 9)
        · rw [hb1f _ (Finset.disjoint_right.mp hd12 (hmem2 _ (by decide))),
            hb0f _ (Finset.disjoint_right.mp hd02 (hmem2 _ (by decide)))]; exact congr_arg e (by decide : (10 : V) = c444B01 10)
        · rw [hb1f _ (Finset.disjoint_right.mp hd12 (hmem2 _ (by decide))),
            hb0f _ (Finset.disjoint_right.mp hd02 (hmem2 _ (by decide)))]; exact congr_arg e (by decide : (11 : V) = c444B01 11)
      have hact_b02 : ∀ i : V, (b0 * b2) (e i) = e (c444B02 i) := fun i => by
        change b0 (b2 (e i)) = e (c444B02 i)
        fin_cases i <;> dsimp only
        · rw [hb2f _ (Finset.disjoint_left.mp hd02 (hmem0 _ (by decide)))]; exact congr_arg e (by decide : (2 : V) = c444B02 0)
        · rw [hb2f _ (Finset.disjoint_left.mp hd02 (hmem0 _ (by decide)))]; exact hcomm_ab0.trans (congr_arg e (by decide : (3 : V) = c444B02 1))
        · rw [hb2f _ (Finset.disjoint_left.mp hd02 (hmem0 _ (by decide)))]; exact (hG_invol b0 hb0G r0).trans (congr_arg e (by decide : (0 : V) = c444B02 2))
        · rw [hb2f _ (Finset.disjoint_left.mp hd02 (hmem0 _ (by decide))), show e ⟨3, by decide⟩ = a0 (b0 r0) from rfl,
            ← hcomm_ab0, hG_invol b0 hb0G (a0 r0)]; exact congr_arg e (by decide : (1 : V) = c444B02 3)
        · rw [hb2f _ (Finset.disjoint_left.mp hd12 (hmem1 _ (by decide))),
            hb0f _ (Finset.disjoint_right.mp hd01 (hmem1 _ (by decide)))]; exact congr_arg e (by decide : (4 : V) = c444B02 4)
        · rw [hb2f _ (Finset.disjoint_left.mp hd12 (hmem1 _ (by decide))),
            hb0f _ (Finset.disjoint_right.mp hd01 (hmem1 _ (by decide)))]; exact congr_arg e (by decide : (5 : V) = c444B02 5)
        · rw [hb2f _ (Finset.disjoint_left.mp hd12 (hmem1 _ (by decide))),
            hb0f _ (Finset.disjoint_right.mp hd01 (hmem1 _ (by decide)))]; exact congr_arg e (by decide : (6 : V) = c444B02 6)
        · rw [hb2f _ (Finset.disjoint_left.mp hd12 (hmem1 _ (by decide))),
            hb0f _ (Finset.disjoint_right.mp hd01 (hmem1 _ (by decide)))]; exact congr_arg e (by decide : (7 : V) = c444B02 7)
        · rw [show b2 (e ⟨8, by decide⟩) = b2 r2 from rfl, hb0f (b2 r2) (Finset.disjoint_right.mp hd02 (hmem2 10 (by decide)))]; exact congr_arg e (by decide : (10 : V) = c444B02 8)
        · rw [show b2 (e ⟨9, by decide⟩) = a2 (b2 r2) from by rw [he_eq]; exact hcomm_ab2, hb0f (a2 (b2 r2)) (Finset.disjoint_right.mp hd02 (hmem2 11 (by decide)))]; exact congr_arg e (by decide : (11 : V) = c444B02 9)
        · rw [show b2 (e ⟨10, by decide⟩) = r2 from by rw [he_eq]; exact hG_invol b2 hb2G r2, hb0f r2 (Finset.disjoint_right.mp hd02 (hmem2 8 (by decide)))]; exact congr_arg e (by decide : (8 : V) = c444B02 10)
        · rw [show b2 (e ⟨11, by decide⟩) = a2 r2 from by change b2 (a2 (b2 r2)) = a2 r2; rw [← hcomm_ab2, hG_invol b2 hb2G],
            hb0f (a2 r2) (Finset.disjoint_right.mp hd02 (hmem2 9 (by decide)))]; exact congr_arg e (by decide : (9 : V) = c444B02 11)
      exact codim1_444_false (A := A') (fun i j => hAsym (e i) (e j)) (fun i => hA0 (e i))
        hP' hComm'
        (hconj_mem c444A0 a0 ha0P hact_a0)
        (hconj_mem c444A1 a1 ha1P hact_a1)
        (hconj_mem c444A2 a2 ha2P hact_a2)
        (hconj_mem c444B01 (b0 * b1) (hidx2 b0 hb0G b1 hb1G hb0nP hb1nP) hact_b01)
        (hconj_mem c444B02 (b0 * b2) (hidx2 b0 hb0G b2 hb2G hb0nP hb2nP) hact_b02)

end H2CaseC



namespace H2Part1

open scoped Classical

private abbrev V := Fin 12
private abbrev Vec := V → ZMod 2
private abbrev Mat := V → V → ZMod 2

private def mkT (A : Mat) (i j k : V) : ZMod 2 := A i j + A i k + A j k
private def mkB (A : Mat) (x : Vec) (i j : V) : ZMod 2 := A i j + x i + x j
private def mkFlip (x : Vec) (v : V) (i : V) : ZMod 2 := x i + if i = v then 1 else 0
private def mkOrb (A : Mat) (P : Subgroup (Equiv.Perm V)) (x y : Vec) : Prop :=
  ∃ p : P, ∀ i j, mkB A x i j = mkB A y (p.val i) (p.val j)

private lemma perm_apply_inv (p : Equiv.Perm V) (x : V) : p (p⁻¹ x) = x := p.apply_symm_apply x
private lemma perm_inv_apply (p : Equiv.Perm V) (x : V) : p⁻¹ (p x) = x := p.symm_apply_apply x

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma mkOrb_refl (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) : mkOrb A P x x :=
  ⟨1, fun _ _ => rfl⟩

private lemma mkOrb_symm {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (h : mkOrb A P x y) : mkOrb A P y x := by
  rcases h with ⟨p, hp⟩
  refine ⟨p⁻¹, fun i j => ?_⟩
  have := hp (p.val⁻¹ i) (p.val⁻¹ j)
  rw [perm_apply_inv, perm_apply_inv] at this
  exact this.symm

private lemma mkOrb_trans {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y z : Vec}
    (hxy : mkOrb A P x y) (hyz : mkOrb A P y z) : mkOrb A P x z := by
  rcases hxy with ⟨p, hp⟩
  rcases hyz with ⟨q, hq⟩
  refine ⟨q * p, fun i j => ?_⟩
  rw [hp i j, hq (p.val i) (p.val j)]
  rfl

private lemma mkOrb_add_one (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) :
    mkOrb A P x (fun i => x i + 1) := by
  refine ⟨1, fun i j => ?_⟩
  simp only [OneMemClass.coe_one, Equiv.Perm.coe_one, id_eq, mkB]
  calc A i j + x i + x j = A i j + x i + x j + ((1 : ZMod 2) + 1) := by rw [zmod2_one_add_one, add_zero]
    _ = A i j + (x i + 1) + (x j + 1) := by ring

private lemma mkFlip_flip (x : Vec) (v : V) : mkFlip (mkFlip x v) v = x := by
  ext i
  simp only [mkFlip]
  by_cases h : i = v <;> simp [h, add_assoc, zmod2_add_self]

private lemma mkOrb_flip_perm {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (p : P) (hp : ∀ i j, mkB A x i j = mkB A y (p.val i) (p.val j)) (v : V) :
    mkOrb A P (mkFlip x v) (mkFlip y (p.val v)) := by
  refine ⟨p, fun i j => ?_⟩
  simp only [mkB, mkFlip]
  have h1 : (if p.val i = p.val v then (1 : ZMod 2) else 0) = if i = v then 1 else 0 := by
    simp [p.val.injective.eq_iff]
  have h2 : (if p.val j = p.val v then (1 : ZMod 2) else 0) = if j = v then 1 else 0 := by
    simp [p.val.injective.eq_iff]
  rw [h1, h2]
  have hij := hp i j
  simp only [mkB] at hij
  calc A i j + (x i + if i = v then 1 else 0) + (x j + if j = v then 1 else 0)
      = (A i j + x i + x j) + (if i = v then 1 else 0) + (if j = v then 1 else 0) := by ring
    _ = (A (p.val i) (p.val j) + y (p.val i) + y (p.val j)) +
          (if i = v then 1 else 0) + (if j = v then 1 else 0) := by rw [hij]
    _ = A (p.val i) (p.val j) + (y (p.val i) + if i = v then 1 else 0) +
          (y (p.val j) + if j = v then 1 else 0) := by ring

private noncomputable def orbSet (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) : Finset Vec :=
  Finset.univ.filter (fun z => mkOrb A P x z)

private lemma mem_orbSet {A : Mat} {P : Subgroup (Equiv.Perm V)} {x z : Vec} :
    z ∈ orbSet A P x ↔ mkOrb A P x z := by
  simp [orbSet]

private lemma self_mem_orbSet (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) :
    x ∈ orbSet A P x := mem_orbSet.mpr (mkOrb_refl A P x)

private lemma orbSet_card_pos (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) :
    0 < (orbSet A P x).card :=
  Finset.card_pos.mpr ⟨x, self_mem_orbSet A P x⟩

private lemma orbSet_eq_of_mkOrb {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (h : mkOrb A P x y) : orbSet A P x = orbSet A P y := by
  ext z
  simp only [mem_orbSet]
  exact ⟨fun hz => mkOrb_trans (mkOrb_symm h) hz, fun hz => mkOrb_trans h hz⟩

private lemma deg_eq_of_mkOrb {A : Mat} {P : Subgroup (Equiv.Perm V)} {x x' z : Vec}
    (h : mkOrb A P x x') :
    (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card =
    (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x' v))).card := by
  rcases h with ⟨p, hp⟩
  refine Finset.card_bij (fun v _ => p.val v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact mkOrb_trans hv (mkOrb_flip_perm p hp v)
  · intro u _ v _ huv
    exact p.val.injective huv
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨p.val⁻¹ w, ?_, perm_apply_inv p.val w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hfl := mkOrb_flip_perm p hp (p.val⁻¹ w)
    rw [perm_apply_inv] at hfl
    exact mkOrb_trans hw (mkOrb_symm hfl)

private lemma orb_double_count (A : Mat) (P : Subgroup (Equiv.Perm V)) (x z : Vec) :
    (orbSet A P z).card * (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card =
    (orbSet A P x).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card := by
  have h1 : (orbSet A P z).card * (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card =
      ∑ u ∈ orbSet A P z, ∑ v : V, if mkOrb A P x (mkFlip u v) then 1 else 0 := by
    calc (orbSet A P z).card * (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card
        = ∑ _u ∈ orbSet A P z, (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card := by
          simp [Finset.sum_const]
      _ = ∑ u ∈ orbSet A P z, (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip u v))).card := by
          refine Finset.sum_congr rfl fun u hu => deg_eq_of_mkOrb (mem_orbSet.mp hu)
      _ = ∑ u ∈ orbSet A P z, ∑ v : V, if mkOrb A P x (mkFlip u v) then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_filter]
  have h2 : (orbSet A P x).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card =
      ∑ w ∈ orbSet A P x, ∑ v : V, if mkOrb A P z (mkFlip w v) then 1 else 0 := by
    calc (orbSet A P x).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card
        = ∑ _w ∈ orbSet A P x, (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card := by
          simp [Finset.sum_const]
      _ = ∑ w ∈ orbSet A P x, (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip w v))).card := by
          refine Finset.sum_congr rfl fun w hw => deg_eq_of_mkOrb (mem_orbSet.mp hw)
      _ = ∑ w ∈ orbSet A P x, ∑ v : V, if mkOrb A P z (mkFlip w v) then 1 else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.card_filter]
  rw [h1, h2]
  have hsum1 : ∑ u ∈ orbSet A P z, ∑ v : V, (if mkOrb A P x (mkFlip u v) then (1 : ℕ) else 0) =
      ∑ v : V, ∑ u : Vec, if mkOrb A P z u ∧ mkOrb A P x (mkFlip u v) then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [orbSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> tauto
  have hsum2 : ∑ w ∈ orbSet A P x, ∑ v : V, (if mkOrb A P z (mkFlip w v) then (1 : ℕ) else 0) =
      ∑ v : V, ∑ w : Vec, if mkOrb A P x w ∧ mkOrb A P z (mkFlip w v) then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [orbSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> tauto
  rw [hsum1, hsum2]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Fintype.sum_equiv (Equiv.mk (fun u => mkFlip u v) (fun w => mkFlip w v)
    (fun u => mkFlip_flip u v) (fun w => mkFlip_flip w v)) _ _ (fun u => ?_)
  simp only [Equiv.coe_fn_mk]
  exact if_congr (by rw [mkFlip_flip, and_comm]) rfl rfl

private noncomputable def F_orb (A : Mat) (P : Subgroup (Equiv.Perm V)) (x y z : Vec) : ℤ :=
  (if z ∈ orbSet A P x then ((orbSet A P y).card : ℤ) else 0) -
  (if z ∈ orbSet A P y then ((orbSet A P x).card : ℤ) else 0)

private lemma sum_F_orb_mul (A : Mat) (P : Subgroup (Equiv.Perm V)) (x y : Vec) (g : Vec → ℤ) :
    ∑ z : Vec, F_orb A P x y z * g z =
    ((orbSet A P y).card : ℤ) * (∑ z ∈ orbSet A P x, g z) -
    ((orbSet A P x).card : ℤ) * (∑ z ∈ orbSet A P y, g z) := by
  have hterm : ∀ z : Vec, F_orb A P x y z * g z =
      (if z ∈ orbSet A P x then ((orbSet A P y).card : ℤ) * g z else 0) -
      (if z ∈ orbSet A P y then ((orbSet A P x).card : ℤ) * g z else 0) := fun z => by
    simp only [F_orb, sub_mul, ite_mul, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum, ← Finset.sum_filter]
    have hEq : Finset.univ.filter (fun z : Vec => z ∈ orbSet A P x) = orbSet A P x := by
      ext z; exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [hEq]
  · rw [Finset.mul_sum, ← Finset.sum_filter]
    have hEq : Finset.univ.filter (fun z : Vec => z ∈ orbSet A P y) = orbSet A P y := by
      ext z; exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [hEq]

private lemma sum_flip_F_eq_zero {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) (z : Vec) :
    ∑ v : V, F_orb A P x y (mkFlip z v) = 0 := by
  rcases hdeck with ⟨σ, hσ⟩
  have hdx : (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card =
             (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip y v))).card := by
    refine Finset.card_bij (fun v _ => σ v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact mkOrb_trans hv (hσ v)
    · intro u _ v _ h; exact σ.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨σ⁻¹ w, ?_, perm_apply_inv σ w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := hσ (σ⁻¹ w)
      rw [perm_apply_inv] at h1
      exact mkOrb_trans hw (mkOrb_symm h1)
  have hcx := orb_double_count A P x z
  have hcy := orb_double_count A P y z
  have hsum : ∑ v : V, F_orb A P x y (mkFlip z v) =
      ((Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card : ℤ) * (orbSet A P y).card -
      ((Finset.univ.filter (fun v : V => mkOrb A P y (mkFlip z v))).card : ℤ) * (orbSet A P x).card := by
    simp only [F_orb, Finset.sum_sub_distrib, mem_orbSet]
    congr 1 <;> simp [Finset.sum_ite, Finset.sum_const]
  rw [hsum]
  have hpos : (0 : ℤ) < (orbSet A P z).card := Nat.cast_pos.mpr (orbSet_card_pos A P z)
  have hmul : ((orbSet A P z).card : ℤ) *
      (((Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card : ℤ) * (orbSet A P y).card -
       ((Finset.univ.filter (fun v : V => mkOrb A P y (mkFlip z v))).card : ℤ) * (orbSet A P x).card) = 0 := by
    have hcxz : ((orbSet A P z).card : ℤ) * (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card =
        (orbSet A P x).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card := by
      exact_mod_cast hcx
    have hcyz : ((orbSet A P z).card : ℤ) * (Finset.univ.filter (fun v : V => mkOrb A P y (mkFlip z v))).card =
        (orbSet A P y).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip y v))).card := by
      exact_mod_cast hcy
    have hdxz : ((Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card : ℤ) =
        (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip y v))).card := by
      exact_mod_cast hdx
    calc ((orbSet A P z).card : ℤ) *
          (((Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card : ℤ) * (orbSet A P y).card -
           ((Finset.univ.filter (fun v : V => mkOrb A P y (mkFlip z v))).card : ℤ) * (orbSet A P x).card)
        = (((orbSet A P z).card : ℤ) * (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card) * (orbSet A P y).card -
          (((orbSet A P z).card : ℤ) * (Finset.univ.filter (fun v : V => mkOrb A P y (mkFlip z v))).card) * (orbSet A P x).card := by ring
      _ = ((orbSet A P x).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card) * (orbSet A P y).card -
          ((orbSet A P y).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip y v))).card) * (orbSet A P x).card := by
            rw [hcxz, hcyz]
      _ = 0 := by rw [hdxz]; ring
  exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos)

-- Walsh-Hadamard transform over ℤ
private def sgnBit (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private lemma sgnBit_zero : sgnBit 0 = 1 := rfl
private lemma sgnBit_one : sgnBit 1 = -1 := rfl

private lemma sgnBit_add (a b : ZMod 2) : sgnBit (a + b) = sgnBit a * sgnBit b := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma sgnBit_mul_self (a : ZMod 2) : sgnBit a * sgnBit a = 1 := by
  fin_cases a <;> rfl

private def chi (U : Finset V) (z : Vec) : ℤ := ∏ i ∈ U, sgnBit (z i)

private lemma chi_add (U : Finset V) (z w : Vec) :
    chi U (fun i => z i + w i) = chi U z * chi U w := by
  simp only [chi, sgnBit_add, Finset.prod_mul_distrib]

private lemma chi_flip (U : Finset V) (z : Vec) (v : V) :
    chi U (mkFlip z v) = (if v ∈ U then -1 else 1) * chi U z := by
  have h1 : mkFlip z v = fun i => z i + (if i = v then (1 : ZMod 2) else 0) := rfl
  rw [h1, chi_add, mul_comm]
  congr 1
  simp only [chi]
  by_cases hv : v ∈ U
  · rw [if_pos hv, ← Finset.mul_prod_erase U _ hv]
    have hrest : ∏ i ∈ U.erase v, sgnBit (if i = v then (1 : ZMod 2) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp [Finset.ne_of_mem_erase hi, sgnBit]
    rw [hrest, mul_one]
    simp [sgnBit]
  · rw [if_neg hv]
    apply Finset.prod_eq_one
    intro i hi
    have hne : i ≠ v := fun h => hv (h ▸ hi)
    simp [hne, sgnBit]

private lemma chi_symmDiff (U S : Finset V) (z : Vec) :
    chi (symmDiff U S) z = chi U z * chi S z := by
  have hU : U = (U \ S) ∪ (U ∩ S) := (Finset.sdiff_union_inter U S).symm
  have hS : S = (S \ U) ∪ (U ∩ S) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter S U).symm
  have hsd : symmDiff U S = (U \ S) ∪ (S \ U) := rfl
  have hdisj_sd : Disjoint (U \ S) (S \ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hdisj_U : Disjoint (U \ S) (U ∩ S) := Finset.disjoint_sdiff_inter U S
  have hdisj_S : Disjoint (S \ U) (U ∩ S) := by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter S U
  have hpU : chi U z = (∏ i ∈ U \ S, sgnBit (z i)) * (∏ i ∈ U ∩ S, sgnBit (z i)) := by
    conv_lhs => rw [chi, hU]
    exact Finset.prod_union hdisj_U
  have hpS : chi S z = (∏ i ∈ S \ U, sgnBit (z i)) * (∏ i ∈ U ∩ S, sgnBit (z i)) := by
    conv_lhs => rw [chi, hS]
    exact Finset.prod_union hdisj_S
  have hsq : (∏ i ∈ U ∩ S, sgnBit (z i)) * (∏ i ∈ U ∩ S, sgnBit (z i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => sgnBit_mul_self (z i)
  rw [hsd, chi, Finset.prod_union hdisj_sd, hpU, hpS]
  calc (∏ i ∈ U \ S, sgnBit (z i)) * (∏ i ∈ S \ U, sgnBit (z i))
      = (∏ i ∈ U \ S, sgnBit (z i)) * (∏ i ∈ S \ U, sgnBit (z i)) * 1 := (mul_one _).symm
    _ = (∏ i ∈ U \ S, sgnBit (z i)) * (∏ i ∈ S \ U, sgnBit (z i)) *
          ((∏ i ∈ U ∩ S, sgnBit (z i)) * (∏ i ∈ U ∩ S, sgnBit (z i))) := by rw [hsq]
    _ = _ := by ring

private def walsh (f : Vec → ℤ) (U : Finset V) : ℤ := ∑ z : Vec, f z * chi U z

private lemma walsh_eq_zero_of_M1 {f : Vec → ℤ} (hM : ∀ z, ∑ v : V, f (mkFlip z v) = 0)
    (U : Finset V) (hU : U.card ≠ 6) : walsh f U = 0 := by
  have h0 : ∑ z : Vec, (∑ v : V, f (mkFlip z v)) * chi U z = 0 := by
    simp [hM]
  have h1 : ∑ z : Vec, (∑ v : V, f (mkFlip z v)) * chi U z =
      (12 - 2 * (U.card : ℤ)) * walsh f U := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ v : V, ∑ z : Vec, f (mkFlip z v) * chi U z =
        (if v ∈ U then (-1 : ℤ) else 1) * walsh f U := by
      intro v
      have hbij : ∑ z : Vec, f (mkFlip z v) * chi U z =
          ∑ w : Vec, f w * chi U (mkFlip w v) := by
        refine Fintype.sum_equiv (Equiv.mk (fun z => mkFlip z v) (fun w => mkFlip w v)
          (fun z => mkFlip_flip z v) (fun w => mkFlip_flip w v)) _ _ (fun z => ?_)
        simp only [Equiv.coe_fn_mk, mkFlip_flip]
      rw [hbij]
      simp_rw [chi_flip]
      rw [walsh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    simp_rw [hinner, ← Finset.sum_mul]
    congr 1
    have hc : ∑ v : V, (if v ∈ U then (-1 : ℤ) else 1) =
        ((Finset.univ.filter (fun v : V => v ∉ U)).card : ℤ) - (U.card : ℤ) := by
      rw [Finset.sum_ite]
      simp only [Finset.sum_const, smul_neg, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      ring
    rw [hc]
    have hcomp : (Finset.univ.filter (fun v : V => v ∉ U)).card + U.card = 12 := by
      have hdisj : Disjoint (Finset.univ.filter (fun v : V => v ∉ U)) U :=
        Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_filter.mp hv1).2 hv2
      have hunion : Finset.univ.filter (fun v : V => v ∉ U) ∪ U = Finset.univ := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  rw [h1] at h0
  have hne : (12 - 2 * (U.card : ℤ)) ≠ 0 := by omega
  exact (mul_eq_zero.mp h0).resolve_left hne

private lemma sum_chi_univ (w : Vec) :
    ∑ U : Finset V, chi U w = if w = 0 then (4096 : ℤ) else 0 := by
  have hprod : ∏ i : V, (sgnBit (w i) + (1 : ℤ)) = ∑ U : Finset V, chi U w := by
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp [chi]
  rw [← hprod]
  by_cases hw : w = 0
  · subst hw
    simp [sgnBit]
  · rw [if_neg hw]
    have hex : ∃ i : V, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    rcases hex with ⟨i, hi⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [sgnBit, hi]

private lemma walsh_inversion (f : Vec → ℤ) (z : Vec) :
    ∑ U : Finset V, walsh f U * chi U z = 4096 * f z := by
  simp only [walsh, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ w : Vec, ∑ U : Finset V, f w * chi U w * chi U z =
      f w * (if (fun i => w i + z i) = 0 then (4096 : ℤ) else 0) := by
    intro w
    rw [← sum_chi_univ (fun i => w i + z i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [chi_add]; ring
  simp_rw [hinner]
  have heq : ∀ w : Vec, ((fun i => w i + z i) = 0) ↔ w = z := by
    intro w
    constructor
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Pi.zero_apply] at hi
      calc w i = w i + z i + z i := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = 0 + z i := by rw [hi]
        _ = z i := zero_add _
    · rintro rfl; ext i; exact zmod2_add_self (w i)
  simp_rw [heq]
  simp [mul_comm]

-- Hamming distance and M_2, M_3, M_4 identities from M_1 f = 0!
private def hdist (u z : Vec) : ℕ := (Finset.univ.filter (fun i : V => u i ≠ z i)).card

private lemma hdist_symm (u z : Vec) : hdist u z = hdist z u := by
  simp only [hdist, ne_comm]

private lemma hdist_add_one (u z : Vec) : hdist u (fun i => z i + 1) = 12 - hdist u z := by
  have hdisj : Disjoint (Finset.univ.filter (fun i : V => u i ≠ z i))
      (Finset.univ.filter (fun i : V => u i ≠ z i + 1)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (z i) with hz | hz <;>
    simp [hu, hz, zmod2_one_add_one] at h1 h2
  have hunion : Finset.univ.filter (fun i : V => u i ≠ z i) ∪
      Finset.univ.filter (fun i : V => u i ≠ z i + 1) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (z i) with hz | hz <;>
    simp [hu, hz, zmod2_one_add_one]
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at htot
  simp only [hdist]
  omega

private lemma hdist_flip_cases (u z : Vec) (v : V) :
    (u v = z v → hdist u (mkFlip z v) = hdist u z + 1) ∧
    (u v ≠ z v → hdist u (mkFlip z v) + 1 = hdist u z) := by
  have hfilt : ∀ i : V, i ≠ v → ((u i ≠ mkFlip z v i) ↔ (u i ≠ z i)) := fun i hi => by
    simp [mkFlip, hi]
  constructor
  · intro heq
    have hset : Finset.univ.filter (fun i : V => u i ≠ mkFlip z v i) =
        insert v (Finset.univ.filter (fun i : V => u i ≠ z i)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi : i = v
      · subst hi; simp [mkFlip, heq]
      · simp [hi, hfilt i hi]
    have hvnot : v ∉ Finset.univ.filter (fun i : V => u i ≠ z i) := by simp [heq]
    simp only [hdist, hset, Finset.card_insert_of_notMem hvnot]
  · intro hne
    have hzv : u v = mkFlip z v v := by
      simp only [mkFlip]
      rcases zmod2_eq_zero_or_one (u v) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (z v) with hz | hz <;>
      simp [hu, hz, zmod2_one_add_one] at hne ⊢
    have hset : Finset.univ.filter (fun i : V => u i ≠ z i) =
        insert v (Finset.univ.filter (fun i : V => u i ≠ mkFlip z v i)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi : i = v
      · subst hi; rw [← hzv]; simp [hne]
      · simp [hi, hfilt i hi]
    have hvnot : v ∉ Finset.univ.filter (fun i : V => u i ≠ mkFlip z v i) := by
      simp [hzv]
    simp only [hdist, hset, Finset.card_insert_of_notMem hvnot]

private def sphereSum (f : Vec → ℤ) (u : Vec) (k : ℕ) : ℤ :=
  ∑ z ∈ Finset.univ.filter (fun z : Vec => hdist u z = k), f z

private lemma sphereSum_step (f : Vec → ℤ) (u : Vec) (k : ℕ) :
    ∑ z ∈ Finset.univ.filter (fun z : Vec => hdist u z = k), ∑ v : V, f (mkFlip z v) =
    (if k = 0 then 0 else ((13 - k : ℕ) : ℤ) * sphereSum f u (k - 1)) +
    ((k + 1 : ℕ) : ℤ) * sphereSum f u (k + 1) := by
  have hlhs : ∑ z ∈ Finset.univ.filter (fun z : Vec => hdist u z = k), ∑ v : V, f (mkFlip z v) =
      ∑ v : V, ∑ z : Vec, (if hdist u z = k then f (mkFlip z v) else 0) := by
    rw [Finset.sum_filter]
    calc ∑ z : Vec, (if hdist u z = k then ∑ v : V, f (mkFlip z v) else 0)
        = ∑ z : Vec, ∑ v : V, (if hdist u z = k then f (mkFlip z v) else 0) := by
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
      _ = ∑ v : V, ∑ z : Vec, (if hdist u z = k then f (mkFlip z v) else 0) := Finset.sum_comm
  have hrew : ∑ z ∈ Finset.univ.filter (fun z : Vec => hdist u z = k), ∑ v : V, f (mkFlip z v) =
      ∑ w : Vec, f w * ((Finset.univ.filter (fun v : V => hdist u (mkFlip w v) = k)).card : ℤ) := by
    rw [hlhs]
    calc ∑ v : V, ∑ z : Vec, (if hdist u z = k then f (mkFlip z v) else 0)
        = ∑ v : V, ∑ w : Vec, (if hdist u (mkFlip w v) = k then f w else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          refine Fintype.sum_equiv (Equiv.mk (fun z => mkFlip z v) (fun w => mkFlip w v)
            (fun z => mkFlip_flip z v) (fun w => mkFlip_flip w v)) _ _ (fun z => ?_)
          simp only [Equiv.coe_fn_mk, mkFlip_flip]
      _ = ∑ w : Vec, ∑ v : V, (if hdist u (mkFlip w v) = k then f w else 0) := Finset.sum_comm
      _ = ∑ w : Vec, f w * ((Finset.univ.filter (fun v : V => hdist u (mkFlip w v) = k)).card : ℤ) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hrew]
  have hcnt : ∀ w : Vec,
      ((Finset.univ.filter (fun v : V => hdist u (mkFlip w v) = k)).card : ℤ) =
      (if k ≠ 0 ∧ hdist u w = k - 1 then ((13 - k : ℕ) : ℤ) else 0) +
      (if hdist u w = k + 1 then ((k + 1 : ℕ) : ℤ) else 0) := by
    intro w
    by_cases h1 : k ≠ 0 ∧ hdist u w = k - 1
    · rcases h1 with ⟨hk0, hdw⟩
      have hne2 : hdist u w ≠ k + 1 := by omega
      rw [if_pos ⟨hk0, hdw⟩, if_neg hne2, add_zero]
      have hset : Finset.univ.filter (fun v : V => hdist u (mkFlip w v) = k) =
          Finset.univ.filter (fun v : V => u v = w v) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hf := hdist_flip_cases u w v
        by_cases he : u v = w v
        · simp [he, hf.1 he, hdw]; omega
        · have := hf.2 he; simp [he]; omega
      rw [hset]
      have hcomp : (Finset.univ.filter (fun v : V => u v = w v)).card + hdist u w = 12 := by
        have hdisj : Disjoint (Finset.univ.filter (fun v : V => u v = w v))
            (Finset.univ.filter (fun v : V => u v ≠ w v)) :=
          Finset.disjoint_left.mpr fun v a b => (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2
        have hunion : Finset.univ.filter (fun v : V => u v = w v) ∪
            Finset.univ.filter (fun v : V => u v ≠ w v) = Finset.univ := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; tauto
        rw [hdist, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have : (Finset.univ.filter (fun v : V => u v = w v)).card = 13 - k := by omega
      exact_mod_cast this
    · by_cases h2 : hdist u w = k + 1
      · rw [if_neg h1, if_pos h2, zero_add]
        have hset : Finset.univ.filter (fun v : V => hdist u (mkFlip w v) = k) =
            Finset.univ.filter (fun v : V => u v ≠ w v) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hf := hdist_flip_cases u w v
          by_cases he : u v = w v
          · have := hf.1 he; simp [he]; omega
          · have := hf.2 he; simp [he]; omega
        rw [hset]
        exact_mod_cast h2
      · rw [if_neg h1, if_neg h2, add_zero]
        have hempty : Finset.univ.filter (fun v : V => hdist u (mkFlip w v) = k) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have hf := hdist_flip_cases u w v
          by_cases he : u v = w v
          · have := hf.1 he; intro heq; exact h1 ⟨by omega, by omega⟩
          · have := hf.2 he; intro heq; exact h2 (by omega)
        rw [hempty, Finset.card_empty]; simp
  simp_rw [hcnt, mul_add, Finset.sum_add_distrib]
  congr 1
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [if_neg hk0, sphereSum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [hk0, mul_comm]
  · rw [sphereSum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring

private lemma sphereSum_zero (f : Vec → ℤ) (u : Vec) : sphereSum f u 0 = f u := by
  have hset : Finset.univ.filter (fun z : Vec => hdist u z = 0) = {u} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hdist,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_not]
    constructor
    · intro h; ext i; exact (h trivial).symm
    · rintro rfl i _; rfl
  simp [sphereSum, hset]

private lemma sphereSum_M2_M3_M4 {f : Vec → ℤ} (hM : ∀ z, ∑ v : V, f (mkFlip z v) = 0) (u : Vec) :
    sphereSum f u 1 = 0 ∧ sphereSum f u 2 = -6 * f u ∧
    sphereSum f u 3 = 0 ∧ sphereSum f u 4 = 15 * f u := by
  have hstep : ∀ k : ℕ, (if k = 0 then 0 else ((13 - k : ℕ) : ℤ) * sphereSum f u (k - 1)) +
      ((k + 1 : ℕ) : ℤ) * sphereSum f u (k + 1) = 0 := fun k => by
    rw [← sphereSum_step f u k]
    exact Finset.sum_eq_zero fun z _ => hM z
  have s0 := hstep 0
  have s1 := hstep 1
  have s2 := hstep 2
  have s3 := hstep 3
  simp only [ite_true, zero_add, Nat.cast_one, one_mul] at s0
  simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, Nat.reduceSub, Nat.reduceAdd,
    Nat.cast_ofNat, sphereSum_zero] at s1
  simp only [show (2 : ℕ) ≠ 0 by decide, ite_false, Nat.reduceSub, Nat.reduceAdd,
    Nat.cast_ofNat] at s2
  simp only [show (3 : ℕ) ≠ 0 by decide, ite_false, Nat.reduceSub, Nat.reduceAdd,
    Nat.cast_ofNat] at s3
  refine ⟨s0, by omega, by omega, by omega⟩

-- Immediate Krawtchouk lower bound: |O_x| ≥ 32!
private lemma orbSet_card_ge_32 {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    15 ≤ ((orbSet A P x).filter (fun z => hdist x z = 4)).card ∧
    32 ≤ (orbSet A P x).card := by
  have hM := sum_flip_F_eq_zero hdeck
  have h4 := (sphereSum_M2_M3_M4 hM x).2.2.2
  have hny : x ∉ orbSet A P y := fun h => hne (mkOrb_symm (mem_orbSet.mp h))
  have hFx : F_orb A P x y x = (orbSet A P y).card := by
    simp [F_orb, self_mem_orbSet, hny]
  rw [hFx] at h4
  have hsph : sphereSum (F_orb A P x y) x 4 =
      (((orbSet A P x).filter (fun z => hdist x z = 4)).card : ℤ) * (orbSet A P y).card -
      (((orbSet A P y).filter (fun z => hdist x z = 4)).card : ℤ) * (orbSet A P x).card := by
    simp only [sphereSum, F_orb, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfeq : (Finset.univ.filter (fun z => hdist x z = 4)).filter (fun z => z ∈ orbSet A P x) =
          (orbSet A P x).filter (fun z => hdist x z = 4) := by ext z; simp [and_comm]
      rw [hfeq]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfeq : (Finset.univ.filter (fun z => hdist x z = 4)).filter (fun z => z ∈ orbSet A P y) =
          (orbSet A P y).filter (fun z => hdist x z = 4) := by ext z; simp [and_comm]
      rw [hfeq]
  rw [hsph] at h4
  have hpy : (0 : ℤ) < (orbSet A P y).card := Nat.cast_pos.mpr (orbSet_card_pos A P y)
  have hpx : (0 : ℤ) ≤ ((orbSet A P y).filter (fun z => hdist x z = 4)).card * (orbSet A P x).card := by
    positivity
  have hn4 : 15 ≤ ((orbSet A P x).filter (fun z => hdist x z = 4)).card := by
    have : 15 * ((orbSet A P y).card : ℤ) ≤
        (((orbSet A P x).filter (fun z => hdist x z = 4)).card : ℤ) * (orbSet A P y).card := by linarith
    have : (15 : ℤ) ≤ ((orbSet A P x).filter (fun z => hdist x z = 4)).card := by nlinarith
    omega
  let S0 := (orbSet A P x).filter (fun z => hdist x z = 0)
  let S4 := (orbSet A P x).filter (fun z => hdist x z = 4)
  let S8 := (orbSet A P x).filter (fun z => hdist x z = 8)
  let S12 := (orbSet A P x).filter (fun z => hdist x z = 12)
  have hS0 : 1 ≤ S0.card := Finset.card_pos.mpr ⟨x, by simp [S0, self_mem_orbSet, hdist]⟩
  have hS4_ge : 15 ≤ S4.card := hn4
  have hS12 : 1 ≤ S12.card := Finset.card_pos.mpr ⟨fun i => x i + 1, by
    have hmem : (fun i => x i + 1) ∈ orbSet A P x := mem_orbSet.mpr (mkOrb_add_one A P x)
    have hd : hdist x (fun i => x i + 1) = 12 := by rw [hdist_add_one]; simp [hdist]
    simp [S12, hmem, hd]⟩
  have hS8 : S8.card = S4.card := by
    refine Finset.card_bij (fun z _ => fun i => z i + 1) ?_ ?_ ?_
    · intro z hz
      simp only [S8, S4, Finset.mem_filter, mem_orbSet] at hz ⊢
      exact ⟨mkOrb_trans hz.1 (mkOrb_add_one A P z), by rw [hdist_add_one, hz.2]⟩
    · intro z1 _ z2 _ h
      ext i; exact add_right_cancel (congr_fun h i)
    · intro z hz
      simp only [S8, S4, Finset.mem_filter, mem_orbSet] at hz ⊢
      refine ⟨fun i => z i + 1, ⟨mkOrb_trans hz.1 (mkOrb_add_one A P z), by rw [hdist_add_one, hz.2]⟩, ?_⟩
      ext i; simp [add_assoc, zmod2_add_self]
  have hsub : S0 ∪ S4 ∪ S8 ∪ S12 ⊆ orbSet A P x := by
    intro z hz
    simp only [Finset.mem_union, S0, S4, S8, S12, Finset.mem_filter] at hz
    rcases hz with (((h | h) | h) | h) <;> exact h.1
  have hcard_u : (S0 ∪ S4 ∪ S8 ∪ S12).card = S0.card + S4.card + S8.card + S12.card := by
    have hd1 : Disjoint S0 S4 := Finset.disjoint_left.mpr fun z a b => by
      simp only [S0, S4, Finset.mem_filter] at a b; omega
    have hd2 : Disjoint (S0 ∪ S4) S8 := Finset.disjoint_left.mpr fun z a b => by
      simp only [Finset.mem_union, S0, S4, S8, Finset.mem_filter] at a b; omega
    have hd3 : Disjoint (S0 ∪ S4 ∪ S8) S12 := Finset.disjoint_left.mpr fun z a b => by
      simp only [Finset.mem_union, S0, S4, S8, S12, Finset.mem_filter] at a b; omega
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1]
  have hle := Finset.card_le_card hsub
  rw [hcard_u, hS8] at hle
  exact ⟨hn4, by omega⟩

-- Even P-invariant set parity and complementation!
private lemma sum_pairs_mkB_mod2 (A : Mat) (z : Vec) (S : Finset V) (hEven : Even S.card) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), mkB A z i j =
    (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), A i j) + ∑ i ∈ S, z i := by
  simp only [mkB]
  have h1 : ∀ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (A i j + z i + z j) =
      (∑ j ∈ S.filter (fun j => i < j), A i j) +
      (∑ j ∈ S.filter (fun j => i < j), z i) +
      (∑ j ∈ S.filter (fun j => i < j), z j) := by
    intro i _; simp only [Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
  congr 1
  have hswap : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), z j =
      ∑ j ∈ S, ∑ i ∈ S.filter (fun i => i < j), z j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.sum_const, ← add_smul]
  have hpart : (S.filter (fun j => i < j)).card + (S.filter (fun j => j < i)).card = S.card - 1 := by
    have hdisj : Disjoint (S.filter (fun j => i < j)) (S.filter (fun j => j < i)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact absurd (lt_trans h1.2 h2.2) (lt_irrefl i)
    have hunion : (S.filter (fun j => i < j)) ∪ (S.filter (fun j => j < i)) = S.erase i := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hj, hlt⟩ | ⟨hj, hlt⟩)
        · exact ⟨ne_of_gt hlt, hj⟩
        · exact ⟨ne_of_lt hlt, hj⟩
      · rintro ⟨hne, hj⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hj, h⟩
        · exact Or.inl ⟨hj, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hi]
  rw [hpart]
  rcases hEven with ⟨m, hm⟩
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hodd : Odd (S.card - 1) := ⟨m - 1, by omega⟩
  rcases hodd with ⟨k, hk⟩
  rw [hk, add_smul, one_smul, mul_smul]
  have h2 : (2 : ℕ) • z i = 0 := by rw [two_nsmul]; exact zmod2_add_self (z i)
  rw [smul_comm, h2, smul_zero, zero_add]

private lemma sum_pinv_const_on_orb {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)} {S : Finset V}
    (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S) (hEven : Even S.card)
    {x z : Vec} (hxz : mkOrb A P x z) :
    ∑ i ∈ S, z i = ∑ i ∈ S, x i := by
  rcases hxz with ⟨p, hp⟩
  have hB : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), mkB A x i j =
            ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), mkB A z i j := by
    let U := S.powersetCard 2
    let edgeVal : Vec → Finset V → ZMod 2 := fun w e =>
      if h : ∃ a b, a < b ∧ e = {a, b} then mkB A w h.choose h.choose_spec.choose else 0
    have hedge_pair : ∀ (w : Vec) (a b : V), a ≠ b →
        edgeVal w {a, b} = mkB A w a b := by
      intro w a b hab
      have hsym_w : ∀ u v, mkB A w u v = mkB A w v u := fun u v => by
        simp only [mkB, hAsym u v]; ring
      have hex : ∃ a' b', a' < b' ∧ ({a, b} : Finset V) = {a', b'} := by
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨a, b, h, rfl⟩
        · exact ⟨b, a, h, Finset.pair_comm a b⟩
      simp only [edgeVal, dif_pos hex]
      have hc := hex.choose_spec.choose_spec
      have hma : a ∈ ({hex.choose, hex.choose_spec.choose} : Finset V) :=
        hc.2 ▸ Finset.mem_insert_self a {b}
      have hmb : b ∈ ({hex.choose, hex.choose_spec.choose} : Finset V) :=
        hc.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb
      rcases hma with ha | ha <;> rcases hmb with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · exact congr_arg₂ (mkB A w) ha.symm hb.symm
      · rw [hsym_w a b]; exact congr_arg₂ (mkB A w) hb.symm ha.symm
      · exact absurd (ha.trans hb.symm) hab
    have hsum_pow : ∀ w : Vec,
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), mkB A w i j = ∑ e ∈ U, edgeVal w e := by
      intro w
      have h1 : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), mkB A w i j =
          ∑ ij ∈ (S ×ˢ S).filter (fun ij => ij.1 < ij.2), mkB A w ij.1 ij.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
      rw [h1]
      refine Finset.sum_bij (fun ij _ => ({ij.1, ij.2} : Finset V)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_product] at hab
        simp only [U, Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair (ne_of_lt hab.2)⟩
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> [exact hab.1.1; exact hab.1.2]
      · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
        have hmem1 : a1 ∈ ({a2, b2} : Finset V) := heq ▸ Finset.mem_insert_self a1 {b1}
        have hmem2 : b1 ∈ ({a2, b2} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b1)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
        · exact absurd h1.2 (lt_irrefl _)
        · rfl
        · exact absurd (lt_trans h1.2 h2.2) (lt_irrefl _)
        · exact absurd h1.2 (lt_irrefl _)
      · intro e he
        simp only [U, Finset.mem_powersetCard] at he
        rcases Finset.card_eq_two.mp he.2 with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · refine ⟨(a, b), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨he.1 (Finset.mem_insert_self a _), he.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩, hlt⟩
        · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨he.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), he.1 (Finset.mem_insert_self a _)⟩, hlt⟩
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_product] at hab
        exact (hedge_pair w a b (ne_of_lt hab.2)).symm
    rw [hsum_pow x, hsum_pow z]
    refine Finset.sum_bij (fun e _ => e.image p.val) ?_ ?_ ?_ ?_
    · intro e he
      simp only [U, Finset.mem_powersetCard] at he ⊢
      refine ⟨?_, ?_⟩
      · intro t ht; rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
        exact hSinv p.val p.prop s (he.1 hs)
      · rw [Finset.card_image_of_injective _ p.val.injective, he.2]
    · intro e1 _ e2 _ heq
      ext t
      have := congr_arg (fun s => p.val t ∈ s) heq
      simp only [Finset.mem_image, p.val.injective.eq_iff, exists_eq_right] at this
      exact eq_iff_iff.mp this
    · intro e he
      simp only [U, Finset.mem_powersetCard] at he
      refine ⟨e.image (p⁻¹).val, ?_, ?_⟩
      · simp only [U, Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro t ht; rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
          exact hSinv (p⁻¹).val (p⁻¹).prop s (he.1 hs)
        · rw [Finset.card_image_of_injective _ (p⁻¹).val.injective, he.2]
      · ext t
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨s, ⟨u, hu, rfl⟩, rfl⟩
          have hpu : p.val ((p⁻¹).val u) = u := perm_apply_inv p.val u
          rw [hpu]; exact hu
        · intro ht
          exact ⟨(p⁻¹).val t, ⟨t, ht, rfl⟩, perm_apply_inv p.val t⟩
    · intro e he
      simp only [U, Finset.mem_powersetCard] at he
      rcases Finset.card_eq_two.mp he.2 with ⟨a, b, hab, rfl⟩
      have him : ({a, b} : Finset V).image p.val = {p.val a, p.val b} := by simp
      rw [him, hedge_pair x a b hab, hedge_pair z (p.val a) (p.val b) (fun h => hab (p.val.injective h))]
      exact hp a b
  rw [sum_pairs_mkB_mod2 A x S hEven, sum_pairs_mkB_mod2 A z S hEven] at hB
  exact (add_left_cancel hB).symm

private lemma chi_eq_sgnBit_sum (S : Finset V) (z : Vec) :
    chi S z = sgnBit (∑ i ∈ S, z i) := by
  induction S using Finset.induction_on with
  | empty => simp [chi, sgnBit]
  | insert a s ha ih =>
    rw [chi, Finset.prod_insert ha, Finset.sum_insert ha, sgnBit_add, ← chi, ih]

private lemma even_pinv_sum_same {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {S : Finset V} (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S)
    (hEven : Even S.card) (hNe6 : S.card ≠ 6) :
    ∑ i ∈ S, x i = ∑ i ∈ S, y i := by
  have hw := walsh_eq_zero_of_M1 (sum_flip_F_eq_zero hdeck) S hNe6
  have hval : walsh (F_orb A P x y) S =
      ((orbSet A P x).card : ℤ) * (orbSet A P y).card *
      (sgnBit (∑ i ∈ S, x i) - sgnBit (∑ i ∈ S, y i)) := by
    rw [walsh, sum_F_orb_mul]
    have hx : ∑ z ∈ orbSet A P x, chi S z = ((orbSet A P x).card : ℤ) * sgnBit (∑ i ∈ S, x i) := by
      have : ∀ z ∈ orbSet A P x, chi S z = sgnBit (∑ i ∈ S, x i) := fun z hz => by
        rw [chi_eq_sgnBit_sum, sum_pinv_const_on_orb hAsym hSinv hEven (mem_orbSet.mp hz)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have hy : ∑ z ∈ orbSet A P y, chi S z = ((orbSet A P y).card : ℤ) * sgnBit (∑ i ∈ S, y i) := by
      have : ∀ z ∈ orbSet A P y, chi S z = sgnBit (∑ i ∈ S, y i) := fun z hz => by
        rw [chi_eq_sgnBit_sum, sum_pinv_const_on_orb hAsym hSinv hEven (mem_orbSet.mp hz)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [hx, hy]; ring
  rw [hval] at hw
  have hpos : (0 : ℤ) < ((orbSet A P x).card : ℤ) * (orbSet A P y).card :=
    mul_pos (Nat.cast_pos.mpr (orbSet_card_pos A P x)) (Nat.cast_pos.mpr (orbSet_card_pos A P y))
  have hsub : sgnBit (∑ i ∈ S, x i) - sgnBit (∑ i ∈ S, y i) = 0 :=
    (mul_eq_zero.mp hw).resolve_left (ne_of_gt hpos)
  have heq : sgnBit (∑ i ∈ S, x i) = sgnBit (∑ i ∈ S, y i) := sub_eq_zero.mp hsub
  rcases zmod2_eq_zero_or_one (∑ i ∈ S, x i) with hx0 | hx1 <;>
  rcases zmod2_eq_zero_or_one (∑ i ∈ S, y i) with hy0 | hy1
  · rw [hx0, hy0]
  · rw [hx0, hy1] at heq; simp [sgnBit] at heq
  · rw [hx1, hy0] at heq; simp [sgnBit] at heq
  · rw [hx1, hy1]

-- Even-Invariant-Set Complementation Theorem!
private lemma even_pinv_F_shift {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {S : Finset V} (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S)
    (hEven : Even S.card) (hNe6 : S.card ≠ 6) (z : Vec) :
    F_orb A P x y (fun i => z i + if i ∈ S then 1 else 0) =
    ((-1 : ℤ) ^ (S.card / 2)) * F_orb A P x y z := by
  have hsame := even_pinv_sum_same hAsym hdeck hSinv hEven hNe6
  have hU_inter : ∀ U : Finset V, walsh (F_orb A P x y) U ≠ 0 → (U ∩ S).card = S.card / 2 := by
    intro U hU
    have hU6 : U.card = 6 := by
      by_contra hne; exact hU (walsh_eq_zero_of_M1 (sum_flip_F_eq_zero hdeck) U hne)
    have hsd : walsh (F_orb A P x y) (symmDiff U S) =
        sgnBit (∑ i ∈ S, x i) * walsh (F_orb A P x y) U := by
      simp only [walsh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [chi_symmDiff, chi_eq_sgnBit_sum S w]
      by_cases hwx : w ∈ orbSet A P x
      · rw [sum_pinv_const_on_orb hAsym hSinv hEven (mem_orbSet.mp hwx)]; ring
      · by_cases hwy : w ∈ orbSet A P y
        · rw [sum_pinv_const_on_orb hAsym hSinv hEven (mem_orbSet.mp hwy), ← hsame]; ring
        · simp [F_orb, hwx, hwy]
    have hsdne : walsh (F_orb A P x y) (symmDiff U S) ≠ 0 := by
      rw [hsd]
      apply mul_ne_zero
      · rcases zmod2_eq_zero_or_one (∑ i ∈ S, x i) with h | h <;> simp [h, sgnBit]
      · exact hU
    have hsd6 : (symmDiff U S).card = 6 := by
      by_contra hne; exact hsdne (walsh_eq_zero_of_M1 (sum_flip_F_eq_zero hdeck) _ hne)
    have hcard : (symmDiff U S).card + 2 * (U ∩ S).card = U.card + S.card := by
      have hdisj_sd : Disjoint (U \ S) (S \ U) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have h1 : (symmDiff U S).card = (U \ S).card + (S \ U).card :=
        Finset.card_union_of_disjoint hdisj_sd
      have h2 := Finset.card_sdiff_add_card_inter U S
      have h3 := Finset.card_sdiff_add_card_inter S U
      rw [Finset.inter_comm] at h3
      omega
    rcases hEven with ⟨m, hm⟩
    omega
  have hinv1 := walsh_inversion (F_orb A P x y) (fun i => z i + if i ∈ S then 1 else 0)
  have hinv2 := walsh_inversion (F_orb A P x y) z
  have hchi_ind : ∀ U : Finset V, chi U (fun i => if i ∈ S then (1 : ZMod 2) else 0) =
      (-1 : ℤ) ^ (U ∩ S).card := by
    intro U
    have hsplit : U = (U ∩ S) ∪ (U \ S) := by rw [Finset.union_comm]; exact (Finset.sdiff_union_inter U S).symm
    have hdisj_is : Disjoint (U ∩ S) (U \ S) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have h1 : ∏ i ∈ U ∩ S, sgnBit (if i ∈ S then (1 : ZMod 2) else 0) = (-1 : ℤ) ^ (U ∩ S).card := by
      calc ∏ i ∈ U ∩ S, sgnBit (if i ∈ S then (1 : ZMod 2) else 0)
          = ∏ _i ∈ U ∩ S, (-1 : ℤ) := Finset.prod_congr rfl fun i hi => by
            simp [(Finset.mem_inter.mp hi).2, sgnBit]
        _ = (-1 : ℤ) ^ (U ∩ S).card := Finset.prod_const _
    have h2 : ∏ i ∈ U \ S, sgnBit (if i ∈ S then (1 : ZMod 2) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp [(Finset.mem_sdiff.mp hi).2, sgnBit]
    calc chi U (fun i => if i ∈ S then (1 : ZMod 2) else 0)
        = ∏ i ∈ (U ∩ S) ∪ (U \ S), sgnBit (if i ∈ S then (1 : ZMod 2) else 0) := by conv_lhs => rw [chi, hsplit]
      _ = (∏ i ∈ U ∩ S, sgnBit (if i ∈ S then (1 : ZMod 2) else 0)) *
          (∏ i ∈ U \ S, sgnBit (if i ∈ S then (1 : ZMod 2) else 0)) := Finset.prod_union hdisj_is
      _ = (-1 : ℤ) ^ (U ∩ S).card := by rw [h1, h2, mul_one]
  have hsum_eq : ∑ U : Finset V, walsh (F_orb A P x y) U *
        chi U (fun i => z i + if i ∈ S then 1 else 0) =
      (-1 : ℤ) ^ (S.card / 2) * ∑ U : Finset V, walsh (F_orb A P x y) U * chi U z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : walsh (F_orb A P x y) U = 0
    · simp [hU]
    · rw [chi_add, hchi_ind, hU_inter U hU]; ring
  rw [hinv1, hinv2] at hsum_eq
  linarith

private lemma even_pinv_card2_orb {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {S : Finset V} (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S) (hcard : S.card = 2) :
    mkOrb A P y (fun i => x i + if i ∈ S then 1 else 0) ∧
    (orbSet A P x).card = (orbSet A P y).card := by
  have hsh := even_pinv_F_shift hAsym hdeck hSinv ⟨1, by omega⟩ (by omega) x
  rw [hcard] at hsh
  norm_num at hsh
  have hxF : F_orb A P x y x = (orbSet A P y).card := by
    have hny : x ∉ orbSet A P y := fun h => hne (mkOrb_symm (mem_orbSet.mp h))
    simp [F_orb, self_mem_orbSet, hny]
  rw [hxF] at hsh
  set x' : Vec := fun i => x i + if i ∈ S then 1 else 0
  have hneg : F_orb A P x y x' < 0 := by
    have hpos : (0 : ℤ) < (orbSet A P y).card := Nat.cast_pos.mpr (orbSet_card_pos A P y)
    linarith
  have hx'y : x' ∈ orbSet A P y := by
    by_contra hny
    simp only [F_orb, if_neg hny, sub_zero] at hneg
    split_ifs at hneg <;> linarith [Nat.cast_nonneg (α := ℤ) (orbSet A P y).card]
  have hx'nx : x' ∉ orbSet A P x := by
    intro hxx
    exact hne (mkOrb_trans (mem_orbSet.mp hxx) (mkOrb_symm (mem_orbSet.mp hx'y)))
  simp only [F_orb, if_neg hx'nx, if_pos hx'y, zero_sub] at hsh
  exact ⟨mem_orbSet.mp hx'y, by omega⟩

private lemma even_pinv_card4_orb {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {S : Finset V} (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S) (hcard : S.card = 4) :
    mkOrb A P x (fun i => x i + if i ∈ S then 1 else 0) := by
  have hsh := even_pinv_F_shift hAsym hdeck hSinv ⟨2, by omega⟩ (by omega) x
  rw [hcard] at hsh
  norm_num at hsh
  have hxF : F_orb A P x y x = (orbSet A P y).card := by
    have hny : x ∉ orbSet A P y := fun h => hne (mkOrb_symm (mem_orbSet.mp h))
    simp [F_orb, self_mem_orbSet, hny]
  rw [hxF] at hsh
  set x' : Vec := fun i => x i + if i ∈ S then 1 else 0
  have hpos : 0 < F_orb A P x y x' := by
    have : (0 : ℤ) < (orbSet A P y).card := Nat.cast_pos.mpr (orbSet_card_pos A P y)
    linarith
  have hx'x : x' ∈ orbSet A P x := by
    by_contra hnx
    simp only [F_orb, if_neg hnx, zero_sub] at hpos
    split_ifs at hpos <;> linarith [Nat.cast_nonneg (α := ℤ) (orbSet A P x).card]
  exact mem_orbSet.mp hx'x

-- Corollary: Odd-Odd Separation by a P-invariant 4-set is IMPOSSIBLE!
private lemma odd_odd_separation_false {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {S U W : Finset V}
    (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S) (hScard : S.card = 4)
    (hUinv : ∀ p ∈ P, ∀ i ∈ U, p i ∈ U) (hUsub : U ⊆ S) (hUodd : Odd U.card)
    (hWinv : ∀ p ∈ P, ∀ i ∈ W, p i ∈ W) (hWdisj : Disjoint W S) (hWodd : Odd W.card) :
    False := by
  have hsw := even_pinv_card4_orb hAsym hne hdeck hSinv hScard
  rcases hsw with ⟨p, hp⟩
  let bitZ : ZMod 2 → ℤ := fun a => if a = 0 then 0 else 1
  have hbit_flip : ∀ a : ZMod 2, bitZ (a + 1) = 1 - bitZ a := fun a => by
    fin_cases a <;> rfl
  set x' : Vec := fun i => x i + if i ∈ S then 1 else 0
  have hcnt1 : ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x i j) =
      ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x' (p.val i) (p.val j)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hp i j]
  have hcnt2 : ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x' (p.val i) (p.val j)) =
      ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x' i j) := by
    have hbijU : ∀ f : V → ℤ, ∑ i ∈ U, f (p.val i) = ∑ i ∈ U, f i := fun f =>
      Finset.sum_bij (fun i _ => p.val i)
        (fun i hi => hUinv p.val p.prop i hi)
        (fun _ _ _ _ h => p.val.injective h)
        (fun i hi => ⟨p.val⁻¹ i, hUinv (p⁻¹).val (p⁻¹).prop i hi, perm_apply_inv p.val i⟩)
        (fun _ _ => rfl)
    have hbijW : ∀ f : V → ℤ, ∑ j ∈ W, f (p.val j) = ∑ j ∈ W, f j := fun f =>
      Finset.sum_bij (fun j _ => p.val j)
        (fun j hj => hWinv p.val p.prop j hj)
        (fun _ _ _ _ h => p.val.injective h)
        (fun j hj => ⟨p.val⁻¹ j, hWinv (p⁻¹).val (p⁻¹).prop j hj, perm_apply_inv p.val j⟩)
        (fun _ _ => rfl)
    rw [hbijU (fun i => ∑ j ∈ W, bitZ (mkB A x' i (p.val j)))]
    exact Finset.sum_congr rfl fun i _ => hbijW (fun j => bitZ (mkB A x' i j))
  have hcnt3 : ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x' i j) =
      (U.card : ℤ) * (W.card : ℤ) - ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x i j) := by
    have hfl : ∀ i ∈ U, ∀ j ∈ W, bitZ (mkB A x' i j) = 1 - bitZ (mkB A x i j) := by
      intro i hi j hj
      have hiS : i ∈ S := hUsub hi
      have hjS : j ∉ S := Finset.disjoint_left.mp hWdisj hj
      have : mkB A x' i j = mkB A x i j + 1 := by
        simp only [mkB, x', if_pos hiS, if_neg hjS]; ring
      rw [this, hbit_flip]
    calc ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x' i j)
        = ∑ i ∈ U, ∑ j ∈ W, (1 - bitZ (mkB A x i j)) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hfl i hi j hj
      _ = ∑ i ∈ U, ((W.card : ℤ) - ∑ j ∈ W, bitZ (mkB A x i j)) := by
          simp [Finset.sum_sub_distrib, Finset.sum_const]
      _ = (U.card : ℤ) * (W.card : ℤ) - ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x i j) := by
          simp [Finset.sum_sub_distrib, Finset.sum_const]
  have heq : 2 * (∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x i j)) = (U.card : ℤ) * (W.card : ℤ) := by
    linarith
  rcases hUodd with ⟨a, ha⟩
  rcases hWodd with ⟨b, hb⟩
  have hprod : (U.card : ℤ) * (W.card : ℤ) = 2 * (2 * (a : ℤ) * b + a + b) + 1 := by
    rw [ha, hb]; push_cast; ring
  omega

-- Action of p ∈ Aut(T) on switching vectors Vec!
private def pAct (A : Mat) (p : Equiv.Perm V) (z : Vec) (i : V) : ZMod 2 :=
  z (p i) + A (p i) (p 0) + A i 0

private lemma mkB_pAct {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {p : Equiv.Perm V} (hp : ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (z : Vec) (i j : V) :
    mkB A (pAct A p z) i j = mkB A z (p i) (p j) := by
  have ht := hp i j 0
  simp only [mkT] at ht
  simp only [mkB, pAct]
  have h1 : A i j + A (p i) (p 0) + A i 0 + A (p j) (p 0) + A j 0 = A (p i) (p j) := by
    calc A i j + A (p i) (p 0) + A i 0 + A (p j) (p 0) + A j 0
        = (A i j + A i 0 + A j 0) + (A (p i) (p 0) + A (p j) (p 0)) := by ring
      _ = (A (p i) (p j) + A (p i) (p 0) + A (p j) (p 0)) + (A (p i) (p 0) + A (p j) (p 0)) := by
          rw [← ht]
      _ = A (p i) (p j) + (A (p i) (p 0) + A (p i) (p 0)) + (A (p j) (p 0) + A (p j) (p 0)) := by ring
      _ = A (p i) (p j) := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  have _ := hAsym
  calc A i j + (z (p i) + A (p i) (p 0) + A i 0) + (z (p j) + A (p j) (p 0) + A j 0)
      = (A i j + A (p i) (p 0) + A i 0 + A (p j) (p 0) + A j 0) + z (p i) + z (p j) := by ring
    _ = A (p i) (p j) + z (p i) + z (p j) := by rw [h1]

private lemma pAct_injective (A : Mat) (p : Equiv.Perm V) : Function.Injective (pAct A p) := by
  intro z1 z2 h
  ext i
  have hi := congr_fun h (p⁻¹ i)
  simp only [pAct, perm_apply_inv] at hi
  exact add_right_cancel (add_right_cancel hi)

private lemma pAct_mem_orbSet {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {u z : Vec} (hz : z ∈ orbSet A P u) (p : P) :
    pAct A p.val z ∈ orbSet A P u := by
  rw [mem_orbSet] at hz ⊢
  refine mkOrb_trans hz ?_
  exact mkOrb_symm ⟨p, fun i j => mkB_pAct hAsym ((hP p.val).mp p.prop) z i j⟩

private lemma mkB_eq_iff {A : Mat} {x y : Vec} :
    (∀ i j, mkB A x i j = mkB A y i j) ↔ x = y ∨ x = fun i => y i + 1 := by
  constructor
  · intro h
    have hdiff : ∀ j : V, x j + y j = x 0 + y 0 := fun j => by
      have hj := h 0 j; simp only [mkB] at hj
      have h0 : (A 0 j + x 0 + x j) + (A 0 j + y 0 + y j) = 0 := by rw [hj, zmod2_add_self]
      have hsum : (x j + y j) + (x 0 + y 0) = 0 := by
        calc (x j + y j) + (x 0 + y 0)
            = (A 0 j + A 0 j) + ((x j + y j) + (x 0 + y 0)) := by rw [zmod2_add_self, zero_add]
          _ = (A 0 j + x 0 + x j) + (A 0 j + y 0 + y j) := by ring
          _ = 0 := h0
      calc x j + y j = ((x j + y j) + (x 0 + y 0)) + (x 0 + y 0) := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = x 0 + y 0 := by rw [hsum, zero_add]
    rcases zmod2_eq_zero_or_one (x 0 + y 0) with h0 | h1
    · left; ext j
      have hxj := hdiff j; rw [h0] at hxj
      calc x j = (x j + y j) + y j := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = y j := by rw [hxj, zero_add]
    · right; ext j
      have hxj := hdiff j; rw [h1] at hxj
      calc x j = (x j + y j) + y j := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = y j + 1 := by rw [hxj, add_comm]
  · rintro (rfl | rfl) i j
    · rfl
    · simp only [mkB]
      calc A i j + (y i + 1) + (y j + 1) = A i j + y i + y j + (1 + 1) := by ring
        _ = A i j + y i + y j := by rw [zmod2_one_add_one, add_zero]

private lemma orbSet_card_le_two_mul_card_P {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (x : Vec) :
    (orbSet A P x).card ≤ 2 * Nat.card P := by
  let f : P × ZMod 2 → Vec := fun ⟨p, c⟩ i => pAct A p.val x i + c
  have hsub : orbSet A P x ⊆ Finset.univ.image f := by
    intro z hz
    rcases mkOrb_symm (mem_orbSet.mp hz) with ⟨p, hp⟩
    have hBeq : ∀ i j, mkB A z i j = mkB A (pAct A p.val x) i j := fun i j => by
      rw [hp i j, mkB_pAct hAsym ((hP p.val).mp p.prop) x i j]
    rcases mkB_eq_iff.mp hBeq with rfl | rfl
    · exact Finset.mem_image.mpr ⟨(p, 0), Finset.mem_univ _, by ext i; simp [f]⟩
    · exact Finset.mem_image.mpr ⟨(p, 1), Finset.mem_univ _, by ext i; simp [f]⟩
  calc (orbSet A P x).card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (P × ZMod 2)).card := Finset.card_image_le
    _ = Fintype.card P * Fintype.card (ZMod 2) := by rw [Finset.card_univ, Fintype.card_prod]
    _ = 2 * Nat.card P := by rw [ZMod.card, Nat.card_eq_fintype_card]; ring

-- Weight-2 Walsh averaging!
private lemma weight2_avg_eq {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {i j : V} (hij : i ≠ j) :
    ∑ p : P, sgnBit (mkB A x (p.val i) (p.val j)) =
    ∑ p : P, sgnBit (mkB A y (p.val i) (p.val j)) := by
  have hU : ({i, j} : Finset V).card = 2 := Finset.card_pair hij
  have hw := walsh_eq_zero_of_M1 (sum_flip_F_eq_zero hdeck) {i, j} (by omega)
  have hchi2 : ∀ z : Vec, chi {i, j} z = sgnBit (A i j) * sgnBit (mkB A z i j) := fun z => by
    rw [chi, Finset.prod_pair hij]
    simp only [mkB, sgnBit_add]
    have := sgnBit_mul_self (A i j)
    calc sgnBit (z i) * sgnBit (z j)
        = (sgnBit (A i j) * sgnBit (A i j)) * (sgnBit (z i) * sgnBit (z j)) := by rw [this, one_mul]
      _ = sgnBit (A i j) * (sgnBit (A i j) * sgnBit (z i) * sgnBit (z j)) := by ring
  have horb_avg : ∀ u : Vec,
      (Nat.card P : ℤ) * (∑ z ∈ orbSet A P u, sgnBit (mkB A z i j)) =
      ((orbSet A P u).card : ℤ) * (∑ p : P, sgnBit (mkB A u (p.val i) (p.val j))) := by
    intro u
    have h1 : ∀ z ∈ orbSet A P u,
        ∑ p : P, sgnBit (mkB A z (p.val i) (p.val j)) =
        ∑ p : P, sgnBit (mkB A u (p.val i) (p.val j)) := by
      intro z hz
      rcases mkOrb_symm (mem_orbSet.mp hz) with ⟨q, hq⟩
      refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ (fun p => ?_)
      have := hq (p.val i) (p.val j)
      simpa [Subgroup.coe_mul, Equiv.Perm.coe_mul] using congr_arg sgnBit this
    have h2 : ∀ p : P,
        ∑ z ∈ orbSet A P u, sgnBit (mkB A z (p.val i) (p.val j)) =
        ∑ z ∈ orbSet A P u, sgnBit (mkB A z i j) := by
      intro p
      have hpT := (hP p.val).mp p.prop
      refine Finset.sum_bij (fun z _ => pAct A p.val z)
        (fun z hz => pAct_mem_orbSet hAsym hP hz p)
        (fun _ _ _ _ h => pAct_injective A p.val h)
        (fun z hz => ?_)
        (fun z _ => by rw [mkB_pAct hAsym hpT z i j])
      let w := pAct A (p⁻¹).val z
      have hwmem : w ∈ orbSet A P u := pAct_mem_orbSet hAsym hP hz p⁻¹
      have hBeq : ∀ a b, mkB A (pAct A p.val w) a b = mkB A z a b := fun a b => by
        rw [mkB_pAct hAsym hpT w a b, mkB_pAct hAsym ((hP (p⁻¹).val).mp (p⁻¹).prop) z (p.val a) (p.val b)]
        have h1 : (p⁻¹).val (p.val a) = a := perm_inv_apply p.val a
        have h2 : (p⁻¹).val (p.val b) = b := perm_inv_apply p.val b
        rw [h1, h2]
      rcases mkB_eq_iff.mp hBeq with heq | heq
      · exact ⟨w, hwmem, heq⟩
      · refine ⟨fun k => w k + 1, mem_orbSet.mpr (mkOrb_trans (mem_orbSet.mp hwmem) (mkOrb_add_one A P w)), ?_⟩
        ext k
        have hk := congr_fun heq k
        simp only [pAct] at hk ⊢
        calc w (p.val k) + 1 + A (p.val k) (p.val 0) + A k 0
            = (w (p.val k) + A (p.val k) (p.val 0) + A k 0) + 1 := by ring
          _ = (z k + 1) + 1 := by rw [hk]
          _ = z k := by rw [add_assoc, zmod2_one_add_one, add_zero]
    have hdbl : ∑ z ∈ orbSet A P u, ∑ p : P, sgnBit (mkB A z (p.val i) (p.val j)) =
        ∑ p : P, ∑ z ∈ orbSet A P u, sgnBit (mkB A z (p.val i) (p.val j)) := Finset.sum_comm
    have hlhs : ∑ z ∈ orbSet A P u, ∑ p : P, sgnBit (mkB A z (p.val i) (p.val j)) =
        ((orbSet A P u).card : ℤ) * ∑ p : P, sgnBit (mkB A u (p.val i) (p.val j)) := by
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hrhs : ∑ p : P, ∑ z ∈ orbSet A P u, sgnBit (mkB A z (p.val i) (p.val j)) =
        (Nat.card P : ℤ) * ∑ z ∈ orbSet A P u, sgnBit (mkB A z i j) := by
      rw [Finset.sum_congr rfl (fun p _ => h2 p), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    linarith
  have hw2 : ((orbSet A P y).card : ℤ) * (∑ z ∈ orbSet A P x, sgnBit (mkB A z i j)) -
      ((orbSet A P x).card : ℤ) * (∑ z ∈ orbSet A P y, sgnBit (mkB A z i j)) = 0 := by
    have hwal : walsh (F_orb A P x y) {i, j} =
        sgnBit (A i j) * (((orbSet A P y).card : ℤ) * (∑ z ∈ orbSet A P x, sgnBit (mkB A z i j)) -
          ((orbSet A P x).card : ℤ) * (∑ z ∈ orbSet A P y, sgnBit (mkB A z i j))) := by
      rw [walsh, sum_F_orb_mul]
      simp_rw [hchi2, ← Finset.mul_sum]
      ring
    rw [hwal] at hw
    have hsgn : sgnBit (A i j) ≠ 0 := by
      rcases zmod2_eq_zero_or_one (A i j) with h | h <;> simp [h, sgnBit]
    exact (mul_eq_zero.mp hw).resolve_left hsgn
  have hmul : ((orbSet A P x).card : ℤ) * (orbSet A P y).card *
      ((∑ p : P, sgnBit (mkB A x (p.val i) (p.val j))) -
       (∑ p : P, sgnBit (mkB A y (p.val i) (p.val j)))) = 0 := by
    have hx := horb_avg x
    have hy := horb_avg y
    have h1 : (Nat.card P : ℤ) * (((orbSet A P y).card : ℤ) * (∑ z ∈ orbSet A P x, sgnBit (mkB A z i j)) -
        ((orbSet A P x).card : ℤ) * (∑ z ∈ orbSet A P y, sgnBit (mkB A z i j))) = 0 := by
      rw [hw2, mul_zero]
    calc ((orbSet A P x).card : ℤ) * (orbSet A P y).card *
          ((∑ p : P, sgnBit (mkB A x (p.val i) (p.val j))) -
           (∑ p : P, sgnBit (mkB A y (p.val i) (p.val j))))
        = (orbSet A P y).card * ((orbSet A P x).card * ∑ p : P, sgnBit (mkB A x (p.val i) (p.val j))) -
          (orbSet A P x).card * ((orbSet A P y).card * ∑ p : P, sgnBit (mkB A y (p.val i) (p.val j))) := by ring
      _ = (orbSet A P y).card * ((Nat.card P : ℤ) * ∑ z ∈ orbSet A P x, sgnBit (mkB A z i j)) -
          (orbSet A P x).card * ((Nat.card P : ℤ) * ∑ z ∈ orbSet A P y, sgnBit (mkB A z i j)) := by
            rw [← hx, ← hy]
      _ = (Nat.card P : ℤ) * (((orbSet A P y).card : ℤ) * (∑ z ∈ orbSet A P x, sgnBit (mkB A z i j)) -
          ((orbSet A P x).card : ℤ) * (∑ z ∈ orbSet A P y, sgnBit (mkB A z i j))) := by ring
      _ = 0 := h1
  have hpos : (0 : ℤ) < ((orbSet A P x).card : ℤ) * (orbSet A P y).card :=
    mul_pos (Nat.cast_pos.mpr (orbSet_card_pos A P x)) (Nat.cast_pos.mpr (orbSet_card_pos A P y))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos))

-- Corollary: Two fixed points + ANY odd P-invariant set disjoint from them is IMPOSSIBLE!
private lemma sum_sgnBit_parity (g : V → ZMod 2) (W : Finset V) :
    Even (∑ w ∈ W, sgnBit (g w) - (W.card : ℤ)) := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    rcases ih with ⟨m, hm⟩
    have hae : ∃ t : ℤ, sgnBit (g a) - 1 = 2 * t := by
      rcases zmod2_eq_zero_or_one (g a) with h | h <;>
        [exact ⟨0, by simp [h, sgnBit]⟩; exact ⟨-1, by simp [h, sgnBit]⟩]
    rcases hae with ⟨t, ht⟩
    exact ⟨m + t, by linarith⟩

private lemma two_fix_odd_orb_false {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {x y : Vec} (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {f1 f2 : V} (hfne : f1 ≠ f2)
    (hf1 : ∀ p ∈ P, p f1 = f1) (hf2 : ∀ p ∈ P, p f2 = f2)
    {W : Finset V} (hWinv : ∀ p ∈ P, ∀ i ∈ W, p i ∈ W)
    (hf1W : f1 ∉ W) (hf2W : f2 ∉ W) (hWodd : Odd W.card) :
    False := by
  let S : Finset V := {f1, f2}
  have hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S := fun p hp i hi => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl
    · exact Or.inl (hf1 p hp)
    · exact Or.inr (hf2 p hp)
  have hyS := (even_pinv_card2_orb hAsym hne hdeck hSinv (Finset.card_pair hfne)).1
  set x' : Vec := fun i => x i + if i ∈ S then 1 else 0
  have hsum_eq : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x (p.val f1) (p.val w)) =
                 ∑ w ∈ W, ∑ p : P, sgnBit (mkB A y (p.val f1) (p.val w)) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    exact weight2_avg_eq hAsym hP hdeck (fun h => hf1W (h ▸ hw))
  rcases hyS with ⟨q, hq⟩
  have hsum_y : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A y (p.val f1) (p.val w)) =
                ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x' (p.val f1) (p.val w)) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ (fun p => ?_)
    have := hq (p.val f1) (p.val w)
    simpa [Subgroup.coe_mul, Equiv.Perm.coe_mul] using congr_arg sgnBit this
  have hsum_neg : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x' (p.val f1) (p.val w)) =
                  -(∑ w ∈ W, ∑ p : P, sgnBit (mkB A x (p.val f1) (p.val w))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hpf1 : p.val f1 = f1 := hf1 p.val p.prop
    have hpw : p.val w ∈ W := hWinv p.val p.prop w hw
    have hpws : p.val w ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hf1W (h ▸ hpw), fun h => hf2W (h ▸ hpw)⟩
    have hf1s : f1 ∈ S := Finset.mem_insert_self f1 {f2}
    have hB : mkB A x' (p.val f1) (p.val w) = mkB A x (p.val f1) (p.val w) + 1 := by
      simp only [mkB, x', hpf1, if_pos hf1s, if_neg hpws]; ring
    rw [hB, sgnBit_add, sgnBit_one]; ring
  have hzero : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x (p.val f1) (p.val w)) = 0 := by linarith
  have hinner : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x (p.val f1) (p.val w)) =
      (Nat.card P : ℤ) * ∑ w ∈ W, sgnBit (mkB A x f1 w) := by
    rw [Finset.sum_comm]
    calc ∑ p : P, ∑ w ∈ W, sgnBit (mkB A x (p.val f1) (p.val w))
        = ∑ _p : P, ∑ w ∈ W, sgnBit (mkB A x f1 w) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hf1 p.val p.prop]
          exact Finset.sum_bij (fun w _ => p.val w)
            (fun w hw => hWinv p.val p.prop w hw)
            (fun _ _ _ _ h => p.val.injective h)
            (fun w hw => ⟨p.val⁻¹ w, hWinv (p⁻¹).val (p⁻¹).prop w hw, perm_apply_inv p.val w⟩)
            (fun _ _ => rfl)
      _ = (Nat.card P : ℤ) * ∑ w ∈ W, sgnBit (mkB A x f1 w) := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  rw [hinner] at hzero
  have hPpos : (0 : ℤ) < Nat.card P := Nat.cast_pos.mpr Nat.card_pos
  have hWzero : ∑ w ∈ W, sgnBit (mkB A x f1 w) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hPpos)
  have hparity := sum_sgnBit_parity (fun w => mkB A x f1 w) W
  rw [hWzero, zero_sub] at hparity
  rcases hparity with ⟨m, hm⟩
  rcases hWodd with ⟨k, hk⟩
  omega

-- Central Transposition Lemma!
private lemma central_swap_fixes_B {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {x y : Vec} (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {a b : V} (hab : a ≠ b) (hsw : Equiv.swap a b ∈ P)
    (hinv : ∀ p ∈ P, ∀ i ∈ ({a, b} : Finset V), p i ∈ ({a, b} : Finset V)) :
    ∀ i j, mkB A x (Equiv.swap a b i) (Equiv.swap a b j) = mkB A x i j := by
  have hyS := (even_pinv_card2_orb hAsym hne hdeck hinv (Finset.card_pair hab)).1
  let sw := Equiv.swap a b
  have hswT : ∀ i j k, mkT A (sw i) (sw j) (sw k) = mkT A i j k := (hP sw).mp hsw
  let z : Vec := pAct A sw x
  have hz_orb : mkOrb A P x z :=
    mkOrb_symm ⟨⟨sw, hsw⟩, fun i j => mkB_pAct hAsym hswT x i j⟩
  have hex_w : ∃ w0 : V, w0 ≠ a ∧ w0 ≠ b := by
    have hlt : ({a, b} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w0, _, hw0⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw0
    exact ⟨w0, hw0⟩
  rcases hex_w with ⟨w0, hw0a, hw0b⟩
  let c : ZMod 2 := z w0 + x w0
  let z' : Vec := fun i => z i + c
  have hz'_orb : mkOrb A P x z' := by
    rcases zmod2_eq_zero_or_one c with hc | hc
    · have : z' = z := by ext i; simp [z', hc]
      rw [this]; exact hz_orb
    · have : z' = fun i => z i + 1 := by ext i; simp [z', hc]
      rw [this]; exact mkOrb_trans hz_orb (mkOrb_add_one A P z)
  have hz'_out : ∀ w : V, w ≠ a → w ≠ b → z' w = x w := by
    intro w hwa hwb
    have hB := mkB_pAct hAsym hswT x w0 w
    have hsw_w0 : sw w0 = w0 := Equiv.swap_apply_of_ne_of_ne hw0a hw0b
    have hsw_w : sw w = w := Equiv.swap_apply_of_ne_of_ne hwa hwb
    rw [hsw_w0, hsw_w] at hB
    simp only [mkB] at hB
    have h0 : (A w0 w + z w0 + z w) + (A w0 w + x w0 + x w) = 0 := by rw [hB, zmod2_add_self]
    have hsum : (z w + x w) + c = 0 := by
      calc (z w + x w) + c = (A w0 w + A w0 w) + ((z w + x w) + (z w0 + x w0)) := by
            simp only [c]; rw [zmod2_add_self, zero_add]
        _ = (A w0 w + z w0 + z w) + (A w0 w + x w0 + x w) := by ring
        _ = 0 := h0
    simp only [z']
    calc z w + c = ((z w + x w) + c) + x w := by
          have : (z w + x w + c) + x w = (z w + c) + (x w + x w) := by ring
          rw [this, zmod2_add_self, add_zero]
      _ = x w := by rw [hsum, zero_add]
  have hsum_ab := sum_pinv_const_on_orb hAsym hinv ⟨1, by rw [Finset.card_pair hab]⟩ hz'_orb
  rw [Finset.sum_pair hab, Finset.sum_pair hab] at hsum_ab
  rcases zmod2_eq_zero_or_one (z' a + x a) with ha0 | ha1
  · have hza : z' a = x a := by
      calc z' a = (z' a + x a) + x a := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = x a := by rw [ha0, zero_add]
    have hzb : z' b = x b := by
      rw [hza] at hsum_ab; exact add_left_cancel hsum_ab
    have hz'eq : z' = x := by
      ext i
      by_cases hia : i = a
      · rw [hia, hza]
      · by_cases hib : i = b
        · rw [hib, hzb]
        · exact hz'_out i hia hib
    intro i j
    rw [← mkB_pAct hAsym hswT x i j]
    change mkB A z i j = mkB A x i j
    have : mkB A z i j = mkB A z' i j := by
      simp only [mkB, z']
      calc A i j + z i + z j = A i j + z i + z j + (c + c) := by rw [zmod2_add_self, add_zero]
        _ = A i j + (z i + c) + (z j + c) := by ring
    rw [this, hz'eq]
  · have hza : z' a = x a + 1 := by
      calc z' a = (z' a + x a) + x a := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = x a + 1 := by rw [ha1, add_comm]
    have hzb : z' b = x b + 1 := by
      calc z' b = (z' a + z' b) + z' a := by rw [add_comm (z' a) (z' b), add_assoc, zmod2_add_self, add_zero]
        _ = (x a + x b) + (x a + 1) := by rw [hsum_ab, hza]
        _ = (x a + x a) + (x b + 1) := by ring
        _ = x b + 1 := by rw [zmod2_add_self, zero_add]
    have hz'eq : z' = fun i => x i + if i ∈ ({a, b} : Finset V) then 1 else 0 := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [hza]
      · by_cases hib : i = b
        · subst hib; simp [hzb]
        · simp [hia, hib, hz'_out i hia hib]
    rw [hz'eq] at hz'_orb
    exact absurd (mkOrb_trans hz'_orb (mkOrb_symm hyS)) hne

-- Helper for Case B: 2-1 Walsh annihilation on a Sym({a,b,c})-invariant weight-6 function!
private lemma caseB_two_one_walsh {Ft : Vec → ℤ} {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hFt_walsh : ∀ U : Finset V, U.card ≠ 6 → walsh Ft U = 0)
    (hwalsh_swap : ∀ u ∈ ({a, b, c} : Finset V), ∀ v ∈ ({a, b, c} : Finset V),
      ∀ U : Finset V, walsh Ft (U.image (Equiv.swap u v)) = walsh Ft U)
    (hs3_m1 : ∀ z : Vec, Ft z ≠ 0 →
      sgnBit (z a) * sgnBit (z b) + sgnBit (z a) * sgnBit (z c) + sgnBit (z b) * sgnBit (z c) = -1)
    (U : Finset V) : walsh Ft U = 0 := by
  by_cases hU6 : U.card ≠ 6
  · exact hFt_walsh U hU6
  push Not at hU6
  have haS : a ∈ ({a, b, c} : Finset V) := by simp
  have hbS : b ∈ ({a, b, c} : Finset V) := by simp
  have hcS : c ∈ ({a, b, c} : Finset V) := by simp
  let W := U \ {a, b, c}
  have haW : a ∉ W := by simp [W]
  have hbW : b ∉ W := by simp [W]
  have hcW : c ∉ W := by simp [W]
  have hsw_W : ∀ u ∈ ({a, b, c} : Finset V), ∀ v ∈ ({a, b, c} : Finset V),
      W.image (Equiv.swap u v) = W := by
    intro u hu v hv
    ext t
    simp only [Finset.mem_image]
    have hfix : ∀ w ∈ W, Equiv.swap u v w = w := fun w hw => by
      have hwS : w ∉ ({a, b, c} : Finset V) := (Finset.mem_sdiff.mp hw).2
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hwS (h ▸ hu)) (fun h => hwS (h ▸ hv))
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [hfix w hw]; exact hw
    · intro ht; exact ⟨t, ht, hfix t ht⟩
  have hchi_ins : ∀ (t : V) (T : Finset V), t ∉ T → ∀ z : Vec,
      chi (insert t T) z = sgnBit (z t) * chi T z := fun t T ht z => by
    simp only [chi, Finset.prod_insert ht]
  have hab_eq_ac : walsh Ft (insert a (insert b W)) = walsh Ft (insert a (insert c W)) := by
    rw [← hwalsh_swap b hbS c hcS (insert a (insert b W))]
    congr 1
    rw [Finset.image_insert, Finset.image_insert, hsw_W b hbS c hcS,
      Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
  have hab_eq_bc : walsh Ft (insert a (insert b W)) = walsh Ft (insert b (insert c W)) := by
    rw [← hwalsh_swap a haS c hcS (insert a (insert b W))]
    congr 1
    rw [Finset.image_insert, Finset.image_insert, hsw_W a haS c hcS,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Finset.insert_comm]
  have ha_eq_b : walsh Ft (insert a W) = walsh Ft (insert b W) := by
    rw [← hwalsh_swap a haS b hbS (insert a W)]
    congr 1; rw [Finset.image_insert, hsw_W a haS b hbS, Equiv.swap_apply_left]
  have ha_eq_c : walsh Ft (insert a W) = walsh Ft (insert c W) := by
    rw [← hwalsh_swap a haS c hcS (insert a W)]
    congr 1; rw [Finset.image_insert, hsw_W a haS c hcS, Equiv.swap_apply_left]
  have ha_bW : a ∉ insert b W := by simp [haW, hab]
  have ha_cW : a ∉ insert c W := by simp [haW, hac]
  have hb_cW : b ∉ insert c W := by simp [hbW, hbc]
  have ha_bcW : a ∉ insert b (insert c W) := by simp [haW, hab, hac]
  have hid1 : 3 * walsh Ft (insert a (insert b W)) = -walsh Ft W := by
    have hsum : walsh Ft (insert a (insert b W)) + walsh Ft (insert a (insert c W)) +
        walsh Ft (insert b (insert c W)) = -walsh Ft W := by
      simp only [walsh, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : Ft z = 0
      · simp [hz]
      · have hs := hs3_m1 z hz
        rw [hchi_ins a _ ha_bW, hchi_ins b _ hbW, hchi_ins a _ ha_cW, hchi_ins c _ hcW,
          hchi_ins b _ hb_cW, hchi_ins c _ hcW]
        linear_combination (Ft z * chi W z) * hs
    linarith
  have hid2 : 3 * walsh Ft (insert a W) = -walsh Ft (insert a (insert b (insert c W))) := by
    have hsum : walsh Ft (insert a W) + walsh Ft (insert b W) + walsh Ft (insert c W) =
        -walsh Ft (insert a (insert b (insert c W))) := by
      simp only [walsh, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : Ft z = 0
      · simp [hz]
      · have hs := hs3_m1 z hz
        rw [hchi_ins a _ haW, hchi_ins b _ hbW, hchi_ins c _ hcW,
          hchi_ins a _ ha_bcW, hchi_ins b _ hb_cW, hchi_ins c _ hcW]
        have hsa := sgnBit_mul_self (z a)
        have hsb := sgnBit_mul_self (z b)
        have hsc := sgnBit_mul_self (z c)
        have hrel : sgnBit (z a) + sgnBit (z b) + sgnBit (z c) =
            -(sgnBit (z a) * sgnBit (z b) * sgnBit (z c)) := by
          have hmul := congr_arg (fun t => sgnBit (z a) * sgnBit (z b) * sgnBit (z c) * t) hs
          have hsimp : sgnBit (z a) * sgnBit (z b) * sgnBit (z c) *
              (sgnBit (z a) * sgnBit (z b) + sgnBit (z a) * sgnBit (z c) + sgnBit (z b) * sgnBit (z c)) =
              sgnBit (z c) + sgnBit (z b) + sgnBit (z a) := by
            calc sgnBit (z a) * sgnBit (z b) * sgnBit (z c) *
                  (sgnBit (z a) * sgnBit (z b) + sgnBit (z a) * sgnBit (z c) + sgnBit (z b) * sgnBit (z c))
                = (sgnBit (z a) * sgnBit (z a)) * (sgnBit (z b) * sgnBit (z b)) * sgnBit (z c) +
                  (sgnBit (z a) * sgnBit (z a)) * (sgnBit (z c) * sgnBit (z c)) * sgnBit (z b) +
                  (sgnBit (z b) * sgnBit (z b)) * (sgnBit (z c) * sgnBit (z c)) * sgnBit (z a) := by ring
              _ = sgnBit (z c) + sgnBit (z b) + sgnBit (z a) := by rw [hsa, hsb, hsc]; ring
          linarith
        linear_combination (Ft z * chi W z) * hrel
    linarith
  have hcard_abW : (insert a (insert b W)).card = W.card + 2 := by
    rw [Finset.card_insert_of_notMem ha_bW, Finset.card_insert_of_notMem hbW]
  have hcard_acW : (insert a (insert c W)).card = W.card + 2 := by
    rw [Finset.card_insert_of_notMem ha_cW, Finset.card_insert_of_notMem hcW]
  have hcard_bcW : (insert b (insert c W)).card = W.card + 2 := by
    rw [Finset.card_insert_of_notMem hb_cW, Finset.card_insert_of_notMem hcW]
  have hcard_aW : (insert a W).card = W.card + 1 := Finset.card_insert_of_notMem haW
  have hcard_bW : (insert b W).card = W.card + 1 := Finset.card_insert_of_notMem hbW
  have hcard_cW : (insert c W).card = W.card + 1 := Finset.card_insert_of_notMem hcW
  have hcard_abcW : (insert a (insert b (insert c W))).card = W.card + 3 := by
    rw [Finset.card_insert_of_notMem ha_bcW, Finset.card_insert_of_notMem hb_cW, Finset.card_insert_of_notMem hcW]
  have hU_recon : ∀ t : V, t ∈ U ↔ (t = a ∧ a ∈ U) ∨ (t = b ∧ b ∈ U) ∨ (t = c ∧ c ∈ U) ∨ t ∈ W := by
    intro t; simp only [W, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_cases hta : t = a; · exact Or.inl ⟨hta, hta ▸ ht⟩
      by_cases htb : t = b; · exact Or.inr (Or.inl ⟨htb, htb ▸ ht⟩)
      by_cases htc : t = c; · exact Or.inr (Or.inr (Or.inl ⟨htc, htc ▸ ht⟩))
      exact Or.inr (Or.inr (Or.inr ⟨ht, by simp [hta, htb, htc]⟩))
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h, _⟩) <;> exact h
  by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U <;> by_cases hcU : c ∈ U
  · have hUe : U = insert a (insert b (insert c W)) := by
      ext t; rw [hU_recon]; simp only [Finset.mem_insert, haU, hbU, hcU, and_true, and_false, false_or]
    rw [hUe] at hU6 ⊢; have h0 := hFt_walsh (insert a W) (by omega); linarith
  · have hUe : U = insert a (insert b W) := by
      ext t; rw [hU_recon]; simp only [Finset.mem_insert, haU, hbU, hcU, and_true, and_false, false_or]
    rw [hUe] at hU6 ⊢; have h0 := hFt_walsh W (by omega); linarith
  · have hUe : U = insert a (insert c W) := by
      ext t; rw [hU_recon]; simp only [Finset.mem_insert, haU, hbU, hcU, and_true, and_false, false_or]
    rw [hUe] at hU6 ⊢; have h0 := hFt_walsh W (by omega); linarith
  · have hUe : U = insert a W := by
      ext t; rw [hU_recon]; simp only [Finset.mem_insert, haU, hbU, hcU, and_true, and_false, false_or]
    rw [hUe] at hU6 ⊢; have h0 := hFt_walsh (insert a (insert b (insert c W))) (by omega); linarith
  · have hUe : U = insert b (insert c W) := by
      ext t; rw [hU_recon]; simp only [Finset.mem_insert, haU, hbU, hcU, and_true, and_false, false_or]
    rw [hUe] at hU6 ⊢; have h0 := hFt_walsh W (by omega); linarith
  · have hUe : U = insert b W := by
      ext t; rw [hU_recon]; simp only [Finset.mem_insert, haU, hbU, hcU, and_true, and_false, false_or]
    rw [hUe] at hU6 ⊢; have h0 := hFt_walsh (insert a (insert b (insert c W))) (by omega); linarith
  · have hUe : U = insert c W := by
      ext t; rw [hU_recon]; simp only [Finset.mem_insert, haU, hbU, hcU, and_true, and_false, false_or]
    rw [hUe] at hU6 ⊢; have h0 := hFt_walsh (insert a (insert b (insert c W))) (by omega); linarith
  · have hUe : U = W := by
      ext t; rw [hU_recon]; simp only [Finset.mem_insert, haU, hbU, hcU, and_true, and_false, false_or]
    rw [hUe] at hU6 ⊢; have h0 := hFt_walsh (insert a (insert b W)) (by omega); linarith

-- 100% OF CASE B: ANY P-invariant 3-twin block S is IMPOSSIBLE!
private lemma caseB_false {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {x y : Vec} (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {S : Finset V} (hScard : S.card = 3)
    (hSsw : ∀ i ∈ S, ∀ j ∈ S, Equiv.swap i j ∈ P)
    (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S) :
    False := by
  rcases Finset.card_eq_three.mp hScard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have haS : a ∈ ({a, b, c} : Finset V) := by simp
  have hbS : b ∈ ({a, b, c} : Finset V) := by simp
  have hcS : c ∈ ({a, b, c} : Finset V) := by simp
  have hex_w : ∃ w0 : V, w0 ∉ ({a, b, c} : Finset V) := by
    have hlt : ({a, b, c} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [hScard, Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w0, _, hw0⟩
    exact ⟨w0, hw0⟩
  rcases hex_w with ⟨w0, hw0⟩
  let At : Mat := fun i j => mkT A i j w0
  let sh : Vec → Vec := fun z i => z i + A i w0
  have hsh_inv : ∀ z, sh (sh z) = z := fun z => by
    ext i; simp only [sh, add_assoc, zmod2_add_self, add_zero]
  have hAt_B : ∀ z i j, mkB At (sh z) i j = mkB A z i j := fun z i j => by
    simp only [mkB, At, mkT, sh]
    calc A i j + A i w0 + A j w0 + (z i + A i w0) + (z j + A j w0)
        = A i j + z i + z j + (A i w0 + A i w0) + (A j w0 + A j w0) := by ring
      _ = A i j + z i + z j := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  have hsw_At : ∀ u ∈ ({a, b, c} : Finset V), ∀ v ∈ ({a, b, c} : Finset V),
      ∀ i j, At (Equiv.swap u v i) (Equiv.swap u v j) = At i j := by
    intro u hu v hv i j
    have hT := (hP (Equiv.swap u v)).mp (hSsw u hu v hv) i j w0
    have hw0_fix : Equiv.swap u v w0 = w0 := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; exact hw0 (h ▸ hu)
      · intro h; exact hw0 (h ▸ hv)
    simpa [At, hw0_fix] using hT
  have hAt_ab_ac : At a b = At a c := by
    have := hsw_At b hbS c hcS a b
    rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left] at this
    exact this.symm
  have hAt_ac_bc : At a c = At b c := by
    have := hsw_At a haS b hbS a c
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] at this
    exact this.symm
  let α : ZMod 2 := At a b
  let Ft : Vec → ℤ := fun z => F_orb A P x y (sh z)
  have hFt_M1 : ∀ z, ∑ v : V, Ft (mkFlip z v) = 0 := fun z => by
    have hfl : ∀ v : V, sh (mkFlip z v) = mkFlip (sh z) v := fun v => by
      ext i; simp only [sh, mkFlip]; ring
    simp_rw [Ft, hfl]
    exact sum_flip_F_eq_zero hdeck (sh z)
  have hFt_walsh : ∀ U : Finset V, U.card ≠ 6 → walsh Ft U = 0 :=
    walsh_eq_zero_of_M1 hFt_M1
  have hFt_swap : ∀ u ∈ ({a, b, c} : Finset V), ∀ v ∈ ({a, b, c} : Finset V),
      ∀ z : Vec, Ft (fun i => z (Equiv.swap u v i)) = Ft z := by
    intro u hu v hv z
    have horb_sw : ∀ w : Vec, mkOrb A P w (sh (fun i => z (Equiv.swap u v i))) ↔ mkOrb A P w (sh z) := by
      intro w
      have hself : mkOrb A P (sh z) (sh (fun i => z (Equiv.swap u v i))) := by
        refine ⟨⟨Equiv.swap u v, hSsw u hu v hv⟩, fun i j => ?_⟩
        rw [← hAt_B, ← hAt_B, hsh_inv, hsh_inv]
        simp only [mkB]
        rw [hsw_At u hu v hv i j, Equiv.swap_apply_self, Equiv.swap_apply_self]
      exact ⟨fun h => mkOrb_trans h (mkOrb_symm hself), fun h => mkOrb_trans h hself⟩
    simp only [Ft, F_orb, mem_orbSet, horb_sw]
  let s3 : Vec → ℤ := fun z => sgnBit (z a + z b) + sgnBit (z a + z c) + sgnBit (z b + z c)
  have hs3_eq_edge : ∀ z : Vec, sgnBit α * s3 z =
      sgnBit (mkB A (sh z) a b) + sgnBit (mkB A (sh z) a c) + sgnBit (mkB A (sh z) b c) := fun z => by
    have hb1 : mkB A (sh z) a b = α + (z a + z b) := by
      rw [← hAt_B, hsh_inv]; simp only [mkB, α]; ring
    have hb2 : mkB A (sh z) a c = α + (z a + z c) := by
      rw [← hAt_B, hsh_inv]; simp only [mkB, ← hAt_ab_ac, α]; ring
    have hb3 : mkB A (sh z) b c = α + (z b + z c) := by
      rw [← hAt_B, hsh_inv]; simp only [mkB, ← hAt_ac_bc, ← hAt_ab_ac, α]; ring
    rw [hb1, hb2, hb3, sgnBit_add α (z a + z b), sgnBit_add α (z a + z c), sgnBit_add α (z b + z c)]
    simp only [s3]; ring
  have hs3_const : ∀ u w : Vec, mkOrb A P (sh u) (sh w) → s3 w = s3 u := by
    intro u w huw
    rcases huw with ⟨p, hp⟩
    have hpS : ∀ t ∈ ({a, b, c} : Finset V), p.val t ∈ ({a, b, c} : Finset V) := hSinv p.val p.prop
    have hsum_eq : sgnBit (mkB A (sh u) a b) + sgnBit (mkB A (sh u) a c) + sgnBit (mkB A (sh u) b c) =
        sgnBit (mkB A (sh w) a b) + sgnBit (mkB A (sh w) a c) + sgnBit (mkB A (sh w) b c) := by
      have hsym_w : ∀ i j, mkB A (sh w) i j = mkB A (sh w) j i := fun i j => by
        simp only [mkB, hAsym i j]; ring
      rw [hp a b, hp a c, hp b c]
      have hpa := hpS a haS; have hpb := hpS b hbS; have hpc := hpS c hcS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpa hpb hpc
      have hne_ab : p.val a ≠ p.val b := fun h => hab (p.val.injective h)
      have hne_ac : p.val a ≠ p.val c := fun h => hac (p.val.injective h)
      have hne_bc : p.val b ≠ p.val c := fun h => hbc (p.val.injective h)
      rcases hpa with h1 | h1 | h1 <;> rcases hpb with h2 | h2 | h2 <;> rcases hpc with h3 | h3 | h3 <;>
        simp_all only [ne_eq, not_true_eq_false]
      all_goals (try rw [hsym_w b a]); (try rw [hsym_w c a]); (try rw [hsym_w c b]); ring
    rw [← hs3_eq_edge u, ← hs3_eq_edge w] at hsum_eq
    have hαne : sgnBit α ≠ 0 := by rcases zmod2_eq_zero_or_one α with h | h <;> simp [h, sgnBit]
    exact (mul_left_cancel₀ hαne hsum_eq).symm
  have hs3_zero : ∑ z : Vec, Ft z * s3 z = 0 := by
    have h1 := hFt_walsh {a, b} (by rw [Finset.card_pair hab]; decide)
    have h2 := hFt_walsh {a, c} (by rw [Finset.card_pair hac]; decide)
    have h3 := hFt_walsh {b, c} (by rw [Finset.card_pair hbc]; decide)
    have heq : ∑ z : Vec, Ft z * s3 z = walsh Ft {a, b} + walsh Ft {a, c} + walsh Ft {b, c} := by
      simp only [walsh, s3, chi, Finset.prod_pair hab, Finset.prod_pair hac, Finset.prod_pair hbc,
        sgnBit_add, mul_add, Finset.sum_add_distrib]
    rw [heq, h1, h2, h3]; ring
  have hs3_xy : s3 (sh x) = s3 (sh y) := by
    have hsum : ∑ z : Vec, Ft z * s3 z =
        ((orbSet A P x).card : ℤ) * (orbSet A P y).card * (s3 (sh x) - s3 (sh y)) := by
      have hbij : ∑ z : Vec, Ft z * s3 z = ∑ w : Vec, F_orb A P x y w * s3 (sh w) :=
        Fintype.sum_equiv (Equiv.mk sh sh hsh_inv hsh_inv) _ _ (fun z => by simp only [Equiv.coe_fn_mk, Ft, hsh_inv])
      rw [hbij, sum_F_orb_mul]
      have hx : ∑ w ∈ orbSet A P x, s3 (sh w) = ((orbSet A P x).card : ℤ) * s3 (sh x) := by
        have hconst : ∀ w ∈ orbSet A P x, s3 (sh w) = s3 (sh x) := fun w hw => by
          apply hs3_const (sh x) (sh w)
          rw [hsh_inv, hsh_inv]; exact mem_orbSet.mp hw
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hy : ∑ w ∈ orbSet A P y, s3 (sh w) = ((orbSet A P y).card : ℤ) * s3 (sh y) := by
        have hconst : ∀ w ∈ orbSet A P y, s3 (sh w) = s3 (sh y) := fun w hw => by
          apply hs3_const (sh y) (sh w)
          rw [hsh_inv, hsh_inv]; exact mem_orbSet.mp hw
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hx, hy]; ring
    rw [hsum] at hs3_zero
    have hpos : (0 : ℤ) < ((orbSet A P x).card : ℤ) * (orbSet A P y).card :=
      mul_pos (Nat.cast_pos.mpr (orbSet_card_pos A P x)) (Nat.cast_pos.mpr (orbSet_card_pos A P y))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs3_zero).resolve_left (ne_of_gt hpos))
  have hs3_supp : ∀ z : Vec, Ft z ≠ 0 → s3 z = s3 (sh x) := by
    intro z hz
    by_cases hzx : sh z ∈ orbSet A P x
    · apply hs3_const (sh x) z; rw [hsh_inv]; exact mem_orbSet.mp hzx
    · by_cases hzy : sh z ∈ orbSet A P y
      · rw [hs3_xy]; apply hs3_const (sh y) z; rw [hsh_inv]; exact mem_orbSet.mp hzy
      · exact absurd (by simp [Ft, F_orb, hzx, hzy]) hz
  have hwalsh_swap : ∀ u ∈ ({a, b, c} : Finset V), ∀ v ∈ ({a, b, c} : Finset V),
      ∀ U : Finset V, walsh Ft (U.image (Equiv.swap u v)) = walsh Ft U := by
    intro u hu v hv U
    simp only [walsh]
    refine Fintype.sum_equiv (Equiv.mk (fun z i => z (Equiv.swap u v i))
      (fun z i => z (Equiv.swap u v i))
      (fun z => by ext i; simp) (fun z => by ext i; simp)) _ _ (fun z => ?_)
    simp only [Equiv.coe_fn_mk]
    rw [hFt_swap u hu v hv z]
    congr 1
    simp only [chi]
    rw [Finset.prod_image (fun _ _ _ _ h => (Equiv.swap u v).injective h)]
  have hs3_val : s3 (sh x) = 3 ∨ s3 (sh x) = -1 := by
    simp only [s3]
    rcases zmod2_eq_zero_or_one (sh x a) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (sh x b) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (sh x c) with h3 | h3 <;>
    simp [h1, h2, h3, zmod2_one_add_one, sgnBit]
  have hwalsh_all_zero : ∀ U : Finset V, walsh Ft U = 0 := by
    rcases hs3_val with h3 | hm1
    · intro U
      by_cases hU6 : U.card ≠ 6
      · exact hFt_walsh U hU6
      push Not at hU6
      have heq_abc : ∀ z : Vec, Ft z ≠ 0 → z a = z b ∧ z a = z c ∧ z b = z c := by
        intro z hz
        have hs := hs3_supp z hz; rw [h3] at hs
        simp only [s3] at hs
        rcases zmod2_eq_zero_or_one (z a) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (z b) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (z c) with h3' | h3' <;>
        simp [h1, h2, h3', zmod2_one_add_one, sgnBit] at hs ⊢
      have hsd_eq : ∀ u v : V, u ≠ v → (∀ z, Ft z ≠ 0 → z u = z v) →
          walsh Ft (symmDiff U {u, v}) = walsh Ft U := by
        intro u v huv heq
        simp only [walsh]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : Ft z = 0
        · simp [hz]
        · have hcp : chi {u, v} z = 1 := by
            rw [chi, Finset.prod_pair huv, ← sgnBit_add, heq z hz, zmod2_add_self, sgnBit_zero]
          rw [chi_symmDiff, hcp, mul_one]
      have hkill : ∀ u v : V, u ≠ v → (∀ z, Ft z ≠ 0 → z u = z v) →
          ((u ∈ U ∧ v ∈ U) ∨ (u ∉ U ∧ v ∉ U)) → walsh Ft U = 0 := by
        intro u v huv heq hsame
        rw [← hsd_eq u v huv heq]
        apply hFt_walsh
        have hdisj : Disjoint (U \ {u, v}) ({u, v} \ U) :=
          Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp a).2 (Finset.mem_sdiff.mp b).1
        have h1 : (symmDiff U {u, v}).card = (U \ {u, v}).card + ({u, v} \ U).card :=
          Finset.card_union_of_disjoint hdisj
        have h2 := Finset.card_sdiff_add_card_inter U {u, v}
        have h3' := Finset.card_sdiff_add_card_inter {u, v} U
        rw [Finset.inter_comm] at h3'
        have hp2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
        rcases hsame with ⟨huU, hvU⟩ | ⟨huU, hvU⟩
        · have hint : U ∩ {u, v} = {u, v} := by
            ext t; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor; · exact fun h => h.2
            · rintro (rfl | rfl) <;> [exact ⟨huU, Or.inl rfl⟩; exact ⟨hvU, Or.inr rfl⟩]
          rw [hint, hp2] at h2 h3'; omega
        · have hint : U ∩ {u, v} = ∅ := by
            ext t; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
            rintro ht (rfl | rfl) <;> [exact huU ht; exact hvU ht]
          rw [hint, Finset.card_empty] at h2 h3'; rw [hp2] at h3'; omega
      by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U <;> by_cases hcU : c ∈ U
      · exact hkill a b hab (fun z hz => (heq_abc z hz).1) (Or.inl ⟨haU, hbU⟩)
      · exact hkill a b hab (fun z hz => (heq_abc z hz).1) (Or.inl ⟨haU, hbU⟩)
      · exact hkill a c hac (fun z hz => (heq_abc z hz).2.1) (Or.inl ⟨haU, hcU⟩)
      · exact hkill b c hbc (fun z hz => (heq_abc z hz).2.2) (Or.inr ⟨hbU, hcU⟩)
      · exact hkill b c hbc (fun z hz => (heq_abc z hz).2.2) (Or.inl ⟨hbU, hcU⟩)
      · exact hkill a c hac (fun z hz => (heq_abc z hz).2.1) (Or.inr ⟨haU, hcU⟩)
      · exact hkill a b hab (fun z hz => (heq_abc z hz).1) (Or.inr ⟨haU, hbU⟩)
      · exact hkill a b hab (fun z hz => (heq_abc z hz).1) (Or.inr ⟨haU, hbU⟩)
    · exact caseB_two_one_walsh hab hac hbc hFt_walsh hwalsh_swap (fun z hz => by
        have hs := hs3_supp z hz; rw [hm1] at hs; simp only [s3, sgnBit_add] at hs; exact hs)
  have hinv := walsh_inversion Ft (sh x)
  simp only [hwalsh_all_zero, zero_mul, Finset.sum_const_zero] at hinv
  have hFx : Ft (sh x) = (orbSet A P y).card := by
    have hny : x ∉ orbSet A P y := fun h => hne (mkOrb_symm (mem_orbSet.mp h))
    simp [Ft, hsh_inv, F_orb, self_mem_orbSet, hny]
  have hpos : (0 : ℤ) < (orbSet A P y).card := Nat.cast_pos.mpr (orbSet_card_pos A P y)
  linarith

end H2Part1


namespace H2Code

private lemma fin12_pairs_lt_card :
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin 12 × Fin 12)).filter (fun ij => ij.1 < ij.2)).card = 66 := by
  decide

open scoped Classical

private abbrev V := Fin 12
private abbrev V6 := Fin 6
private abbrev Vec := V → ZMod 2
private abbrev Mat := V → V → ZMod 2

private def mkT (A : Mat) (i j k : V) : ZMod 2 := A i j + A i k + A j k
private def mkB (A : Mat) (x : Vec) (i j : V) : ZMod 2 := A i j + x i + x j
private def mkOrb (A : Mat) (P : Subgroup (Equiv.Perm V)) (x y : Vec) : Prop :=
  ∃ p : P, ∀ i j, mkB A x i j = mkB A y (p.val i) (p.val j)

private noncomputable def orbSet (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) : Finset Vec :=
  Finset.univ.filter (fun z => mkOrb A P x z)

private def hdist (u w : Vec) : ℕ := (Finset.univ.filter (fun i : V => u i ≠ w i)).card
private def hwt (u : Vec) : ℕ := (Finset.univ.filter (fun i : V => u i ≠ 0)).card
private def dot2 (u w : Vec) : ZMod 2 := ∑ i : V, u i * w i

private lemma z2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a; exact Or.inl rfl; exact Or.inr rfl
private lemma perm_apply_inv (p : Equiv.Perm V) (x : V) : p (p⁻¹ x) = x := p.apply_symm_apply x
private lemma perm_inv_apply (p : Equiv.Perm V) (x : V) : p⁻¹ (p x) = x := p.symm_apply_apply x

private lemma mkOrb_refl (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) : mkOrb A P x x :=
  ⟨1, fun _ _ => rfl⟩

private lemma mkOrb_symm {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (h : mkOrb A P x y) : mkOrb A P y x := by
  rcases h with ⟨p, hp⟩
  refine ⟨p⁻¹, fun i j => ?_⟩
  have := hp (p.val⁻¹ i) (p.val⁻¹ j)
  rw [perm_apply_inv, perm_apply_inv] at this
  exact this.symm

private lemma mkOrb_trans {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y z : Vec}
    (hxy : mkOrb A P x y) (hyz : mkOrb A P y z) : mkOrb A P x z := by
  rcases hxy with ⟨p, hp⟩
  rcases hyz with ⟨q, hq⟩
  refine ⟨q * p, fun i j => ?_⟩
  rw [hp i j, hq (p.val i) (p.val j)]; rfl

private lemma mkOrb_add_one (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) :
    mkOrb A P x (fun i => x i + 1) := by
  refine ⟨1, fun i j => ?_⟩
  simp only [OneMemClass.coe_one, Equiv.Perm.coe_one, id_eq, mkB]
  calc A i j + x i + x j = A i j + x i + x j + ((1 : ZMod 2) + 1) := by rw [z2_add_self, add_zero]
    _ = A i j + (x i + 1) + (x j + 1) := by ring

private lemma mem_orbSet {A : Mat} {P : Subgroup (Equiv.Perm V)} {x z : Vec} :
    z ∈ orbSet A P x ↔ mkOrb A P x z := by simp [orbSet]

private lemma vec_add_cancel_left (a b : Vec) : a + (b + a) = b := by
  ext i; simp only [Pi.add_apply]; calc a i + (b i + a i) = b i + (a i + a i) := by ring
    _ = b i := by rw [z2_add_self, add_zero]

private lemma vec_add_cancel_right (a b : Vec) : (a + b) + a = b := by
  ext i; simp only [Pi.add_apply]; calc a i + b i + a i = b i + (a i + a i) := by ring
    _ = b i := by rw [z2_add_self, add_zero]

private lemma vec_add_self_cancel (a b : Vec) : (a + b) + b = a := by
  ext i; simp only [Pi.add_apply, add_assoc, z2_add_self, add_zero]

private lemma hdist_symm (u w : Vec) : hdist u w = hdist w u := by
  simp only [hdist]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ne_comm

private lemma hdist_eq_hwt_add (u w : Vec) : hdist u w = hwt (u + w) := by
  simp only [hdist, hwt]; congr 1; ext i
  simp only [Pi.add_apply]
  rcases z2_cases (u i) with ha | ha <;> rcases z2_cases (w i) with hb | hb <;> simp [ha, hb, z2_add_self]

private lemma hwt_add_eq (u w : Vec) :
    hwt (u + w) + 2 * (Finset.univ.filter (fun i : V => u i = 1 ∧ w i = 1)).card = hwt u + hwt w := by
  let Su := Finset.univ.filter (fun i : V => u i ≠ 0)
  let Sw := Finset.univ.filter (fun i : V => w i ≠ 0)
  let S11 := Finset.univ.filter (fun i : V => u i = 1 ∧ w i = 1)
  have h11 : Su ∩ Sw = S11 := by
    ext i; simp only [Su, Sw, S11, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases z2_cases (u i) with ha | ha <;> rcases z2_cases (w i) with hb | hb <;> simp [ha, hb]
  have hsym : Finset.univ.filter (fun i : V => (u + w) i ≠ 0) = (Su \ Sw) ∪ (Sw \ Su) := by
    ext i; simp only [Su, Sw, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Pi.add_apply]
    rcases z2_cases (u i) with ha | ha <;> rcases z2_cases (w i) with hb | hb <;> simp [ha, hb, z2_add_self]
  have hdisj : Disjoint (Su \ Sw) (Sw \ Su) := Finset.disjoint_left.mpr fun i h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hu : (Su \ Sw).card + (Su ∩ Sw).card = Su.card := Finset.card_sdiff_add_card_inter Su Sw
  have hw : (Sw \ Su).card + (Sw ∩ Su).card = Sw.card := Finset.card_sdiff_add_card_inter Sw Su
  rw [Finset.inter_comm] at hw
  simp only [hwt]
  rw [hsym, Finset.card_union_of_disjoint hdisj]
  change (Su \ Sw).card + (Sw \ Su).card + 2 * S11.card = Su.card + Sw.card
  rw [← h11]
  omega

private lemma dot2_eq_zero_iff (u w : Vec) :
    dot2 u w = 0 ↔ (Finset.univ.filter (fun i : V => u i = 1 ∧ w i = 1)).card % 2 = 0 := by
  have hsum : dot2 u w = ((Finset.univ.filter (fun i : V => u i = 1 ∧ w i = 1)).card : ZMod 2) := by
    simp only [dot2]
    have h1 : ∀ i : V, u i * w i = if u i = 1 ∧ w i = 1 then (1 : ZMod 2) else 0 := fun i => by
      rcases z2_cases (u i) with ha | ha <;> rcases z2_cases (w i) with hb | hb <;> simp [ha, hb]
    simp only [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, ZMod.natCast_eq_zero_iff]
  omega

private lemma hwt_add_mod4 {u w : Vec} (hu : hwt u % 4 = 0) (hw : hwt w % 4 = 0) (hd : dot2 u w = 0) :
    hwt (u + w) % 4 = 0 := by
  have h1 := hwt_add_eq u w
  have h2 := (dot2_eq_zero_iff u w).mp hd
  omega

private lemma dot2_eq_zero_of_mod4 {u w : Vec} (hu : hwt u % 4 = 0) (hw : hwt w % 4 = 0)
    (huw : hwt (u + w) % 4 = 0) : dot2 u w = 0 := by
  rw [dot2_eq_zero_iff]
  have h1 := hwt_add_eq u w
  omega

private lemma hdist_add_one (u w : Vec) : hdist u (fun i => w i + 1) = 12 - hdist u w := by
  have hdisj : Disjoint (Finset.univ.filter (fun i : V => u i ≠ w i))
      (Finset.univ.filter (fun i : V => u i ≠ w i + 1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases z2_cases (u i) with ha | ha <;> rcases z2_cases (w i) with hb | hb <;>
      simp [ha, hb, z2_add_self] at h1 h2
  have hunion : Finset.univ.filter (fun i : V => u i ≠ w i) ∪
      Finset.univ.filter (fun i : V => u i ≠ w i + 1) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases z2_cases (u i) with ha | ha <;> rcases z2_cases (w i) with hb | hb <;>
      simp [ha, hb, z2_add_self]
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
  simp only [hdist]; omega

private lemma hdist_eq_zero_iff (u w : Vec) : hdist u w = 0 ↔ u = w := by
  simp only [hdist, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_not, Finset.mem_univ, true_implies]
  exact ⟨fun h => funext h, fun h i => congr_fun h i⟩

private lemma hdist_eq_12_iff (u w : Vec) : hdist u w = 12 ↔ w = fun i => u i + 1 := by
  rw [eq_comm (a := w), ← hdist_eq_zero_iff (fun i => u i + 1) w]
  have : hdist (fun i => u i + 1) w = 12 - hdist u w := by
    rw [hdist_symm, hdist_add_one, hdist_symm]
  have hle : hdist u w ≤ 12 := by
    calc hdist u w ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
      _ = 12 := by simp
  omega

-- Weight-2 block characterization: if a 2×2 binary matrix has sum 2, it is one of the 3 canonical patterns!
private lemma block_wt2_cases (a00 a01 a10 a11 : ZMod 2)
    (h : a00.val + a01.val + a10.val + a11.val = 2) :
    (a00 = a01 ∧ a10 = a11 ∧ a10 = a00 + 1) ∨
    (a00 = a10 ∧ a01 = a11 ∧ a01 = a00 + 1) ∨
    (a01 = a00 + 1 ∧ a10 = a00 + 1 ∧ a11 = a00) := by
  rcases z2_cases a00 with rfl | rfl <;> rcases z2_cases a01 with rfl | rfl <;>
  rcases z2_cases a10 with rfl | rfl <;> rcases z2_cases a11 with rfl | rfl <;>
  simp [ZMod.val_zero, ZMod.val_one, show (1 : ZMod 2) + 1 = 0 from rfl] at h ⊢

-- Counting clone equivalence classes of size ≤ 2 with 6 unordered same-class pairs yields a bijection V6 × Fin 2 ≃ V!
private lemma six_pairs_equiv_of_clone_rel (R : V → V → Prop)
    (hrefl : ∀ i, R i i) (hsym : ∀ i j, R i j → R j i) (htrans : ∀ i j k, R i j → R j k → R i k)
    (hno3 : ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k → R i j → R i k → False)
    (hcnt : ((Finset.univ ×ˢ Finset.univ).filter (fun ij : V × V => ij.1 < ij.2 ∧ R ij.1 ij.2)).card = 6) :
    ∃ e : V6 × Fin 2 ≃ V, ∀ i j : V, R i j ↔ (e.symm i).1 = (e.symm j).1 := by
  -- Every vertex has at most 1 mate ≠ itself; counting ordered pairs shows EVERY vertex has a unique mate!
  let mateSet (i : V) : Finset V := Finset.univ.filter (fun j => j ≠ i ∧ R i j)
  have hle1 : ∀ i : V, (mateSet i).card ≤ 1 := fun i => by
    by_contra h
    have hgt : 1 < (mateSet i).card := by omega
    rcases Finset.one_lt_card.mp hgt with ⟨j, hj, k, hk, hjk⟩
    simp only [mateSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
    exact hno3 i j k hj.1.symm hk.1.symm hjk hj.2 hk.2
  have hsum12 : ∑ i : V, (mateSet i).card = 12 := by
    let P_lt := (Finset.univ ×ˢ Finset.univ).filter (fun ij : V × V => ij.1 < ij.2 ∧ R ij.1 ij.2)
    let P_gt := (Finset.univ ×ˢ Finset.univ).filter (fun ij : V × V => ij.2 < ij.1 ∧ R ij.1 ij.2)
    let P_ne := (Finset.univ ×ˢ Finset.univ).filter (fun ij : V × V => ij.2 ≠ ij.1 ∧ R ij.1 ij.2)
    have hgt_card : P_gt.card = 6 := by
      rw [← hcnt]
      refine Finset.card_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ h; simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h ⊢
        exact ⟨h.1, hsym _ _ h.2⟩
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨a, b⟩ h; simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h ⊢
        exact ⟨(b, a), ⟨h.1, hsym _ _ h.2⟩, rfl⟩
    have hdisj : Disjoint P_lt P_gt := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
      simp only [P_lt, P_gt, Finset.mem_filter] at h1 h2; exact lt_asymm h1.2.1 h2.2.1
    have hunion : P_lt ∪ P_gt = P_ne := by
      ext ⟨a, b⟩; simp only [P_lt, P_gt, P_ne, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨ne_of_gt h1, h2⟩; exact ⟨ne_of_lt h1, h2⟩
      · rintro ⟨hne, hr⟩; rcases lt_or_gt_of_ne hne with h | h; exact Or.inr ⟨h, hr⟩; exact Or.inl ⟨h, hr⟩
    have hne_card : P_ne.card = 12 := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hcnt, hgt_card]
    have hsum : ∑ i : V, (mateSet i).card = P_ne.card := by
      have : P_ne = (Finset.univ : Finset V).biUnion (fun i => (mateSet i).image (fun j => (i, j))) := by
        ext ⟨i, j⟩; simp only [P_ne, mateSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun h => ⟨i, j, h, rfl, rfl⟩, fun ⟨_, _, h, h1, h2⟩ => h1 ▸ h2 ▸ h⟩
      rw [this, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      · intro i1 _ i2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨_, _, h, _⟩; exact hne h.symm
    exact hsum.trans hne_card
  have heq1 : ∀ i : V, (mateSet i).card = 1 := fun i => by
    by_contra h
    have hi0 : (mateSet i).card = 0 := by have := hle1 i; omega
    have hlt : ∑ j : V, (mateSet j).card < 12 := by
      have h1 : ∑ j ∈ (Finset.univ : Finset V).erase i, (mateSet j).card ≤ 11 := by
        calc ∑ j ∈ Finset.univ.erase i, (mateSet j).card
            ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => hle1 j
          _ = 11 := by simp
      have h2 := Finset.add_sum_erase (Finset.univ : Finset V) (fun j => (mateSet j).card) (Finset.mem_univ i)
      omega
    omega
  -- Pick the 6 smaller elements (each pair has a unique smaller element: S_lo = {i | ∃ j > i, R i j})!
  let mate (i : V) : V := (Finset.card_eq_one.mp (heq1 i)).choose
  have hmate_spec : ∀ i : V, mate i ≠ i ∧ R i (mate i) := fun i => by
    have hmem : mate i ∈ mateSet i := by
      rw [(Finset.card_eq_one.mp (heq1 i)).choose_spec]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hmem).2
  have hmate_uniq : ∀ i j : V, j ≠ i → R i j → j = mate i := fun i j hne hr => by
    have hmem : j ∈ mateSet i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne, hr⟩
    rw [(Finset.card_eq_one.mp (heq1 i)).choose_spec, Finset.mem_singleton] at hmem
    exact hmem
  have hmate_inv : ∀ i : V, mate (mate i) = i := fun i =>
    (hmate_uniq (mate i) i (hmate_spec i).1.symm (hsym _ _ (hmate_spec i).2)).symm
  let Slo : Finset V := Finset.univ.filter (fun i => i < mate i)
  have hSlo_card : Slo.card = 6 := by
    rw [← hcnt]
    refine Finset.card_bij (fun i _ => (i, mate i)) ?_ ?_ ?_
    · intro i hi; simp only [Slo, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hi, (hmate_spec i).2⟩
    · intro i1 _ i2 _ h; exact (Prod.mk.inj h).1
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hij
      have hjm : j = mate i := hmate_uniq i j (ne_of_gt hij.1) hij.2
      refine ⟨i, ?_, Prod.ext rfl hjm.symm⟩
      simp only [Slo, Finset.mem_filter, Finset.mem_univ, true_and]; rw [← hjm]; exact hij.1
  let enumLo : V6 ≃ {i : V // i ∈ Slo} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hSlo_card])
  let f : V6 × Fin 2 → V := fun p => if p.2 = 0 then (enumLo p.1).val else mate (enumLo p.1).val
  have hfinj : Function.Injective f := by
    rintro ⟨r1, a1⟩ ⟨r2, a2⟩ h
    have hr1 : (enumLo r1).val < mate (enumLo r1).val := (Finset.mem_filter.mp (enumLo r1).prop).2
    have hr2 : (enumLo r2).val < mate (enumLo r2).val := (Finset.mem_filter.mp (enumLo r2).prop).2
    fin_cases a1 <;> fin_cases a2
    · change (enumLo r1).val = (enumLo r2).val at h
      exact Prod.ext (enumLo.injective (Subtype.ext h)) rfl
    · change (enumLo r1).val = mate (enumLo r2).val at h
      exfalso
      have hlt : mate (enumLo r2).val < (enumLo r2).val := by
        have := hr1; rw [h, hmate_inv] at this; exact this
      exact lt_asymm hr2 hlt
    · change mate (enumLo r1).val = (enumLo r2).val at h
      exfalso
      have hlt : mate (enumLo r1).val < (enumLo r1).val := by
        have := hr2; rw [← h, hmate_inv] at this; exact this
      exact lt_asymm hr1 hlt
    · change mate (enumLo r1).val = mate (enumLo r2).val at h
      have h1 : (enumLo r1).val = (enumLo r2).val := by
        calc (enumLo r1).val = mate (mate (enumLo r1).val) := (hmate_inv _).symm
          _ = mate (mate (enumLo r2).val) := by rw [h]
          _ = (enumLo r2).val := hmate_inv _
      exact Prod.ext (enumLo.injective (Subtype.ext h1)) rfl
  let e : V6 × Fin 2 ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp⟩)
  refine ⟨e, fun i j => ?_⟩
  have hRe : ∀ r : V6, ∀ a b : Fin 2, R (e (r, a)) (e (r, b)) := fun r a b => by
    fin_cases a <;> fin_cases b
    · exact hrefl _
    · exact (hmate_spec _).2
    · exact hsym _ _ (hmate_spec _).2
    · exact hrefl _
  constructor
  · intro hij
    have hi := e.apply_symm_apply i
    have hj := e.apply_symm_apply j
    rcases hp1 : e.symm i with ⟨r1, a1⟩
    rcases hp2 : e.symm j with ⟨r2, a2⟩
    rw [hp1] at hi; rw [hp2] at hj
    dsimp only
    have hR0 : R (e (r1, 0)) (e (r2, 0)) :=
      htrans _ _ _ (hRe r1 0 a1) (htrans _ _ _ (by rw [hi, hj]; exact hij) (hRe r2 a2 0))
    have h1 : (enumLo r1).val < mate (enumLo r1).val := (Finset.mem_filter.mp (enumLo r1).prop).2
    have h2 : (enumLo r2).val < mate (enumLo r2).val := (Finset.mem_filter.mp (enumLo r2).prop).2
    change R (enumLo r1).val (enumLo r2).val at hR0
    by_cases heq : (enumLo r1).val = (enumLo r2).val
    · exact enumLo.injective (Subtype.ext heq)
    · exfalso
      have hmate_eq : (enumLo r2).val = mate (enumLo r1).val := hmate_uniq _ _ (Ne.symm heq) hR0
      have hlt : mate (enumLo r1).val < (enumLo r1).val := by
        have := h2; rw [hmate_eq, hmate_inv] at this; exact this
      exact lt_asymm h1 hlt
  · intro heq
    have hi := e.apply_symm_apply i
    have hj := e.apply_symm_apply j
    rcases hp1 : e.symm i with ⟨r1, a1⟩
    rcases hp2 : e.symm j with ⟨r2, a2⟩
    rw [hp1] at hi heq; rw [hp2] at hj heq
    dsimp only at heq
    subst heq
    rw [← hi, ← hj]
    exact hRe r1 a1 a2

-- Step 10 factored out: from the 6-pair even code bijection `e` to `False` via cut-sum + `hsix`!
private lemma six_pairs_G_false
    {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {x : Vec} {C : Finset Vec}
    (hmem_C : ∀ u : Vec, u ∈ C ↔ (x + u) ∈ orbSet A P x)
    (hC_add : ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C)
    (e : V6 × Fin 2 ≃ V)
    (he_clone : ∀ i j : V, (∀ u ∈ C, u i = u j) ↔ (e.symm i).1 = (e.symm j).1)
    (hC_even : ∀ u : Vec, u ∈ C ↔ (∀ r : V6, u (e (r, 0)) = u (e (r, 1))) ∧ ∑ r : V6, u (e (r, 0)) = 0)
    (hsix : ∀ (G : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2),
      (∀ a b, G a b = G b a) → (∀ a, G a a = 0) →
      (∀ r t : V6, r ≠ t →
        ((G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
          G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1) ∨
         (G (r, 0) (t, 0) = G (r, 1) (t, 0) ∧ G (r, 0) (t, 1) = G (r, 1) (t, 1) ∧
          G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1) ∨
         (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
          G (r, 1) (t, 1) = G (r, 0) (t, 0)))) →
      (∀ s : V6 → ZMod 2, ∑ r : V6, s r = 0 →
        ∃ (π : Equiv.Perm V6) (v : V6 → Fin 2),
          ∀ r t : V6, ∀ a b : Fin 2,
            G (π r, a + v r) (π t, b + v t) = G (r, a) (t, b) + s r + s t) →
      (∀ (v s : V6 → ZMod 2),
        (∀ r t : V6, ∀ a b : Fin 2,
          G (r, a + (if v r = 0 then 0 else 1)) (t, b + (if v t = 0 then 0 else 1)) =
            G (r, a) (t, b) + s r + s t) →
        ∑ r : V6, s r = 0) →
      False) :
    False := by
  let G : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2 := fun a b => mkB A x (e a) (e b)
  have hGsym : ∀ a b, G a b = G b a := fun a b => by simp only [G, mkB, hAsym]; ring
  have hG0 : ∀ a, G a a = 0 := fun a => by simp only [G, mkB, hA0, zero_add, z2_add_self]
  have hreal : ∀ s : V6 → ZMod 2, ∑ r : V6, s r = 0 →
      ∃ (π : Equiv.Perm V6) (v : V6 → Fin 2),
        ∀ r t : V6, ∀ a b : Fin 2,
          G (π r, a + v r) (π t, b + v t) = G (r, a) (t, b) + s r + s t := by
    intro s hs
    let cs : Vec := fun i => s (e.symm i).1
    have hcs_C : cs ∈ C := (hC_even cs).mpr ⟨fun r => by simp [cs], by simpa [cs] using hs⟩
    have horb : mkOrb A P (x + cs) x := mkOrb_symm (mem_orbSet.mp ((hmem_C cs).mp hcs_C))
    rcases horb with ⟨⟨p, hpP⟩, hpB⟩
    have hpB' : ∀ i j : V, mkB A x (p i) (p j) = mkB A x i j + cs i + cs j := fun i j => by
      have h1 := (hpB i j).symm
      simp only [mkB, Pi.add_apply] at h1 ⊢
      calc A (p i) (p j) + x (p i) + x (p j) = A i j + (x i + cs i) + (x j + cs j) := h1
        _ = (A i j + x i + x j) + cs i + cs j := by ring
    have hp_pres_C : ∀ d ∈ C, (fun i => d (p i)) ∈ C := by
      intro d hd
      rcases mkOrb_symm (mem_orbSet.mp ((hmem_C d).mp hd)) with ⟨⟨q, hqP⟩, hqB⟩
      have hqB' : ∀ i j : V, mkB A x (q i) (q j) = mkB A x i j + d i + d j := fun i j => by
        have h1 := (hqB i j).symm; simp only [mkB, Pi.add_apply] at h1 ⊢
        calc A (q i) (q j) + x (q i) + x (q j) = A i j + (x i + d i) + (x j + d j) := h1
          _ = (A i j + x i + x j) + d i + d j := by ring
      have hcd : (fun i => cs i + d (p i)) ∈ C := by
        rw [hmem_C, mem_orbSet]
        apply mkOrb_symm
        refine ⟨⟨q * p, P.mul_mem hqP hpP⟩, fun i j => ?_⟩
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, mkB, Pi.add_apply]
        have h1 := hqB' (p i) (p j)
        have h2 := hpB' i j
        simp only [mkB] at h1 h2
        rw [h1, h2]; ring
      have hadd := hC_add cs hcs_C (fun i => cs i + d (p i)) hcd
      convert hadd using 1; ext i; simp only [Pi.add_apply]
      calc d (p i) = (cs i + cs i) + d (p i) := by rw [z2_add_self, zero_add]
        _ = cs i + (cs i + d (p i)) := by ring
    let πFun : V6 → V6 := fun r => (e.symm (p (e (r, 0)))).1
    let vFun : V6 → Fin 2 := fun r => (e.symm (p (e (r, 0)))).2
    have hp_act : ∀ r : V6, ∀ a : Fin 2, p (e (r, a)) = e (πFun r, a + vFun r) := by
      intro r a
      fin_cases a
      · simp [πFun, vFun]
      · have hsame : (e.symm (p (e (r, 0)))).1 = (e.symm (p (e (r, 1)))).1 :=
          (he_clone _ _).mp fun d hd =>
            ((he_clone (e (r, 0)) (e (r, 1))).mpr (by simp)) (fun i => d (p i)) (hp_pres_C d hd)
        have hne_p : e.symm (p (e (r, 0))) ≠ e.symm (p (e (r, 1))) := fun h => by
          have h1 := congr_arg Prod.snd (e.injective (p.injective (e.symm.injective h)))
          have h2 := congr_arg Fin.val h1
          simp at h2
        have h2ne : (e.symm (p (e (r, 0)))).2 ≠ (e.symm (p (e (r, 1)))).2 := fun h =>
          hne_p (Prod.ext hsame h)
        have h2eq : (e.symm (p (e (r, 1)))).2 = 1 + vFun r := by
          dsimp only [vFun]
          generalize (e.symm (p (e (r, 0)))).2 = x0 at h2ne ⊢
          generalize (e.symm (p (e (r, 1)))).2 = x1 at h2ne ⊢
          fin_cases x0 <;> fin_cases x1 <;> simp at h2ne ⊢
        calc p (e (r, 1)) = e (e.symm (p (e (r, 1)))) := (e.apply_symm_apply _).symm
          _ = e (πFun r, 1 + vFun r) := by congr 1; exact Prod.ext hsame.symm h2eq
    have hπ_inj : Function.Injective πFun := by
      intro r1 r2 hr
      have hsame_cl : ∀ d ∈ C, d (p (e (r1, 0))) = d (p (e (r2, 0))) := (he_clone _ _).mpr hr
      have hclone_r : ∀ d ∈ C, d (e (r1, 0)) = d (e (r2, 0)) := fun d hd => by
        have hp_inv_C : (fun i => d (p⁻¹ i)) ∈ C := by
          have hbijC : C.image (fun u => fun i => u (p i)) = C := by
            apply Finset.eq_of_subset_of_card_le
            · intro u hu; rcases Finset.mem_image.mp hu with ⟨d', hd', rfl⟩; exact hp_pres_C d' hd'
            · rw [Finset.card_image_of_injective _ (fun u1 u2 h => by
                ext i; have := congr_fun h (p⁻¹ i); rwa [perm_apply_inv] at this)]
          have hmem : d ∈ C.image (fun u => fun i => u (p i)) := hbijC.symm ▸ hd
          rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
          convert hu using 1; ext i; simp
        have h1 := hsame_cl (fun i => d (p⁻¹ i)) hp_inv_C
        rw [perm_inv_apply, perm_inv_apply] at h1
        exact h1
      have hcl := (he_clone (e (r1, 0)) (e (r2, 0))).mp hclone_r
      rw [e.symm_apply_apply, e.symm_apply_apply] at hcl
      exact hcl
    let π : Equiv.Perm V6 := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
    refine ⟨π, vFun, fun r t a b => ?_⟩
    change mkB A x (e (πFun r, a + vFun r)) (e (πFun t, b + vFun t)) = mkB A x (e (r, a)) (e (t, b)) + s r + s t
    rw [← hp_act r a, ← hp_act t b, hpB']
    simp only [cs, e.symm_apply_apply]
  have hw2 : ∀ r t : V6, r ≠ t →
      ((G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
        G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1) ∨
       (G (r, 0) (t, 0) = G (r, 1) (t, 0) ∧ G (r, 0) (t, 1) = G (r, 1) (t, 1) ∧
        G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1) ∨
       (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
        G (r, 1) (t, 1) = G (r, 0) (t, 0))) := by
    let E (r t : V6) : ℤ := ∑ a : Fin 2, ∑ b : Fin 2, ((G (r, a) (t, b)).val : ℤ)
    have hEsym : ∀ r t : V6, E r t = E t r := fun r t => by
      simp only [E]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hGsym]
    let D (r : V6) : ℤ := ∑ u ∈ Finset.univ.erase r, E r u
    have hcut : ∀ r t : V6, r ≠ t → D r + D t - 2 * E r t = 16 := by
      intro r t hrt
      let s : V6 → ZMod 2 := fun u => if u = r ∨ u = t then 1 else 0
      have hs : ∑ u : V6, s u = 0 := by
        have hflt : Finset.univ.filter (fun u : V6 => u = r ∨ u = t) = {r, t} := by ext u; simp
        simp only [s, ← Finset.sum_filter, hflt, Finset.sum_pair hrt, z2_add_self]
      rcases hreal s hs with ⟨π, v, hG⟩
      let q : Equiv.Perm (V6 × Fin 2) :=
        { toFun := fun p => (π p.1, p.2 + v p.1)
          invFun := fun p => (π⁻¹ p.1, p.2 + v (π⁻¹ p.1))
          left_inv := fun p => Prod.ext (π.symm_apply_apply p.1) (by
            dsimp; rw [π.symm_apply_apply]; generalize p.2 = a; generalize v p.1 = b; fin_cases a <;> fin_cases b <;> rfl)
          right_inv := fun p => Prod.ext (π.apply_symm_apply p.1) (by
            dsimp; generalize p.2 = a; generalize v (π⁻¹ p.1) = b; fin_cases a <;> fin_cases b <;> rfl) }
      have htot_eq : ∑ p : V6 × Fin 2, ∑ q' : V6 × Fin 2, ((G (q p) (q q')).val : ℤ) =
          ∑ p : V6 × Fin 2, ∑ q' : V6 × Fin 2, ((G p q').val : ℤ) := by
        calc ∑ p : V6 × Fin 2, ∑ q' : V6 × Fin 2, ((G (q p) (q q')).val : ℤ)
            = ∑ p : V6 × Fin 2, ∑ q' : V6 × Fin 2, ((G (q p) q').val : ℤ) :=
              Finset.sum_congr rfl fun p _ => Equiv.sum_comp q (fun q' => ((G (q p) q').val : ℤ))
          _ = ∑ p : V6 × Fin 2, ∑ q' : V6 × Fin 2, ((G p q').val : ℤ) :=
              Equiv.sum_comp q (fun p => ∑ q' : V6 × Fin 2, ((G p q').val : ℤ))
      have hval_add1 : ∀ z : ZMod 2, ((z + 1).val : ℤ) = 1 - (z.val : ℤ) := fun z => by
        rcases z2_cases z with rfl | rfl <;> simp [ZMod.val_zero, ZMod.val_one, show (1 : ZMod 2) + 1 = 0 from rfl]
      have hdiff : ∑ p : V6 × Fin 2, ∑ q' : V6 × Fin 2,
          (((G (q p) (q q')).val : ℤ) - ((G p q').val : ℤ)) = 0 := by
        simp_rw [Finset.sum_sub_distrib]
        rw [htot_eq, sub_self]
      have hterm : ∀ p q' : V6 × Fin 2,
          (((G (q p) (q q')).val : ℤ) - ((G p q').val : ℤ)) =
          if s p.1 ≠ s q'.1 then 1 - 2 * ((G p q').val : ℤ) else 0 := fun ⟨u, a⟩ ⟨w, b⟩ => by
        have hg := hG u w a b
        change G (q (u, a)) (q (w, b)) = G (u, a) (w, b) + s u + s w at hg
        rw [hg]
        rcases z2_cases (s u) with hu | hu <;> rcases z2_cases (s w) with hw | hw
        · simp [hu, hw]
        · simp [hu, hw, hval_add1]; ring
        · simp [hu, hw, hval_add1]; ring
        · simp [hu, hw, add_assoc, z2_add_self]
      simp_rw [hterm] at hdiff
      let S : Finset V6 := {r, t}
      have hblock : ∑ u : V6, ∑ w : V6,
          (if s u ≠ s w then (4 : ℤ) - 2 * E u w else 0) = 0 := by
        have h1 : ∑ p : V6 × Fin 2, ∑ q' : V6 × Fin 2,
            (if s p.1 ≠ s q'.1 then (1 : ℤ) - 2 * ((G p q').val : ℤ) else 0) =
            ∑ u : V6, ∑ w : V6, (if s u ≠ s w then (4 : ℤ) - 2 * E u w else 0) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
          by_cases hne : s u ≠ s w
          · simp only [if_pos hne, E, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          · simp [hne]
        rw [← h1]; exact hdiff
      have hiff_s : ∀ u w : V6, s u ≠ s w ↔ (u ∈ S ∧ w ∉ S) ∨ (u ∉ S ∧ w ∈ S) := fun u w => by
        simp only [s, S, Finset.mem_insert, Finset.mem_singleton]
        by_cases hu : u = r ∨ u = t <;> by_cases hw : w = r ∨ w = t <;> simp [hu, hw]
      have hsym_term : ∀ u w : V6, (if u ∈ S ∧ w ∉ S then (4 : ℤ) - 2 * E u w else 0) +
          (if u ∉ S ∧ w ∈ S then (4 : ℤ) - 2 * E u w else 0) =
          if s u ≠ s w then (4 : ℤ) - 2 * E u w else 0 := fun u w => by
        have h1 := hiff_s u w
        by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
        · have hsw : ¬ (s u ≠ s w) := fun h => by rcases h1.mp h with ⟨_, hn⟩ | ⟨hn, _⟩; exact hn hw; exact hn hu
          simp [hu, hw, hsw]
        · have hsw : s u ≠ s w := h1.mpr (Or.inl ⟨hu, hw⟩)
          simp [hu, hw, hsw]
        · have hsw : s u ≠ s w := h1.mpr (Or.inr ⟨hu, hw⟩)
          simp [hu, hw, hsw]
        · have hsw : ¬ (s u ≠ s w) := fun h => by rcases h1.mp h with ⟨h', _⟩ | ⟨_, h'⟩; exact hu h'; exact hw h'
          simp [hu, hw, hsw]
      rw [← Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => hsym_term u w] at hblock
      simp_rw [Finset.sum_add_distrib] at hblock
      have h2eq : (∑ u : V6, ∑ w : V6, if u ∉ S ∧ w ∈ S then (4 : ℤ) - 2 * E u w else 0) =
          ∑ u : V6, ∑ w : V6, if u ∈ S ∧ w ∉ S then (4 : ℤ) - 2 * E u w else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
        · simp [hu, hw]
        · simp only [hu, hw, not_false_eq_true, and_true, ↓reduceIte]; rw [hEsym w u]
        · simp [hu, hw]
        · simp [hu, hw]
      rw [h2eq] at hblock
      have hhalf : ∑ u : V6, ∑ w : V6, (if u ∈ S ∧ w ∉ S then (4 : ℤ) - 2 * E u w else 0) = 0 := by omega
      have hS_sum : ∑ u ∈ S, ∑ w ∈ Finset.univ \ S, ((4 : ℤ) - 2 * E u w) = 0 := by
        have h1 : ∀ u : V6, (∑ w : V6, if u ∈ S ∧ w ∉ S then (4 : ℤ) - 2 * E u w else 0) =
            if u ∈ S then ∑ w ∈ Finset.univ \ S, ((4 : ℤ) - 2 * E u w) else 0 := fun u => by
          by_cases hu : u ∈ S
          · simp only [hu, true_and, ↓reduceIte, ← Finset.sum_filter]
            congr 1; ext w; simp [Finset.mem_sdiff]
          · simp [hu]
        simp_rw [h1, ← Finset.sum_filter] at hhalf
        have hflt : Finset.univ.filter (fun u : V6 => u ∈ S) = S := by ext u; simp
        rwa [hflt] at hhalf
      have hScard : (Finset.univ \ S).card = 4 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, Finset.card_pair hrt]
      have hSc : S.card = 2 := Finset.card_pair hrt
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, hSc, nsmul_eq_mul, ← Finset.mul_sum] at hS_sum
      rw [Finset.sum_pair hrt] at hS_sum
      have hEr : ∑ w ∈ Finset.univ \ S, E r w = D r - E r t := by
        have hsub : Finset.univ \ S = (Finset.univ.erase r).erase t := by
          ext w; simp [S, Finset.mem_sdiff, Finset.mem_erase, and_comm, not_or]
        rw [hsub]
        have hmem : t ∈ (Finset.univ : Finset V6).erase r := Finset.mem_erase.mpr ⟨hrt.symm, Finset.mem_univ _⟩
        have h := Finset.add_sum_erase (Finset.univ.erase r) (E r) hmem
        change E r t + ∑ w ∈ (Finset.univ.erase r).erase t, E r w = D r at h
        omega
      have hEt : ∑ w ∈ Finset.univ \ S, E t w = D t - E r t := by
        have hsub : Finset.univ \ S = (Finset.univ.erase t).erase r := by
          ext w; simp [S, Finset.mem_sdiff, Finset.mem_erase, not_or]
        rw [hsub]
        have hmem : r ∈ (Finset.univ : Finset V6).erase t := Finset.mem_erase.mpr ⟨hrt, Finset.mem_univ _⟩
        have h := Finset.add_sum_erase (Finset.univ.erase t) (E t) hmem
        change E t r + ∑ w ∈ (Finset.univ.erase t).erase r, E t w = D t at h
        rw [hEsym t r] at h; omega
      rw [hEr, hEt] at hS_sum
      norm_num at hS_sum
      omega
    let d (r : V6) : ℤ := D r - 10
    have hd_eq : ∀ r t : V6, r ≠ t → d r + d t = 2 * (E r t - 2) := fun r t hrt => by
      have := hcut r t hrt; simp only [d]; omega
    have hsum_row : ∀ r : V6, 4 * d r + ∑ t : V6, d t = 2 * d r := fun r => by
      have h1 : ∑ t ∈ Finset.univ.erase r, (d r + d t) = ∑ t ∈ Finset.univ.erase r, (2 * (E r t - 2)) :=
        Finset.sum_congr rfl fun t ht => hd_eq r t (Finset.mem_erase.mp ht).1.symm
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib (f := fun t => E r t), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      simp only [Nat.reduceSub, Nat.cast_ofNat] at h1
      have htot := Finset.add_sum_erase (Finset.univ : Finset V6) d (Finset.mem_univ r)
      have hDr : ∑ t ∈ Finset.univ.erase r, E r t = D r := rfl
      rw [hDr] at h1
      have hd_def : d r = D r - 10 := rfl
      omega
    have hsum_all : ∑ t : V6, d t = 0 := by
      have h1 : ∑ r : V6, (4 * d r + ∑ t : V6, d t) = ∑ r : V6, (2 * d r) :=
        Finset.sum_congr rfl fun r _ => hsum_row r
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      omega
    have hd0 : ∀ r : V6, d r = 0 := fun r => by have := hsum_row r; rw [hsum_all] at this; omega
    intro r t hrt
    have hE2 : E r t = 2 := by have := hd_eq r t hrt; rw [hd0 r, hd0 t] at this; omega
    have hnat2 : (G (r, 0) (t, 0)).val + (G (r, 0) (t, 1)).val + (G (r, 1) (t, 0)).val + (G (r, 1) (t, 1)).val = 2 := by
      simp only [E, Fin.sum_univ_two] at hE2; omega
    exact block_wt2_cases _ _ _ _ hnat2
  have heven_ker : ∀ (v s : V6 → ZMod 2),
      (∀ r t : V6, ∀ a b : Fin 2,
        G (r, a + (if v r = 0 then 0 else 1)) (t, b + (if v t = 0 then 0 else 1)) =
          G (r, a) (t, b) + s r + s t) →
      ∑ r : V6, s r = 0 := by
    intro v s hG
    let vf : V6 → Fin 2 := fun r => if v r = 0 then 0 else 1
    let q : Equiv.Perm (V6 × Fin 2) :=
      { toFun := fun p => (p.1, p.2 + vf p.1)
        invFun := fun p => (p.1, p.2 + vf p.1)
        left_inv := fun p => Prod.ext rfl (by dsimp; generalize p.2 = a; generalize vf p.1 = b; fin_cases a <;> fin_cases b <;> rfl)
        right_inv := fun p => Prod.ext rfl (by dsimp; generalize p.2 = a; generalize vf p.1 = b; fin_cases a <;> fin_cases b <;> rfl) }
    let p : Equiv.Perm V := (e.symm.trans q).trans e
    let cs : Vec := fun i => s (e.symm i).1
    have hpB : ∀ i j : V, mkB A x (p i) (p j) = mkB A x i j + cs i + cs j := by
      intro i j
      have h1 := hG (e.symm i).1 (e.symm j).1 (e.symm i).2 (e.symm j).2
      have hpi : p i = e ((e.symm i).1, (e.symm i).2 + vf (e.symm i).1) := rfl
      have hpj : p j = e ((e.symm j).1, (e.symm j).2 + vf (e.symm j).1) := rfl
      change mkB A x (e ((e.symm i).1, (e.symm i).2 + vf (e.symm i).1))
        (e ((e.symm j).1, (e.symm j).2 + vf (e.symm j).1)) =
        mkB A x (e (e.symm i)) (e (e.symm j)) + s (e.symm i).1 + s (e.symm j).1 at h1
      simpa [hpi, hpj, cs] using h1
    have hpP : p ∈ P := by
      rw [hP]; intro i j k
      have hT_eq : ∀ u w z : V, mkT A u w z = mkB A x u w + mkB A x u z + mkB A x w z := fun u w z => by
        simp only [mkT, mkB]
        calc A u w + A u z + A w z
            = A u w + A u z + A w z + (x u + x u) + (x w + x w) + (x z + x z) := by
              rw [z2_add_self, z2_add_self, z2_add_self, add_zero, add_zero, add_zero]
          _ = (A u w + x u + x w) + (A u z + x u + x z) + (A w z + x w + x z) := by ring
      rw [hT_eq (p i) (p j) (p k), hT_eq i j k, hpB i j, hpB i k, hpB j k]
      calc (mkB A x i j + cs i + cs j) + (mkB A x i k + cs i + cs k) + (mkB A x j k + cs j + cs k)
          = (mkB A x i j + mkB A x i k + mkB A x j k) + (cs i + cs i) + (cs j + cs j) + (cs k + cs k) := by ring
        _ = mkB A x i j + mkB A x i k + mkB A x j k := by rw [z2_add_self, z2_add_self, z2_add_self, add_zero, add_zero, add_zero]
    have hcs_C : cs ∈ C := by
      rw [hmem_C, mem_orbSet]
      apply mkOrb_symm
      refine ⟨⟨p, hpP⟩, fun i j => ?_⟩
      have h1 := (hpB i j).symm
      simp only [mkB, Pi.add_apply] at h1 ⊢
      calc A i j + (x i + cs i) + (x j + cs j) = (A i j + x i + x j) + cs i + cs j := by ring
        _ = A (p i) (p j) + x (p i) + x (p j) := h1
    have hsum := ((hC_even cs).mp hcs_C).2
    simpa [cs] using hsum
  exact hsix G hGsym hG0 hw2 hreal heven_ker

-- Core Part 2A Theorem: |O_x| = 32 is IMPOSSIBLE!
private lemma orbSet_card_ne_32_core
    {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {x y : Vec} (hne : ¬ mkOrb A P x y)
    (hOx32 : (orbSet A P x).card = 32)
    (hOy_ge32 : 32 ≤ (orbSet A P y).card)
    (hM2 : ∀ z : Vec,
      (((orbSet A P x).filter (fun u => hdist z u = 2)).card : ℤ) * (orbSet A P y).card -
      (((orbSet A P y).filter (fun u => hdist z u = 2)).card : ℤ) * (orbSet A P x).card =
      -6 * ((if z ∈ orbSet A P x then ((orbSet A P y).card : ℤ) else 0) -
            (if z ∈ orbSet A P y then ((orbSet A P x).card : ℤ) else 0)))
    (hM4 : ∀ z : Vec,
      (((orbSet A P x).filter (fun u => hdist z u = 4)).card : ℤ) * (orbSet A P y).card -
      (((orbSet A P y).filter (fun u => hdist z u = 4)).card : ℤ) * (orbSet A P x).card =
      15 * ((if z ∈ orbSet A P x then ((orbSet A P y).card : ℤ) else 0) -
            (if z ∈ orbSet A P y then ((orbSet A P x).card : ℤ) else 0)))
    (hsix : ∀ (G : (V6 × Fin 2) → (V6 × Fin 2) → ZMod 2),
      (∀ a b, G a b = G b a) → (∀ a, G a a = 0) →
      (∀ r t : V6, r ≠ t →
        ((G (r, 0) (t, 0) = G (r, 0) (t, 1) ∧ G (r, 1) (t, 0) = G (r, 1) (t, 1) ∧
          G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1) ∨
         (G (r, 0) (t, 0) = G (r, 1) (t, 0) ∧ G (r, 0) (t, 1) = G (r, 1) (t, 1) ∧
          G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1) ∨
         (G (r, 0) (t, 1) = G (r, 0) (t, 0) + 1 ∧ G (r, 1) (t, 0) = G (r, 0) (t, 0) + 1 ∧
          G (r, 1) (t, 1) = G (r, 0) (t, 0)))) →
      (∀ s : V6 → ZMod 2, ∑ r : V6, s r = 0 →
        ∃ (π : Equiv.Perm V6) (v : V6 → Fin 2),
          ∀ r t : V6, ∀ a b : Fin 2,
            G (π r, a + v r) (π t, b + v t) = G (r, a) (t, b) + s r + s t) →
      (∀ (v s : V6 → ZMod 2),
        (∀ r t : V6, ∀ a b : Fin 2,
          G (r, a + (if v r = 0 then 0 else 1)) (t, b + (if v t = 0 then 0 else 1)) =
            G (r, a) (t, b) + s r + s t) →
        ∑ r : V6, s r = 0) →
      False) :
    False := by
  have hdisj_xy : ∀ z, z ∈ orbSet A P x → z ∉ orbSet A P y := fun z hzx hzy =>
    hne (mkOrb_trans (mem_orbSet.mp hzx) (mkOrb_symm (mem_orbSet.mp hzy)))
  have hdisj_yx : ∀ z, z ∈ orbSet A P y → z ∉ orbSet A P x := fun z hzy hzx =>
    hdisj_xy z hzx hzy
  -- Step 1: Exact distance distribution around ANY z ∈ O_x!
  have hdist_Ox : ∀ z ∈ orbSet A P x,
      ((orbSet A P x).filter (fun u => hdist z u = 4)).card = 15 ∧
      ((orbSet A P x).filter (fun u => hdist z u = 8)).card = 15 ∧
      ((orbSet A P y).filter (fun u => hdist z u = 4)).card = 0 ∧
      (∀ u ∈ orbSet A P x, hdist z u = 0 ∨ hdist z u = 4 ∨ hdist z u = 8 ∨ hdist z u = 12) ∧
      32 * ((orbSet A P y).filter (fun u => hdist z u = 2)).card = 6 * (orbSet A P y).card := by
    intro z hz
    have hm4 := hM4 z
    have hny : z ∉ orbSet A P y := hdisj_xy z hz
    simp only [hz, hny, ↓reduceIte, sub_zero] at hm4
    have hpy : (0 : ℤ) < (orbSet A P y).card := by omega
    have hn4_ge : 15 ≤ ((orbSet A P x).filter (fun u => hdist z u = 4)).card := by
      have : (15 : ℤ) * (orbSet A P y).card ≤ (((orbSet A P x).filter (fun u => hdist z u = 4)).card : ℤ) * (orbSet A P y).card := by
        have hnn : (0 : ℤ) ≤ (((orbSet A P y).filter (fun u => hdist z u = 4)).card : ℤ) * (orbSet A P x).card := by positivity
        linarith
      have : (15 : ℤ) ≤ ((orbSet A P x).filter (fun u => hdist z u = 4)).card := by nlinarith
      omega
    let S0 := (orbSet A P x).filter (fun u => hdist z u = 0)
    let S4 := (orbSet A P x).filter (fun u => hdist z u = 4)
    let S8 := (orbSet A P x).filter (fun u => hdist z u = 8)
    let S12 := (orbSet A P x).filter (fun u => hdist z u = 12)
    have hS0 : S0.card = 1 := by
      have : S0 = {z} := by
        ext u; simp only [S0, Finset.mem_filter, Finset.mem_singleton, hdist_eq_zero_iff]
        exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hz, h.symm⟩⟩
      rw [this, Finset.card_singleton]
    have hS12 : S12.card = 1 := by
      have hz1 : (fun i => z i + 1) ∈ orbSet A P x := mem_orbSet.mpr (mkOrb_trans (mem_orbSet.mp hz) (mkOrb_add_one A P z))
      have : S12 = {fun i => z i + 1} := by
        ext u; simp only [S12, Finset.mem_filter, Finset.mem_singleton, hdist_eq_12_iff]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hz1, h⟩⟩
      rw [this, Finset.card_singleton]
    have hS8 : S8.card = S4.card := by
      refine Finset.card_bij (fun u _ => fun i => u i + 1) ?_ ?_ ?_
      · intro u hu; simp only [S8, S4, Finset.mem_filter, mem_orbSet] at hu ⊢
        exact ⟨mkOrb_trans hu.1 (mkOrb_add_one A P u), by rw [hdist_add_one, hu.2]⟩
      · intro u1 _ u2 _ h; ext i; exact add_right_cancel (congr_fun h i)
      · intro u hu; simp only [S8, S4, Finset.mem_filter, mem_orbSet] at hu ⊢
        refine ⟨fun i => u i + 1, ⟨mkOrb_trans hu.1 (mkOrb_add_one A P u), by rw [hdist_add_one, hu.2]⟩, ?_⟩
        ext i; simp [add_assoc, z2_add_self]
    have hd1 : Disjoint S0 S4 := Finset.disjoint_left.mpr fun u a b => by simp only [S0, S4, Finset.mem_filter] at a b; omega
    have hd2 : Disjoint (S0 ∪ S4) S8 := Finset.disjoint_left.mpr fun u a b => by simp only [Finset.mem_union, S0, S4, S8, Finset.mem_filter] at a b; omega
    have hd3 : Disjoint (S0 ∪ S4 ∪ S8) S12 := Finset.disjoint_left.mpr fun u a b => by simp only [Finset.mem_union, S0, S4, S8, S12, Finset.mem_filter] at a b; omega
    have hsub : S0 ∪ S4 ∪ S8 ∪ S12 ⊆ orbSet A P x := fun u hu => by
      simp only [Finset.mem_union, S0, S4, S8, S12, Finset.mem_filter] at hu
      rcases hu with (((h | h) | h) | h) <;> exact h.1
    have hucard : (S0 ∪ S4 ∪ S8 ∪ S12).card = 2 + 2 * S4.card := by
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1, hS0, hS12, hS8]; omega
    have hle := Finset.card_le_card hsub
    rw [hucard, hOx32] at hle
    change 15 ≤ S4.card at hn4_ge
    have hS4_eq : S4.card = 15 := by omega
    have hfull : S0 ∪ S4 ∪ S8 ∪ S12 = orbSet A P x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hucard, hS4_eq, hOx32])
    have hall : ∀ u ∈ orbSet A P x, hdist z u = 0 ∨ hdist z u = 4 ∨ hdist z u = 8 ∨ hdist z u = 12 := fun u hu => by
      rw [← hfull] at hu
      simp only [Finset.mem_union, S0, S4, S8, S12, Finset.mem_filter] at hu
      rcases hu with (((h | h) | h) | h)
      · exact Or.inl h.2
      · exact Or.inr (Or.inl h.2)
      · exact Or.inr (Or.inr (Or.inl h.2))
      · exact Or.inr (Or.inr (Or.inr h.2))
    have hn4y : ((orbSet A P y).filter (fun u => hdist z u = 4)).card = 0 := by
      change (S4.card : ℤ) * _ - _ = _ at hm4
      rw [hS4_eq, hOx32] at hm4
      push_cast at hm4
      omega
    have hn2x : ((orbSet A P x).filter (fun u => hdist z u = 2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu h2
      rcases hall u hu with h | h | h | h <;> omega
    have hm2 := hM2 z
    simp only [hz, hny, ↓reduceIte, sub_zero, hn2x, hOx32, Nat.cast_zero, zero_mul, zero_sub] at hm2
    exact ⟨hS4_eq, hS8.trans hS4_eq, hn4y, hall, by omega⟩
  -- Step 2: Define shifted code C = { u | x + u ∈ O_x }!
  let C : Finset Vec := (orbSet A P x).image (fun z => z + x)
  have hx_mem : x ∈ orbSet A P x := mem_orbSet.mpr (mkOrb_refl A P x)
  have hmem_C : ∀ u : Vec, u ∈ C ↔ (x + u) ∈ orbSet A P x := fun u => by
    simp only [C, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; rwa [vec_add_cancel_left]
    · intro h; exact ⟨x + u, h, vec_add_cancel_right x u⟩
  have hC_card : C.card = 32 := by
    rw [Finset.card_image_of_injective _ (fun a b h => add_right_cancel h), hOx32]
  have hC_mod4 : ∀ u ∈ C, hwt u = 0 ∨ hwt u = 4 ∨ hwt u = 8 ∨ hwt u = 12 := fun u hu => by
    have h := (hdist_Ox x hx_mem).2.2.2.1 (x + u) ((hmem_C u).mp hu)
    have hd : hdist x (x + u) = hwt u := by
      rw [hdist_eq_hwt_add, add_comm x u, vec_add_cancel_left]
    rwa [hd] at h
  have hC_add_mod4 : ∀ u ∈ C, ∀ v ∈ C, hwt (u + v) % 4 = 0 := fun u hu v hv => by
    have h := (hdist_Ox (x + u) ((hmem_C u).mp hu)).2.2.2.1 (x + v) ((hmem_C v).mp hv)
    have hd : hdist (x + u) (x + v) = hwt (u + v) := by
      rw [hdist_eq_hwt_add]; congr 1; ext i
      calc (x + u + (x + v)) i = (x i + x i) + (u i + v i) := by simp only [Pi.add_apply]; ring
        _ = (u + v) i := by rw [z2_add_self, zero_add]; rfl
    rw [hd] at h
    rcases h with h | h | h | h <;> omega
  have hC_dot0 : ∀ u ∈ C, ∀ v ∈ C, dot2 u v = 0 := fun u hu v hv =>
    dot2_eq_zero_of_mod4
      (by rcases hC_mod4 u hu with h | h | h | h <;> omega)
      (by rcases hC_mod4 v hv with h | h | h | h <;> omega)
      (hC_add_mod4 u hu v hv)
  -- Step 3: Every weight-2 vector in O_y - x is a clone pair of C!
  let clonePairs : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun ij : V × V => ij.1 < ij.2 ∧ ∀ u ∈ C, u ij.1 = u ij.2)
  let ePair (i j : V) : Vec := fun k => if k = i ∨ k = j then 1 else 0
  have hePair_wt : ∀ i j : V, i ≠ j → hwt (ePair i j) = 2 := fun i j hij => by
    have hset : Finset.univ.filter (fun k : V => ePair i j k ≠ 0) = {i, j} := by
      ext k; simp only [ePair, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      by_cases h : k = i ∨ k = j <;> simp [h]
    simp only [hwt, hset, Finset.card_pair hij]
  have hOy2_to_clone : ∀ i j : V, i < j → (x + ePair i j) ∈ orbSet A P y → (i, j) ∈ clonePairs := by
    intro i j hij hy_mem
    simp only [clonePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    refine ⟨hij, fun u hu => ?_⟩
    have hwt4_eq : ∀ w ∈ C, hwt w = 4 → w i = w j := fun w hw hwt4 => by
      by_contra hne_ij
      have h11 : (Finset.univ.filter (fun k : V => w k = 1 ∧ ePair i j k = 1)).card = 1 := by
        rcases z2_cases (w i) with hi | hi <;> rcases z2_cases (w j) with hj | hj
        · exact absurd (hi.trans hj.symm) hne_ij
        · have : Finset.univ.filter (fun k : V => w k = 1 ∧ ePair i j k = 1) = {j} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ePair]
            constructor
            · rintro ⟨hwk, hek⟩
              by_cases hki : k = i
              · rw [hki, hi] at hwk; exact absurd hwk (by decide)
              · by_cases hkj : k = j; exact hkj; simp [hki, hkj] at hek
            · rintro rfl; exact ⟨hj, by simp⟩
          rw [this, Finset.card_singleton]
        · have : Finset.univ.filter (fun k : V => w k = 1 ∧ ePair i j k = 1) = {i} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ePair]
            constructor
            · rintro ⟨hwk, hek⟩
              by_cases hki : k = i; exact hki
              · by_cases hkj : k = j
                · rw [hkj, hj] at hwk; exact absurd hwk (by decide)
                · simp [hki, hkj] at hek
            · rintro rfl; exact ⟨hi, by simp⟩
          rw [this, Finset.card_singleton]
        · exact absurd (hi.trans hj.symm) hne_ij
      have hadd := hwt_add_eq w (ePair i j)
      rw [hwt4, hePair_wt i j (ne_of_lt hij), h11] at hadd
      have hd4 : hdist (x + w) (x + ePair i j) = 4 := by
        rw [hdist_eq_hwt_add]
        have heq : (x + w) + (x + ePair i j) = w + ePair i j := by
          ext k; simp only [Pi.add_apply]
          calc x k + w k + (x k + ePair i j k) = (x k + x k) + (w k + ePair i j k) := by ring
            _ = w k + ePair i j k := by rw [z2_add_self, zero_add]
        rw [heq]; omega
      have hzero := (hdist_Ox (x + w) ((hmem_C w).mp hw)).2.2.1
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
      exact hzero hy_mem hd4
    rcases hC_mod4 u hu with h0 | h4 | h8 | h12
    · have hu0 : u = 0 := by
        have := (hdist_eq_zero_iff u 0).mp (by simpa [hdist, hwt] using h0)
        exact this
      simp [hu0]
    · exact hwt4_eq u hu h4
    · let u1 : Vec := fun k => u k + 1
      have hu1_C : u1 ∈ C := by
        rw [hmem_C]
        have heq : x + u1 = fun k => (x + u) k + 1 := by ext k; simp [u1, add_assoc]
        rw [heq]; exact mem_orbSet.mpr (mkOrb_trans (mem_orbSet.mp ((hmem_C u).mp hu)) (mkOrb_add_one A P (x + u)))
      have hu1_wt : hwt u1 = 4 := by
        have h1 : hdist 0 u1 = 12 - hdist 0 u := hdist_add_one 0 u
        have h2 : hdist 0 u = hwt u := by rw [hdist_eq_hwt_add, zero_add]
        have h3 : hdist 0 u1 = hwt u1 := by rw [hdist_eq_hwt_add, zero_add]
        omega
      have heq := hwt4_eq u1 hu1_C hu1_wt
      exact add_right_cancel heq
    · have hu1 : u = fun _ => 1 := by
        have := (hdist_eq_12_iff 0 u).mp (by rw [hdist_eq_hwt_add, zero_add]; exact h12)
        simpa using this
      simp [hu1]
  -- Count: 6 ≤ n2(x, O_y) ≤ clonePairs.card!
  have hn2_ge6 : 6 ≤ ((orbSet A P y).filter (fun u => hdist x u = 2)).card := by
    have h := (hdist_Ox x hx_mem).2.2.2.2
    omega
  have hn2_le_clone : ((orbSet A P y).filter (fun u => hdist x u = 2)).card ≤ clonePairs.card := by
    have hsub : ((orbSet A P y).filter (fun u => hdist x u = 2)) ⊆
        clonePairs.image (fun ij => x + ePair ij.1 ij.2) := by
      intro w hw
      simp only [Finset.mem_filter] at hw
      have hcard2 : (Finset.univ.filter (fun k : V => x k ≠ w k)).card = 2 := hw.2
      rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab, hset⟩
      have hpair_eq : ∀ i j : V, ({i, j} : Finset V) = Finset.univ.filter (fun k : V => x k ≠ w k) →
          w = x + ePair i j := fun i j hfe => by
        ext k
        have hk := congr_arg (fun s => k ∈ s) hfe
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_cases h : k = i ∨ k = j
        · have hne_k : x k ≠ w k := hk.mp h
          simp only [Pi.add_apply, ePair, if_pos h]
          rcases z2_cases (x k) with hx | hx <;> rcases z2_cases (w k) with hw' | hw' <;>
            simp [hx, hw', show (1 : ZMod 2) + 1 = 0 from rfl] at hne_k ⊢
        · have heq_k : x k = w k := not_not.mp (fun hn => h (hk.mpr hn))
          simp only [Pi.add_apply, ePair, if_neg h, add_zero]; exact heq_k.symm
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · have hw_eq : w = x + ePair a b := hpair_eq a b hset.symm
        exact Finset.mem_image.mpr ⟨(a, b), hOy2_to_clone a b hlt (hw_eq ▸ hw.1), hw_eq.symm⟩
      · have hw_eq : w = x + ePair b a := hpair_eq b a (by rw [Finset.pair_comm]; exact hset.symm)
        exact Finset.mem_image.mpr ⟨(b, a), hOy2_to_clone b a hlt (hw_eq ▸ hw.1), hw_eq.symm⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- Step 4: C is a 5-dimensional linear subspace of Vec (C = W = span C)!
  let W : Submodule (ZMod 2) Vec := Submodule.span (ZMod 2) (C : Set Vec)
  have hW_props : ∀ w ∈ W, hwt w % 4 = 0 ∧ ∀ u ∈ W, dot2 w u = 0 := by
    have hdot_W : ∀ u ∈ W, ∀ v ∈ W, dot2 u v = 0 := by
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ∀ v ∈ W, dot2 u v = 0)
        (fun a ha v hv => ?_) (fun v _ => by simp [dot2])
        (fun a b _ _ ha hb v hv => by
          have : dot2 (a + b) v = dot2 a v + dot2 b v := by
            simp only [dot2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          rw [this, ha v hv, hb v hv, add_zero])
        (fun c a _ ha v hv => by
          have : dot2 (c • a) v = c * dot2 a v := by
            simp only [dot2, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
          rw [this, ha v hv, mul_zero]) hu
      refine Submodule.span_induction (p := fun v _ => dot2 a v = 0)
        (fun b hb => hC_dot0 a ha b hb) (by simp [dot2])
        (fun b c _ _ hb hc => by
          have : dot2 a (b + c) = dot2 a b + dot2 a c := by
            simp only [dot2, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          rw [this, hb, hc, add_zero])
        (fun c b _ hb => by
          have : dot2 a (c • b) = c * dot2 a b := by
            simp only [dot2, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]
          rw [this, hb, mul_zero]) hv
    intro w hw
    refine ⟨?_, hdot_W w hw⟩
    refine Submodule.span_induction (p := fun w _ => hwt w % 4 = 0)
      (fun a ha => by rcases hC_mod4 a ha with h | h | h | h <;> omega)
      (by simp [hwt])
      (fun a b ha hb hwa hwb => hwt_add_mod4 hwa hwb (hdot_W a ha b hb))
      (fun c a _ hwa => by
        rcases z2_cases c with rfl | rfl
        · simp [hwt]
        · simpa using hwa) hw
  have hW_finrank_le5 : Module.finrank (ZMod 2) W ≤ 5 := by
    -- Pick a clone pair (i0, j0) from clonePairs (card ≥ 6 ≥ 1)!
    have hcp_pos : 0 < clonePairs.card := by omega
    rcases Finset.card_pos.mp hcp_pos with ⟨⟨i0, j0⟩, hcp0⟩
    simp only [clonePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hcp0
    let dotMap : Vec →ₗ[ZMod 2] Module.Dual (ZMod 2) Vec :=
      { toFun := fun v =>
          { toFun := fun u => dot2 u v
            map_add' := fun u1 u2 => by simp only [dot2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c u => by simp only [dot2, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
        map_add' := fun v1 v2 => by
          apply LinearMap.ext; intro u; change dot2 u (v1 + v2) = dot2 u v1 + dot2 u v2
          simp only [dot2, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          apply LinearMap.ext; intro u; change dot2 u (c • v) = c * dot2 u v
          simp only [dot2, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum] }
    have hdot_inj : Function.Injective dotMap := by
      intro v1 v2 h
      ext k
      have hk := congr_arg (fun f => f (Pi.single k 1)) h
      change dot2 (Pi.single k 1) v1 = dot2 (Pi.single k 1) v2 at hk
      have hsum : ∀ v : Vec, dot2 (Pi.single k (1 : ZMod 2)) v = v k := fun v => by
        simp only [dot2]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [Pi.single_eq_of_ne hik]
        · intro hk'; exact absurd (Finset.mem_univ k) hk'
      rwa [hsum, hsum] at hk
    let dotEquiv : Vec ≃ₗ[ZMod 2] Module.Dual (ZMod 2) Vec :=
      LinearEquiv.ofBijective dotMap
        ⟨hdot_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hdot_inj⟩
    let W_ann : Submodule (ZMod 2) Vec := W.dualAnnihilator.comap dotEquiv.toLinearMap
    have hW_le_ann : W ≤ W_ann := by
      intro v hv
      rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
      intro u hu
      exact (hW_props u hu).2 v hv
    have he_mem_ann : ePair i0 j0 ∈ W_ann := by
      rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
      intro u hu
      refine Submodule.span_induction (p := fun u _ => dotEquiv (ePair i0 j0) u = 0)
        (fun a ha => ?_) (by simp [dotEquiv, dotMap, dot2])
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hu
      change dot2 a (ePair i0 j0) = 0
      simp only [dot2, ePair]
      have hsub_sum : ∑ k : V, a k * (if k = i0 ∨ k = j0 then (1 : ZMod 2) else 0) =
          ∑ k : V, if k = i0 ∨ k = j0 then a k else 0 := Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [hsub_sum]
      have hflt : Finset.univ.filter (fun k : V => k = i0 ∨ k = j0) = {i0, j0} := by ext k; simp
      rw [← Finset.sum_filter, hflt, Finset.sum_pair (ne_of_lt hcp0.1), hcp0.2 a ha, z2_add_self]
    have he_not_W : ePair i0 j0 ∉ W := fun hmem => by
      have h4 := (hW_props (ePair i0 j0) hmem).1
      rw [hePair_wt i0 j0 (ne_of_lt hcp0.1)] at h4
      omega
    have hW_lt_ann : W < W_ann := lt_of_le_of_ne hW_le_ann fun h => he_not_W (h ▸ he_mem_ann)
    have hlt := Submodule.finrank_lt_finrank_of_lt hW_lt_ann
    have hann_rank : Module.finrank (ZMod 2) W_ann = Module.finrank (ZMod 2) W.dualAnnihilator := by
      let eqAnn : W_ann ≃ₗ[ZMod 2] W.dualAnnihilator :=
        { toFun := fun v => ⟨dotEquiv v.val, v.prop⟩
          invFun := fun f => ⟨dotEquiv.symm f.val, by
            change dotEquiv (dotEquiv.symm f.val) ∈ W.dualAnnihilator
            simp [f.prop]⟩
          map_add' := fun a b => Subtype.ext (dotEquiv.map_add a.val b.val)
          map_smul' := fun c a => Subtype.ext (dotEquiv.map_smul c a.val)
          left_inv := fun v => Subtype.ext (dotEquiv.symm_apply_apply v.val)
          right_inv := fun f => Subtype.ext (dotEquiv.apply_symm_apply f.val) }
      exact eqAnn.finrank_eq
    have hsum12 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rw [Module.finrank_fin_fun] at hsum12
    omega
  -- Step 5: Since C ⊆ W and |W| ≤ 32 = |C|, C = W!
  have hC_eq_W : ∀ u : Vec, u ∈ C ↔ u ∈ W := by
    have hW_card : (W : Set Vec).toFinset.card ≤ 32 := by
      have h1 : Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
        rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]
      have h2 : (W : Set Vec).toFinset.card = Nat.card W := by
        rw [Nat.card_eq_fintype_card]; simp [Set.toFinset_card]
      rw [h2, h1]
      exact (Nat.pow_le_pow_right (by omega) hW_finrank_le5).trans (by norm_num)
    have hsub : C ⊆ (W : Set Vec).toFinset := fun u hu => Set.mem_toFinset.mpr (Submodule.subset_span hu)
    have heq : C = (W : Set Vec).toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro u; rw [heq, Set.mem_toFinset]; rfl
  -- Step 6: Double-count ∑_{i<j} #{u ∈ C | u i ≠ u j} = 960 = 16 * (66 - clonePairs.card) => clonePairs.card = 6!
  let allPairs : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter (fun ij : V × V => ij.1 < ij.2)
  have hallPairs_card : allPairs.card = 66 := by
    convert fin12_pairs_lt_card using 2
  have hbal : ∀ ij ∈ allPairs,
      (C.filter (fun u => u ij.1 ≠ u ij.2)).card = if ij ∈ clonePairs then 0 else 16 := by
    intro ⟨i, j⟩ hij
    have hlt : i < j := (Finset.mem_filter.mp hij).2
    by_cases hcl : (i, j) ∈ clonePairs
    · rw [if_pos hcl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu; exact not_not.mpr ((Finset.mem_filter.mp hcl).2.2 u hu)
    · rw [if_neg hcl]
      have hex : ∃ u0 ∈ C, u0 i ≠ u0 j := by
        by_contra h; push Not at h
        exact hcl (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, h⟩)
      rcases hex with ⟨u0, hu0, hu0ne⟩
      have heq_part : (C.filter (fun u => u i ≠ u j)).card = (C.filter (fun u => u i = u j)).card := by
        refine Finset.card_bij (fun u _ => u + u0) ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_filter] at hu ⊢
          refine ⟨(hC_eq_W _).mpr (W.add_mem ((hC_eq_W _).mp hu.1) ((hC_eq_W _).mp hu0)), ?_⟩
          simp only [Pi.add_apply]
          rcases z2_cases (u i) with a | a <;> rcases z2_cases (u j) with b | b <;>
          rcases z2_cases (u0 i) with c | c <;> rcases z2_cases (u0 j) with d | d <;>
          simp [a, b, c, d, z2_add_self] at hu hu0ne ⊢
        · intro u1 _ u2 _ h; exact add_right_cancel h
        · intro u hu; simp only [Finset.mem_filter] at hu ⊢
          refine ⟨u + u0, ⟨(hC_eq_W _).mpr (W.add_mem ((hC_eq_W _).mp hu.1) ((hC_eq_W _).mp hu0)), ?_⟩,
            by ext k; simp [add_assoc, z2_add_self]⟩
          simp only [Pi.add_apply]
          rcases z2_cases (u i) with a | a <;> rcases z2_cases (u j) with b | b <;>
          rcases z2_cases (u0 i) with c | c <;> rcases z2_cases (u0 j) with d | d <;>
          simp [a, b, c, d, z2_add_self] at hu hu0ne ⊢
      have htot := Finset.card_filter_add_card_filter_not (s := C) (p := fun u : Vec => u i = u j)
      have hfilt_eq : C.filter (fun u => ¬ u i = u j) = C.filter (fun u => u i ≠ u j) := by ext u; simp
      rw [hfilt_eq, hC_card] at htot
      change (C.filter (fun u => u i ≠ u j)).card = 16
      omega
  have hdc_lhs : ∑ ij ∈ allPairs, (C.filter (fun u => u ij.1 ≠ u ij.2)).card = 16 * (66 - clonePairs.card) := by
    have hsub : clonePairs ⊆ allPairs := fun ij h => by
      simp only [clonePairs, allPairs, Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩
    rw [Finset.sum_congr rfl hbal, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, smul_eq_mul, mul_comm]
    have hflt : allPairs.filter (fun ij => ij ∉ clonePairs) = allPairs \ clonePairs := by
      ext ij; simp [Finset.mem_sdiff]
    rw [hflt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hallPairs_card]
  have hdc_rhs : ∑ ij ∈ allPairs, (C.filter (fun u => u ij.1 ≠ u ij.2)).card = 960 := by
    have hswap : ∑ ij ∈ allPairs, (C.filter (fun u => u ij.1 ≠ u ij.2)).card =
        ∑ u ∈ C, (allPairs.filter (fun ij => u ij.1 ≠ u ij.2)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hper_u : ∀ u ∈ C, (allPairs.filter (fun ij => u ij.1 ≠ u ij.2)).card = hwt u * (12 - hwt u) := by
      intro u _
      let S1 := Finset.univ.filter (fun i : V => u i ≠ 0)
      let S0 := Finset.univ.filter (fun i : V => u i = 0)
      have hS0 : S0.card = 12 - hwt u := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (p := fun i : V => u i ≠ 0)
        simp only [Finset.card_univ, Fintype.card_fin, not_not] at htot
        change hwt u + S0.card = 12 at htot; omega
      have hbij : (allPairs.filter (fun ij => u ij.1 ≠ u ij.2)).card = (S1 ×ˢ S0).card := by
        refine Finset.card_bij (fun ij _ => if u ij.1 ≠ 0 then (ij.1, ij.2) else (ij.2, ij.1)) ?_ ?_ ?_
        · intro ⟨a, b⟩ h
          simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, S1, S0] at h ⊢
          rcases z2_cases (u a) with ha | ha <;> rcases z2_cases (u b) with hb | hb <;> simp [ha, hb] at h ⊢
        · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
          simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
          split_ifs at heq with c1 c2 c2
          · simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 heq.2
          · simp only [Prod.mk.injEq] at heq; exfalso; exact lt_asymm h1.1 (by rw [heq.1, heq.2]; exact h2.1)
          · simp only [Prod.mk.injEq] at heq; exfalso; exact lt_asymm h1.1 (by rw [heq.1, heq.2]; exact h2.1)
          · simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
        · intro ⟨a, b⟩ h
          simp only [S1, S0, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h
          have hne_ab : a ≠ b := fun he => h.1 (he ▸ h.2)
          rcases lt_or_gt_of_ne hne_ab with hlt | hlt
          · refine ⟨(a, b), ?_, by simp [h.1]⟩
            simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact ⟨hlt, fun he => h.1 (he.trans h.2)⟩
          · refine ⟨(b, a), ?_, by simp [h.2]⟩
            simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact ⟨hlt, fun he => h.1 (he.symm.trans h.2)⟩
      rw [hbij, Finset.card_product, hS0]; rfl
    rw [Finset.sum_congr rfl hper_u]
    -- Count: 15 of wt 4 (each gives 32), 15 of wt 8 (each gives 32), 1 of wt 0 (0), 1 of wt 12 (0)!
    have hval32 : ∀ u ∈ C, hwt u * (12 - hwt u) = if hwt u = 4 ∨ hwt u = 8 then 32 else 0 := fun u hu => by
      rcases hC_mod4 u hu with h | h | h | h <;> simp [h]
    rw [Finset.sum_congr rfl hval32, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have hcard30 : (C.filter (fun u => hwt u = 4 ∨ hwt u = 8)).card = 30 := by
      have hdisj : Disjoint (C.filter (fun u => hwt u = 4)) (C.filter (fun u => hwt u = 8)) :=
        Finset.disjoint_left.mpr fun u a b => by simp only [Finset.mem_filter] at a b; omega
      have hun : C.filter (fun u => hwt u = 4 ∨ hwt u = 8) =
          C.filter (fun u => hwt u = 4) ∪ C.filter (fun u => hwt u = 8) := by ext u; simp [and_or_left]
      have hc4 : (C.filter (fun u => hwt u = 4)).card = 15 := by
        rw [← (hdist_Ox x hx_mem).1]
        refine Finset.card_bij (fun u _ => x + u) ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_filter] at hu ⊢
          refine ⟨(hmem_C u).mp hu.1, ?_⟩
          rw [hdist_eq_hwt_add, add_comm x u, vec_add_cancel_left]; exact hu.2
        · intro u1 _ u2 _ h; exact add_left_cancel h
        · intro z hz; simp only [Finset.mem_filter] at hz ⊢
          refine ⟨z + x, ⟨(hmem_C _).mpr (by rw [vec_add_cancel_left]; exact hz.1), ?_⟩, vec_add_cancel_left x z⟩
          rw [← hdist_eq_hwt_add, hdist_symm]; exact hz.2
      have hc8 : (C.filter (fun u => hwt u = 8)).card = 15 := by
        rw [← (hdist_Ox x hx_mem).2.1]
        refine Finset.card_bij (fun u _ => x + u) ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_filter] at hu ⊢
          refine ⟨(hmem_C u).mp hu.1, ?_⟩
          rw [hdist_eq_hwt_add, add_comm x u, vec_add_cancel_left]; exact hu.2
        · intro u1 _ u2 _ h; exact add_left_cancel h
        · intro z hz; simp only [Finset.mem_filter] at hz ⊢
          refine ⟨z + x, ⟨(hmem_C _).mpr (by rw [vec_add_cancel_left]; exact hz.1), ?_⟩, vec_add_cancel_left x z⟩
          rw [← hdist_eq_hwt_add, hdist_symm]; exact hz.2
      rw [hun, Finset.card_union_of_disjoint hdisj, hc4, hc8]
    rw [hcard30]
  have hclone_eq6 : clonePairs.card = 6 := by omega
  have hn2_eq6 : ((orbSet A P y).filter (fun u => hdist x u = 2)).card = 6 := by omega
  have hOy32 : (orbSet A P y).card = 32 := by
    have h := (hdist_Ox x hx_mem).2.2.2.2
    rw [hn2_eq6] at h; omega
  -- Step 7: EVERY clone pair (i, j) has x + ePair i j ∈ O_y, AND |O_y| = 32 forces no distance-2 pair in O_y!
  have hclone_in_Oy : ∀ ij ∈ clonePairs, (x + ePair ij.1 ij.2) ∈ orbSet A P y := by
    have hsub : clonePairs.image (fun ij => x + ePair ij.1 ij.2) ⊇
        (orbSet A P y).filter (fun u => hdist x u = 2) := by
      intro w hw; simp only [Finset.mem_filter] at hw
      rcases Finset.card_eq_two.mp hw.2 with ⟨a, b, hab, hset⟩
      have hpair_eq : ∀ i j : V, ({i, j} : Finset V) = Finset.univ.filter (fun k : V => x k ≠ w k) →
          w = x + ePair i j := fun i j hfe => by
        ext k
        have hk := congr_arg (fun s => k ∈ s) hfe
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_cases h : k = i ∨ k = j
        · have hne_k : x k ≠ w k := hk.mp h
          simp only [Pi.add_apply, ePair, if_pos h]
          rcases z2_cases (x k) with hx | hx <;> rcases z2_cases (w k) with hw' | hw' <;>
            simp [hx, hw', show (1 : ZMod 2) + 1 = 0 from rfl] at hne_k ⊢
        · have heq_k : x k = w k := not_not.mp (fun hn => h (hk.mpr hn))
          simp only [Pi.add_apply, ePair, if_neg h, add_zero]; exact heq_k.symm
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · have hw_eq : w = x + ePair a b := hpair_eq a b hset.symm
        exact Finset.mem_image.mpr ⟨(a, b), hOy2_to_clone a b hlt (hw_eq ▸ hw.1), hw_eq.symm⟩
      · have hw_eq : w = x + ePair b a := hpair_eq b a (by rw [Finset.pair_comm]; exact hset.symm)
        exact Finset.mem_image.mpr ⟨(b, a), hOy2_to_clone b a hlt (hw_eq ▸ hw.1), hw_eq.symm⟩
    have him_eq : clonePairs.image (fun ij => x + ePair ij.1 ij.2) =
        (orbSet A P y).filter (fun u => hdist x u = 2) :=
      (Finset.eq_of_subset_of_card_le hsub (by
        calc (clonePairs.image (fun ij => x + ePair ij.1 ij.2)).card ≤ clonePairs.card := Finset.card_image_le
          _ = 6 := hclone_eq6
          _ = ((orbSet A P y).filter (fun u => hdist x u = 2)).card := hn2_eq6.symm)).symm
    intro ij hij
    have hmem : x + ePair ij.1 ij.2 ∈ (orbSet A P y).filter (fun u => hdist x u = 2) :=
      him_eq ▸ Finset.mem_image_of_mem _ hij
    exact (Finset.mem_filter.mp hmem).1
  have hOy_no_dist2 : ∀ w1 ∈ orbSet A P y, ∀ w2 ∈ orbSet A P y, hdist w1 w2 ≠ 2 := by
    intro w1 hw1 w2 hw2 hd2
    -- Apply M4 to w1 ∈ O_y (using n4(w1, O_x) = 0) and then |O_y| = 32 forces all distances in O_y to be ∈ {0,4,8,12}!
    have hn4x : ((orbSet A P x).filter (fun u => hdist w1 u = 4)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hd4
      have hz := (hdist_Ox u hu).2.2.1
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
      exact hz hw1 (by rwa [hdist_symm])
    have hm4 := hM4 w1
    have hnx : w1 ∉ orbSet A P x := hdisj_yx w1 hw1
    simp only [hw1, hnx, ↓reduceIte, zero_sub, hn4x, Nat.cast_zero, zero_mul, hOx32] at hm4
    have hn4y : ((orbSet A P y).filter (fun u => hdist w1 u = 4)).card = 15 := by omega
    let T0 := (orbSet A P y).filter (fun u => hdist w1 u = 0)
    let T4 := (orbSet A P y).filter (fun u => hdist w1 u = 4)
    let T8 := (orbSet A P y).filter (fun u => hdist w1 u = 8)
    let T12 := (orbSet A P y).filter (fun u => hdist w1 u = 12)
    have hT0 : T0.card = 1 := by
      have : T0 = {w1} := by
        ext u; simp only [T0, Finset.mem_filter, Finset.mem_singleton, hdist_eq_zero_iff]
        exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hw1, h.symm⟩⟩
      rw [this, Finset.card_singleton]
    have hT12 : T12.card = 1 := by
      have hw11 : (fun i => w1 i + 1) ∈ orbSet A P y := mem_orbSet.mpr (mkOrb_trans (mem_orbSet.mp hw1) (mkOrb_add_one A P w1))
      have : T12 = {fun i => w1 i + 1} := by
        ext u; simp only [T12, Finset.mem_filter, Finset.mem_singleton, hdist_eq_12_iff]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hw11, h⟩⟩
      rw [this, Finset.card_singleton]
    have hT8 : T8.card = 15 := by
      rw [← hn4y]
      refine Finset.card_bij (fun u _ => fun i => u i + 1) ?_ ?_ ?_
      · intro u hu; simp only [T8, Finset.mem_filter, mem_orbSet] at hu ⊢
        exact ⟨mkOrb_trans hu.1 (mkOrb_add_one A P u), by rw [hdist_add_one, hu.2]⟩
      · intro u1 _ u2 _ h; ext i; exact add_right_cancel (congr_fun h i)
      · intro u hu; simp only [T8, Finset.mem_filter, mem_orbSet] at hu ⊢
        refine ⟨fun i => u i + 1, ⟨mkOrb_trans hu.1 (mkOrb_add_one A P u), by rw [hdist_add_one, hu.2]⟩, ?_⟩
        ext i; simp [add_assoc, z2_add_self]
    have hd1 : Disjoint T0 T4 := Finset.disjoint_left.mpr fun u a b => by simp only [T0, T4, Finset.mem_filter] at a b; omega
    have hd2' : Disjoint (T0 ∪ T4) T8 := Finset.disjoint_left.mpr fun u a b => by simp only [Finset.mem_union, T0, T4, T8, Finset.mem_filter] at a b; omega
    have hd3 : Disjoint (T0 ∪ T4 ∪ T8) T12 := Finset.disjoint_left.mpr fun u a b => by simp only [Finset.mem_union, T0, T4, T8, T12, Finset.mem_filter] at a b; omega
    have hsub : T0 ∪ T4 ∪ T8 ∪ T12 ⊆ orbSet A P y := fun u hu => by
      simp only [Finset.mem_union, T0, T4, T8, T12, Finset.mem_filter] at hu
      rcases hu with (((h | h) | h) | h) <;> exact h.1
    have hfull : T0 ∪ T4 ∪ T8 ∪ T12 = orbSet A P y :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2',
          Finset.card_union_of_disjoint hd1, hT0, hT12, hT8, hn4y, hOy32])
    rw [← hfull] at hw2
    simp only [Finset.mem_union, T0, T4, T8, T12, Finset.mem_filter] at hw2
    rcases hw2 with (((h | h) | h) | h) <;> omega
  -- Step 8: No clone class has size ≥ 3 => 6 disjoint pairs (bijection e : V6 × Fin 2 ≃ V)!
  have hno3 : ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k →
      (∀ u ∈ C, u i = u j) → (∀ u ∈ C, u i = u k) → False := by
    intro i j k hij hik hjk hRij hRik
    have hmem_pair : ∀ a b : V, a ≠ b → (∀ u ∈ C, u a = u b) → (x + ePair a b) ∈ orbSet A P y := fun a b hab hR => by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact hclone_in_Oy (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hR⟩)
      · have heq : ePair a b = ePair b a := by ext t; simp [ePair, or_comm]
        rw [heq]
        exact hclone_in_Oy (b, a) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, fun u hu => (hR u hu).symm⟩)
    have h1 := hmem_pair i j hij hRij
    have h2 := hmem_pair i k hik hRik
    have hd2 : hdist (x + ePair i j) (x + ePair i k) = 2 := by
      rw [hdist_eq_hwt_add]
      have heq : (x + ePair i j) + (x + ePair i k) = ePair j k := by
        ext t
        have hxt : ((x + ePair i j) + (x + ePair i k)) t = ePair i j t + ePair i k t := by
          simp only [Pi.add_apply]
          calc x t + ePair i j t + (x t + ePair i k t) = (x t + x t) + (ePair i j t + ePair i k t) := by ring
            _ = ePair i j t + ePair i k t := by rw [z2_add_self, zero_add]
        rw [hxt]
        simp only [ePair]
        by_cases hti : t = i
        · subst hti; simp [hij, hik, z2_add_self]
        · by_cases htj : t = j
          · subst htj; simp [hti, hjk]
          · by_cases htk : t = k
            · subst htk; simp [hti, htj]
            · simp [hti, htj, htk]
      rw [heq]; exact hePair_wt j k hjk
    exact hOy_no_dist2 _ h1 _ h2 hd2
  rcases six_pairs_equiv_of_clone_rel (fun i j => ∀ u ∈ C, u i = u j)
    (fun _ _ _ => rfl) (fun _ _ h u hu => (h u hu).symm) (fun _ _ _ h1 h2 u hu => (h1 u hu).trans (h2 u hu))
    hno3 (by convert hclone_eq6) with ⟨e, he_clone⟩
  -- Step 9: C is literally the 6-pair even code!
  let evenCode : Finset Vec :=
    Finset.univ.filter (fun u : Vec => (∀ r : V6, u (e (r, 0)) = u (e (r, 1))) ∧ ∑ r : V6, u (e (r, 0)) = 0)
  have hC_sub_even : C ⊆ evenCode := by
    intro u hu
    simp only [evenCode, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpair : ∀ r : V6, u (e (r, 0)) = u (e (r, 1)) := fun r =>
      ((he_clone (e (r, 0)) (e (r, 1))).mpr (by simp)) u hu
    refine ⟨hpair, ?_⟩
    have hwt2 : hwt u = 2 * (Finset.univ.filter (fun r : V6 => u (e (r, 0)) = 1)).card := by
      have h1 : hwt u = (Finset.univ.filter (fun p : V6 × Fin 2 => u (e p) ≠ 0)).card := by
        simp only [hwt]
        refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply] at hi ⊢; exact hi
        · intro a _ b _ h; exact e.symm.injective h
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨e p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp, e.symm_apply_apply p⟩
      have h2 : Finset.univ.filter (fun p : V6 × Fin 2 => u (e p) ≠ 0) =
          (Finset.univ.filter (fun r : V6 => u (e (r, 0)) = 1)) ×ˢ (Finset.univ : Finset (Fin 2)) := by
        ext ⟨r, a⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
        have ha : u (e (r, a)) = u (e (r, 0)) := by fin_cases a; rfl; exact (hpair r).symm
        rw [ha]; rcases z2_cases (u (e (r, 0))) with h | h <;> simp [h]
      rw [h1, h2, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    have hmod4 : hwt u % 4 = 0 := by rcases hC_mod4 u hu with h | h | h | h <;> omega
    have hev : (Finset.univ.filter (fun r : V6 => u (e (r, 0)) = 1)).card % 2 = 0 := by omega
    have hsum : ∑ r : V6, u (e (r, 0)) = ((Finset.univ.filter (fun r : V6 => u (e (r, 0)) = 1)).card : ZMod 2) := by
      have : ∀ r : V6, u (e (r, 0)) = if u (e (r, 0)) = 1 then (1 : ZMod 2) else 0 := fun r => by
        rcases z2_cases (u (e (r, 0))) with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun r _ => this r, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, ZMod.natCast_eq_zero_iff]; omega
  have heven_card : evenCode.card = 32 := by
    let mkU : (Fin 5 → ZMod 2) → Vec := fun f i =>
      let r := (e.symm i).1
      if h : r.val = 5 then ∑ k : Fin 5, f k else f ⟨r.val, by have := r.isLt; omega⟩
    have hbij : Finset.univ.image mkU = evenCode := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, evenCode, Finset.mem_filter]
      constructor
      · rintro ⟨f, rfl⟩
        refine ⟨fun r => by simp [mkU], ?_⟩
        rw [Fin.sum_univ_six]
        simp only [mkU, Equiv.symm_apply_apply]
        change f 0 + f 1 + f 2 + f 3 + f 4 + ∑ k : Fin 5, f k = 0
        rw [Fin.sum_univ_five]
        have := z2_add_self (f 0 + f 1 + f 2 + f 3 + f 4)
        simpa [add_assoc] using this
      · rintro ⟨hpair, hsum⟩
        refine ⟨fun k => u (e (⟨k.val, by omega⟩, 0)), ?_⟩
        ext i
        have hi := e.apply_symm_apply i
        rcases hr : e.symm i with ⟨r, a⟩
        have hua : u i = u (e (r, 0)) := by
          rw [← hi, hr]; fin_cases a; rfl; exact (hpair r).symm
        rw [hua]; simp only [mkU, hr]
        fin_cases r
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rw [Fin.sum_univ_six] at hsum
          change ∑ k : Fin 5, u (e (⟨k.val, by omega⟩, 0)) = u (e (5, 0))
          rw [Fin.sum_univ_five]
          change u (e (0, 0)) + u (e (1, 0)) + u (e (2, 0)) + u (e (3, 0)) + u (e (4, 0)) = u (e (5, 0))
          have h1 : (u (e (0, 0)) + u (e (1, 0)) + u (e (2, 0)) + u (e (3, 0)) + u (e (4, 0))) + u (e (5, 0)) = 0 := by
            simpa [add_assoc] using hsum
          calc u (e (0, 0)) + u (e (1, 0)) + u (e (2, 0)) + u (e (3, 0)) + u (e (4, 0))
              = (u (e (0, 0)) + u (e (1, 0)) + u (e (2, 0)) + u (e (3, 0)) + u (e (4, 0))) +
                (u (e (5, 0)) + u (e (5, 0))) := by rw [z2_add_self, add_zero]
            _ = ((u (e (0, 0)) + u (e (1, 0)) + u (e (2, 0)) + u (e (3, 0)) + u (e (4, 0))) + u (e (5, 0))) +
                u (e (5, 0)) := by ring
            _ = u (e (5, 0)) := by rw [h1, zero_add]
    have hinj : Function.Injective mkU := by
      intro f1 f2 h; ext k
      have hk := congr_fun h (e (⟨k.val, by omega⟩, 0))
      have hne5 : (⟨k.val, by omega⟩ : V6).val ≠ 5 := by simp; omega
      simpa [mkU, hne5] using hk
    rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  have hC_eq_even : C = evenCode := Finset.eq_of_subset_of_card_le hC_sub_even (by omega)
  exact six_pairs_G_false hAsym hA0 hP hmem_C
    (fun u hu v hv => (hC_eq_W _).mpr (W.add_mem ((hC_eq_W _).mp hu) ((hC_eq_W _).mp hv)))
    e he_clone (fun u => by rw [hC_eq_even]; simp [evenCode]) hsix

end H2Code

namespace OMA.R_opg_switching_reconstruction_conjecture_R1_H1_R1_H2_R1

private lemma card_dvd_factorial_12 (P : Subgroup (Equiv.Perm (Fin 12))) :
    Nat.card P ∣ Nat.factorial 12 := by
  have h1 : Nat.card P ∣ Nat.card (Equiv.Perm (Fin 12)) := Subgroup.card_subgroup_dvd_card P
  rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 12)), Fintype.card_perm, Fintype.card_fin] at h1
  exact h1

private lemma prime_split_dvd_fact12 {n : ℕ} (hdvd : n ∣ Nat.factorial 12) :
    (5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) ∨
    (3 ∣ n ∧ ¬ (5 ∣ n) ∧ ¬ (7 ∣ n) ∧ ¬ (11 ∣ n)) ∨
    (∃ k : ℕ, n = 2 ^ k) := by
  by_cases h5 : 5 ∣ n
  · exact Or.inl (Or.inl h5)
  by_cases h7 : 7 ∣ n
  · exact Or.inl (Or.inr (Or.inl h7))
  by_cases h11 : 11 ∣ n
  · exact Or.inl (Or.inr (Or.inr h11))
  by_cases h3 : 3 ∣ n
  · exact Or.inr (Or.inl ⟨h3, h5, h7, h11⟩)
  right; right
  have hc3 : Nat.Coprime n 3 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3 |>.symm
  have hc5 : Nat.Coprime n 5 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5 |>.symm
  have hc7 : Nat.Coprime n 7 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7 |>.symm
  have hc11 : Nat.Coprime n 11 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h11 |>.symm
  have hc_odd : Nat.Coprime n (3 ^ 5 * 5 ^ 2 * 7 * 11) :=
    (((hc3.pow_right 5).mul_right (hc5.pow_right 2)).mul_right hc7).mul_right hc11
  have hfact : Nat.factorial 12 = 2 ^ 10 * (3 ^ 5 * 5 ^ 2 * 7 * 11) := by decide
  rw [hfact] at hdvd
  have h2pow : n ∣ 2 ^ 10 := hc_odd.dvd_of_dvd_mul_right hdvd
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp h2pow with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

open scoped Classical in
private lemma orbSet_card_ge_34 {A : Fin 12 → Fin 12 → ZMod 2}
    (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm (Fin 12))}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, H2Part1.mkT A (p i) (p j) (p k) = H2Part1.mkT A i j k)
    {x y : Fin 12 → ZMod 2} (hne : ¬ H2Part1.mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm (Fin 12), ∀ v, H2Part1.mkOrb A P (H2Part1.mkFlip x v) (H2Part1.mkFlip y (σ v))) :
    34 ≤ (H2Part1.orbSet A P x).card := by
  have hOx_ge32 : 32 ≤ (H2Part1.orbSet A P x).card := (H2Part1.orbSet_card_ge_32 hne hdeck).2
  have hdeck_symm : ∃ τ : Equiv.Perm (Fin 12), ∀ v, H2Part1.mkOrb A P (H2Part1.mkFlip y v) (H2Part1.mkFlip x (τ v)) := by
    rcases hdeck with ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun v => ?_⟩
    have h := hσ (σ⁻¹ v)
    simpa using H2Part1.mkOrb_symm h
  have hne_symm : ¬ H2Part1.mkOrb A P y x := fun h => hne (H2Part1.mkOrb_symm h)
  have hOy_ge32 : 32 ≤ (H2Part1.orbSet A P y).card := (H2Part1.orbSet_card_ge_32 hne_symm hdeck_symm).2
  have hEven : Even (H2Part1.orbSet A P x).card := by
    let S0 := (H2Part1.orbSet A P x).filter (fun z => z 0 = 0)
    let S1 := (H2Part1.orbSet A P x).filter (fun z => z 0 = 1)
    have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun z h0 h1 => by
      simp only [S0, S1, Finset.mem_filter] at h0 h1; rw [h0.2] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) h1.2
    have hunion : S0 ∪ S1 = H2Part1.orbSet A P x := by
      ext z; simp only [Finset.mem_union, S0, S1, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hz; rcases H2Part1.zmod2_eq_zero_or_one (z 0) with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
    have hbij : S0.card = S1.card := by
      refine Finset.card_bij (fun z _ => fun i => z i + 1) ?_ ?_ ?_
      · intro z hz; simp only [S0, S1, Finset.mem_filter, H2Part1.mem_orbSet] at hz ⊢
        exact ⟨H2Part1.mkOrb_trans hz.1 (H2Part1.mkOrb_add_one A P z), by rw [hz.2, zero_add]⟩
      · intro z1 _ z2 _ h; ext i; exact add_right_cancel (congr_fun h i)
      · intro z hz; simp only [S0, S1, Finset.mem_filter, H2Part1.mem_orbSet] at hz ⊢
        refine ⟨fun i => z i + 1, ⟨H2Part1.mkOrb_trans hz.1 (H2Part1.mkOrb_add_one A P z),
          by dsimp; rw [hz.2]; rfl⟩, by ext i; simp [add_assoc, H2Part1.zmod2_add_self]⟩
    refine ⟨S0.card, ?_⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
  have hne32 : (H2Part1.orbSet A P x).card ≠ 32 := by
    intro hOx32
    have hM := H2Part1.sum_flip_F_eq_zero hdeck
    have hsph_eq : ∀ (z : Fin 12 → ZMod 2) (k : ℕ),
        H2Part1.sphereSum (H2Part1.F_orb A P x y) z k =
        (((H2Part1.orbSet A P x).filter (fun u => H2Part1.hdist z u = k)).card : ℤ) * (H2Part1.orbSet A P y).card -
        (((H2Part1.orbSet A P y).filter (fun u => H2Part1.hdist z u = k)).card : ℤ) * (H2Part1.orbSet A P x).card := by
      intro z k
      simp only [H2Part1.sphereSum, H2Part1.F_orb, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hfeq : (Finset.univ.filter (fun u => H2Part1.hdist z u = k)).filter (fun u => u ∈ H2Part1.orbSet A P x) =
            (H2Part1.orbSet A P x).filter (fun u => H2Part1.hdist z u = k) := by ext u; simp [and_comm]
        rw [hfeq]
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hfeq : (Finset.univ.filter (fun u => H2Part1.hdist z u = k)).filter (fun u => u ∈ H2Part1.orbSet A P y) =
            (H2Part1.orbSet A P y).filter (fun u => H2Part1.hdist z u = k) := by ext u; simp [and_comm]
        rw [hfeq]
    have horb_eq : ∀ w : Fin 12 → ZMod 2, H2Part1.orbSet A P w = H2Code.orbSet A P w := fun w => by
      ext u; simp [H2Part1.orbSet, H2Code.orbSet, H2Part1.mkOrb, H2Code.mkOrb, H2Part1.mkB, H2Code.mkB]
    have hdist_eq : ∀ u w : Fin 12 → ZMod 2, H2Part1.hdist u w = H2Code.hdist u w := fun _ _ => rfl
    have hM2 : ∀ z : Fin 12 → ZMod 2,
        (((H2Code.orbSet A P x).filter (fun u => H2Code.hdist z u = 2)).card : ℤ) * (H2Code.orbSet A P y).card -
        (((H2Code.orbSet A P y).filter (fun u => H2Code.hdist z u = 2)).card : ℤ) * (H2Code.orbSet A P x).card =
        -6 * ((if z ∈ H2Code.orbSet A P x then ((H2Code.orbSet A P y).card : ℤ) else 0) -
              (if z ∈ H2Code.orbSet A P y then ((H2Code.orbSet A P x).card : ℤ) else 0)) := fun z => by
      have h := (H2Part1.sphereSum_M2_M3_M4 hM z).2.1
      rw [hsph_eq z 2] at h
      simp only [H2Part1.F_orb, horb_eq, hdist_eq] at h
      convert h using 2
    have hM4 : ∀ z : Fin 12 → ZMod 2,
        (((H2Code.orbSet A P x).filter (fun u => H2Code.hdist z u = 4)).card : ℤ) * (H2Code.orbSet A P y).card -
        (((H2Code.orbSet A P y).filter (fun u => H2Code.hdist z u = 4)).card : ℤ) * (H2Code.orbSet A P x).card =
        15 * ((if z ∈ H2Code.orbSet A P x then ((H2Code.orbSet A P y).card : ℤ) else 0) -
              (if z ∈ H2Code.orbSet A P y then ((H2Code.orbSet A P x).card : ℤ) else 0)) := fun z => by
      have h := (H2Part1.sphereSum_M2_M3_M4 hM z).2.2.2
      rw [hsph_eq z 4] at h
      simp only [H2Part1.F_orb, horb_eq, hdist_eq] at h
      convert h using 2
    exact H2Code.orbSet_card_ne_32_core hAsym hA0 hP hne (horb_eq x ▸ hOx32) (horb_eq y ▸ hOy_ge32) hM2 hM4 H2Mixed.six_pairs_false
  rcases hEven with ⟨m, hm⟩
  omega

-- Remaining Case A split into three strictly simpler prime-divisibility regimes,
-- after completely eliminating Case B (3-twin blocks), Case C (all elementary abelian 2-groups),
-- the extremal orbit size |O_x| = 32 (giving universal 34 ≤ |O_x|, 18 ≤ |P|, and 32 ≤ |P| for 2-groups),
-- and two-fixed-point odd invariant subsets.

def H1 : Prop :=
  ∀ A : Fin 12 → Fin 12 → ZMod 2,
    (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
    (∀ i, A 0 i = 0) → A 1 2 = 0 →
    let T := fun i j k => A i j + A i k + A j k
    ∀ P : Subgroup (Equiv.Perm (Fin 12)),
    (∀ p, p ∈ P ↔ ∀ i j k, T (p i) (p j) (p k) = T i j k) →
    18 ≤ Nat.card P →
    (5 ∣ Nat.card P ∨ 7 ∣ Nat.card P ∨ 11 ∣ Nat.card P) →
    (∀ F : Finset (Fin 12), (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2) →
    (∃ p ∈ P, 5 ≤ (p ^ 2).support.card ∨ ((p ^ 2).support.card = 4 ∧ 4 < p.support.card)) →
    let B := fun (x : Fin 12 → ZMod 2) i j => A i j + x i + x j
    let flip := fun (x : Fin 12 → ZMod 2) v i => x i + if i = v then 1 else 0
    let orbit := fun x y => ∃ p : P, ∀ i j, B x i j = B y (p.val i) (p.val j)
    ∀ x y, (∃ σ : Equiv.Perm (Fin 12), ∀ v, orbit (flip x v) (flip y (σ v))) →
    (¬ orbit x y → 34 ≤ Nat.card { z : Fin 12 → ZMod 2 // orbit x z }) →
    (¬ orbit x y → ∀ S : Finset (Fin 12), S.card = 3 →
      (∀ i ∈ S, ∀ j ∈ S, Equiv.swap i j ∈ P) →
      (∀ p ∈ P, ∀ i ∈ S, p i ∈ S) → False) →
    (¬ orbit x y → ∀ f1 f2 : Fin 12, f1 ≠ f2 →
      (∀ p ∈ P, p f1 = f1) → (∀ p ∈ P, p f2 = f2) →
      ∀ W : Finset (Fin 12), (∀ p ∈ P, ∀ i ∈ W, p i ∈ W) →
      f1 ∉ W → f2 ∉ W → Odd W.card → False) →
    orbit x y

def H2 : Prop :=
  ∀ A : Fin 12 → Fin 12 → ZMod 2,
    (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
    (∀ i, A 0 i = 0) → A 1 2 = 0 →
    let T := fun i j k => A i j + A i k + A j k
    ∀ P : Subgroup (Equiv.Perm (Fin 12)),
    (∀ p, p ∈ P ↔ ∀ i j k, T (p i) (p j) (p k) = T i j k) →
    18 ≤ Nat.card P →
    (3 ∣ Nat.card P ∧ ¬ (5 ∣ Nat.card P) ∧ ¬ (7 ∣ Nat.card P) ∧ ¬ (11 ∣ Nat.card P)) →
    (∀ F : Finset (Fin 12), (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2) →
    (∃ p ∈ P, 5 ≤ (p ^ 2).support.card ∨ ((p ^ 2).support.card = 4 ∧ 4 < p.support.card)) →
    let B := fun (x : Fin 12 → ZMod 2) i j => A i j + x i + x j
    let flip := fun (x : Fin 12 → ZMod 2) v i => x i + if i = v then 1 else 0
    let orbit := fun x y => ∃ p : P, ∀ i j, B x i j = B y (p.val i) (p.val j)
    ∀ x y, (∃ σ : Equiv.Perm (Fin 12), ∀ v, orbit (flip x v) (flip y (σ v))) →
    (¬ orbit x y → 34 ≤ Nat.card { z : Fin 12 → ZMod 2 // orbit x z }) →
    (¬ orbit x y → ∀ S : Finset (Fin 12), S.card = 3 →
      (∀ i ∈ S, ∀ j ∈ S, Equiv.swap i j ∈ P) →
      (∀ p ∈ P, ∀ i ∈ S, p i ∈ S) → False) →
    (¬ orbit x y → ∀ f1 f2 : Fin 12, f1 ≠ f2 →
      (∀ p ∈ P, p f1 = f1) → (∀ p ∈ P, p f2 = f2) →
      ∀ W : Finset (Fin 12), (∀ p ∈ P, ∀ i ∈ W, p i ∈ W) →
      f1 ∉ W → f2 ∉ W → Odd W.card → False) →
    orbit x y

def H3 : Prop :=
  ∀ A : Fin 12 → Fin 12 → ZMod 2,
    (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
    (∀ i, A 0 i = 0) → A 1 2 = 0 →
    let T := fun i j k => A i j + A i k + A j k
    ∀ P : Subgroup (Equiv.Perm (Fin 12)),
    (∀ p, p ∈ P ↔ ∀ i j k, T (p i) (p j) (p k) = T i j k) →
    32 ≤ Nat.card P →
    (∃ k : ℕ, Nat.card P = 2 ^ k) →
    (∀ F : Finset (Fin 12), (∀ i ∈ F, ∀ p : P, p.val i = i) → F.card ≤ 2) →
    (∃ p ∈ P, 5 ≤ (p ^ 2).support.card ∨ ((p ^ 2).support.card = 4 ∧ 4 < p.support.card)) →
    let B := fun (x : Fin 12 → ZMod 2) i j => A i j + x i + x j
    let flip := fun (x : Fin 12 → ZMod 2) v i => x i + if i = v then 1 else 0
    let orbit := fun x y => ∃ p : P, ∀ i j, B x i j = B y (p.val i) (p.val j)
    ∀ x y, (∃ σ : Equiv.Perm (Fin 12), ∀ v, orbit (flip x v) (flip y (σ v))) →
    (¬ orbit x y → 34 ≤ Nat.card { z : Fin 12 → ZMod 2 // orbit x z }) →
    (¬ orbit x y → ∀ S : Finset (Fin 12), S.card = 3 →
      (∀ i ∈ S, ∀ j ∈ S, Equiv.swap i j ∈ P) →
      (∀ p ∈ P, ∀ i ∈ S, p i ∈ S) → False) →
    orbit x y

open scoped Classical in
theorem main : H1 → H2 → H3 → OMA.R_opg_switching_reconstruction_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 h3 A hAsym hA0 hAroot hA12 T P hP _hP16 hFix hcases B flip orbit x y hdeck
  by_contra hne
  have hOx34 : 34 ≤ (H2Part1.orbSet A P x).card := orbSet_card_ge_34 hAsym hA0 hP hne hdeck
  have hOx34C : 34 ≤ (H2CaseC.orbSet A P x).card := by
    have heq : H2Part1.orbSet A P x = H2CaseC.orbSet A P x := by
      ext u; simp [H2Part1.orbSet, H2CaseC.orbSet, H2Part1.mkOrb, H2CaseC.mkOrb, H2Part1.mkB, H2CaseC.mkB]
    rwa [← heq]
  have hOx_nat : 34 ≤ Nat.card { z : Fin 12 → ZMod 2 // orbit x z } := by
    have heq : (H2Part1.orbSet A P x).card = Nat.card { z : Fin 12 → ZMod 2 // orbit x z } := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext z; simp [H2Part1.orbSet, H2Part1.mkOrb, H2Part1.mkB, orbit, B]
    omega
  have hP18 : 18 ≤ Nat.card P := by
    have hle : (H2Part1.orbSet A P x).card ≤ 2 * Nat.card P := H2Part1.orbSet_card_le_two_mul_card_P hAsym hP x
    have h17 : 17 ≤ Nat.card P := Nat.le_of_mul_le_mul_left (show 2 * 17 ≤ 2 * Nat.card P from hOx34.trans hle) (by decide : 0 < 2)
    have hne17 : Nat.card P ≠ 17 := fun h => by
      have hd := card_dvd_factorial_12 P
      rw [h] at hd
      exact (by decide : ¬ (17 ∣ Nat.factorial 12)) hd
    exact Nat.lt_of_le_of_ne h17 hne17.symm
  have hnoB : ∀ S : Finset (Fin 12), S.card = 3 →
      (∀ i ∈ S, ∀ j ∈ S, Equiv.swap i j ∈ P) →
      (∀ p ∈ P, ∀ i ∈ S, p i ∈ S) → False :=
    fun S hSc hSsw hSinv => H2Part1.caseB_false hAsym hP hne hdeck hSc hSsw hSinv
  have hno2f : ∀ f1 f2 : Fin 12, f1 ≠ f2 →
      (∀ p ∈ P, p f1 = f1) → (∀ p ∈ P, p f2 = f2) →
      ∀ W : Finset (Fin 12), (∀ p ∈ P, ∀ i ∈ W, p i ∈ W) →
      f1 ∉ W → f2 ∉ W → Odd W.card → False :=
    fun f1 f2 hfne hf1 hf2 W hWinv hf1W hf2W hWodd =>
      H2Part1.two_fix_odd_orb_false hAsym hP hne hdeck hfne hf1 hf2 hWinv hf1W hf2W hWodd
  have hCaseA : ∃ p ∈ P, 5 ≤ (p ^ 2).support.card ∨ ((p ^ 2).support.card = 4 ∧ 4 < p.support.card) := by
    rcases hcases with hA | hB | hC
    · exact hA
    · rcases hB with ⟨S, hSc, hSsw, hSinv, _⟩
      exact absurd (hnoB S hSc hSsw hSinv) id
    · exact absurd (H2CaseC.caseC_false hAsym hA0 hP hC.1 hC.2 hFix hOx34C
        (fun a b hab hsw hinv => H2Part1.central_swap_fixes_B hAsym hP hne hdeck hab hsw hinv)) id
  rcases prime_split_dvd_fact12 (card_dvd_factorial_12 P) with h5711 | h3only | ⟨k, hk⟩
  · exact hne (h1 A hAsym hA0 hAroot hA12 P hP hP18 h5711 hFix hCaseA x y hdeck
      (fun _ => hOx_nat) (fun _ => hnoB) (fun _ => hno2f))
  · exact hne (h2 A hAsym hA0 hAroot hA12 P hP hP18 h3only hFix hCaseA x y hdeck
      (fun _ => hOx_nat) (fun _ => hnoB) (fun _ => hno2f))
  · have hP32 : 32 ≤ Nat.card P := by
      rw [hk] at hP18 ⊢
      have hk5 : 5 ≤ k := by
        by_contra hlt; push Not at hlt
        have hle16 : 2 ^ k ≤ 16 := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_lt_succ hlt)).trans (by decide)
        exact absurd (hP18.trans hle16) (by decide)
      exact (by decide : 32 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk5)
    exact hne (h3 A hAsym hA0 hAroot hA12 P hP hP32 ⟨k, hk⟩ hFix hCaseA x y hdeck
      (fun _ => hOx_nat) (fun _ => hnoB))

end OMA.R_opg_switching_reconstruction_conjecture_R1_H1_R1_H2_R1

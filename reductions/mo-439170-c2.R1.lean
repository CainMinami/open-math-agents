import OMAStatements.S_mo_439170_c2

-- Reduction mo-439170-c2.R1 of mo-439170-c2
-- Credit: @bigdegenenergy

/-!
Reduces `mo-439170-c2` to three clean goals:
- `H1`: unbounded simplex dimension (proved in `mo-439170-c2.R1.H1.lean` via CRT)
- `H2`: existence of a nontrivial automorphism (proved in `mo-439170-c2.R1.H2.lean` by swapping two infinite proper sets)
- `H3`: for every odd prime `p` and every odd `1 < a < p`, `P a` is connected to `∅` in the link graph of `{p}`

All of the automorphism classification logic (finiteness preservation, `PreservesSums` iff,
`e ∅ = ∅`, connectedness of `G_∅`, connectedness of the upper fiber `{A ≠ {p} | p ∈ A}` in `G_{p}`,
singleton characterization, recovering `σ`, and `e A = σ '' A` for all finite `A`) is proved directly
in `main` below.
-/

namespace OMA.R_mo_439170_c2_R1
open OMA.S_mo_439170_c2

/-- Unbounded simplex dimension. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ f : Fin n → Vertex, Function.Injective f ∧ Simplex (Set.range f)

/-- Existence of a nontrivial automorphism. -/
def H2 : Prop :=
  ∃ e : Equiv.Perm Vertex, IsAut e ∧ e ≠ 1

/-- Connectivity of small odd numbers to `∅` in the link graph of `{p}`. -/
def H3 : Prop :=
  ∀ p : OddPrime, ∀ a : ℕ, 1 < a → a < p.val → Odd a →
    Relation.ReflTransGen
      (fun A B : Vertex => A.Finite ∧ B.Finite ∧ A ≠ {p} ∧ B ≠ {p} ∧ A ≠ B ∧ Realizes {p} A B)
      ∅ (P (a : ℤ))

section Helpers

private def LinkAdj (V A B : Vertex) : Prop :=
  A.Finite ∧ B.Finite ∧ A ≠ V ∧ B ≠ V ∧ A ≠ B ∧ Realizes V A B

private lemma P_neg (a : ℤ) : P (-a) = P a := by
  ext p
  simp [P, dvd_neg]

private lemma P_zero : P 0 = Set.univ := by
  ext p
  simp [P]

private lemma P_one : P 1 = ∅ := by
  ext p
  simp only [P, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma P_two : P 2 = ∅ := by
  ext p
  simp only [P, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have := Int.le_of_dvd (by norm_num) h
  have hp := p.property.2
  omega

private lemma P_four : P 4 = ∅ := by
  ext p
  simp only [P, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have h1 : p.val ∣ 4 := by exact_mod_cast h
  have h2 : p.val ∣ 2 ^ 2 := by simpa using h1
  have h3 : p.val ∣ 2 := p.property.1.dvd_of_dvd_pow h2
  have := Nat.le_of_dvd (by norm_num) h3
  have hp := p.property.2
  omega

private lemma P_two_pow (k : ℕ) : P ((2 : ℤ) ^ k) = ∅ := by
  ext p
  simp only [P, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have h1 : p.val ∣ 2 ^ k := by exact_mod_cast h
  have h2 : p.val ∣ 2 := p.property.1.dvd_of_dvd_pow h1
  have := Nat.le_of_dvd (by norm_num) h2
  have hp := p.property.2
  omega

private lemma P_mul (a b : ℤ) : P (a * b) = P a ∪ P b := by
  ext p
  simp only [P, Set.mem_setOf_eq, Set.mem_union]
  have hp : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property.1
  exact hp.dvd_mul

private lemma P_finite_of_ne_zero {a : ℤ} (ha : a ≠ 0) : (P a).Finite := by
  have hna : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  refine Set.Finite.subset (Set.finite_Iic a.natAbs |>.preimage (Subtype.val_injective.injOn)) ?_
  intro p hp
  simp only [Set.mem_preimage, Set.mem_Iic]
  have hd : p.val ∣ a.natAbs := by
    have : (p.val : ℤ) ∣ a := hp
    exact Int.natCast_dvd.mp this
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hna) hd

private lemma P_nat_dvd_iff (n : ℕ) (p : OddPrime) : p ∈ P (n : ℤ) ↔ p.val ∣ n := by
  simp [P, Int.natCast_dvd_natCast]

private lemma odd_prime_of_odd_gt_one {n : ℕ} (hn : Odd n) (h1 : 1 < n) :
    ∃ p : OddPrime, p ∈ P (n : ℤ) := by
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hq2 : 2 < q := by
    have h2 : 2 ≤ q := hqp.two_le
    by_contra hc
    have hqeq : q = 2 := by omega
    subst hqeq
    obtain ⟨k, hk⟩ := hn
    omega
  exact ⟨⟨q, hqp, hq2⟩, (P_nat_dvd_iff n ⟨q, hqp, hq2⟩).mpr hqd⟩

private lemma P_ne_empty_of_odd_ge_three {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) : P (n : ℤ) ≠ ∅ := by
  obtain ⟨p, hp⟩ := odd_prime_of_odd_gt_one hn (by omega)
  intro he
  rw [he] at hp
  exact hp

private lemma exists_odd_nat_P_eq {A : Vertex} (hA : A.Finite) :
    ∃ n : ℕ, 0 < n ∧ Odd n ∧ P (n : ℤ) = A := by
  refine ⟨∏ p ∈ hA.toFinset, p.val, ?_, ?_, ?_⟩
  · exact Finset.prod_pos (fun p _ => p.property.1.pos)
  · induction hA.toFinset using Finset.cons_induction with
    | empty => simpa using (by decide : Odd 1)
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      have haodd : Odd a.val := a.property.1.odd_of_ne_two (by have := a.property.2; omega)
      exact haodd.mul ih
  · ext q
    rw [P_nat_dvd_iff]
    have hq : Prime q.val := Nat.prime_iff.mp q.property.1
    rw [hq.dvd_finset_prod_iff]
    constructor
    · rintro ⟨p, hp, hd⟩
      have heq : q.val = p.val := (Nat.prime_dvd_prime_iff_eq q.property.1 p.property.1).mp hd
      have : q = p := Subtype.ext heq
      rw [this]
      exact hA.mem_toFinset.mp hp
    · intro hqA
      exact ⟨q, hA.mem_toFinset.mpr hqA, dvd_refl _⟩

private lemma exists_odd_nat_P_eq_of_mem_empty_compl {A : Vertex} (hA : A.Finite) (hAne : A ≠ ∅) :
    ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ P (n : ℤ) = A := by
  obtain ⟨n, hpos, hodd, hn⟩ := exists_odd_nat_P_eq hA
  refine ⟨n, ?_, hodd, hn⟩
  by_contra hlt
  have h1 : n = 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  subst h1
  exact hAne (hn ▸ P_one)

private lemma P_singleton (p : OddPrime) : P (p.val : ℤ) = {p} := by
  ext q
  rw [P_nat_dvd_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property.1 p.property.1).mp h)
  · intro h
    subst h
    exact dvd_refl _

private lemma P_two_pow_mul (k : ℕ) (a : ℤ) : P ((2 : ℤ) ^ k * a) = P a := by
  rw [P_mul, P_two_pow, Set.empty_union]

private lemma realizes_symm12 {A B C : Vertex} (h : Realizes A B C) : Realizes B A C := by
  rcases h with ⟨x, y, hx, hy, hxy⟩
  exact ⟨y, x, hy, hx, by rwa [add_comm]⟩

private lemma realizes_symm23 {A B C : Vertex} (h : Realizes A B C) : Realizes A C B := by
  rcases h with ⟨x, y, hx, hy, hxy⟩
  refine ⟨-x, x + y, ?_, hxy, ?_⟩
  · rwa [P_neg]
  · simpa using hy

private lemma realizes_symm13 {A B C : Vertex} (h : Realizes A B C) : Realizes C B A :=
  realizes_symm12 (realizes_symm23 (realizes_symm12 h))

private lemma realizes_finite_of_ne {A B C : Vertex} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (h : Realizes A B C) : A.Finite ∧ B.Finite ∧ C.Finite := by
  rcases h with ⟨x, y, hx, hy, hxy⟩
  have hx0 : x ≠ 0 := by
    intro h0; subst h0; apply hBC; rw [← hy, ← hxy, zero_add]
  have hy0 : y ≠ 0 := by
    intro h0; subst h0; apply hAC; rw [← hx, ← hxy, add_zero]
  have hxy0 : x + y ≠ 0 := by
    intro h0; apply hAB
    have : y = -x := eq_neg_of_add_eq_zero_right h0
    rw [← hx, ← hy, this, P_neg]
  exact ⟨hx ▸ P_finite_of_ne_zero hx0, hy ▸ P_finite_of_ne_zero hy0,
    hxy ▸ P_finite_of_ne_zero hxy0⟩

private lemma realizes_inter_eq {A B C : Vertex} (h : Realizes A B C) :
    A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C := by
  rcases h with ⟨x, y, hx, hy, hxy⟩
  subst hx; subst hy; subst hxy
  constructor
  · ext p; simp only [Set.mem_inter_iff, P, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, dvd_add h1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (dvd_add_right h1).mp h2⟩
  · ext p; simp only [Set.mem_inter_iff, P, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, dvd_add h1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(dvd_add_left h1).mp h2, h1⟩

private lemma realizes_union_right {A B C D : Vertex} (hD : D.Finite) (h : Realizes A B C) :
    Realizes (A ∪ D) (B ∪ D) (C ∪ D) := by
  obtain ⟨m, _, _, hm⟩ := exists_odd_nat_P_eq hD
  rcases h with ⟨x, y, hx, hy, hxy⟩
  refine ⟨(m : ℤ) * x, (m : ℤ) * y, ?_, ?_, ?_⟩
  · rw [P_mul, hm, hx, Set.union_comm]
  · rw [P_mul, hm, hy, Set.union_comm]
  · rw [← mul_add, P_mul, hm, hxy, Set.union_comm]

private lemma realizes_of_preservesSums {σ : Equiv.Perm OddPrime} (hσ : PreservesSums σ)
    {A B C : Vertex} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (h : Realizes A B C) :
    Realizes (σ '' A) (σ '' B) (σ '' C) := by
  rcases h with ⟨x, y, hx, hy, hxy⟩
  have hx0 : x ≠ 0 := by
    intro h0; subst h0; apply hBC; rw [← hy, ← hxy, zero_add]
  let g : ℤ := (Int.gcd x y : ℤ)
  have hg_pos : 0 < Int.gcd x y := Int.gcd_pos_of_ne_zero_left y hx0
  have hg0 : g ≠ 0 := by
    change (Int.gcd x y : ℤ) ≠ 0
    exact Int.natCast_ne_zero.mpr hg_pos.ne'
  have hgx : g ∣ x := Int.gcd_dvd_left x y
  have hgy : g ∣ y := Int.gcd_dvd_right x y
  let x' : ℤ := x / g
  let y' : ℤ := y / g
  have hxx' : g * x' = x := Int.mul_ediv_cancel' hgx
  have hyy' : g * y' = y := Int.mul_ediv_cancel' hgy
  have hcop : IsCoprime x' y' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact Int.gcd_div_gcd_div_gcd hg_pos
  have hP_disj : ∀ a b : ℤ, IsCoprime a b → P a ∩ P b = ∅ := by
    intro a b hab
    ext p
    simp only [Set.mem_inter_iff, P, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hpa, hpb⟩
    have hu : IsUnit (p.val : ℤ) := hab.isUnit_of_dvd' hpa hpb
    have := Int.isUnit_iff.mp hu
    have hp := p.property.2
    omega
  have hne1 : P x' ≠ P y' := by
    intro heq
    have hempty : P x' = ∅ := by
      have := hP_disj x' y' hcop
      rw [heq, Set.inter_self] at this
      exact heq ▸ this
    apply hAB
    rw [← hx, ← hy, ← hxx', ← hyy', P_mul, P_mul, hempty, ← heq, hempty]
  have hne2 : P x' ≠ P (x' + y') := by
    intro heq
    have hcop' : IsCoprime x' (x' + y') := by
      have h1 := hcop.add_mul_right_right 1
      simpa [mul_one, add_comm] using h1
    have hempty : P x' = ∅ := by
      have := hP_disj x' (x' + y') hcop'
      rw [heq, Set.inter_self] at this
      exact heq ▸ this
    apply hAC
    rw [← hx, ← hxy, ← hxx', ← hyy', ← mul_add, P_mul, P_mul, hempty, ← heq, hempty]
  have hne3 : P y' ≠ P (x' + y') := by
    intro heq
    have hcop' : IsCoprime y' (x' + y') := by
      simpa [add_comm] using hcop.symm.add_mul_right_right 1
    have hempty : P y' = ∅ := by
      have := hP_disj y' (x' + y') hcop'
      rw [heq, Set.inter_self] at this
      exact heq ▸ this
    apply hBC
    rw [← hy, ← hxy, ← hxx', ← hyy', ← mul_add, P_mul, P_mul, hempty, ← heq, hempty]
  obtain ⟨u, v, hu, hv, huv⟩ := hσ x' y' hcop hne1 hne2 hne3
  have hDfin : (σ '' P g).Finite := (P_finite_of_ne_zero hg0).image σ
  obtain ⟨m, _, _, hm⟩ := exists_odd_nat_P_eq hDfin
  refine ⟨(m : ℤ) * u, (m : ℤ) * v, ?_, ?_, ?_⟩
  · rw [P_mul, hm, hu, ← Set.image_union, ← P_mul, hxx', hx]
  · rw [P_mul, hm, hv, ← Set.image_union, ← P_mul, hyy', hy]
  · rw [← mul_add, P_mul, hm, huv, ← Set.image_union, ← P_mul, mul_add, hxx', hyy', hxy]

private lemma Simplex_triple {A B C : Vertex} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    Simplex ({A, B, C} : Set Vertex) ↔ Realizes A B C := by
  constructor
  · intro h
    exact h.2 A (by simp) B (by simp) C (by simp) hAB hAC hBC
  · intro h
    refine ⟨by simp, ?_⟩
    intro X hX Y hY Z hZ hXY hXZ hYZ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY hZ
    rcases hX with rfl | rfl | rfl <;>
      rcases hY with rfl | rfl | rfl <;>
        rcases hZ with rfl | rfl | rfl <;>
          first
          | exact (hXY rfl).elim
          | exact (hXZ rfl).elim
          | exact (hYZ rfl).elim
          | exact h
          | exact realizes_symm12 h
          | exact realizes_symm23 h
          | exact realizes_symm13 h
          | exact realizes_symm23 (realizes_symm12 h)
          | exact realizes_symm12 (realizes_symm23 h)

private lemma isAut_realizes_iff {e : Equiv.Perm Vertex} (he : IsAut e)
    {A B C : Vertex} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    Realizes A B C ↔ Realizes (e A) (e B) (e C) := by
  have h1 := he {A, B, C}
  rw [Simplex_triple hAB hAC hBC] at h1
  have himg : e '' ({A, B, C} : Set Vertex) = {e A, e B, e C} := by
    simp [Set.image_insert_eq, Set.image_singleton]
  rw [himg, Simplex_triple (e.injective.ne hAB) (e.injective.ne hAC) (e.injective.ne hBC)] at h1
  exact h1

private lemma isAut_symm {e : Equiv.Perm Vertex} (he : IsAut e) : IsAut e.symm := by
  intro S
  have h := he (e.symm '' S)
  have heq : e '' (e.symm '' S) = S := by
    ext x
    simp
  rw [heq] at h
  exact h.symm

private lemma exists_realizes_of_finite {A : Vertex} (hA : A.Finite) :
    ∃ B C : Vertex, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ Realizes A B C := by
  by_cases hAe : A = ∅
  · subst hAe
    let p3 : OddPrime := ⟨3, by decide, by decide⟩
    let p5 : OddPrime := ⟨5, by decide, by decide⟩
    refine ⟨{p3}, {p5}, ?_, ?_, ?_, ?_⟩
    · intro h; have : p3 ∈ (∅ : Vertex) := h ▸ Set.mem_singleton p3; exact this
    · intro h; have : p5 ∈ (∅ : Vertex) := h ▸ Set.mem_singleton p5; exact this
    · intro h
      have h35 : p3 = p5 := Set.singleton_eq_singleton_iff.mp h
      have : (3 : ℕ) = 5 := congrArg Subtype.val h35
      omega
    · have hr : Realizes {p3} {p5} ∅ :=
        ⟨3, 5, P_singleton p3, P_singleton p5, by norm_num; exact P_two_pow 3⟩
      exact realizes_symm23 (realizes_symm13 hr)
  · obtain ⟨n, h3, hodd, hn⟩ := exists_odd_nat_P_eq_of_mem_empty_compl hA hAe
    by_cases h1 : P ((n + 1 : ℕ) : ℤ) = ∅
    · refine ⟨∅, P ((n + 2 : ℕ) : ℤ), hAe, ?_, ?_, ?_⟩
      · intro heq
        obtain ⟨p, hp⟩ := odd_prime_of_odd_gt_one hodd (by omega)
        rw [hn] at hp
        have hp2 : p ∈ P ((n + 2 : ℕ) : ℤ) := heq ▸ hp
        rw [P_nat_dvd_iff] at hp2
        rw [← hn, P_nat_dvd_iff] at hp
        have hd2 : p.val ∣ 2 := (Nat.dvd_add_right hp).mp hp2
        have := Nat.le_of_dvd (by norm_num) hd2
        have hpv := p.property.2
        omega
      · exact (P_ne_empty_of_odd_ge_three (by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩) (by omega)).symm
      · exact ⟨(n : ℤ), 2, hn, P_two, by push_cast; rfl⟩
    · refine ⟨∅, P ((n + 1 : ℕ) : ℤ), hAe, ?_, Ne.symm h1, ?_⟩
      · intro heq
        obtain ⟨p, hp⟩ := odd_prime_of_odd_gt_one hodd (by omega)
        rw [hn] at hp
        have hp1 : p ∈ P ((n + 1 : ℕ) : ℤ) := heq ▸ hp
        rw [P_nat_dvd_iff] at hp1
        rw [← hn, P_nat_dvd_iff] at hp
        have hd1 : p.val ∣ 1 := (Nat.dvd_add_right hp).mp hp1
        have := Nat.le_of_dvd (by norm_num) hd1
        have hpv := p.property.2
        omega
      · exact ⟨(n : ℤ), 1, hn, P_one, by push_cast; rfl⟩

private lemma isAut_finite_iff {e : Equiv.Perm Vertex} (he : IsAut e) (A : Vertex) :
    A.Finite ↔ (e A).Finite := by
  constructor
  · intro hA
    obtain ⟨B, C, hAB, hAC, hBC, hr⟩ := exists_realizes_of_finite hA
    have hr' := (isAut_realizes_iff he hAB hAC hBC).mp hr
    exact (realizes_finite_of_ne (e.injective.ne hAB) (e.injective.ne hAC) (e.injective.ne hBC) hr').1
  · intro heA
    obtain ⟨B, C, hAB, hAC, hBC, hr⟩ := exists_realizes_of_finite heA
    have hr' := (isAut_realizes_iff (isAut_symm he) hAB hAC hBC).mp hr
    have hfin := (realizes_finite_of_ne (e.symm.injective.ne hAB) (e.symm.injective.ne hAC)
      (e.symm.injective.ne hBC) hr').1
    simpa using hfin

private lemma linkAdj_symm {V A B : Vertex} (h : LinkAdj V A B) : LinkAdj V B A :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.1.symm, realizes_symm23 h.2.2.2.2.2⟩

private lemma linkAdj_inter_eq {V A B : Vertex} (h : LinkAdj V A B) : A ∩ V = B ∩ V := by
  have ⟨h1, h2⟩ := realizes_inter_eq h.2.2.2.2.2
  rw [Set.inter_comm A V, Set.inter_comm B V, ← h1, h2]

private lemma rtg_inter_eq {V A B : Vertex}
    (h : Relation.ReflTransGen (LinkAdj V) A B) : A ∩ V = B ∩ V := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (linkAdj_inter_eq hstep)

private lemma rtg_symm {V A B : Vertex}
    (h : Relation.ReflTransGen (LinkAdj V) A B) : Relation.ReflTransGen (LinkAdj V) B A := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head (linkAdj_symm hstep) ih

private lemma isAut_linkAdj_iff {e : Equiv.Perm Vertex} (he : IsAut e) {V A B : Vertex} :
    LinkAdj V A B ↔ LinkAdj (e V) (e A) (e B) := by
  unfold LinkAdj
  constructor
  · rintro ⟨hA, hB, hAV, hBV, hAB, hr⟩
    exact ⟨(isAut_finite_iff he A).mp hA, (isAut_finite_iff he B).mp hB,
      e.injective.ne hAV, e.injective.ne hBV, e.injective.ne hAB,
      (isAut_realizes_iff he hAV.symm hBV.symm hAB).mp hr⟩
  · rintro ⟨hA, hB, hAV, hBV, hAB, hr⟩
    have hAV' : A ≠ V := fun h => hAV (congrArg e h)
    have hBV' : B ≠ V := fun h => hBV (congrArg e h)
    have hAB' : A ≠ B := fun h => hAB (congrArg e h)
    exact ⟨(isAut_finite_iff he A).mpr hA, (isAut_finite_iff he B).mpr hB,
      hAV', hBV', hAB', (isAut_realizes_iff he hAV'.symm hBV'.symm hAB').mpr hr⟩

private lemma isAut_rtg_linkAdj_iff {e : Equiv.Perm Vertex} (he : IsAut e) {V A B : Vertex} :
    Relation.ReflTransGen (LinkAdj V) A B ↔ Relation.ReflTransGen (LinkAdj (e V)) (e A) (e B) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail ((isAut_linkAdj_iff he).mp hstep)
  · intro h
    have hs := isAut_symm he
    have hgen : ∀ X Y : Vertex,
        Relation.ReflTransGen (LinkAdj (e V)) X Y →
        Relation.ReflTransGen (LinkAdj (e.symm (e V))) (e.symm X) (e.symm Y) := by
      intro X Y hXY
      induction hXY with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail ((isAut_linkAdj_iff hs).mp hstep)
    have h' := hgen (e A) (e B) h
    simpa using h'

private lemma nat_coprime_sub_two {a : ℕ} (ha : Odd a) (h2 : 2 ≤ a) : Nat.Coprime (a - 2) a := by
  have heq : a = (a - 2) + 2 := by omega
  conv_rhs => rw [heq]
  rw [Nat.coprime_self_add_right]
  have ho : Odd (a - 2) := by
    obtain ⟨k, hk⟩ := ha
    exact ⟨k - 1, by omega⟩
  rw [Nat.coprime_two_right]
  exact ho

private lemma nat_coprime_sub_four {a : ℕ} (ha : Odd a) (h4 : 4 ≤ a) : Nat.Coprime (a - 4) a := by
  have heq : a = (a - 4) + 4 := by omega
  conv_rhs => rw [heq]
  rw [Nat.coprime_self_add_right]
  have ho : Odd (a - 4) := by
    obtain ⟨k, hk⟩ := ha
    exact ⟨k - 2, by omega⟩
  have h2 : Nat.Coprime (a - 4) 2 := Nat.coprime_two_right.mpr ho
  have : (4 : ℕ) = 2 * 2 := by norm_num
  rw [this]
  exact h2.mul_right h2

private lemma P_ne_of_coprime_left {a b : ℕ} (hcop : Nat.Coprime a b) (ha : Odd a) (h3 : 3 ≤ a) :
    P (a : ℤ) ≠ P (b : ℤ) := by
  obtain ⟨p, hp⟩ := odd_prime_of_odd_gt_one ha (by omega)
  intro heq
  have hpb : p ∈ P (b : ℤ) := heq ▸ hp
  rw [P_nat_dvd_iff] at hp hpb
  have hd1 : p.val ∣ 1 := hcop ▸ Nat.dvd_gcd hp hpb
  have := Nat.le_of_dvd (by norm_num) hd1
  have hpv := p.property.2
  omega

private lemma empty_link_conn_nat :
    ∀ a : ℕ, Odd a → 3 ≤ a → Relation.ReflTransGen (LinkAdj ∅) (P 3) (P (a : ℤ)) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha h3
    by_cases h5 : a = 3
    · subst h5; exact .refl
    · by_cases h5' : a = 5
      · subst h5'
        refine .tail .refl ?_
        refine ⟨P_finite_of_ne_zero (by norm_num), P_finite_of_ne_zero (by norm_num),
          P_ne_empty_of_odd_ge_three (by decide) (by norm_num),
          P_ne_empty_of_odd_ge_three (by decide) (by norm_num), ?_, ?_⟩
        · exact P_ne_of_coprime_left (by decide) (by decide) (by norm_num)
        · exact ⟨2, 3, P_two, rfl, by norm_num⟩
      · have h7 : 7 ≤ a := by
          obtain ⟨k, hk⟩ := ha
          omega
        have hbodd : Odd (a - 2) := by
          obtain ⟨k, hk⟩ := ha
          exact ⟨k - 1, by omega⟩
        have hb3 : 3 ≤ a - 2 := by omega
        have hstep := ih (a - 2) (by omega) hbodd hb3
        refine hstep.tail ?_
        refine ⟨P_finite_of_ne_zero (by positivity), P_finite_of_ne_zero (by positivity),
          P_ne_empty_of_odd_ge_three hbodd hb3,
          P_ne_empty_of_odd_ge_three ha h3,
          P_ne_of_coprime_left (nat_coprime_sub_two ha (by omega)) hbodd hb3, ?_⟩
        exact ⟨2, ((a - 2 : ℕ) : ℤ), P_two, rfl, by congr 1; omega⟩

private lemma empty_link_conn {A B : Vertex} (hA : A.Finite) (hB : B.Finite)
    (hAne : A ≠ ∅) (hBne : B ≠ ∅) : Relation.ReflTransGen (LinkAdj ∅) A B := by
  obtain ⟨a, ha3, haodd, ha⟩ := exists_odd_nat_P_eq_of_mem_empty_compl hA hAne
  obtain ⟨b, hb3, hbodd, hb⟩ := exists_odd_nat_P_eq_of_mem_empty_compl hB hBne
  rw [← ha, ← hb]
  exact (rtg_symm (empty_link_conn_nat a haodd ha3)).trans (empty_link_conn_nat b hbodd hb3)

private lemma isAut_map_empty {e : Equiv.Perm Vertex} (he : IsAut e) : e ∅ = ∅ := by
  by_contra hne
  have hfin : (e ∅).Finite := (isAut_finite_iff he ∅).mp Set.finite_empty
  have hne' : (e ∅).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨p, hp⟩ := hne'
  obtain ⟨q, hqd, hqp⟩ := Nat.exists_infinite_primes (max 3 ((∏ r ∈ hfin.toFinset, r.val) + 1))
  let q' : OddPrime := ⟨q, hqp, lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hqd)⟩
  have hqnot : q' ∉ e ∅ := by
    intro hmem
    have hd : q ∣ ∏ r ∈ hfin.toFinset, r.val :=
      Finset.dvd_prod_of_mem (fun r : OddPrime => r.val) (hfin.mem_toFinset.mpr hmem)
    have hpos : 0 < ∏ r ∈ hfin.toFinset, r.val := Finset.prod_pos (fun r _ => r.property.1.pos)
    have := Nat.le_of_dvd hpos hd
    omega
  let A : Vertex := ∅
  let B : Vertex := e ∅ ∪ {q'}
  have hBfin : B.Finite := hfin.union (Set.finite_singleton q')
  have hA' : e.symm A ≠ ∅ := by
    intro h
    have : A = e ∅ := by rw [← h, Equiv.apply_symm_apply]
    exact hne this.symm
  have hB' : e.symm B ≠ ∅ := by
    intro h
    have hBe : B = e ∅ := by rw [← h, Equiv.apply_symm_apply]
    have : q' ∈ e ∅ := hBe ▸ Set.mem_union_right _ (Set.mem_singleton q')
    exact hqnot this
  have hrtg := empty_link_conn
    ((isAut_finite_iff (isAut_symm he) A).mp Set.finite_empty)
    ((isAut_finite_iff (isAut_symm he) B).mp hBfin) hA' hB'
  have hrtg' : Relation.ReflTransGen (LinkAdj (e ∅)) A B := by
    have := (isAut_rtg_linkAdj_iff he).mp hrtg
    simpa using this
  have hinter := rtg_inter_eq hrtg'
  have hpB : p ∈ B ∩ e ∅ := ⟨Set.mem_union_left _ hp, hp⟩
  rw [← hinter] at hpB
  exact hpB.1

private lemma base_ne_p (p : OddPrime) : ¬ p.val ∣ (if p.val = 3 then 5 else 3) := by
  split_ifs with h
  · rw [h]; decide
  · intro hd
    have h3 := Nat.le_of_dvd (by norm_num) hd
    have hp := p.property.2
    omega

private lemma singleton_union_P_ne {p : OddPrime} {a : ℕ} (ha : Odd a) (h3 : 3 ≤ a)
    (hp : ¬ p.val ∣ a) : ({p} : Vertex) ∪ P (a : ℤ) ≠ {p} := by
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  have hq2 : 2 < q := by
    have := hqp.two_le
    by_contra hc
    have : q = 2 := by omega
    subst this
    obtain ⟨k, hk⟩ := ha
    omega
  let q' : OddPrime := ⟨q, hqp, hq2⟩
  have hqne : q' ≠ p := by
    intro h
    have : p.val = q := (congrArg Subtype.val h).symm
    exact hp (this ▸ hqd)
  intro heq
  have hmem : q' ∈ ({p} : Vertex) ∪ P (a : ℤ) :=
    Set.mem_union_right _ ((P_nat_dvd_iff a q').mpr hqd)
  rw [heq, Set.mem_singleton_iff] at hmem
  exact hqne hmem

private lemma singleton_union_P_ne_of_coprime {p : OddPrime} {a b : ℕ}
    (hcop : Nat.Coprime a b) (hb : Odd b) (hb3 : 3 ≤ b) (hpb : ¬ p.val ∣ b) :
    ({p} : Vertex) ∪ P (a : ℤ) ≠ ({p} : Vertex) ∪ P (b : ℤ) := by
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have hq2 : 2 < q := by
    have := hqp.two_le
    by_contra hc
    have : q = 2 := by omega
    subst this
    obtain ⟨k, hk⟩ := hb
    omega
  let q' : OddPrime := ⟨q, hqp, hq2⟩
  have hqne : q' ≠ p := by
    intro h
    have : p.val = q := (congrArg Subtype.val h).symm
    exact hpb (this ▸ hqd)
  have hqa : ¬ q' ∈ P (a : ℤ) := by
    intro hmem
    rw [P_nat_dvd_iff] at hmem
    have hd1 : q ∣ 1 := hcop ▸ Nat.dvd_gcd hmem hqd
    have := Nat.le_of_dvd (by norm_num) hd1
    omega
  intro heq
  have hmem : q' ∈ ({p} : Vertex) ∪ P (b : ℤ) :=
    Set.mem_union_right _ ((P_nat_dvd_iff b q').mpr hqd)
  rw [← heq] at hmem
  rcases hmem with rfl | hmem
  · exact hqne rfl
  · exact hqa hmem

private lemma singleton_union_adj {p : OddPrime} {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (ha3 : 3 ≤ a) (hb3 : 3 ≤ b) (hpa : ¬ p.val ∣ a) (hpb : ¬ p.val ∣ b)
    (hcop : Nat.Coprime a b) (hr : Realizes ∅ (P (a : ℤ)) (P (b : ℤ))) :
    LinkAdj {p} (({p} : Vertex) ∪ P (a : ℤ)) (({p} : Vertex) ∪ P (b : ℤ)) := by
  refine ⟨(Set.finite_singleton p).union (P_finite_of_ne_zero (by positivity)),
    (Set.finite_singleton p).union (P_finite_of_ne_zero (by positivity)),
    singleton_union_P_ne ha ha3 hpa,
    singleton_union_P_ne hb hb3 hpb,
    singleton_union_P_ne_of_coprime hcop hb hb3 hpb, ?_⟩
  have h := realizes_union_right (Set.finite_singleton p) hr
  simpa [Set.empty_union, Set.union_comm] using h

private lemma singleton_upper_conn_nat (p : OddPrime) :
    ∀ a : ℕ, Odd a → 3 ≤ a → ¬ p.val ∣ a →
      Relation.ReflTransGen (LinkAdj {p}) (({p} : Vertex) ∪ P ((if p.val = 3 then 5 else 3 : ℕ) : ℤ))
        (({p} : Vertex) ∪ P (a : ℤ)) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha h3 hpa
    by_cases ha3 : a = 3
    · subst ha3
      have hp3 : p.val ≠ 3 := fun h => hpa (by rw [h])
      simp only [hp3, ↓reduceIte]
      exact .refl
    · by_cases ha5 : a = 5
      · subst ha5
        by_cases hp3 : p.val = 3
        · simp only [hp3, ↓reduceIte]
          exact .refl
        · simp only [hp3, ↓reduceIte]
          refine .tail .refl ?_
          exact singleton_union_adj (by decide) (by decide) (by norm_num) (by norm_num)
            (by simpa [hp3] using base_ne_p p) hpa (by decide)
            ⟨2, 3, P_two, rfl, by norm_num⟩
      · have h7 : 7 ≤ a := by
          obtain ⟨k, hk⟩ := ha
          omega
        have hnotboth : ¬ (p.val ∣ (a - 2) ∧ p.val ∣ (a - 4)) := by
          rintro ⟨h1, h2⟩
          have hd2 : p.val ∣ 2 := by
            have heq : (a - 2) = (a - 4) + 2 := by omega
            rw [heq] at h1
            exact (Nat.dvd_add_right h2).mp h1
          have := Nat.le_of_dvd (by norm_num) hd2
          have hpv := p.property.2
          omega
        by_cases hp2 : p.val ∣ (a - 2)
        · have hp4 : ¬ p.val ∣ (a - 4) := fun h => hnotboth ⟨hp2, h⟩
          have hbodd : Odd (a - 4) := by
            obtain ⟨k, hk⟩ := ha
            exact ⟨k - 2, by omega⟩
          have hb3 : 3 ≤ a - 4 := by omega
          refine (ih (a - 4) (by omega) hbodd hb3 hp4).tail ?_
          exact singleton_union_adj hbodd ha hb3 h3 hp4 hpa
            (nat_coprime_sub_four ha (by omega))
            ⟨4, ((a - 4 : ℕ) : ℤ), P_four, rfl, by congr 1; omega⟩
        · have hbodd : Odd (a - 2) := by
            obtain ⟨k, hk⟩ := ha
            exact ⟨k - 1, by omega⟩
          have hb3 : 3 ≤ a - 2 := by omega
          refine (ih (a - 2) (by omega) hbodd hb3 hp2).tail ?_
          exact singleton_union_adj hbodd ha hb3 h3 hp2 hpa
            (nat_coprime_sub_two ha (by omega))
            ⟨2, ((a - 2 : ℕ) : ℤ), P_two, rfl, by congr 1; omega⟩

private lemma singleton_upper_conn {p : OddPrime} {A B : Vertex}
    (hA : A.Finite) (hB : B.Finite) (hpA : p ∈ A) (hpB : p ∈ B)
    (hAne : A ≠ {p}) (hBne : B ≠ {p}) : Relation.ReflTransGen (LinkAdj {p}) A B := by
  have hA'ne : A \ {p} ≠ ∅ := by
    intro h
    apply hAne
    ext q
    constructor
    · intro hq
      by_contra hqp
      have : q ∈ A \ {p} := ⟨hq, hqp⟩
      rw [h] at this
      exact this
    · intro hq
      rw [Set.mem_singleton_iff] at hq
      exact hq ▸ hpA
  have hB'ne : B \ {p} ≠ ∅ := by
    intro h
    apply hBne
    ext q
    constructor
    · intro hq
      by_contra hqp
      have : q ∈ B \ {p} := ⟨hq, hqp⟩
      rw [h] at this
      exact this
    · intro hq
      rw [Set.mem_singleton_iff] at hq
      exact hq ▸ hpB
  obtain ⟨a, ha3, haodd, ha⟩ := exists_odd_nat_P_eq_of_mem_empty_compl (hA.subset Set.diff_subset) hA'ne
  obtain ⟨b, hb3, hbodd, hb⟩ := exists_odd_nat_P_eq_of_mem_empty_compl (hB.subset Set.diff_subset) hB'ne
  have hpa : ¬ p.val ∣ a := by
    intro hd
    have : p ∈ P (a : ℤ) := (P_nat_dvd_iff a p).mpr hd
    rw [ha] at this
    exact this.2 (Set.mem_singleton p)
  have hpb : ¬ p.val ∣ b := by
    intro hd
    have : p ∈ P (b : ℤ) := (P_nat_dvd_iff b p).mpr hd
    rw [hb] at this
    exact this.2 (Set.mem_singleton p)
  have hAeq : ({p} : Vertex) ∪ P (a : ℤ) = A := by
    rw [ha]
    ext q
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_diff]
    constructor
    · rintro (rfl | ⟨hq, _⟩); exact hpA; exact hq
    · intro hq; by_cases hqp : q = p; exact Or.inl hqp; exact Or.inr ⟨hq, hqp⟩
  have hBeq : ({p} : Vertex) ∪ P (b : ℤ) = B := by
    rw [hb]
    ext q
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_diff]
    constructor
    · rintro (rfl | ⟨hq, _⟩); exact hpB; exact hq
    · intro hq; by_cases hqp : q = p; exact Or.inl hqp; exact Or.inr ⟨hq, hqp⟩
  rw [← hAeq, ← hBeq]
  exact (rtg_symm (singleton_upper_conn_nat p a haodd ha3 hpa)).trans
    (singleton_upper_conn_nat p b hbodd hb3 hpb)

private lemma singleton_lower_conn (h3 : H3) (p : OddPrime) :
    ∀ a : ℕ, 0 < a → Odd a → ¬ p.val ∣ a → Relation.ReflTransGen (LinkAdj {p}) ∅ (P (a : ℤ)) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro hpos hodd hpa
    by_cases ha1 : a = 1
    · subst ha1; rw [Nat.cast_one, P_one]
    · by_cases hlt : a < p.val
      · exact h3 p a (by omega) hlt hodd
      · have hgt : p.val < a := by
          by_contra hc
          have heq : a = p.val := by omega
          exact hpa (heq ▸ dvd_refl _)
        have hex : ∃ m : ℕ, a < 2 ^ m * p.val := by
          refine ⟨a, ?_⟩
          have h1 : a < 2 ^ a := Nat.lt_two_pow_self
          have h2 : 1 ≤ p.val := p.property.1.pos
          calc a < 2 ^ a := h1
            _ = 2 ^ a * 1 := (mul_one _).symm
            _ ≤ 2 ^ a * p.val := Nat.mul_le_mul_left _ h2
        let m : ℕ := Nat.find hex
        have hm_spec : a < 2 ^ m * p.val := Nat.find_spec hex
        have hm_pos : 1 ≤ m := by
          by_contra hc
          have hm0 : m = 0 := by omega
          rw [hm0] at hm_spec
          simp at hm_spec
          omega
        have hm_min : 2 ^ (m - 1) * p.val ≤ a := by
          by_contra hc
          push_neg at hc
          exact Nat.find_min hex (by omega : m - 1 < m) hc
        have hm_lt : 2 ^ (m - 1) * p.val < a := by
          refine lt_of_le_of_ne hm_min ?_
          intro heq
          exact hpa (heq ▸ dvd_mul_left p.val _)
        have hpow : 2 ^ m * p.val = 2 * (2 ^ (m - 1) * p.val) := by
          have hm1 : m = (m - 1) + 1 := by omega
          calc 2 ^ m * p.val = 2 ^ ((m - 1) + 1) * p.val := by rw [← hm1]
            _ = 2 ^ (m - 1) * 2 * p.val := by rw [pow_succ]
            _ = 2 * (2 ^ (m - 1) * p.val) := by ring
        let b : ℕ := 2 ^ m * p.val - a
        have hb_pos : 0 < b := by omega
        have hb_lt : b < a := by omega
        have hb_odd : Odd b := by
          obtain ⟨k, hk⟩ := hodd
          refine ⟨2 ^ (m - 1) * p.val - k - 1, ?_⟩
          omega
        have hpb : ¬ p.val ∣ b := by
          intro hdb
          have hds : p.val ∣ b + a := by
            have : b + a = 2 ^ m * p.val := by omega
            rw [this]
            exact dvd_mul_left p.val _
          exact hpa ((Nat.dvd_add_right hdb).mp hds)
        have hcop : Nat.Coprime a b := by
          apply Nat.coprime_of_dvd
          intro q hq hqa hqb
          have hqs : q ∣ 2 ^ m * p.val := by
            have : b + a = 2 ^ m * p.val := by omega
            rw [← this]
            exact dvd_add hqb hqa
          rcases hq.dvd_mul.mp hqs with hq2 | hqp
          · have hd2 : q ∣ 2 := hq.dvd_of_dvd_pow hq2
            have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2
            subst hqeq
            obtain ⟨k, hk⟩ := hodd
            omega
          · have hqeq : q = p.val := (Nat.prime_dvd_prime_iff_eq hq p.property.1).mp hqp
            subst hqeq
            exact hpa hqa
        have hpa_ne : P (a : ℤ) ≠ {p} := by
          intro heq
          have : p ∈ P (a : ℤ) := heq ▸ Set.mem_singleton p
          exact hpa ((P_nat_dvd_iff a p).mp this)
        have hpb_ne : P (b : ℤ) ≠ {p} := by
          intro heq
          have : p ∈ P (b : ℤ) := heq ▸ Set.mem_singleton p
          exact hpb ((P_nat_dvd_iff b p).mp this)
        have hne : P (b : ℤ) ≠ P (a : ℤ) :=
          (P_ne_of_coprime_left hcop hodd (by have := p.property.2; omega)).symm
        refine (ih b hb_lt hb_pos hb_odd hpb).tail ?_
        refine ⟨P_finite_of_ne_zero (by positivity), P_finite_of_ne_zero (by positivity),
          hpb_ne, hpa_ne, hne, ?_⟩
        refine ⟨((2 ^ m * p.val : ℕ) : ℤ), -(b : ℤ), ?_, ?_, ?_⟩
        · push_cast
          rw [P_two_pow_mul, P_singleton]
        · rw [P_neg]
        · congr 1
          omega

private lemma singleton_lower_conn_all (h3 : H3) {p : OddPrime} {A : Vertex}
    (hA : A.Finite) (hpA : p ∉ A) : Relation.ReflTransGen (LinkAdj {p}) ∅ A := by
  obtain ⟨a, hpos, hodd, ha⟩ := exists_odd_nat_P_eq hA
  have hpa : ¬ p.val ∣ a := by
    intro hd
    exact hpA (ha ▸ (P_nat_dvd_iff a p).mpr hd)
  rw [← ha]
  exact singleton_lower_conn h3 p a hpos hodd hpa

private def IsSingletonChar (V : Vertex) : Prop :=
  V.Finite ∧ V ≠ ∅ ∧
    ∀ A B : Vertex, A.Finite → B.Finite → A ≠ V → B ≠ V →
      ¬ Relation.ReflTransGen (LinkAdj V) ∅ A →
      ¬ Relation.ReflTransGen (LinkAdj V) ∅ B →
      Relation.ReflTransGen (LinkAdj V) A B

private lemma isSingletonChar_iff (h3 : H3) (V : Vertex) :
    IsSingletonChar V ↔ ∃ p : OddPrime, V = {p} := by
  constructor
  · rintro ⟨hVfin, hVne, hconn⟩
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hVne
    refine ⟨p, ?_⟩
    ext q
    constructor
    · intro hq
      by_contra hqp
      have hAp : ({p} : Vertex) ≠ V := by
        intro h
        have : q ∈ ({p} : Vertex) := h ▸ hq
        exact hqp this
      have hBq : ({q} : Vertex) ≠ V := by
        intro h
        have : p ∈ ({q} : Vertex) := h ▸ hp
        exact hqp this.symm
      have hnA : ¬ Relation.ReflTransGen (LinkAdj V) ∅ {p} := by
        intro hr
        have hi := rtg_inter_eq hr
        have : p ∈ ({p} : Vertex) ∩ V := ⟨Set.mem_singleton p, hp⟩
        rw [← hi] at this
        exact this.1
      have hnB : ¬ Relation.ReflTransGen (LinkAdj V) ∅ {q} := by
        intro hr
        have hi := rtg_inter_eq hr
        have : q ∈ ({q} : Vertex) ∩ V := ⟨Set.mem_singleton q, hq⟩
        rw [← hi] at this
        exact this.1
      have hAB := hconn {p} {q} (Set.finite_singleton p) (Set.finite_singleton q) hAp hBq hnA hnB
      have hi := rtg_inter_eq hAB
      have : p ∈ ({p} : Vertex) ∩ V := ⟨Set.mem_singleton p, hp⟩
      rw [hi] at this
      exact hqp this.1.symm
    · intro hq
      exact (Set.mem_singleton_iff.mp hq) ▸ hp
  · rintro ⟨p, rfl⟩
    refine ⟨Set.finite_singleton p, Set.singleton_ne_empty p, ?_⟩
    intro A B hA hB hAne hBne hnA hnB
    have hpA : p ∈ A := by
      by_contra hnot
      exact hnA (singleton_lower_conn_all h3 hA hnot)
    have hpB : p ∈ B := by
      by_contra hnot
      exact hnB (singleton_lower_conn_all h3 hB hnot)
    exact singleton_upper_conn hA hB hpA hpB hAne hBne

private lemma isAut_isSingletonChar_iff {e : Equiv.Perm Vertex} (he : IsAut e) (V : Vertex) :
    IsSingletonChar V ↔ IsSingletonChar (e V) := by
  have hempty : e ∅ = ∅ := isAut_map_empty he
  have hsempty : e.symm ∅ = ∅ := isAut_map_empty (isAut_symm he)
  unfold IsSingletonChar
  constructor
  · rintro ⟨hVfin, hVne, hconn⟩
    refine ⟨(isAut_finite_iff he V).mp hVfin, ?_, ?_⟩
    · intro h; apply hVne; rw [← hempty] at h; exact e.injective h
    · intro A B hA hB hAV hBV hnA hnB
      have hA' : (e.symm A).Finite := (isAut_finite_iff (isAut_symm he) A).mp hA
      have hB' : (e.symm B).Finite := (isAut_finite_iff (isAut_symm he) B).mp hB
      have hAV' : e.symm A ≠ V := fun h => hAV (by rw [← h, Equiv.apply_symm_apply])
      have hBV' : e.symm B ≠ V := fun h => hBV (by rw [← h, Equiv.apply_symm_apply])
      have hnA' : ¬ Relation.ReflTransGen (LinkAdj V) ∅ (e.symm A) := by
        intro hr
        apply hnA
        have := (isAut_rtg_linkAdj_iff he).mp hr
        simpa [hempty] using this
      have hnB' : ¬ Relation.ReflTransGen (LinkAdj V) ∅ (e.symm B) := by
        intro hr
        apply hnB
        have := (isAut_rtg_linkAdj_iff he).mp hr
        simpa [hempty] using this
      have hr := hconn (e.symm A) (e.symm B) hA' hB' hAV' hBV' hnA' hnB'
      have := (isAut_rtg_linkAdj_iff he).mp hr
      simpa using this
  · rintro ⟨hVfin, hVne, hconn⟩
    refine ⟨(isAut_finite_iff he V).mpr hVfin, ?_, ?_⟩
    · intro h; apply hVne; rw [h, hempty]
    · intro A B hA hB hAV hBV hnA hnB
      have hA' : (e A).Finite := (isAut_finite_iff he A).mp hA
      have hB' : (e B).Finite := (isAut_finite_iff he B).mp hB
      have hAV' : e A ≠ e V := e.injective.ne hAV
      have hBV' : e B ≠ e V := e.injective.ne hBV
      have hnA' : ¬ Relation.ReflTransGen (LinkAdj (e V)) ∅ (e A) := by
        intro hr
        apply hnA
        rw [← hempty] at hr
        exact (isAut_rtg_linkAdj_iff he).mpr hr
      have hnB' : ¬ Relation.ReflTransGen (LinkAdj (e V)) ∅ (e B) := by
        intro hr
        apply hnB
        rw [← hempty] at hr
        exact (isAut_rtg_linkAdj_iff he).mpr hr
      have hr := hconn (e A) (e B) hA' hB' hAV' hBV' hnA' hnB'
      exact (isAut_rtg_linkAdj_iff he).mpr hr

private lemma aut_of_preservesSums {e : Equiv.Perm Vertex} {σ : Equiv.Perm OddPrime}
    (hσ : PreservesSums σ) (hσs : PreservesSums σ.symm)
    (heq : ∀ A : Vertex, A.Finite → e A = σ '' A) : IsAut e := by
  have hfin_iff : ∀ A : Vertex, A.Finite ↔ (e A).Finite := by
    intro A
    constructor
    · intro hA; rw [heq A hA]; exact hA.image σ
    · intro heA
      have hBfin : (σ.symm '' e A).Finite := heA.image σ.symm
      have heB : e (σ.symm '' e A) = e A := by
        rw [heq _ hBfin, Set.image_image]
        simp
      have : σ.symm '' e A = A := e.injective heB
      exact this ▸ hBfin
  intro S
  constructor
  · rintro ⟨hSfin, hS⟩
    refine ⟨hSfin.image e, ?_⟩
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ hAB hAC hBC
    have hAB' : A ≠ B := fun h => hAB (congrArg e h)
    have hAC' : A ≠ C := fun h => hAC (congrArg e h)
    have hBC' : B ≠ C := fun h => hBC (congrArg e h)
    have hr := hS A hA B hB C hC hAB' hAC' hBC'
    obtain ⟨hAfin, hBfin, hCfin⟩ := realizes_finite_of_ne hAB' hAC' hBC' hr
    rw [heq A hAfin, heq B hBfin, heq C hCfin]
    exact realizes_of_preservesSums hσ hAB' hAC' hBC' hr
  · rintro ⟨hSfin, hS⟩
    refine ⟨?_, ?_⟩
    · have : S = e.symm '' (e '' S) := by ext x; simp
      rw [this]
      exact hSfin.image e.symm
    · intro A hA B hB C hC hAB hAC hBC
      have hr := hS (e A) ⟨A, hA, rfl⟩ (e B) ⟨B, hB, rfl⟩ (e C) ⟨C, hC, rfl⟩
        (e.injective.ne hAB) (e.injective.ne hAC) (e.injective.ne hBC)
      obtain ⟨heAfin, heBfin, heCfin⟩ :=
        realizes_finite_of_ne (e.injective.ne hAB) (e.injective.ne hAC) (e.injective.ne hBC) hr
      have hAfin : A.Finite := (hfin_iff A).mpr heAfin
      have hBfin : B.Finite := (hfin_iff B).mpr heBfin
      have hCfin : C.Finite := (hfin_iff C).mpr heCfin
      rw [heq A hAfin, heq B hBfin, heq C hCfin] at hr
      have h1 := realizes_of_preservesSums hσs
        (Set.image_injective.mpr σ.injective |>.ne hAB)
        (Set.image_injective.mpr σ.injective |>.ne hAC)
        (Set.image_injective.mpr σ.injective |>.ne hBC) hr
      simpa [Set.image_image] using h1

private lemma preservesSums_of_isAut {e : Equiv.Perm Vertex} {σ : Equiv.Perm OddPrime}
    (he : IsAut e) (heq : ∀ A : Vertex, A.Finite → e A = σ '' A) : PreservesSums σ := by
  intro x y hcop hxy hxz hyz
  have hx0 : x ≠ 0 := by
    intro h0; subst h0; apply hyz; simp
  have hy0 : y ≠ 0 := by
    intro h0; subst h0; apply hxz; simp
  have hxy0 : x + y ≠ 0 := by
    intro h0; apply hxy
    have : y = -x := eq_neg_of_add_eq_zero_right h0
    rw [this, P_neg]
  have hr : Realizes (P x) (P y) (P (x + y)) := ⟨x, y, rfl, rfl, rfl⟩
  have hr' := (isAut_realizes_iff he hxy hxz hyz).mp hr
  rw [heq _ (P_finite_of_ne_zero hx0), heq _ (P_finite_of_ne_zero hy0),
    heq _ (P_finite_of_ne_zero hxy0)] at hr'
  exact hr'

private lemma aut_to_perm (h3 : H3) {e : Equiv.Perm Vertex} (he : IsAut e) :
    ∃ σ : Equiv.Perm OddPrime, PreservesSums σ ∧ PreservesSums σ.symm ∧
      ∀ A : Vertex, A.Finite → e A = σ '' A := by
  have hfwd : ∀ p : OddPrime, ∃ q : OddPrime, e {p} = {q} := by
    intro p
    have hc : IsSingletonChar {p} := (isSingletonChar_iff h3 {p}).mpr ⟨p, rfl⟩
    exact (isSingletonChar_iff h3 (e {p})).mp ((isAut_isSingletonChar_iff he {p}).mp hc)
  have hbwd : ∀ p : OddPrime, ∃ q : OddPrime, e.symm {p} = {q} := by
    intro p
    have hc : IsSingletonChar {p} := (isSingletonChar_iff h3 {p}).mpr ⟨p, rfl⟩
    exact (isSingletonChar_iff h3 (e.symm {p})).mp ((isAut_isSingletonChar_iff (isAut_symm he) {p}).mp hc)
  let σ : Equiv.Perm OddPrime :=
    { toFun := fun p => Classical.choose (hfwd p)
      invFun := fun p => Classical.choose (hbwd p)
      left_inv := fun p => by
        have h1 := Classical.choose_spec (hfwd p)
        have h2 := Classical.choose_spec (hbwd (Classical.choose (hfwd p)))
        have : ({Classical.choose (hbwd (Classical.choose (hfwd p)))} : Vertex) = {p} := by
          rw [← h2, ← h1, Equiv.symm_apply_apply]
        exact Set.singleton_eq_singleton_iff.mp this
      right_inv := fun p => by
        have h1 := Classical.choose_spec (hbwd p)
        have h2 := Classical.choose_spec (hfwd (Classical.choose (hbwd p)))
        have : ({Classical.choose (hfwd (Classical.choose (hbwd p)))} : Vertex) = {p} := by
          rw [← h2, ← h1, Equiv.apply_symm_apply]
        exact Set.singleton_eq_singleton_iff.mp this }
  have hσ_spec : ∀ p : OddPrime, e {p} = {σ p} := fun p => Classical.choose_spec (hfwd p)
  have hmem_char : ∀ (p : OddPrime) (A : Vertex), A.Finite →
      (p ∈ A ↔ A = {p} ∨ (A ≠ {p} ∧ ¬ Relation.ReflTransGen (LinkAdj {p}) ∅ A)) := by
    intro p A hA
    constructor
    · intro hpA
      by_cases hAe : A = {p}
      · exact Or.inl hAe
      · refine Or.inr ⟨hAe, ?_⟩
        intro hr
        have hi := rtg_inter_eq hr
        have : p ∈ A ∩ {p} := ⟨hpA, Set.mem_singleton p⟩
        rw [← hi] at this
        exact this.1
    · rintro (rfl | ⟨_, hnr⟩)
      · exact Set.mem_singleton p
      · by_contra hnot
        exact hnr (singleton_lower_conn_all h3 hA hnot)
  have heq : ∀ A : Vertex, A.Finite → e A = σ '' A := by
    intro A hA
    have heA : (e A).Finite := (isAut_finite_iff he A).mp hA
    have hempty : e ∅ = ∅ := isAut_map_empty he
    ext q
    constructor
    · intro hq
      refine ⟨σ.symm q, ?_, σ.apply_symm_apply q⟩
      rw [hmem_char (σ.symm q) A hA]
      rw [hmem_char q (e A) heA] at hq
      have hs : e {σ.symm q} = {q} := by
        rw [hσ_spec, σ.apply_symm_apply]
      rcases hq with hEq | ⟨hNe, hnr⟩
      · left; exact e.injective (hEq.trans hs.symm)
      · refine Or.inr ⟨fun h => hNe (by rw [h, hs]), ?_⟩
        intro hr
        apply hnr
        have := (isAut_rtg_linkAdj_iff he).mp hr
        simpa [hempty, hs] using this
    · rintro ⟨p, hp, rfl⟩
      rw [hmem_char (σ p) (e A) heA]
      rw [hmem_char p A hA] at hp
      have hs := hσ_spec p
      rcases hp with rfl | ⟨hNe, hnr⟩
      · exact Or.inl hs
      · refine Or.inr ⟨fun h => hNe (e.injective (h.trans hs.symm)), ?_⟩
        intro hr
        apply hnr
        rw [← hempty, ← hs] at hr
        exact (isAut_rtg_linkAdj_iff he).mpr hr
  have heq_symm : ∀ A : Vertex, A.Finite → e.symm A = σ.symm '' A := by
    intro A hA
    have hB : (σ.symm '' A).Finite := hA.image σ.symm
    have h1 := heq (σ.symm '' A) hB
    have h2 : σ '' (σ.symm '' A) = A := by ext x; simp
    rw [h2] at h1
    have h3 : e.symm (e (σ.symm '' A)) = σ.symm '' A := e.symm_apply_apply _
    rw [h1] at h3
    exact h3
  exact ⟨σ, preservesSums_of_isAut he heq, preservesSums_of_isAut (isAut_symm he) heq_symm, heq⟩

end Helpers

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_mo_439170_c2.main := by
  intro h1 h2 h3
  refine ⟨h1, h2, ?_⟩
  intro e
  constructor
  · exact aut_to_perm h3
  · rintro ⟨σ, hσ, hσs, heq⟩
    exact aut_of_preservesSums hσ hσs heq

end OMA.R_mo_439170_c2_R1

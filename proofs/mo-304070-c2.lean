import OMAStatements.S_mo_304070_c2
import Mathlib

namespace W304070

open Filter Topology

section Loc
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

theorem dedekind (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    {x y : A} (h : x * y = 1) : y * x = 1 := by
  have : IsNoetherian k A := inferInstance
  have : IsNoetherianRing A := isNoetherian_of_tower k this
  exact mul_eq_one_comm.1 h

theorem mem_jac (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    [IsLocalRing A] (x : A) : x ∈ Ring.jacobson A ↔ ¬ IsUnit x := by
  constructor
  · intro hx hu
    exact (Ring.jacobson_lt_top A).ne (Ideal.eq_top_of_isUnit_mem _ hx hu)
  · intro hx
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro m hm
    by_contra hxm
    obtain ⟨y, z, hz, h⟩ := hm.exists_inv hxm
    have hzu : ¬ IsUnit z := fun hu => hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hu)
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one h with h1 | h1
    · obtain ⟨u, hu⟩ := h1
      have h2 : (↑u⁻¹ * y) * x = 1 := by
        rw [mul_assoc, ← hu, Units.inv_mul]
      exact hx ⟨⟨x, ↑u⁻¹ * y, dedekind k h2, h2⟩, rfl⟩
    · exact hzu h1

theorem jac_mul_left {x : A} (y : A) (hx : x ∈ Ring.jacobson A) : y * x ∈ Ring.jacobson A :=
  Ideal.mul_mem_left _ _ hx

theorem jac_mul_right {x : A} (y : A) (hx : x ∈ Ring.jacobson A) : x * y ∈ Ring.jacobson A :=
  Ideal.mul_mem_right _ _ hx

/-- a complement to the radical of dimension at most `r` -/
theorem exists_theta [Module.Finite k A] [IsLocalRing A] {r : ℕ} (hr : 1 ≤ r)
    (h : Module.finrank k
      (Ring.jacobson A ⧸ (Ring.jacobson A ^ 2).submoduleOf (Ring.jacobson A)) = r) :
    ∃ θ : Fin r → A, ∀ a : A, ∃ s ∈ Submodule.span k (Set.range θ), a - s ∈ Ring.jacobson A := by
  classical
  set J := Ring.jacobson A with hJ
  set Q := (J ⧸ (J ^ 2).submoduleOf J) with hQ
  have hnt : Nontrivial Q := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have h0 := Module.finrank_zero_of_subsingleton (R := k) (M := Q)
    exact absurd (h.symm.trans h0) (by omega)
  obtain ⟨c, hc⟩ := exists_ne (0 : Q)
  let f : A →ₗ[k] Q := (LinearMap.toSpanSingleton A Q c).restrictScalars k
  have hker : ∀ a : A, f a = 0 → a ∈ J := by
    intro a ha
    rw [mem_jac k]
    rintro ⟨u, rfl⟩
    apply hc
    have h2 : (u : A) • c = 0 := ha
    calc c = (↑u⁻¹ * (u : A)) • c := by rw [Units.inv_mul, one_smul]
      _ = 0 := by rw [mul_smul, h2, smul_zero]
  have hfr : Module.finrank k (LinearMap.range f) ≤ r := by
    rw [← h]; exact Submodule.finrank_le _
  set d := Module.finrank k (LinearMap.range f) with hd
  let b := Module.finBasis k (LinearMap.range f)
  choose g hg using fun i : Fin d => (b i).2
  have hdr : d ≤ r := hfr
  have hd0 : ∀ i : Fin d, (i : ℕ) < d := fun i => i.2
  refine ⟨fun i => if hi : (i : ℕ) < d then g ⟨i, hi⟩ else 0, fun a => ?_⟩
  let y : LinearMap.range f := ⟨f a, a, rfl⟩
  refine ⟨∑ i, b.repr y i • g i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i, lt_of_lt_of_le (hd0 i) hdr⟩, by simp [hd0 i]⟩), hker _ ?_⟩
  have h3 := congrArg Subtype.val (b.sum_repr y)
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [map_smul, hg]
  rw [Submodule.coe_sum] at h3
  exact h3.symm

theorem exists_v {r : ℕ} [Module.Finite k A]
    (h : Module.finrank k
      (Ring.jacobson A ⧸ (Ring.jacobson A ^ 2).submoduleOf (Ring.jacobson A)) = r) :
    ∃ v : Fin r → A, (∀ i, v i ∈ Ring.jacobson A) ∧ ∀ a ∈ Ring.jacobson A,
      ∃ s ∈ Submodule.span k (Set.range v), a - s ∈ Ring.jacobson A ^ 2 := by
  set J := Ring.jacobson A with hJ
  let b := Module.finBasisOfFinrankEq k _ h
  choose g hg using fun i => Submodule.Quotient.mk_surjective ((J ^ 2).submoduleOf J) (b i)
  refine ⟨fun i => (g i : A), fun i => (g i).2, fun a ha => ?_⟩
  let y : (J ⧸ (J ^ 2).submoduleOf J) := Submodule.Quotient.mk ⟨a, ha⟩
  refine ⟨∑ i, b.repr y i • (g i : A), Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  have h3 : ((J ^ 2).submoduleOf J).mkQ (⟨a, ha⟩ - ∑ i, b.repr y i • g i) = 0 := by
    have h4 : ((J ^ 2).submoduleOf J).mkQ (∑ i, b.repr y i • g i) = y := by
      refine (map_sum (((J ^ 2).submoduleOf J).mkQ) _ _).trans ?_
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (b.sum_repr y)
      rw [← hg i]; rfl
    rw [map_sub, h4, sub_eq_zero]; rfl
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h3
  have h5 := Submodule.mem_comap.1 h3
  simpa using h5

theorem jac_sub_adjoin {r l : ℕ} (v : Fin r → A) (hv : ∀ i, v i ∈ Ring.jacobson A)
    (hs : ∀ a ∈ Ring.jacobson A,
      ∃ s ∈ Submodule.span k (Set.range v), a - s ∈ Ring.jacobson A ^ 2)
    (hl : Ring.jacobson A ^ l = ⊥) :
    ∀ a ∈ Ring.jacobson A, a ∈ Algebra.adjoin k (Set.range v) := by
  set J := Ring.jacobson A with hJ
  have hsp : ∀ s ∈ Submodule.span k (Set.range v), s ∈ Algebra.adjoin k (Set.range v) ∧ s ∈ J := by
    intro s hs
    refine ⟨Algebra.span_le_adjoin k _ hs, ?_⟩
    have : Submodule.span k (Set.range v) ≤ J.restrictScalars k := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hv i
    exact this hs
  have key : ∀ n : ℕ, ∀ a ∈ J, ∃ m ∈ Algebra.adjoin k (Set.range v), m ∈ J ∧ a - m ∈ J ^ (n + 2) := by
    intro n
    induction n with
    | zero =>
      intro a ha
      obtain ⟨s, hs1, hs2⟩ := hs a ha
      exact ⟨s, (hsp s hs1).1, (hsp s hs1).2, hs2⟩
    | succ n ih =>
      have h2 : ∀ a ∈ J * J, ∃ m ∈ Algebra.adjoin k (Set.range v), m ∈ J ∧
          a - m ∈ J ^ (n + 1 + 2) := by
        intro a ha
        refine Submodule.mul_induction_on ha ?_ ?_
        · intro x hx y hy
          obtain ⟨m, hm1, hm2, hm3⟩ := ih x hx
          obtain ⟨m', hm1', hm2', hm3'⟩ := ih y hy
          refine ⟨m * m', mul_mem hm1 hm1', Ideal.mul_mem_left _ _ hm2', ?_⟩
          have e : x * y - m * m' = (x - m) * y + m * (y - m') := by noncomm_ring
          rw [e]
          refine add_mem ?_ ?_
          · rw [show n + 1 + 2 = (n + 2) + 1 from rfl, Submodule.pow_succ]
            exact Ideal.mul_mem_mul hm3 hy
          · rw [show n + 1 + 2 = (n + 2) + 1 from rfl, Ideal.IsTwoSided.pow_succ]
            exact Ideal.mul_mem_mul hm2 hm3'
        · rintro x y ⟨m, h1, h2, h3⟩ ⟨m', h1', h2', h3'⟩
          refine ⟨m + m', add_mem h1 h1', add_mem h2 h2', ?_⟩
          rw [add_sub_add_comm]; exact add_mem h3 h3'
      intro a ha
      obtain ⟨s, hs1, hs2⟩ := hs a ha
      obtain ⟨m, h1, h2', h3⟩ := h2 (a - s) (by rwa [Submodule.pow_succ, Submodule.pow_one] at hs2)
      refine ⟨s + m, add_mem (hsp s hs1).1 h1, add_mem (hsp s hs1).2 h2', ?_⟩
      rwa [← sub_sub]
  intro a ha
  obtain ⟨m, h1, h2, h3⟩ := key l a ha
  have h4 : a - m ∈ J ^ l := Ideal.pow_le_pow_right (by omega) h3
  rw [hl, Submodule.mem_bot, sub_eq_zero] at h4
  rwa [h4]

/-- words of length below `l` in `r` letters -/
abbrev Wd (r l : ℕ) := Σ n : Fin l, List.Vector (Fin r) n

theorem prod_mem_pow {r : ℕ} (v : Fin r → A) (hv : ∀ i, v i ∈ Ring.jacobson A) (w : List (Fin r)) :
    (w.map v).prod ∈ Ring.jacobson A ^ w.length := by
  induction w with
  | nil => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (hv i) ih

theorem adjoin_span {r l : ℕ} (v : Fin r → A)
    (hl : ∀ w : List (Fin r), l ≤ w.length → (w.map v).prod = 0) :
    ∀ a ∈ Algebra.adjoin k (Set.range v),
      a ∈ Submodule.span k (Set.range fun w : Wd r l => (w.2.toList.map v).prod) := by
  intro a ha
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at ha
  refine Submodule.span_le.2 ?_ ha
  intro x hx
  have h1 : ∃ w : List (Fin r), (w.map v).prod = x := by
    induction hx using Submonoid.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨[i], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨w, rfl⟩ := hx
      obtain ⟨w', rfl⟩ := hy
      exact ⟨w ++ w', by simp⟩
  obtain ⟨w, rfl⟩ := h1
  by_cases h : w.length < l
  · exact Submodule.subset_span ⟨⟨⟨w.length, h⟩, ⟨w, rfl⟩⟩, rfl⟩
  · rw [hl w (by omega)]; exact Submodule.zero_mem _

end Loc

section Core
variable {k : Type*} [Field k]

/-- the span of the `Θ` and the algebra generated by the `V` -/
def big (k : Type*) [Field k] {C : Type*} [Ring C] [Algebra k C] {r : ℕ} (Θ V : Fin r → C) :
    Submodule k C :=
  Submodule.span k (Set.range Θ) ⊔ Subalgebra.toSubmodule (Algebra.adjoin k (Set.range V))

section
variable {C : Type*} [Ring C] [Algebra k C] {r : ℕ} {Θ V : Fin r → C}

theorem theta_mem (a : Fin r) : Θ a ∈ big k Θ V :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨a, rfl⟩)

theorem adj_mem {x : C} (h : x ∈ Algebra.adjoin k (Set.range V)) : x ∈ big k Θ V :=
  Submodule.mem_sup_right h

theorem big_lin (g : C →ₗ[k] C) (M : Submodule k C) (h1 : ∀ a, g (Θ a) ∈ M)
    (h2 : ∀ s ∈ Algebra.adjoin k (Set.range V), g s ∈ M) : ∀ x ∈ big k Θ V, g x ∈ M := by
  have : big k Θ V ≤ M.comap g := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact h1 a
    · intro s hs; exact h2 s hs
  exact this

theorem big_mul (h1 : ∀ a b, Θ a * Θ b ∈ big k Θ V) (h2 : ∀ a i, Θ a * V i ∈ big k Θ V)
    (h3 : ∀ i a, V i * Θ a ∈ big k Θ V) :
    ∀ x ∈ big k Θ V, ∀ y ∈ big k Θ V, x * y ∈ big k Θ V := by
  have R1 : ∀ x ∈ Algebra.adjoin k (Set.range V), ∀ b, x * Θ b ∈ big k Θ V := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h3 i
    | algebraMap c =>
      intro b
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (theta_mem b)
    | add x y _ _ hx hy => intro b; rw [add_mul]; exact add_mem (hx b) (hy b)
    | mul x y hx' hy' hx hy =>
      intro b
      rw [mul_assoc]
      exact big_lin (LinearMap.mulLeft k x) _ hx (fun s hs => adj_mem (mul_mem hx' hs)) _ (hy b)
  have R2 : ∀ x ∈ Algebra.adjoin k (Set.range V), ∀ b, Θ b * x ∈ big k Θ V := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact fun a => h2 a i
    | algebraMap c =>
      intro b
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (theta_mem b)
    | add x y _ _ hx hy => intro b; rw [mul_add]; exact add_mem (hx b) (hy b)
    | mul x y hx' hy' hx hy =>
      intro b
      rw [← mul_assoc]
      exact big_lin (LinearMap.mulRight k y) _ hy (fun s hs => adj_mem (mul_mem hs hy')) _ (hx b)
  intro x hx y hy
  refine big_lin (LinearMap.mulRight k y) _ ?_ ?_ x hx
  · intro a
    exact big_lin (LinearMap.mulLeft k (Θ a)) _ (h1 a) (fun s hs => R2 s hs a) y hy
  · intro s hs
    exact big_lin (LinearMap.mulLeft k s) _ (R1 s hs) (fun t ht => adj_mem (mul_mem hs ht)) y hy

end

abbrev Ix (r l : ℕ) := Fin r ⊕ Wd r l

/-- the spanning family -/
def fam {A : Type*} [Ring A] {r : ℕ} (l : ℕ) (θ v : Fin r → A) : Ix r l → A :=
  Sum.elim θ fun w => (w.2.toList.map v).prod

/-- the finite set of data -/
abbrev Dt (k : Type*) (r l : ℕ) := Fin 3 × Fin r × Fin r → Ix r l → k

/-- the algebra `A` with form `ε` has the data `c`, `e` -/
def Rep {r l : ℕ} (c : Dt k r l) (e : Ix r l → k) (A : Type*) [Ring A] [Algebra k A] : Prop :=
  ∃ (θ v : Fin r → A) (ε : A →ₗ[k] k),
    (∀ I : Ideal A, (∀ x ∈ I, ε x = 0) → I = ⊥) ∧
    Submodule.span k (Set.range (fam l θ v)) = ⊤ ∧
    (∀ w : List (Fin r), l ≤ w.length → (w.map v).prod = 0) ∧
    (∀ a b, θ a * θ b = ∑ j, c (0, a, b) j • fam l θ v j) ∧
    (∀ a b, θ a * v b = ∑ j, c (1, a, b) j • fam l θ v j) ∧
    (∀ a b, v a * θ b = ∑ j, c (2, a, b) j • fam l θ v j) ∧
    ∀ j, ε (fam l θ v j) = e j

section
variable {C : Type*} [Ring C] [Algebra k C] {r l : ℕ} {Θ V : Fin r → C}

theorem fam_mem (j : Ix r l) : fam l Θ V j ∈ big k Θ V := by
  rcases j with a | w
  · exact theta_mem a
  · refine adj_mem ?_
    refine Subalgebra.list_prod_mem _ fun x hx => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact Algebra.subset_adjoin ⟨i, rfl⟩

theorem big_le (hl : ∀ w : List (Fin r), l ≤ w.length → (w.map V).prod = 0) :
    big k Θ V ≤ Submodule.span k (Set.range (fam l Θ V)) := by
  refine sup_le ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨Sum.inl a, rfl⟩
  · intro s hs
    refine Submodule.span_mono ?_ (adjoin_span V hl s hs)
    rintro _ ⟨w, rfl⟩; exact ⟨Sum.inr w, rfl⟩
end

theorem list_prod_pair {A B : Type*} [Ring A] [Ring B] {r : ℕ} (v : Fin r → A) (v' : Fin r → B)
    (w : List (Fin r)) :
    (w.map fun i => (v i, v' i)).prod = ((w.map v).prod, (w.map v').prod) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ih]

theorem iso_of_rep {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] {r l : ℕ}
    {c : Dt k r l} {e : Ix r l → k} (hA : Rep c e A) (hB : Rep c e B) :
    Nonempty (A ≃ₐ[k] B) := by
  obtain ⟨θ, v, ε, fr, sp, hl, c0, c1, c2, he⟩ := hA
  obtain ⟨θ', v', ε', fr', sp', hl', c0', c1', c2', he'⟩ := hB
  let Θ : Fin r → A × B := fun i => (θ i, θ' i)
  let V : Fin r → A × B := fun i => (v i, v' i)
  have hV : ∀ w : List (Fin r), l ≤ w.length → (w.map V).prod = 0 := by
    intro w hw
    rw [list_prod_pair, hl w hw, hl' w hw]; rfl
  have hfam : ∀ j, fam l Θ V j = (fam l θ v j, fam l θ' v' j) := by
    rintro (a | w)
    · rfl
    · exact list_prod_pair _ _ _
  have hsum : ∀ c : Ix r l → k, ((∑ j, c j • fam l θ v j, ∑ j, c j • fam l θ' v' j) : A × B)
      ∈ big k Θ V := by
    intro c
    have : ((∑ j, c j • fam l θ v j, ∑ j, c j • fam l θ' v' j) : A × B)
        = ∑ j, c j • fam l Θ V j := by
      simp only [hfam]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (fam_mem j)
  have hmul : ∀ x ∈ big k Θ V, ∀ y ∈ big k Θ V, x * y ∈ big k Θ V := by
    refine big_mul ?_ ?_ ?_
    · intro a b
      have : Θ a * Θ b = (θ a * θ b, θ' a * θ' b) := rfl
      rw [this, c0, c0']; exact hsum _
    · intro a b
      have : Θ a * V b = (θ a * v b, θ' a * v' b) := rfl
      rw [this, c1, c1']; exact hsum _
    · intro a b
      have : V a * Θ b = (v a * θ b, v' a * θ' b) := rfl
      rw [this, c2, c2']; exact hsum _
  have hε : ∀ x ∈ big k Θ V, ε x.1 = ε' x.2 := by
    intro x hx
    have h1 := big_le hV hx
    have h2 : Submodule.span k (Set.range (fam l Θ V)) ≤
        LinearMap.ker (ε ∘ₗ LinearMap.fst k A B - ε' ∘ₗ LinearMap.snd k A B) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp [hfam, he, he']
    have h3 := LinearMap.mem_ker.1 (h2 h1)
    simpa [sub_eq_zero] using h3
  have sA : ∀ a : A, ∃ x ∈ big k Θ V, x.1 = a := by
    intro a
    have h1 : Submodule.span k (Set.range (fam l θ v)) ≤
        (big k Θ V).map (LinearMap.fst k A B) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨fam l Θ V j, fam_mem j, by simp [hfam]⟩
    obtain ⟨x, hx, hxa⟩ := h1 (sp ▸ Submodule.mem_top : a ∈ _)
    exact ⟨x, hx, hxa⟩
  have sB : ∀ a : B, ∃ x ∈ big k Θ V, x.2 = a := by
    intro a
    have h1 : Submodule.span k (Set.range (fam l θ' v')) ≤
        (big k Θ V).map (LinearMap.snd k A B) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨fam l Θ V j, fam_mem j, by simp [hfam]⟩
    obtain ⟨x, hx, hxa⟩ := h1 (sp' ▸ Submodule.mem_top : a ∈ _)
    exact ⟨x, hx, hxa⟩
  have iB : ∀ x ∈ big k Θ V, x.1 = 0 → x = 0 := by
    intro x hx hx0
    let I : Ideal B :=
      { carrier := {b | ((0, b) : A × B) ∈ big k Θ V}
        zero_mem' := (big k Θ V).zero_mem
        add_mem' := fun {a b} ha hb => by
          have ha' : ((0, a) : A × B) ∈ big k Θ V := ha
          have hb' : ((0, b) : A × B) ∈ big k Θ V := hb
          have := add_mem ha' hb'
          simpa using this
        smul_mem' := fun y b hb => by
          obtain ⟨z, hz, rfl⟩ := sB y
          have := hmul z hz _ hb
          simpa [Prod.mul_def] using this }
    have hI : I = ⊥ := fr' I fun b hb => by
      have := hε _ hb
      simpa using this.symm
    have h2 : x.2 ∈ I := by
      change (0, x.2) ∈ big k Θ V
      rw [← hx0]; exact hx
    rw [hI, Submodule.mem_bot] at h2
    exact Prod.ext hx0 h2
  have iA : ∀ x ∈ big k Θ V, x.2 = 0 → x = 0 := by
    intro x hx hx0
    let I : Ideal A :=
      { carrier := {b | ((b, 0) : A × B) ∈ big k Θ V}
        zero_mem' := (big k Θ V).zero_mem
        add_mem' := fun {a b} ha hb => by
          have ha' : ((a, 0) : A × B) ∈ big k Θ V := ha
          have hb' : ((b, 0) : A × B) ∈ big k Θ V := hb
          have := add_mem ha' hb'
          simpa using this
        smul_mem' := fun y b hb => by
          obtain ⟨z, hz, rfl⟩ := sA y
          have := hmul z hz _ hb
          simpa [Prod.mul_def] using this }
    have hI : I = ⊥ := fr I fun b hb => by
      have := hε _ hb
      simpa using this
    have h2 : x.1 ∈ I := by
      change (x.1, 0) ∈ big k Θ V
      rw [← hx0]; exact hx
    rw [hI, Submodule.mem_bot] at h2
    exact Prod.ext h2 hx0
  let R : Subalgebra k (A × B) :=
    { carrier := big k Θ V
      add_mem' := fun ha hb => add_mem ha hb
      mul_mem' := fun ha hb => hmul _ ha _ hb
      algebraMap_mem' := fun c => adj_mem (Subalgebra.algebraMap_mem _ c) }
  let f : R →ₐ[k] A := (AlgHom.fst k A B).comp R.val
  let g : R →ₐ[k] B := (AlgHom.snd k A B).comp R.val
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext (iB x.1 x.2 hx), fun a => ?_⟩
    obtain ⟨x, hx, h⟩ := sA a
    exact ⟨⟨x, hx⟩, h⟩
  have hg : Function.Bijective g := by
    refine ⟨(injective_iff_map_eq_zero g).2 fun x hx => Subtype.ext (iA x.1 x.2 hx), fun a => ?_⟩
    obtain ⟨x, hx, h⟩ := sB a
    exact ⟨⟨x, hx⟩, h⟩
  exact ⟨(AlgEquiv.ofBijective f hf).symm.trans (AlgEquiv.ofBijective g hg)⟩

end Core

section Cls
open OMA.S_mo_304070_c2

universe u
variable {k : Type u} [Field k] {r l : ℕ}

theorem exists_span (hr : 1 ≤ r) (A : LocalAlg k r l) : ∃ θ v : Fin r → A.carrier,
    Submodule.span k (Set.range (fam l θ v)) = ⊤ ∧
    (∀ w : List (Fin r), l ≤ w.length → (w.map v).prod = 0) := by
  have := A.finite
  have := A.isLocal
  obtain ⟨θ, hθ⟩ := exists_theta hr A.finrank_cotangent
  obtain ⟨v, hv, hs⟩ := exists_v A.finrank_cotangent
  have hl : ∀ w : List (Fin r), l ≤ w.length → (w.map v).prod = 0 := by
    intro w hw
    have h1 := Ideal.pow_le_pow_right hw (prod_mem_pow v hv w)
    have h2 : (w.map v).prod ∈ (⊥ : Ideal A.carrier) := by
      rw [← A.jacobson_pow]; exact h1
    exact h2
  refine ⟨θ, v, eq_top_iff.2 (le_trans ?_ (big_le hl)), hl⟩
  intro a _
  obtain ⟨s, h1, h2⟩ := hθ a
  have h3 := jac_sub_adjoin v hv hs A.jacobson_pow _ h2
  rw [← add_sub_cancel s a]
  exact add_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h3)

theorem exists_rep (hr : 1 ≤ r) (A : LocalAlg k r l) (hA : IsFrobenius k A.carrier) :
    ∃ d : Dt k r l × (Ix r l → k), Rep d.1 d.2 A.carrier := by
  obtain ⟨θ, v, h1, h2⟩ := exists_span hr A
  obtain ⟨ε, hε⟩ := hA
  have h3 : ∀ a : A.carrier, ∃ c : Ix r l → k, ∑ j, c j • fam l θ v j = a := by
    intro a
    exact (Submodule.mem_span_range_iff_exists_fun k).1 (h1 ▸ Submodule.mem_top)
  choose c hc using h3
  refine ⟨(fun t => c (if t.1 = 0 then θ t.2.1 * θ t.2.2 else if t.1 = 1 then θ t.2.1 * v t.2.2
    else v t.2.1 * θ t.2.2), fun j => ε (fam l θ v j)), θ, v, ε, hε, h1, h2, ?_, ?_, ?_, ?_⟩
  · intro a b; simp [hc]
  · intro a b; simp [hc]
  · intro a b; simp [hc]
  · intro j; rfl

/-- the number of spanning elements -/
abbrev NN (r l : ℕ) : ℕ := Fintype.card (Ix r l)

theorem card_fun {k : Type*} [Finite k] (r l : ℕ) : Nat.card (Ix r l → k) = Nat.card k ^ NN r l := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Ix r l)]

theorem card_alg [Finite k] (hr : 1 ≤ r) (A : LocalAlg k r l) :
    Nat.card A.carrier ≤ Nat.card k ^ NN r l := by
  obtain ⟨θ, v, h1, h2⟩ := exists_span hr A
  rw [← card_fun]
  refine Nat.card_le_card_of_surjective (fun c : Ix r l → k => ∑ j, c j • fam l θ v j) ?_
  intro a
  exact (Submodule.mem_span_range_iff_exists_fun k).1 (h1 ▸ Submodule.mem_top)

theorem inj_of_rel (S : Set (U k r l)) {D : Type*} (Rel : LocalAlg k r l → D → Prop)
    (tot : ∀ c ∈ S, ∃ A d, Quotient.mk (isoSetoid k r l) A = c ∧ Rel A d)
    (iso : ∀ A B d, Rel A d → Rel B d → Nonempty (A.carrier ≃ₐ[k] B.carrier)) :
    ∃ f : S → D, Function.Injective f := by
  choose A d h1 h2 using fun c : S => tot c.1 c.2
  refine ⟨d, fun c c' h => Subtype.ext ?_⟩
  rw [← h1 c, ← h1 c']
  exact Quotient.sound (iso _ _ (d c) (h2 c) (h ▸ h2 c'))

theorem finite_U [Finite k] (hr : 1 ≤ r) (l : ℕ) : Finite (U k r l) := by
  let M := Nat.card k ^ NN r l
  let D := Σ n : Fin (M + 1), (Fin n → Fin n → Fin n) × (Fin n → Fin n → Fin n) ×
    (k → Fin n → Fin n)
  obtain ⟨f, hf⟩ := inj_of_rel (Set.univ : Set (U k r l)) (D := D)
    (fun A d => ∃ e : A.carrier ≃ Fin d.1, (∀ x y, e (x * y) = d.2.1 (e x) (e y)) ∧
      (∀ x y, e (x + y) = d.2.2.1 (e x) (e y)) ∧ ∀ c x, e (c • x) = d.2.2.2 c (e x)) (by
      intro c _
      obtain ⟨A, rfl⟩ := Quotient.exists_rep c
      have := A.finite
      have := Module.finite_of_finite k (M := A.carrier)
      let e := Finite.equivFin A.carrier
      refine ⟨A, ⟨⟨Nat.card A.carrier, Nat.lt_succ_of_le (card_alg hr A)⟩,
        fun x y => e (e.symm x * e.symm y), fun x y => e (e.symm x + e.symm y),
        fun c x => e (c • e.symm x)⟩, rfl, e, ?_, ?_, ?_⟩ <;> intros <;> simp) (by
      rintro A B ⟨n, m, a, s⟩ ⟨e, h1, h2, h3⟩ ⟨e', h1', h2', h3'⟩
      dsimp only at e e' h1 h2 h3 h1' h2' h3'
      let g : A.carrier ≃ B.carrier := e.trans e'.symm
      have hg : ∀ x, e' (g x) = e x := fun x => by simp [g]
      have gm : ∀ x y, g (x * y) = g x * g y := fun x y => e'.injective (by
        rw [hg, h1, h1', hg, hg])
      have ga : ∀ x y, g (x + y) = g x + g y := fun x y => e'.injective (by
        rw [hg, h2, h2', hg, hg])
      have gs : ∀ (c : k) x, g (c • x) = c • g x := fun c x => e'.injective (by
        rw [hg, h3, h3', hg])
      let gr : A.carrier ≃+* B.carrier :=
        { g with map_mul' := gm, map_add' := ga }
      refine ⟨AlgEquiv.ofRingEquiv (f := gr) fun c => ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      have h5 : gr (c • 1) = c • gr 1 := gs c 1
      rw [h5, map_one])
  have := Finite.of_injective f hf
  exact Set.finite_univ_iff.1 this

theorem card_W [Finite k] (hr : 1 ≤ r) (l : ℕ) :
    Nat.card (W k r l) ≤ Nat.card k ^ ((3 * (r * r) + 1) * NN r l) := by
  obtain ⟨f, hf⟩ := inj_of_rel (W k r l) (D := Dt k r l × (Ix r l → k))
    (fun A d => Rep d.1 d.2 A.carrier) (by
      rintro c ⟨A, hA, rfl⟩
      obtain ⟨d, hd⟩ := exists_rep hr A hA
      exact ⟨A, d, rfl, hd⟩) (fun A B d h h' => iso_of_rep h h')
  refine (Nat.card_le_card_of_injective f hf).trans (le_of_eq ?_)
  rw [Nat.card_prod, Nat.card_fun, card_fun, ← pow_mul, ← pow_add]
  congr 1
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  ring

end Cls

section Free
open FreeMonoid

/-- the free algebra on `r` letters, as the algebra of the free monoid -/
abbrev FF (k : Type*) [Field k] (r : ℕ) := MonoidAlgebra k (FreeMonoid (Fin r))

/-- no words of length below `n` occur in `x` -/
def Van {k : Type*} [Field k] {r : ℕ} (n : ℕ) (x : FF k r) : Prop :=
  ∀ w : FreeMonoid (Fin r), w.length < n → x.coeff w = 0

section
variable {k : Type*} [Field k] {r : ℕ}

theorem van_zero (n : ℕ) : Van n (0 : FF k r) := fun _ _ => by simp

theorem van_add {n : ℕ} {x y : FF k r} (hx : Van n x) (hy : Van n y) : Van n (x + y) :=
  fun w hw => by simp [hx w hw, hy w hw]

theorem van_sub {n : ℕ} {x y : FF k r} (hx : Van n x) (hy : Van n y) : Van n (x - y) :=
  fun w hw => by simp [MonoidAlgebra.coeff_sub, hx w hw, hy w hw]

theorem van_smul {n : ℕ} {x : FF k r} (c : k) (hx : Van n x) : Van n (c • x) :=
  fun w hw => by simp [hx w hw]

theorem van_mul {a b : ℕ} {x y : FF k r} (hx : Van a x) (hy : Van b y) : Van (a + b) (x * y) := by
  classical
  intro w hw
  rw [MonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h
  · subst h
    rw [length_mul] at hw
    rcases lt_or_ge u.length a with h1 | h1
    · rw [hx u h1, zero_mul]
    · rw [hy v (by omega), mul_zero]
  · rfl

theorem van_one_iff (x : FF k r) : Van 1 x ↔ x.coeff 1 = 0 := by
  constructor
  · intro h; exact h 1 (by simp)
  · intro h w hw
    have : w = 1 := by rw [← length_eq_zero]; omega
    rw [this, h]

theorem split_one (x : FF k r) : Van 1 (x - x.coeff 1 • (1 : FF k r)) := by
  rw [van_one_iff]
  simp [MonoidAlgebra.coeff_sub, MonoidAlgebra.one_def]

theorem van_zero' (x : FF k r) : Van 0 x := fun _ h => absurd h (by omega)

theorem coeff_one_mul (x y : FF k r) : (x * y).coeff 1 = x.coeff 1 * y.coeff 1 := by
  have h1 := van_mul (split_one x) (van_zero' y) 1 (by simp)
  rw [sub_mul, smul_mul_assoc, one_mul, MonoidAlgebra.coeff_sub] at h1
  simpa [sub_eq_zero] using h1

theorem coeff_mul_left {n : ℕ} (y : FF k r) {x : FF k r} (hx : Van n x) (w : FreeMonoid (Fin r))
    (hw : w.length = n) : (y * x).coeff w = y.coeff 1 * x.coeff w := by
  have h1 := van_mul (split_one y) hx w (by omega)
  rw [sub_mul, smul_mul_assoc, one_mul, MonoidAlgebra.coeff_sub] at h1
  simpa [sub_eq_zero] using h1

theorem coeff_mul_right {n : ℕ} (y : FF k r) {x : FF k r} (hx : Van n x) (w : FreeMonoid (Fin r))
    (hw : w.length = n) : (x * y).coeff w = y.coeff 1 * x.coeff w := by
  have h1 := van_mul hx (split_one y) w (by omega)
  rw [mul_sub, mul_smul_comm, mul_one, MonoidAlgebra.coeff_sub] at h1
  simpa [sub_eq_zero] using h1

/-- the coefficients in degree `n` -/
def top (n : ℕ) (x : FF k r) : List.Vector (Fin r) n → k := fun w => x.coeff (ofList w.toList)

/-- the ideal of a subspace of the span of the words of length `n` -/
def II (n : ℕ) (S : Submodule k (List.Vector (Fin r) n → k)) : Ideal (FF k r) where
  carrier := {x | Van n x ∧ top n x ∈ S}
  zero_mem' := ⟨van_zero n, by
    have : top n (0 : FF k r) = 0 := rfl
    rw [this]; exact S.zero_mem⟩
  add_mem' := fun {x y} hx hy => ⟨van_add hx.1 hy.1, by
    have : top n (x + y) = top n x + top n y := rfl
    rw [this]; exact S.add_mem hx.2 hy.2⟩
  smul_mem' := fun y x hx => ⟨by simpa using van_mul (van_zero' y) hx.1, by
    have : top n (y * x) = y.coeff 1 • top n x := by
      funext w
      exact coeff_mul_left y hx.1 _ w.2
    rw [smul_eq_mul, this]; exact S.smul_mem _ hx.2⟩

theorem mem_II {n : ℕ} {S : Submodule k (List.Vector (Fin r) n → k)} {x : FF k r} :
    x ∈ II n S ↔ Van n x ∧ top n x ∈ S := Iff.rfl

instance II_two (n : ℕ) (S : Submodule k (List.Vector (Fin r) n → k)) : (II n S).IsTwoSided :=
  ⟨fun {x} y hx => ⟨by simpa using van_mul hx.1 (van_zero' y), by
    have : top n (x * y) = y.coeff 1 • top n x := by
      funext w
      exact coeff_mul_right y hx.1 _ w.2
    rw [this]; exact S.smul_mem _ hx.2⟩⟩

theorem van_II {n : ℕ} (S : Submodule k (List.Vector (Fin r) n → k)) {x : FF k r}
    (hx : Van (n + 1) x) : x ∈ II n S := by
  refine ⟨fun w hw => hx w (by omega), ?_⟩
  have : top n x = 0 := by
    funext w
    refine hx _ ?_
    have : (ofList w.toList).length = n := w.2
    omega
  rw [this]; exact S.zero_mem

theorem van_pow {x : FF k r} (hx : Van 1 x) (n : ℕ) : Van n (x ^ n) := by
  induction n with
  | zero => exact van_zero' _
  | succ n ih => rw [pow_succ]; exact van_mul ih hx

theorem decomp (x : FF k r) : x = ∑ w ∈ x.coeff.support, x.coeff w • MonoidAlgebra.of k _ w := by
  have h := x.coeff.sum_single
  refine MonoidAlgebra.coeff_injective ?_
  rw [MonoidAlgebra.coeff_sum]
  conv_lhs => rw [← h]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp

/-- a letter -/
noncomputable def lt (k : Type*) [Field k] {r : ℕ} (i : Fin r) : FF k r := MonoidAlgebra.of k _ (FreeMonoid.of i)

theorem van_of (w : FreeMonoid (Fin r)) : Van w.length (MonoidAlgebra.of k _ w) := by
  classical
  intro u hu
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  rintro rfl; omega

theorem lt_eq (i : Fin r) : lt k i = MonoidAlgebra.of k _ (FreeMonoid.of i) := rfl

theorem van_lt (i : Fin r) : Van 1 (lt k i) := van_of (FreeMonoid.of i)

theorem coeff_lt (i j : Fin r) : (lt k i).coeff (FreeMonoid.of j) = if i = j then 1 else 0 := by
  classical
  rw [lt_eq, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [FreeMonoid.of_injective.eq_iff]

section Quot
variable {A : Type*} [Ring A] [Algebra k A] {n : ℕ} {S : Submodule k (List.Vector (Fin r) n → k)}
  {π : FF k r →ₐ[k] A}

theorem fin_A (hs : Function.Surjective π) (hk : ∀ x, π x = 0 ↔ x ∈ II n S) :
    Module.Finite k A := by
  classical
  refine ⟨⟨(Finset.univ : Finset (Σ m : Fin (n + 1), List.Vector (Fin r) m)).image
    (fun w => π (MonoidAlgebra.of k _ (ofList w.2.toList))), eq_top_iff.2 fun a _ => ?_⟩⟩
  obtain ⟨x, rfl⟩ := hs a
  rw [decomp x, map_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  by_cases h : w.length < n + 1
  · refine Submodule.subset_span ?_
    rw [Finset.coe_image]
    exact ⟨⟨⟨w.length, h⟩, ⟨w.toList, rfl⟩⟩, by simp, rfl⟩
  · rw [(hk _).2 (van_II S fun u hu => van_of w u (by omega))]
    exact Submodule.zero_mem _

theorem unit_A (hk : ∀ x, π x = 0 ↔ x ∈ II n S) {x : FF k r} (hx : x.coeff 1 ≠ 0) :
    IsUnit (π x) := by
  set c := x.coeff 1 with hc
  let z : FF k r := 1 - c⁻¹ • x
  have hz : Van 1 z := by
    rw [van_one_iff]
    simp [z, MonoidAlgebra.coeff_sub, MonoidAlgebra.one_def, ← hc, hx]
  have h1 : IsNilpotent (π z) := ⟨n + 1, by rw [← map_pow, hk]; exact van_II S (van_pow hz _)⟩
  have h2 := h1.isUnit_one_sub
  have h3 : π x = algebraMap k A c * (1 - π z) := by
    have : x = c • (1 - z) := by simp [z, smul_smul, hx]
    conv_lhs => rw [this]
    rw [map_smul, map_sub, map_one, Algebra.smul_def]
  rw [h3]
  exact ((IsUnit.mk0 c hx).map (algebraMap k A)).mul h2

theorem coeff_one_II (hn : 1 ≤ n) {x : FF k r} (hx : x ∈ II n S) : x.coeff 1 = 0 :=
  hx.1 1 (by rw [length_one]; omega)

theorem nonunit_A (hn : 1 ≤ n) (hs : Function.Surjective π) (hk : ∀ x, π x = 0 ↔ x ∈ II n S)
    {x : FF k r} (hx : x.coeff 1 = 0) : ¬ IsUnit (π x) := by
  rintro ⟨u, hu⟩
  obtain ⟨y, hy⟩ := hs (↑u⁻¹ : A)
  have h1 : π (x * y - 1) = 0 := by rw [map_sub, map_mul, hy, ← hu, map_one]; simp
  have h2 := coeff_one_II hn ((hk _).1 h1)
  rw [MonoidAlgebra.coeff_sub] at h2
  simp [coeff_one_mul, hx, MonoidAlgebra.one_def] at h2

theorem local_A (hn : 1 ≤ n) (hs : Function.Surjective π) (hk : ∀ x, π x = 0 ↔ x ∈ II n S) :
    IsLocalRing A := by
  have hnt : Nontrivial A := by
    refine ⟨1, 0, fun h => ?_⟩
    rw [← map_one π, hk] at h
    have := coeff_one_II hn h
    simp [MonoidAlgebra.one_def] at this
  refine { isUnit_or_isUnit_of_add_one := fun {a b} h => ?_ }
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  by_cases hx : x.coeff 1 = 0
  · right
    refine unit_A hk fun hy => ?_
    have h1 : π (x + y - 1) = 0 := by rw [map_sub, map_add, h, map_one, sub_self]
    have h2 := coeff_one_II hn ((hk _).1 h1)
    simp [MonoidAlgebra.coeff_sub, hx, hy, MonoidAlgebra.one_def] at h2
  · exact Or.inl (unit_A hk hx)

theorem jac_A (hn : 1 ≤ n) (hs : Function.Surjective π) (hk : ∀ x, π x = 0 ↔ x ∈ II n S)
    (x : FF k r) : π x ∈ Ring.jacobson A ↔ Van 1 x := by
  have := fin_A hs hk
  have := local_A hn hs hk
  rw [mem_jac k, van_one_iff]
  constructor
  · intro h; by_contra h1; exact h (unit_A hk h1)
  · exact nonunit_A hn hs hk

theorem jac_pow_A (hn : 1 ≤ n) (hs : Function.Surjective π) (hk : ∀ x, π x = 0 ↔ x ∈ II n S)
    (m : ℕ) : ∀ a ∈ Ring.jacobson A ^ m, ∃ x, Van m x ∧ π x = a := by
  induction m with
  | zero => intro a _; obtain ⟨x, rfl⟩ := hs a; exact ⟨x, van_zero' x, rfl⟩
  | succ m ih =>
    intro a ha
    rw [Submodule.pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := ih a ha
      obtain ⟨y, rfl⟩ := hs b
      exact ⟨x * y, van_mul hx ((jac_A hn hs hk y).1 hb), map_mul _ _ _⟩
    · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x + y, van_add hx hy, map_add _ _ _⟩

theorem jac_sq_A (hn : 1 ≤ n) (hs : Function.Surjective π) (hk : ∀ x, π x = 0 ↔ x ∈ II n S)
    {x : FF k r} (hx : Van 2 x) : π x ∈ Ring.jacobson A ^ 2 := by
  rw [decomp x, map_sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  rw [map_smul, Algebra.smul_def]
  refine Ideal.mul_mem_left _ _ ?_
  have h2 : 2 ≤ w.length := by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hw) (hx w (by omega))
  rw [Submodule.pow_succ, Submodule.pow_one]
  induction w using FreeMonoid.casesOn with
  | one => simp at h2
  | of_mul i w =>
    rw [length_mul, length_of] at h2
    rw [map_mul, map_mul]
    exact Ideal.mul_mem_mul ((jac_A hn hs hk _).2 (van_lt i))
      ((jac_A hn hs hk _).2 fun u hu => van_of w u (by omega))

/-- the linear part -/
noncomputable def lin (c : Fin r → k) : FF k r := ∑ i, c i • lt k i

theorem van_lin (c : Fin r → k) : Van 1 (lin c) := by
  rw [van_one_iff, lin, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MonoidAlgebra.coeff_smul_apply, (van_one_iff _).1 (van_lt i), smul_zero]

theorem coeff_lin (c : Fin r → k) (j : Fin r) : (lin c).coeff (FreeMonoid.of j) = c j := by
  rw [lin, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp [coeff_lt]

theorem finrank_A (hn : 2 ≤ n) (hs : Function.Surjective π) (hk : ∀ x, π x = 0 ↔ x ∈ II n S) :
    Module.finrank k
      (Ring.jacobson A ⧸ (Ring.jacobson A ^ 2).submoduleOf (Ring.jacobson A)) = r := by
  have hn1 : 1 ≤ n := by omega
  let φ : (Fin r → k) →ₗ[k]
      (Ring.jacobson A ⧸ (Ring.jacobson A ^ 2).submoduleOf (Ring.jacobson A)) :=
    { toFun := fun c => Submodule.Quotient.mk ⟨π (lin c), (jac_A hn1 hs hk _).2 (van_lin c)⟩
      map_add' := fun c d => by
        rw [← Submodule.Quotient.mk_add]
        congr 1
        refine Subtype.ext ?_
        simp [lin, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1
        refine Subtype.ext ?_
        simp [lin, mul_smul, Finset.smul_sum] }
  have hφ : ∀ c, φ c = 0 ↔ π (lin c) ∈ Ring.jacobson A ^ 2 := by
    intro c
    change Submodule.Quotient.mk _ = _ ↔ _
    rw [Submodule.Quotient.mk_eq_zero]; rfl
  have hb : Function.Bijective φ := by
    constructor
    · refine (injective_iff_map_eq_zero φ).2 fun c hc => ?_
      rw [hφ] at hc
      obtain ⟨y, hy, h⟩ := jac_pow_A hn1 hs hk 2 _ hc
      have h1 : π (lin c - y) = 0 := by rw [map_sub, h, sub_self]
      have h2 := ((hk _).1 h1).1
      funext j
      have h3 := h2 (FreeMonoid.of j) (by rw [length_of]; omega)
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_lin,
        hy (FreeMonoid.of j) (by rw [length_of]; omega), sub_zero] at h3
      exact h3
    · intro q
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, rfl⟩ := hs a
      have hx := (jac_A hn1 hs hk x).1 ha
      refine ⟨fun j => x.coeff (FreeMonoid.of j), ?_⟩
      change Submodule.Quotient.mk _ = _
      rw [Submodule.Quotient.eq]
      change π _ - π x ∈ Ring.jacobson A ^ 2
      rw [← map_sub]
      refine jac_sq_A hn1 hs hk fun w hw => ?_
      rcases Nat.lt_or_ge w.length 1 with h | h
      · exact van_sub (van_lin _) hx w h
      · obtain ⟨j, rfl⟩ := length_eq_one.1 (show w.length = 1 by omega)
        rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_lin, sub_self]
  rw [← (LinearEquiv.ofBijective φ hb).finrank_eq]
  simp

end Quot
end
end Free
section Count
open OMA.S_mo_304070_c2 FreeMonoid

universe u
variable {k : Type u} [Field k] {r : ℕ}

/-- the member of `U` given by a subspace of the span of the words of length `n` -/
noncomputable def mkAlg (n l : ℕ) (hn : 2 ≤ n) (S : Submodule k (List.Vector (Fin r) n → k))
    (hl : ∀ x, Van l x → x ∈ II n S) : LocalAlg k r l where
  carrier := FF k r ⧸ II n S
  finite := fin_A (π := Ideal.Quotient.mkₐ k (II n S)) Ideal.Quotient.mk_surjective
    fun _ => Ideal.Quotient.eq_zero_iff_mem
  isLocal := local_A (π := Ideal.Quotient.mkₐ k (II n S)) (by omega) Ideal.Quotient.mk_surjective
    fun _ => Ideal.Quotient.eq_zero_iff_mem
  finrank_cotangent := finrank_A (π := Ideal.Quotient.mkₐ k (II n S)) hn
    Ideal.Quotient.mk_surjective fun _ => Ideal.Quotient.eq_zero_iff_mem
  jacobson_pow := by
    refine eq_bot_iff.2 fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := jac_pow_A (π := Ideal.Quotient.mkₐ k (II n S)) (by omega)
      Ideal.Quotient.mk_surjective (fun _ => Ideal.Quotient.eq_zero_iff_mem) l a ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hl x hx)

theorem mkAlg_hom (n l : ℕ) (hn : 2 ≤ n) (S : Submodule k (List.Vector (Fin r) n → k))
    (hl : ∀ x, Van l x → x ∈ II n S) : ∃ π : FF k r →ₐ[k] (mkAlg n l hn S hl).carrier,
      ∀ x, π x = 0 ↔ x ∈ II n S :=
  ⟨Ideal.Quotient.mkₐ k (II n S), fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

theorem van_mono {a b : ℕ} (h : a ≤ b) {x : FF k r} (hx : Van b x) : Van a x :=
  fun w hw => hx w (by omega)

theorem exists_top (n : ℕ) (f : List.Vector (Fin r) n → k) :
    ∃ y : FF k r, Van n y ∧ top n y = f := by
  classical
  refine ⟨∑ w, f w • MonoidAlgebra.of k _ (ofList w.toList), ?_, ?_⟩
  · intro u hu
    rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun w _ => ?_
    have hw : (ofList w.toList).length = n := w.2
    rw [MonoidAlgebra.coeff_smul_apply, van_of (ofList w.toList) u (by omega), smul_zero]
  · funext u
    rw [top, MonoidAlgebra.coeff_sum, Finset.sum_apply']
    rw [Finset.sum_eq_single u]
    · rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro w _ hw
      rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_neg, smul_zero]
      intro h
      exact hw (Subtype.ext (ofList.injective h))
    · intro h; exact absurd (Finset.mem_univ u) h

theorem II_inj {n : ℕ} {S S' : Submodule k (List.Vector (Fin r) n → k)}
    (h : ∀ x : FF k r, x ∈ II n S ↔ x ∈ II n S') : S = S' := by
  refine Submodule.ext fun f => ?_
  obtain ⟨y, hy, rfl⟩ := exists_top n f
  exact ⟨fun hf => ((h y).1 ⟨hy, hf⟩).2, fun hf => ((h y).2 ⟨hy, hf⟩).2⟩

/-- a subspace given by a matrix -/
def Sf {X : Type*} {M : ℕ} (e : Fin M ⊕ Fin M → X) (f : Fin M → Fin M → k) :
    Submodule k (X → k) where
  carrier := {x | ∀ j, x (e (Sum.inr j)) = ∑ i, f i j * x (e (Sum.inl i))}
  zero_mem' := fun j => by simp
  add_mem' := fun {x y} hx hy j => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx j, hy j]
  smul_mem' := fun c x hx j => by
    simp only [Pi.smul_apply, smul_eq_mul, hx j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem Sf_inj {X : Type*} {M : ℕ} {e : Fin M ⊕ Fin M → X} (he : Function.Injective e) :
    Function.Injective (Sf (k := k) e) := by
  classical
  intro f g h
  funext i j
  let y : Fin M ⊕ Fin M → k := Sum.elim (fun i' => if i' = i then 1 else 0) (fun j => f i j)
  let x : X → k := Function.extend e y 0
  have hx : ∀ s, x (e s) = y s := fun s => he.extend_apply _ _ _
  have h1 : x ∈ Sf e f := by
    intro j
    simp [hx, y]
  rw [h] at h1
  have h2 := h1 j
  simpa [hx, y] using h2

theorem count_le [Finite k] (hr : 1 ≤ r) (n l : ℕ) (hn : 2 ≤ n)
    {T : Type*} (S : T → Submodule k (List.Vector (Fin r) n → k)) (hS : Function.Injective S)
    (hl : ∀ t x, Van l x → x ∈ II n (S t)) :
    Nat.card T ≤ Nat.card (U k r l) * (Nat.card k ^ NN r l) ^ r := by
  have := finite_U (k := k) hr l
  let M := Nat.card k ^ NN r l
  have hcode : ∀ c : U k r l, ∃ g : (Quotient.out c).carrier → Fin M, Function.Injective g := by
    intro c
    have := (Quotient.out c).finite
    have := Module.finite_of_finite k (M := (Quotient.out c).carrier)
    have h := card_alg hr (Quotient.out c)
    exact ⟨fun x => Fin.castLE h (Finite.equivFin _ x),
      (Fin.castLE_injective h).comp (Finite.equivFin _).injective⟩
  choose code hcode using hcode
  have hP : ∀ t : T, ∃ d : U k r l × (Fin r → Fin M),
      ∃ π : FF k r →ₐ[k] (Quotient.out d.1).carrier, (∀ x, π x = 0 ↔ x ∈ II n (S t)) ∧
        ∀ i, d.2 i = code d.1 (π (lt k i)) := by
    intro t
    obtain ⟨π, hπ⟩ := mkAlg_hom n l hn (S t) (hl t)
    obtain ⟨e⟩ : Nonempty ((mkAlg n l hn (S t) (hl t)).carrier ≃ₐ[k]
        (Quotient.out (Quotient.mk (isoSetoid k r l) (mkAlg n l hn (S t) (hl t)))).carrier) :=
      (isoSetoid k r l).symm (Quotient.mk_out (s := isoSetoid k r l) _)
    refine ⟨(Quotient.mk (isoSetoid k r l) (mkAlg n l hn (S t) (hl t)), fun i =>
      code _ (e (π (lt k i)))), (e : _ →ₐ[k] _).comp π, fun x => ?_, fun i => rfl⟩
    rw [← hπ x]
    exact map_eq_zero_iff e e.injective
  choose d hd using hP
  have hdi : Function.Injective d := by
    intro t s h
    obtain ⟨π, h1, h2⟩ := hd t
    obtain ⟨π', h1', h2'⟩ := hd s
    revert π' h2'
    rw [← h]
    intro π' h1' h2'
    have h3 : π = π' := by
      have h4 : (π : FF k r →* _).comp (MonoidAlgebra.of k _) =
          (π' : FF k r →* _).comp (MonoidAlgebra.of k _) :=
        FreeMonoid.hom_eq fun i =>
          hcode (d t).1 (show code (d t).1 (π (lt k i)) = code (d t).1 (π' (lt k i)) from
            (h2 i).symm.trans (h2' i))
      refine AlgHom.ext fun x => ?_
      rw [decomp x, map_sum, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_smul, map_smul]
      exact congrArg _ (DFunLike.congr_fun h4 w)
    subst h3
    exact hS (II_inj fun x => (h1 x).symm.trans (h1' x))
  refine (Nat.card_le_card_of_injective d hdi).trans (le_of_eq ?_)
  rw [Nat.card_prod, Nat.card_fun]
  simp [M]

theorem U_pos [Finite k] (hr : 1 ≤ r) (l : ℕ) (hl : 2 ≤ l) : 0 < Nat.card (U k r l) := by
  have := finite_U (k := k) hr l
  have : Nonempty (U k r l) := ⟨Quotient.mk (isoSetoid k r l)
    (mkAlg 2 l le_rfl ⊤ fun x hx => ⟨van_mono hl hx, Submodule.mem_top⟩)⟩
  exact Nat.card_pos

theorem U_big [Finite k] (hr : 1 ≤ r) (l : ℕ) (hl : 3 ≤ l) :
    Nat.card k ^ (r ^ (l - 1) / 2 * (r ^ (l - 1) / 2)) ≤
      Nat.card (U k r l) * Nat.card k ^ (NN r l * r) := by
  set M := r ^ (l - 1) / 2 with hM
  have hc : Fintype.card (Fin M ⊕ Fin M) ≤ Fintype.card (List.Vector (Fin r) (l - 1)) := by
    rw [Fintype.card_sum, Fintype.card_fin, card_vector, Fintype.card_fin]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have h := count_le hr (l - 1) l (by omega) (Sf (k := k) e) (Sf_inj e.injective)
    (fun t x hx => van_II _ (by rwa [show l - 1 + 1 = l by omega]))
  rw [← pow_mul, Nat.card_fun, Nat.card_fun, ← pow_mul] at h
  simpa using h

theorem NN_le (hr : 2 ≤ r) (l : ℕ) (hl : 1 ≤ l) : NN r l ≤ 2 * r * (r ^ (l - 1) / 2 + 1) := by
  have h1 : NN r l = r + ∑ m : Fin l, r ^ (m : ℕ) := by
    simp [NN, Fintype.card_sigma]
  have h2 : ∑ m : Fin l, r ^ (m : ℕ) < r ^ l := by
    rw [Fin.sum_univ_eq_sum_range (fun m => r ^ m) l]
    exact Nat.geomSum_lt hr fun m hm => Finset.mem_range.1 hm
  have h3 : r ^ l = r * r ^ (l - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : r ^ (l - 1) ≤ 2 * (r ^ (l - 1) / 2) + 1 := by omega
  have h5 := Nat.mul_le_mul_left r h4
  rw [h1]
  calc r + ∑ m : Fin l, r ^ (m : ℕ) ≤ r + r * (2 * (r ^ (l - 1) / 2) + 1) := by omega
    _ = 2 * r * (r ^ (l - 1) / 2 + 1) := by ring

theorem ratio_le [Finite k] (hr : 2 ≤ r) (l : ℕ) (hl : 3 ≤ l)
    (hM : 2 * ((3 * (r * r) + 1 + r) * (2 * r)) + 1 ≤ r ^ (l - 1) / 2) :
    Nat.card (W k r l) * Nat.card k ^ (r ^ (l - 1) / 2) ≤ Nat.card (U k r l) := by
  have hq : 1 ≤ Nat.card k := Nat.card_pos
  have h1 := card_W (k := k) (r := r) (by omega) l
  have h2 := U_big (k := k) (r := r) (by omega) l hl
  have h3 := NN_le hr l (by omega)
  set M := r ^ (l - 1) / 2
  set K := (3 * (r * r) + 1 + r) * (2 * r)
  have h4 : (3 * (r * r) + 1) * NN r l + M + NN r l * r ≤ M * M := by
    have a1 : (3 * (r * r) + 1) * NN r l + NN r l * r ≤ K * (M + 1) := by
      calc (3 * (r * r) + 1) * NN r l + NN r l * r = (3 * (r * r) + 1 + r) * NN r l := by ring
        _ ≤ (3 * (r * r) + 1 + r) * (2 * r * (M + 1)) := Nat.mul_le_mul_left _ h3
        _ = K * (M + 1) := by ring
    nlinarith [Nat.zero_le K]
  refine Nat.le_of_mul_le_mul_right (c := Nat.card k ^ (NN r l * r)) ?_ (pow_pos hq _)
  calc Nat.card (W k r l) * Nat.card k ^ M * Nat.card k ^ (NN r l * r)
      ≤ Nat.card k ^ ((3 * (r * r) + 1) * NN r l) * Nat.card k ^ M * Nat.card k ^ (NN r l * r) := by
        gcongr
    _ = Nat.card k ^ ((3 * (r * r) + 1) * NN r l + M + NN r l * r) := by rw [pow_add, pow_add]
    _ ≤ Nat.card k ^ (M * M) := Nat.pow_le_pow_right hq h4
    _ ≤ _ := h2

theorem ratio_tendsto [Finite k] (hr : 2 ≤ r) :
    Tendsto (fun l : ℕ => (Nat.card (W k r l) : ℝ) / (Nat.card (U k r l) : ℝ)) atTop (𝓝 0) := by
  have hM : Tendsto (fun l : ℕ => r ^ (l - 1) / 2) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by norm_num)).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by omega)).comp (tendsto_sub_atTop_nat 1))
  have hg : Tendsto (fun l : ℕ => (1 / 2 : ℝ) ^ (r ^ (l - 1) / 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun l => by positivity) ?_
  filter_upwards [eventually_ge_atTop 3, hM.eventually_ge_atTop
    (2 * ((3 * (r * r) + 1 + r) * (2 * r)) + 1)] with l hl h
  have h1 := ratio_le (k := k) hr l hl h
  have h0 := U_pos (k := k) (r := r) (by omega) l (by omega)
  have hq : 2 ≤ Nat.card k := Finite.one_lt_card
  have h2 : Nat.card (W k r l) * 2 ^ (r ^ (l - 1) / 2) ≤ Nat.card (U k r l) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)).trans h1
  have h3 : (Nat.card (W k r l) : ℝ) * 2 ^ (r ^ (l - 1) / 2) ≤ Nat.card (U k r l) := by
    exact_mod_cast h2
  rw [div_le_iff₀ (by exact_mod_cast h0), one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact h3

end Count

end W304070

theorem OMA.solution : type_of% @OMA.S_mo_304070_c2.main := by
  intro k _ _ r hr
  exact ⟨fun l => W304070.finite_U (by omega) l, fun l hl => W304070.U_pos (by omega) l hl,
    W304070.ratio_tendsto hr⟩

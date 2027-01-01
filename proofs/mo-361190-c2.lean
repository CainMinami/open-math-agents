import OMAStatements.S_mo_361190_c2

namespace OMA.S_mo_361190_c2.GradedParabolic

open Module

variable {G V : Type} [Group G] [LieRing V] [LieAlgebra ℂ V]
  {P U L : Subgroup G} (A : GradedParabolic G V P U L)
  {g h u : G}

private theorem act (a b : G) (x : V) :
    A.Ad (a * b) x = A.Ad a (A.Ad b x) := by
  rw [map_mul, LinearEquiv.mul_apply]

private theorem decreasing : Antitone A.F := by
  apply antitone_int_of_succ_le
  intro i
  exact le_sup_right.trans (A.split i).ge

private theorem degree_le (i : ℤ) : A.D i ≤ A.F i :=
  le_sup_left.trans (A.split i).ge

private theorem levi_degree (hh : h ∈ L) (i : ℤ) {x : V} (hx : x ∈ A.D i) :
    A.Ad h x ∈ A.D i := by
  apply (A.degree i _).mpr
  calc
    ⁅A.E, A.Ad h x⁆ = A.Ad h ⁅A.E, x⁆ := by
      rw [A.bracket, (A.levi h).mp hh]
    _ = _ := by rw [(A.degree i x).mp hx, map_smul]

private theorem levi_filtration (hh : h ∈ L) (i : ℤ) :
    ∀ x ∈ A.F i, A.Ad h x ∈ A.F i := by
  obtain ⟨b, _, _, hb⟩ := A.bounded
  have base : ∀ j : ℤ, b ≤ j → ∀ x ∈ A.F j, A.Ad h x ∈ A.F j := by
    intro j hj
    have hbot := eq_bot_mono (A.decreasing hj) hb
    simp [hbot]
  by_cases hi : b ≤ i
  · exact base i hi
  have hib := le_of_not_ge hi
  clear hi
  induction i, hib using Int.leInductionDown with
  | base => exact base _ le_rfl
  | pred j _ ih =>
    rw [A.split, sub_add_cancel]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, A.levi_degree hh _ hy, _, ih z hz, rfl⟩

/-- The positive Lie algebra raises filtration degree under repeated brackets. -/
private theorem iterated {x y : V} (hx : x ∈ A.F 1) {i : ℤ}
    (hy : y ∈ A.F i) (n : ℕ) :
    (LieAlgebra.ad ℂ V x ^ n) y ∈ A.F (i + n) := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply,
      show i + ((n + 1 : ℕ) : ℤ) = 1 + (i + n) by omega]
    exact A.filtered _ _ _ _ hx ih

private theorem raises (hu : u ∈ U) {i : ℤ} {y : V} (hy : y ∈ A.F i) :
    A.Ad u y - y ∈ A.F (i + 1) := by
  obtain ⟨x, hx, rfl⟩ := (A.radical u).mp hu
  obtain ⟨b, _, _, hb⟩ := A.bounded
  let n := (b - i).toNat
  have hn : b ≤ i + ((n + 1 : ℕ) : ℤ) := by dsimp [n]; omega
  have hz := A.decreasing hn (A.iterated hx hy (n + 1))
  rw [hb, Submodule.mem_bot] at hz
  rw [A.adjoint_exp x y (n + 1) hz, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, Module.End.one_apply,
    one_smul, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  exact A.decreasing (show i + 1 ≤ i + ((k + 1 : ℕ) : ℤ) by omega)
    (A.iterated hx hy (k + 1))

private def fixed (a : G) : Submodule ℂ V :=
  LinearMap.ker ((A.Ad a).toLinearMap - LinearMap.id)

private theorem mem_fixed {a : G} {x : V} : x ∈ A.fixed a ↔ A.Ad a x = x :=
  sub_eq_zero

/-- Each initial term of a g-fixed vector is fixed by the Levi projection h. -/
private theorem initial (hh : h ∈ L) (hu : g * h⁻¹ ∈ U) (i : ℤ) :
    (A.fixed g ⊓ A.F i) ⊔ A.F (i+1) ≤ (A.fixed h ⊓ A.F i) ⊔ A.F (i+1) := by
  refine sup_le ?_ le_sup_right
  rintro x ⟨hx, hxi⟩
  have he := A.raises hu (A.levi_filtration hh i x hxi)
  rw [← A.act, inv_mul_cancel_right, A.mem_fixed.mp hx] at he
  rw [A.split i] at hxi
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxi
  rw [map_add, add_sub_add_comm] at he
  have hz' := (A.F (i+1)).sub_mem hz (A.levi_filtration hh _ z hz)
  have he' := (A.F (i+1)).sub_mem he hz'
  rw [add_sub_cancel_right] at he'
  have hfix := Submodule.disjoint_def.mp (A.direct i) _
    ((A.D i).sub_mem hy (A.levi_degree hh i hy)) he'
  exact Submodule.mem_sup.mpr ⟨y, ⟨A.mem_fixed.mpr (sub_eq_zero.mp hfix).symm,
    A.degree_le i hy⟩, z, hz, rfl⟩

private theorem fixed_rank (hc : IsConj h g) :
    finrank ℂ (A.fixed g) = finrank ℂ (A.fixed h) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hc
  have rel : g * c = c * h := by rw [← hc]; group
  have he : (A.fixed h).map (A.Ad c).toLinearMap = A.fixed g := by
    ext x
    obtain ⟨y, rfl⟩ := (A.Ad c).surjective x
    have eq : A.Ad g (A.Ad c y) = A.Ad c (A.Ad h y) := by
      rw [← A.act, rel, A.act]
    rw [Submodule.mem_map, A.mem_fixed, eq, (A.Ad c).injective.eq_iff]
    constructor
    · rintro ⟨z, hz, he⟩
      have : z = y := (A.Ad c).injective he
      exact this ▸ (A.mem_fixed.mp hz)
    · exact fun hy => ⟨y, A.mem_fixed.mpr hy, rfl⟩
  rw [← he, LinearEquiv.finrank_map_eq]

/-- The difference of the two filtered dimensions increases with i.
Since it vanishes at both ends, no initial terms can have been lost. -/
private theorem lift [FiniteDimensional ℂ V] (hh : h ∈ L) (hu : g * h⁻¹ ∈ U) (hc : IsConj h g) :
    ∃ x ∈ A.fixed g, x - A.E ∈ A.F 1 := by
  let K (a : G) (i : ℤ) := A.fixed a ⊓ A.F i
  let S (a : G) (i : ℤ) := K a i ⊔ A.F (i+1)
  have dims (a : G) (i : ℤ) :
      finrank ℂ (S a i) + finrank ℂ (K a (i+1)) =
        finrank ℂ (K a i) + finrank ℂ (A.F (i+1)) := by
    have e : K a i ⊓ A.F (i+1) = K a (i+1) := by
      dsimp [K]
      rw [inf_assoc, inf_eq_right.mpr (A.decreasing (by omega : i ≤ i+1))]
    rw [← e]
    exact Submodule.finrank_sup_add_finrank_inf_eq _ _
  let δ (i : ℤ) := (finrank ℂ (K g i) : ℤ) - finrank ℂ (K h i)
  have mono : Monotone δ := by
    apply monotone_int_of_le_succ
    intro i
    have le : finrank ℂ (S g i) ≤ finrank ℂ (S h i) :=
      Submodule.finrank_mono (A.initial hh hu i)
    have eg := dims g i
    have eh := dims h i
    dsimp only [δ]
    omega
  obtain ⟨b, hb, htop, hbot⟩ := A.bounded
  have left : δ (-b) = 0 := by
    have hl (a : G) : K a (-b) = A.fixed a := by unfold K; rw [htop, inf_top_eq]
    unfold δ
    rw [hl, hl, A.fixed_rank hc, sub_self]
  have right : δ b = 0 := by
    have hr (a : G) : K a b = ⊥ := by unfold K; rw [hbot, inf_bot_eq]
    unfold δ
    rw [hr, hr, sub_self]
  have e : S g 0 = S h 0 := by
    apply Submodule.eq_of_le_of_finrank_le (A.initial hh hu 0)
    change finrank ℂ (S h 0) ≤ finrank ℂ (S g 0)
    have l := mono (show -b ≤ 0 by omega)
    have r := mono (show 0 + 1 ≤ b by omega)
    rw [left] at l
    rw [right] at r
    dsimp only [δ] at l r
    have eg := dims g 0
    have eh := dims h 0
    omega
  have em : A.E ∈ S g 0 := by
    rw [e]
    have hE : A.E ∈ A.D 0 := (A.degree _ _).mpr (by simp)
    exact Submodule.mem_sup_left (show A.E ∈ K h 0 from
      ⟨A.mem_fixed.mpr ((A.levi h).mp hh), A.degree_le 0 hE⟩)
  obtain ⟨x, hx, z, hz, he⟩ := Submodule.mem_sup.mp em
  refine ⟨x, hx.1, ?_⟩
  rw [← he, sub_add_cancel_left]
  exact (A.F 1).neg_mem hz

/-- A homogeneous exponential translates E by exactly minus its degree
times the homogeneous vector, since the second bracket is zero. -/
private theorem translate {i : ℤ} (hi : 1 ≤ i) {y : V} (hy : y ∈ A.D i) :
    ∃ v ∈ U, A.Ad v A.E = A.E - y := by
  let w := (i : ℂ)⁻¹ • y
  have hw : w ∈ A.D i := (A.D i).smul_mem _ hy
  refine ⟨A.exp w, (A.radical _).mpr
    ⟨w, A.decreasing hi (A.degree_le i hw), rfl⟩, ?_⟩
  have hi' : (i : ℂ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
  have he : ⁅w, A.E⁆ = -y := by
    rw [← lie_skew, (A.degree i w).mp hw, show (i : ℂ) • w = y from
      smul_inv_smul₀ hi' y]
  have hz : (LieAlgebra.ad ℂ V w ^ 2) A.E = 0 := by
    rw [sq, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, he]
    simp [w, smul_lie]
  rw [A.adjoint_exp w A.E 2 hz]
  simp [Finset.sum_range_succ, LieAlgebra.ad_apply, he, sub_eq_add_neg]

/-- Remove the leading error successively, starting in degree one. -/
private theorem straighten {x : V} (hx : x - A.E ∈ A.F 1) :
    ∃ u ∈ U, A.Ad u x = A.E := by
  have improve : ∀ i : ℤ, 1 ≤ i → ∃ u ∈ U, A.Ad u x - A.E ∈ A.F i := by
    intro i hi
    induction i, hi using Int.leInduction with
    | base => exact ⟨1, U.one_mem, by simpa using hx⟩
    | succ i hi ih =>
      obtain ⟨u, hu, he⟩ := ih
      have hs := he
      rw [A.split i] at hs
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hs
      obtain ⟨v, hv, hvE⟩ := A.translate hi hy
      refine ⟨v * u, U.mul_mem hv hu, ?_⟩
      have hr := A.raises hv he
      rw [map_sub, hvE] at hr
      rw [A.act]
      have ez : z = A.Ad u x - A.E - y := by rw [← hyz]; abel
      rw [ez] at hz
      convert (A.F (i+1)).add_mem hr hz using 1
      abel
  obtain ⟨b, hb, _, hbot⟩ := A.bounded
  obtain ⟨u, hu, he⟩ := improve b (by omega)
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at he
  exact ⟨u, hu, he⟩

include A in
private theorem conjugate [FiniteDimensional ℂ V] (hh : h ∈ L) (hu : g * h⁻¹ ∈ U)
    (hc : IsConj h g) : ∃ v ∈ U, v * h * v⁻¹ = g := by
  obtain ⟨x, hx, hxE⟩ := A.lift hh hu hc
  obtain ⟨u, hu', he⟩ := A.straighten hxE
  have huE : A.Ad u⁻¹ A.E = x := by rw [← he, ← A.act]; simp
  have hl : u * g * u⁻¹ ∈ L := by
    apply (A.levi _).mpr
    rw [A.act, huE, A.act, A.mem_fixed.mp hx, he]
  have hp : L ≤ P := le_sup_right.trans A.product.ge
  have hn := (Subgroup.mem_normalizer_iff.mp (A.normal (hp hh)) _).mp (U.inv_mem hu')
  have hr : u * g * u⁻¹ * h⁻¹ ∈ U := by
    convert U.mul_mem (U.mul_mem hu' hu) hn using 1
    group
  have eq := Subgroup.disjoint_def.mp A.complement hr (L.mul_mem hl (L.inv_mem hh))
  have eh := mul_inv_eq_one.mp eq
  exact ⟨u⁻¹, U.inv_mem hu', by rw [← eh]; group⟩

end OMA.S_mo_361190_c2.GradedParabolic

theorem OMA.solution : type_of% @OMA.S_mo_361190_c2.main := by
  intro G V _ _ _ _ P U L A g h _hg _hh hu hc hLevi
  obtain ⟨p, hp, hl⟩ := hLevi
  have hu' : p⁻¹ * g * p * (p⁻¹ * h * p)⁻¹ ∈ U := by
    have hn := (Subgroup.mem_normalizer_iff''.mp (A.normal hp) _).mp hu
    convert hn using 1
    group
  have hc' : IsConj (p⁻¹ * h * p) (p⁻¹ * g * p) := by
    obtain ⟨c, rfl⟩ := isConj_iff.mp hc
    exact isConj_iff.mpr ⟨p⁻¹ * c * p, by group⟩
  obtain ⟨v, hv, he⟩ := A.conjugate hl hu' hc'
  let u := p * v * p⁻¹
  have hum : u ∈ U := (Subgroup.mem_normalizer_iff.mp (A.normal hp) _).mp hv
  have heq : u * h * u⁻¹ = g := by
    calc
      _ = p * (v * (p⁻¹ * h * p) * v⁻¹) * p⁻¹ := by unfold u; group
      _ = g := by rw [he]; group
  have hup : U ≤ P := le_sup_left.trans A.product.ge
  refine ⟨⟨u, hum, heq⟩, u * p, P.mul_mem (hup hum) hp, ?_⟩
  rw [← heq, show (u * p)⁻¹ * (u * h * u⁻¹) * (u * p) = p⁻¹ * h * p by group]
  exact hl


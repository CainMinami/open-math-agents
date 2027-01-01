import OMAStatements.S_arxiv_2012_15478_c2
import Mathlib

/-
Idea. G_N acts on Q, and Q is the union of the orbits of finitely many generators, so Q is finite if G_N is. If Q is
finite, the kernel of the action is central, because g x g⁻¹ = g • x for the generators x. So G_N has centre of finite
index, its commutator subgroup is finite by Schur's theorem, and its abelianisation is a finitely generated torsion
group.
-/

namespace P201215478
open OMA.S_arxiv_2012_15478_c2
open scoped commutatorElement

variable {Q : Type} [Quandle Q]

private def inc (x : Q) : Rack.EnvelGroup Q := Rack.toEnvelGroup Q x

private lemma inc_act (x y : Q) : inc (Shelf.act x y) = inc x * inc y * (inc x)⁻¹ :=
  (Rack.toEnvelGroup Q).map_act

private lemma envTop (H : Subgroup (Rack.EnvelGroup Q)) (h : ∀ x, inc x ∈ H) : ∀ g, g ∈ H := by
  intro g
  refine Quotient.inductionOn g fun p => ?_
  induction p with
  | unit => exact H.one_mem
  | incl x => exact h x
  | mul a b ha hb => exact H.mul_mem ha hb
  | inv a ha => exact H.inv_mem ha

private def rel (N : Q → ℕ) : Set (Rack.EnvelGroup Q) := {g | ∃ x : Q, g = inc x ^ N x}

private abbrev G (Q : Type) [Quandle Q] (N : Q → ℕ) : Type :=
  Rack.EnvelGroup Q ⧸ Subgroup.normalClosure (rel N)

private def e (N : Q → ℕ) (x : Q) : G Q N := QuotientGroup.mk' (Subgroup.normalClosure (rel N)) (inc x)

private lemma e_act (N : Q → ℕ) (x y : Q) : e N (Shelf.act x y) = e N x * e N y * (e N x)⁻¹ := by
  simp only [e, inc_act, map_mul, map_inv]

private lemma e_pow (N : Q → ℕ) (x : Q) : e N x ^ N x = 1 := by
  rw [e, ← map_pow]
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨x, rfl⟩)

private lemma top (N : Q → ℕ) (H : Subgroup (G Q N)) (h : ∀ x, e N x ∈ H) : ∀ g, g ∈ H := by
  intro g
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ g
  exact envTop (H.comap (QuotientGroup.mk' (Subgroup.normalClosure (rel N)))) h g

private lemma exA (N : Q → ℕ) (hN : IsNQuandle Q N) :
    ∃ α : G Q N →* Equiv.Perm Q, ∀ x y, α (e N x) y = Shelf.act x y := by
  have hk : Subgroup.normalClosure (rel N) ≤ (Rack.envelAction (R := Q)).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨x, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
    ext y
    rw [← Equiv.Perm.iterate_eq_pow]
    exact hN.2.2 x y
  exact ⟨QuotientGroup.lift _ Rack.envelAction hk, fun x y => rfl⟩

private lemma equivar (N : Q → ℕ) (α : G Q N →* Equiv.Perm Q) (hα : ∀ x y, α (e N x) y = Shelf.act x y)
    (g : G Q N) : ∀ y, g * e N y * g⁻¹ = e N (α g y) := by
  let H : Subgroup (G Q N) :=
    { carrier := {g | ∀ y, g * e N y * g⁻¹ = e N (α g y)}
      one_mem' := fun y => by simp
      mul_mem' := fun {a b} ha hb y => by
        rw [map_mul, Equiv.Perm.mul_apply, ← ha, ← hb]; group
      inv_mem' := fun {a} ha y => by
        have := ha (α a⁻¹ y)
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at this
        rw [← this]; group }
  exact top N H (fun x y => by rw [hα, e_act]) g

private lemma schur {K P : Type} [Group K] [Group P] [Finite P] (α : K →* P) (S : Set K) (hS : S.Finite)
    (htop : ∀ H : Subgroup K, S ⊆ H → H = ⊤) (hfin : ∀ s ∈ S, IsOfFinOrder s)
    (hc : ∀ g, α g = 1 → ∀ h, g * h = h * g) : Finite K := by
  classical
  have hcomm : ∀ g g' h h' : K, α g = α g' → α h = α h' → ⁅g, h⁆ = ⁅g', h'⁆ := by
    intro g g' h h' h1 h2
    have z1 := hc (g'⁻¹ * g) (by rw [map_mul, map_inv, h1, inv_mul_cancel])
    have z2 := hc (h'⁻¹ * h) (by rw [map_mul, map_inv, h2, inv_mul_cancel])
    obtain ⟨z, hz⟩ : ∃ z, z = g'⁻¹ * g := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = h'⁻¹ * h := ⟨_, rfl⟩
    rw [← hz] at z1; rw [← hw] at z2
    have eg : g = g' * z := by rw [hz]; group
    have eh : h = h' * w := by rw [hw]; group
    rw [eg, eh]
    simp only [commutatorElement_def, mul_inv_rev]
    calc g' * z * (h' * w) * (z⁻¹ * g'⁻¹) * (w⁻¹ * h'⁻¹)
        = g' * (z * (h' * w)) * z⁻¹ * g'⁻¹ * w⁻¹ * h'⁻¹ := by group
      _ = g' * h' * (w * g'⁻¹) * w⁻¹ * h'⁻¹ := by rw [z1]; group
      _ = g' * h' * g'⁻¹ * h'⁻¹ := by rw [z2]; group
  haveI : Finite (commutatorSet K) := by
    let s : P → K := fun p => if h : ∃ g, α g = p then h.choose else 1
    have hs : ∀ g, α (s (α g)) = α g := by
      intro g
      have h : ∃ g', α g' = α g := ⟨g, rfl⟩
      simp only [s, dif_pos h]; exact h.choose_spec
    refine Set.Finite.to_subtype ((Set.finite_range fun p : P × P => ⁅s p.1, s p.2⁆).subset ?_)
    rintro _ ⟨g, h, rfl⟩
    exact ⟨(α g, α h), hcomm _ _ _ _ (hs g) (hs h)⟩
  haveI : Group.FG K := (Group.fg_iff).2 ⟨S, htop _ Subgroup.subset_closure, hS⟩
  haveI : Finite (Abelianization K) := by
    haveI : Group.FG (Abelianization K) := QuotientGroup.fg _
    have ht : ∀ a : Abelianization K, IsOfFinOrder a := by
      intro a
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      have := htop ((CommGroup.torsion (Abelianization K)).comap Abelianization.of)
        (fun s hs => (Abelianization.of : K →* _).isOfFinOrder (hfin s hs))
      have h2 : g ∈ (CommGroup.torsion (Abelianization K)).comap Abelianization.of := by
        rw [this]; trivial
      exact h2
    exact CommGroup.finite_of_fg_isMulTorsion _ ht
  haveI : Finite (K ⧸ commutator K) := ‹Finite (Abelianization K)›
  exact Finite.of_subgroup_quotient (commutator K)

end P201215478

open P201215478 OMA.S_arxiv_2012_15478_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15478_c2.main := by
  intro Q _ N hN hS
  obtain ⟨α, hα⟩ := exA N hN
  change Finite Q ↔ Finite (G Q N)
  constructor
  · intro hQ
    refine schur α (Set.range (e N)) (Set.finite_range _) ?_ ?_ ?_
    · intro H hH
      exact (Subgroup.eq_top_iff' H).2 (top N H fun x => hH ⟨x, rfl⟩)
    · rintro _ ⟨x, rfl⟩
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨N x, hN.1 x, e_pow N x⟩
    · intro g hg h
      have := top N (Subgroup.centralizer {g}) (fun x => by
        rw [Subgroup.mem_centralizer_singleton_iff]
        have h1 := equivar N α hα g x
        rw [hg, Equiv.Perm.one_apply, mul_inv_eq_iff_eq_mul] at h1
        exact h1.symm) h
      exact ((Subgroup.mem_centralizer_singleton_iff).1 this).symm
  · intro hG
    obtain ⟨S, hS⟩ := hS
    have hT := hS (Set.range fun p : G Q N × S => α p.1 p.2) (fun s hs => ⟨(1, ⟨s, hs⟩), by simp⟩) (by
      rintro x _ _ ⟨⟨g, s⟩, rfl⟩
      refine ⟨⟨(e N x * g, s), ?_⟩, ⟨((e N x)⁻¹ * g, s), ?_⟩⟩
      · simp only [map_mul, Equiv.Perm.mul_apply, hα]
      · simp only [map_mul, map_inv, Equiv.Perm.mul_apply]
        rw [Equiv.Perm.inv_eq_iff_eq, hα, Rack.act_invAct_eq])
    exact Set.finite_univ_iff.1 (hT ▸ Set.finite_range _)

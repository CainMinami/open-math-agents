import OMAStatements.S_mo_383341_c2
import Mathlib

namespace W4_383341

variable {A : Type} [AddCommGroup A]

/-- multiplication by `p` as an additive hom -/
def mulp (p : ℕ) : A →+ A := AddMonoidHom.mk' (fun x : A => p • x) (fun a b => smul_add p a b)

/-- If every element is the sum of a `p`-torsion element and a multiple of `p`, then `p` kills everything
(using bounded exponent `p^k`). -/
lemma kill_of_top (p k : ℕ) (hk : ∀ x : A, p ^ k • x = 0)
    (htop : ∀ x : A, ∃ t z : A, p • t = 0 ∧ x = t + p • z) (x : A) : p • x = 0 := by
  have step : ∀ i : ℕ, ∃ y : A, p • x = p ^ (i + 1) • y := by
    intro i
    induction i with
    | zero => exact ⟨x, by simp⟩
    | succ i ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨t, z, ht, rfl⟩ := htop y
      refine ⟨z, ?_⟩
      rw [hy, smul_add, smul_smul, ← pow_succ, pow_succ p i, ← smul_smul, ht, smul_zero, zero_add]
  obtain ⟨y, hy⟩ := step k
  rw [hy, pow_succ, ← smul_smul, hk]

lemma dual_ex (p : ℕ) [Fact p.Prime] (C : Type) [AddCommGroup C] [Module (ZMod p) C] (c : C)
    (hc : c ≠ 0) : ∃ f : C →+ ZMod p, f c ≠ 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : C →ₗ[ZMod p] ZMod p, φ c ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hc ((Module.forall_dual_apply_eq_zero_iff (ZMod p) c).mp hh)
  exact ⟨φ.toAddMonoidHom, hφ⟩

lemma exists_f (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : ∀ x : A, p ^ k • x = 0) (a : A)
    (ha : p • a ≠ 0) : ∃ f : A →+ ZMod p, (∀ x : A, p • x = 0 → f x = 0) ∧ f ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set S : AddSubgroup A := (mulp (A := A) p).ker ⊔ (mulp (A := A) p).range with hS
  -- some element is not in S
  have hnot : ∃ x : A, x ∉ S := by
    by_contra hall
    push Not at hall
    apply ha
    refine kill_of_top p k hk (fun x => ?_) a
    obtain ⟨t, ht, u, hu, htu⟩ := AddSubgroup.mem_sup.mp (hall x)
    obtain ⟨z, rfl⟩ := hu
    exact ⟨t, z, ht, htu.symm⟩
  obtain ⟨x, hx⟩ := hnot
  have hkill : ∀ c : A ⧸ S, p • c = 0 := by
    intro c
    induction c using QuotientAddGroup.induction_on with
    | H y =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.mem_sup_right ⟨y, rfl⟩
  letI _ : Module (ZMod p) (A ⧸ S) := AddCommMonoid.zmodModule hkill
  have hc : (QuotientAddGroup.mk x : A ⧸ S) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨φ, hφ⟩ := dual_ex p (A ⧸ S) _ hc
  refine ⟨φ.comp (QuotientAddGroup.mk' S), ?_, ?_⟩
  · intro y hy
    have hyS : y ∈ S := AddSubgroup.mem_sup_left (by simpa [mulp] using hy)
    simp [(QuotientAddGroup.eq_zero_iff y).mpr hyS]
  · intro h0
    apply hφ
    have := DFunLike.congr_fun h0 x
    simpa using this

end W4_383341

theorem OMA.solution : type_of% @OMA.S_mo_383341_c2.main := by
  intro p hp A _ k hk
  constructor
  · intro h x
    by_contra hx
    obtain ⟨f, hf0, hf⟩ := W4_383341.exists_f p hp k hk x hx
    exact hf (h f hf0)
  · intro h f _
    ext y
    simp_all

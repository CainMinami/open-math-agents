import OMAStatements.S_mo_86665_c2

section
open OMA.S_mo_86665_c2 TrivSqZeroExt

namespace KoszulTwo

abbrev R := ZMod 2

abbrev target : DG ℤ where
  Obj := Unit
  H := fun _ _ => R
  P := fun i => if i = 0 then ⊤ else ⊥
  d := fun _ => 0
  one := fun _ => 1
  mul := fun _ _ x y => x * y
  d_mem := by simp
  dd := by simp
  one_mem := by simp
  closed := by simp
  mul_mem := by intros; split_ifs at * <;> simp_all
  addL := fun _ _ => add_mul
  addR := fun _ _ => mul_add
  smulL := fun _ _ => smul_mul_assoc
  smulR := fun _ _ => mul_smul_comm
  left := fun _ x _ => one_mul x
  right := fun _ x _ => mul_one x
  assoc := fun _ _ _ x y z _ _ _ => mul_assoc x y z
  deriv := by simp

def part (i : ℤ) : Submodule ℤ (DualNumber ℤ) :=
  if i = 0 then LinearMap.ker (sndHom ℤ ℤ) else
  if i = -1 then LinearMap.ker (fstHom ℤ ℤ ℤ).toLinearMap else ⊥

lemma casesPart {i x} (h : x ∈ part i) :
    i = 0 ∧ x.snd = 0 ∨ i = -1 ∧ x.fst = 0 ∨ x = 0 := by
  unfold part at h
  split_ifs at h <;> simp_all

abbrev resolution : DG ℤ where
  Obj := Unit
  H := fun _ _ => DualNumber ℤ
  P := part
  d := fun _ => (sndHom ℤ ℤ).smulRight (inl 2)
  one := fun _ => 1
  mul := fun _ _ x y => x * y
  d_mem := by
    intro _ _ i x h
    rcases casesPart h with ⟨rfl, h⟩ | ⟨rfl, _⟩ | rfl <;> simp [part, *]
  dd := by intros; refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  one_mem := fun _ => rfl
  closed := fun _ => rfl
  mul_mem := by
    intro _ _ _ i j x y hx hy
    rcases casesPart hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl <;>
      rcases casesPart hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl <;>
      simp [part, TrivSqZeroExt.ext_iff, *]
  addL := fun _ _ => add_mul
  addR := fun _ _ => mul_add
  smulL := fun _ _ => smul_mul_assoc
  smulR := fun _ _ => mul_smul_comm
  left := fun _ x _ => one_mul x
  right := fun _ x _ => mul_one x
  assoc := fun _ _ _ x y z _ _ _ => mul_assoc x y z
  deriv := by
    intro _ _ _ i j x y h _
    rcases casesPart h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl <;> ext <;> simp [*] <;> ring

def ρ : DualNumber ℤ →ₐ[ℤ] R := (Algebra.ofId ℤ R).comp (fstHom ℤ ℤ ℤ)

def projection : FunDG resolution target where
  obj := id
  map := fun _ => ρ.toLinearMap
  mem := by
    intro _ _ i x h
    rcases casesPart h with ⟨rfl, _⟩ | ⟨rfl, h⟩ | rfl <;> simp [ρ, *]
  chain := by
    intros
    simp [ρ, show (2 : R) = 0 from rfl]
  unit := fun _ => map_one ρ
  comp := fun _ _ x y _ _ => map_mul ρ x y

lemma concentrated : target.Concentrated :=
  fun i y hi hy => by simpa [hi] using hy

lemma memPart (i) (y : R) (hy : i ≠ 0 → y = 0) : (y.val : DualNumber ℤ) ∈ part i := by
  by_cases h : i = 0
  · subst h; rfl
  · rw [hy h]
    exact zero_mem _

lemma proj_val (y : R) : ρ y.val = y := (map_natCast ρ _).trans (ZMod.natCast_zmod_val y)

lemma trivialFib : projection.TrivFib := by
  refine ⟨fun _ => ⟨(), rfl⟩, ⟨?_, fun _ _ i y hy => ?_⟩,
    fun _ _ i y hy => ⟨_, memPart i y (concentrated i y · hy), proj_val y⟩⟩
  · intro _ _ i x hx ⟨_, _, hy⟩
    have hs : x.snd * 2 = 0 := congrArg fst hx.2
    by_cases hi : i = 0
    · obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.fst 2).mp hy.symm
      refine ⟨(inr z : DualNumber ℤ), by subst hi; rfl, ?_⟩
      exact TrivSqZeroExt.ext (by simp [hz, mul_comm]) (by simp; omega)
    · have : x = 0 := TrivSqZeroExt.ext
        (by rcases casesPart hx.1 with ⟨h, _⟩ | ⟨_, h⟩ | rfl <;> simp_all) (by simp; omega)
      exact ⟨0, zero_mem _, (map_zero _).trans this.symm⟩
  · refine ⟨(ZMod.val (n := 2) y : DualNumber ℤ), ⟨memPart i y (concentrated i y · hy.1), rfl⟩, 0, zero_mem _, ?_⟩
    rw [map_zero]
    exact (sub_eq_zero.2 (proj_val y)).symm

end KoszulTwo

open KoszulTwo

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86665_c2.main) := by
  intro h
  obtain ⟨C, hc, cof, F, hF⟩ := h ℤ target concentrated
  obtain ⟨X, _⟩ := hF.2 ()
  obtain ⟨G, _, _⟩ := cof resolution target projection trivialFib F
  have ht : F.map 0 (C.one X + C.one X) = 0 := by
    rw [map_add, F.unit]
    rfl
  obtain ⟨z, hz, he⟩ := hF.1.1 0 (C.one X + C.one X)
    ⟨add_mem (C.one_mem X) (C.one_mem X), by rw [map_add, C.closed, add_zero]⟩
    ⟨0, zero_mem _, (map_zero _).trans ht.symm⟩
  rw [hc _ z (by decide) hz, map_zero] at he
  have bad := congrArg (G.map (X := X) (Y := X) 0) he
  rw [map_zero, map_add, G.unit] at bad
  cases congrArg fst bad
end

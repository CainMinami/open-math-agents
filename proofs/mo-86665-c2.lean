import OMAStatements.S_mo_86665_c2

open OMA.S_mo_86665_c2

namespace KoszulTwo

abbrev R := ZMod 2

def target : DG ℤ where
  Obj := Unit
  H := fun _ _ => R
  P := fun i => if i = 0 then ⊤ else ⊥
  d := fun _ => 0
  one := fun _ => 1
  mul := fun _ _ x y => x * y
  d_mem := by intros; simp
  dd := by intros; simp
  one_mem := by simp
  closed := by simp
  mul_mem := by
    intro X Y Z i j x y hx hy
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · simp [hj]
      · simp [hj] at hy; simp [hy]
    · simp [hi] at hx; simp [hx]
  addL := by intros; exact add_mul _ _ _
  addR := by intros; exact mul_add _ _ _
  smulL := by intros; exact smul_mul_assoc _ _ _
  smulR := by intros; exact mul_smul_comm _ _ _
  left := by intros; exact one_mul _
  right := by intros; exact mul_one _
  assoc := by intros; exact mul_assoc _ _ _
  deriv := by intros; simp

def part (i : ℤ) : Submodule ℤ ℤ := if i = 0 ∨ i = -1 then ⊤ else ⊥

lemma casesPart {i x : ℤ} (h : x ∈ part i) : i = 0 ∨ i = -1 ∨ x = 0 := by
  unfold part at h
  split at h
  · tauto
  · exact Or.inr (Or.inr (by simpa using h))

def diff (i : ℤ) : ℤ →ₗ[ℤ] ℤ :=
  if i = -1 then (2 : ℤ) • LinearMap.id else 0

def prodD (i j x y : ℤ) := if i = -1 ∧ j = -1 then 0 else x*y

@[simp] lemma prod_zero (i j x : ℤ) : prodD i j x 0 = 0 := by simp [prodD]
@[simp] lemma zero_prod (i j y : ℤ) : prodD i j 0 y = 0 := by simp [prodD]

/-- 单对象 dg 范畴，态射复形为 ℤ（次数 −1）到 ℤ（次数 0），微分为乘 2。-/
def resolution : DG ℤ where
  Obj := Unit
  H := fun _ _ => ℤ
  P := part
  d := diff
  one := fun _ => 1
  mul := prodD
  d_mem := by
    intro X Y i x _
    by_cases h : i = -1
    · simp [h, part]
    · simp [diff, h]
  dd := by
    intro X Y i x _
    by_cases h : i = -1
    · norm_num [h, diff]
    · simp [diff, h]
  one_mem := by simp [part]
  closed := by norm_num [diff]
  mul_mem := by
    intro X Y Z i j x y hx hy
    rcases casesPart hx with rfl | rfl | rfl <;>
      rcases casesPart hy with rfl | rfl | rfl <;> norm_num [part, prodD]
  addL := by intros; unfold prodD; split <;> simp [add_mul]
  addR := by intros; unfold prodD; split <;> simp [mul_add]
  smulL := by intros; unfold prodD; split <;> simp [mul_assoc]
  smulR := by intros; unfold prodD; split <;> simp [mul_left_comm]
  left := by intros; norm_num [prodD]
  right := by intros; norm_num [prodD]
  assoc := by
    intro W X Y Z i j l x y z hx hy hz
    rcases casesPart hx with rfl | rfl | rfl <;> try simp only [zero_prod]
    all_goals
      rcases casesPart hy with rfl | rfl | rfl <;> try simp only [prod_zero, zero_prod]
    all_goals
      rcases casesPart hz with rfl | rfl | rfl <;> norm_num [prodD, mul_assoc]
  deriv := by
    intro X Y Z i j x y hx hy
    rcases casesPart hx with rfl | rfl | rfl <;>
      rcases casesPart hy with rfl | rfl | rfl <;>
      norm_num [diff, prodD, Int.even_iff] <;> ring

def red : ℤ →ₗ[ℤ] R := (Int.castRingHom R).toAddMonoidHom.toIntLinearMap

@[simp] lemma red_apply (x : ℤ) : red x = (x : R) := rfl

def projection : FunDG resolution target where
  obj := fun _ => ()
  map := fun i => if i = 0 then red else 0
  mem := by
    intro X Y i x _
    change ℤ at x
    change (if i = 0 then red else 0) x ∈ (if i = 0 then ⊤ else ⊥ : Submodule ℤ R)
    by_cases hi : i = 0 <;> simp [hi]
  chain := by
    intro X Y i x _
    change ℤ at x
    change (if i+1 = 0 then red else 0) (diff i x) = (0 : R)
    by_cases h : i = -1
    · have ht : (2 : R) = 0 := by decide
      subst i
      change red (2 * x) = 0
      rw [red_apply, Int.cast_mul, Int.cast_ofNat, ht, zero_mul]
    · simp [diff, h]
  unit := by intro X; change (if (0 : ℤ) = 0 then red else 0) 1 = (1 : R); simp
  comp := by
    intro X Y Z i j x y hx hy
    change ℤ at x y
    change x ∈ part i at hx
    change y ∈ part j at hy
    change (if i+j = 0 then red else 0) (prodD i j x y) =
      (if i = 0 then red else 0) x * (if j = 0 then red else 0) y
    rcases casesPart hx with rfl | rfl | rfl <;>
      rcases casesPart hy with rfl | rfl | rfl <;> norm_num [prodD]

lemma concentrated : target.Concentrated := by
  intro X Y i y hi hy
  change R at y
  change y ∈ (if i = 0 then ⊤ else ⊥ : Submodule ℤ R) at hy
  change y = (0 : R)
  simpa [hi] using hy

lemma liftCycle (X Y : resolution.Obj) (i : ℤ)
    (y : target.H (projection.obj X) (projection.obj Y)) (hy : y ∈ target.P i) :
    ∃ x : resolution.H X Y, resolution.Cycle i x ∧ projection.map i x = y := by
  by_cases hi : i = 0
  · subst i
    change R at y
    refine ⟨(y.val : ℤ), ⟨?_, ?_⟩, ?_⟩
    · change (y.val : ℤ) ∈ part 0
      simp [part]
    · change diff 0 (y.val : ℤ) = 0
      norm_num [diff]
    · change red (y.val : ℤ) = y
      rw [red_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [concentrated i y hi hy]
    exact ⟨0, ⟨Submodule.zero_mem _, map_zero _⟩, map_zero _⟩

lemma trivialFib : projection.TrivFib := by
  refine ⟨fun y => ⟨(), by cases y; rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · intro X Y i x hx hb
    obtain ⟨hx, hd⟩ := hx
    obtain ⟨y, _, hy⟩ := hb
    change ℤ at x
    change x ∈ part i at hx
    change diff i x = 0 at hd
    change ∃ z : ℤ, z ∈ part (i-1) ∧ diff (i-1) z = x
    rcases casesPart hx with rfl | rfl | rfl
    · change (0 : R) = red x at hy
      rw [red_apply] at hy
      obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hy.symm
      refine ⟨z, by norm_num [part], ?_⟩
      change 2 * z = x
      simpa using hz.symm
    · change 2 * x = 0 at hd
      have h : x = 0 := by omega
      exact ⟨0, Submodule.zero_mem _, (map_zero _).trans h.symm⟩
    · exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  · intro X Y i y hy
    obtain ⟨x, hx, he⟩ := liftCycle X Y i y hy.1
    refine ⟨x, hx, 0, Submodule.zero_mem _, ?_⟩
    rw [he, sub_self, map_zero]
  · intro X Y i y hy
    obtain ⟨x, hx, he⟩ := liftCycle X Y i y hy
    exact ⟨x, hx.1, he⟩

end KoszulTwo

open KoszulTwo

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86665_c2.main) := by
  intro h
  obtain ⟨C, hc, cof, F, hF⟩ := h ℤ target concentrated
  obtain ⟨X, _⟩ := hF.2 ()
  obtain ⟨G, _, _⟩ := cof resolution target projection trivialFib F
  -- 拟等价在 H⁰ 上忠实，且 C 的次数 0 边界全为零。
  have ht : F.map 0 (C.one X + C.one X) = 0 := by
    rw [map_add, F.unit]
    change (1 : R) + 1 = 0
    decide
  have cyc : C.Cycle 0 (C.one X + C.one X) := by
    exact ⟨Submodule.add_mem _ (C.one_mem X) (C.one_mem X), by rw [map_add, C.closed, add_zero]⟩
  obtain ⟨z, hz, he⟩ := hF.1.1 0 _ cyc ⟨0, Submodule.zero_mem _, (map_zero _).trans ht.symm⟩
  rw [hc _ z (by decide) hz, map_zero] at he
  -- 提升保持单位元，故把上述等式送到整数中的 0 = 1 + 1。
  have bad := congrArg (G.map (X := X) (Y := X) 0) he
  rw [map_zero, map_add, G.unit] at bad
  change (0 : ℤ) = 1 + 1 at bad
  omega

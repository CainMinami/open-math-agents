import OMAStatements.S_mo_404084_c2

open OMA.S_mo_404084_c2
namespace Blowup
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable (I : Ideal R) (N : Submodule R M)

lemma principal (a : R) (ha : a ∈ I) :
    I.map (algebraMap R (chart I a)) = Ideal.span {algebraMap R (chart I a) a} ∧
    IsRegular (algebraMap R (chart I a) a) := by
  let f := algebraMap R (Localization.Away a)
  have hu : IsUnit (f a) := IsLocalization.Away.algebraMap_isUnit a
  constructor
  · apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      intro b hb
      apply Ideal.mem_span_singleton.mpr
      have h : f b * IsLocalization.Away.invSelf a ∈ chart I a :=
        Algebra.subset_adjoin ⟨b, hb, rfl⟩
      refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
      change f b = f a * (f b * IsLocalization.Away.invSelf a)
      rw [mul_left_comm, show f a * IsLocalization.Away.invSelf a = 1 from
        IsLocalization.Away.mul_invSelf a, mul_one]
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Ideal.mem_map_of_mem _ ha)
  · constructor
    · intro x y h
      exact Subtype.ext (hu.mul_right_inj.mp (congrArg Subtype.val h))
    · intro x y h
      exact Subtype.ext (hu.mul_left_inj.mp (congrArg Subtype.val h))



/-- 主理想情形，在有限模 P 内稳定冒号模 (Q : aʲ)。 -/
lemma principalAR [IsNoetherianRing R] (P Q : Submodule R M) (hP : P.FG) (a : R) :
    let J := Ideal.span {a}
    ∃ k : ℕ, ∀ j ≥ k, J ^ j • P ⊓ Q = J ^ (j - k) • (J ^ k • P ⊓ Q) := by
  intro J
  let C (j : ℕ) : Submodule R M :=
    { carrier := {x | x ∈ P ∧ a ^ j • x ∈ Q}
      zero_mem' := ⟨P.zero_mem, by simp⟩
      add_mem' := fun hx hy => ⟨P.add_mem hx.1 hy.1, by rw [smul_add]; exact Q.add_mem hx.2 hy.2⟩
      smul_mem' := fun b x hx => ⟨P.smul_mem b hx.1, by rw [smul_comm]; exact Q.smul_mem b hx.2⟩ }
  have hm : Monotone C := by
    apply monotone_nat_of_le_succ
    intro n x hx
    exact ⟨hx.1, by rw [pow_succ', mul_smul]; exact Q.smul_mem _ hx.2⟩
  let U : ℕ →o Submodule R M := ⟨C, hm⟩
  have hle : iSup U ≤ P := iSup_le fun _ _ hx => hx.1
  obtain ⟨k, hk⟩ := (hP.of_le hle).stabilizes_of_iSup_eq U rfl
  refine ⟨k, fun j hj => le_antisymm ?_ ?_⟩
  · intro x hx
    have h₁ := hx.1
    have h₂ := hx.2
    dsimp only [J] at h₁ ⊢
    simp only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_inf] at h₁ ⊢
    obtain ⟨y, hy, rfl⟩ := h₁
    have hy' : y ∈ U k := (show U j ≤ U k from hk ▸ le_iSup U j) ⟨hy, h₂⟩
    exact ⟨a ^ k • y, ⟨⟨y, hy, rfl⟩, hy'.2⟩, by
      rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hj]; rfl⟩
  · apply le_inf
    · refine (Submodule.smul_mono le_rfl inf_le_left).trans ?_
      rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hj]
    · exact Submodule.smul_le_right.trans inf_le_right

lemma localAR [IsNoetherianRing R] [Module.Finite R M] (a : R)
    (he : I.map (algebraMap R (chart I a)) = Ideal.span {algebraMap R (chart I a) a}) :
    chartArtinRees I N a := by
  let g : R →ₗ[R] Localization.Away a := (LinearMap.id : R →ₗ[R] R).smulRight
    (IsLocalization.Away.invSelf a)
  have fg : (chart I a).FG := by
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I).map g
    have eq : chart I a = Algebra.adjoin R (Submodule.map g I : Set (Localization.Away a)) := by
      change _ = Algebra.adjoin R (g '' (I : Set R))
      unfold chart
      congr 1
      exact congrArg (fun h : R → Localization.Away a => h '' (I : Set R))
        (funext fun b => (Algebra.smul_def b (IsLocalization.Away.invSelf a)).symm)
    rw [eq, ← hs, Algebra.adjoin_span]
    exact Subalgebra.fg_adjoin_finset _
  let : Algebra.FiniteType R (chart I a) := ⟨(chart I a).fg_top.mpr fg⟩
  let : IsNoetherianRing (chart I a) := Algebra.FiniteType.isNoetherianRing R _
  have hp : (transform I a (⊤ : Submodule R M)).FG :=
    ((IsNoetherian.noetherian (⊤ : Submodule R M)).map
      (LocalizedModule.mkLinearMap (Submonoid.powers a) M)).span
  unfold chartArtinRees
  rw [he]
  exact principalAR _ _ hp _

def den (a : R) : Submonoid.powers a := ⟨a, Submonoid.mem_powers a⟩

lemma den_pow (a : R) (n : ℕ) : ((den a ^ n : Submonoid.powers a) : R) = a ^ n := rfl

noncomputable def frac (a : R) (n : ℕ) (x : M) :=
  LocalizedModule.mk x (den a ^ n)

lemma ratio (a b : R) (n : ℕ) (x : M) :
    (algebraMap R (Localization.Away a) b * IsLocalization.Away.invSelf a) • frac a n x =
    frac a (n+1) (b • x) := by
  have e : algebraMap R (Localization.Away a) b * IsLocalization.Away.invSelf a =
      Localization.mk b (den a) := by
    rw [Localization.mk_eq_mk', eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
    change _ = _ * algebraMap R (Localization.Away a) a
    rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf a), IsLocalization.Away.mul_invSelf,
      mul_one]
  rw [e, frac, frac, LocalizedModule.mk_smul_mk, pow_succ']


def presented (a : R) (z : LocalizedModule (Submonoid.powers a) M) : Prop :=
  ∃ n : ℕ, ∃ x ∈ I ^ n • N, z = frac a n x

lemma plusFrac {a : R} (ha : a ∈ I) {z w : LocalizedModule (Submonoid.powers a) M}
    (hz : presented I N a z) (hw : presented I N a w) : presented I N a (z+w) := by
  obtain ⟨n, x, hx, rfl⟩ := hz
  obtain ⟨m, y, hy, rfl⟩ := hw
  refine ⟨n+m, a ^ m • x + a ^ n • y, Submodule.add_mem _ ?_ ?_, ?_⟩
  · rw [add_comm, pow_add, mul_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow ha m) hx
  · rw [pow_add, mul_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow ha n) hy
  · simp only [frac, LocalizedModule.mk_add_mk, Submonoid.smul_def, den_pow,
      pow_add]

lemma present {a : R} (ha : a ∈ I) {z : LocalizedModule (Submonoid.powers a) M}
    (hz : z ∈ transform I a N) : presented I N a z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨0, x, by simpa using hx, by simp [frac]⟩
  | zero => exact ⟨0, 0, Submodule.zero_mem _, (LocalizedModule.zero_mk _).symm⟩
  | add _ _ _ _ hx hy => exact plusFrac I N ha hx hy
  | smul b x _ hx =>
    rw [Subalgebra.smul_def]
    suffices aux : ∀ r ∈ chart I a, ∀ w, presented I N a w → presented I N a (r • w) from
      aux b b.property x hx
    intro r hr
    unfold chart at hr
    induction hr using Algebra.adjoin_induction with
    | mem v hv =>
      obtain ⟨c, hc, rfl⟩ := hv
      rintro _ ⟨n, y, hy, rfl⟩
      exact ⟨n+1, c • y, by rw [pow_succ', mul_smul]; exact Submodule.smul_mem_smul hc hy,
        ratio a c n y⟩
    | algebraMap c =>
      rintro _ ⟨n, y, hy, rfl⟩
      exact ⟨n, c • y, Submodule.smul_mem _ _ hy, by
        rw [algebraMap_smul, frac, frac, LocalizedModule.smul'_mk]⟩
    | add _ _ _ _ h₁ h₂ =>
      intro w hw
      rw [add_smul]
      exact plusFrac I N ha (h₁ w hw) (h₂ w hw)
    | mul _ _ _ _ h₁ h₂ =>
      intro w hw
      rw [mul_smul]
      exact h₁ _ (h₂ w hw)


lemma frac_mem {a : R} {n : ℕ} {x : M} (hx : x ∈ I ^ n • N) :
    frac a n x ∈ transform I a N := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_smul] at hx
    apply Submodule.subset_span
    exact ⟨x, hx, by simp [frac]⟩
  | succ n ih =>
    rw [pow_succ', mul_smul] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro b hb y hy
      have hb' : algebraMap R (Localization.Away a) b * IsLocalization.Away.invSelf a ∈
          chart I a := Algebra.subset_adjoin ⟨b, hb, rfl⟩
      rw [← ratio]
      exact (transform I a N).smul_mem ⟨_, hb'⟩ (ih hy)
    · intro y z hy hz
      have add : frac a (n+1) (y+z) = frac a (n+1) y + frac a (n+1) z := by
        rw [frac, frac, frac, LocalizedModule.mk_add_mk, ← smul_add,
          LocalizedModule.mk_cancel_common_left]
      rw [add]
      exact Submodule.add_mem _ hy hz

lemma frac_iff {a : R} (ha : a ∈ I) (n : ℕ) (x : M) :
    frac a n x ∈ transform I a N ↔ onChart I N a n x := by
  constructor
  · intro h
    obtain ⟨m, y, hy, e⟩ := present I N ha h
    obtain ⟨⟨u, l, rfl⟩, he⟩ := LocalizedModule.mk_eq.mp e
    simp only [Submonoid.smul_def, den_pow, ← mul_smul, ← pow_add] at he
    refine ⟨l+m, ?_⟩
    rw [he, show n + (l + m) = (l + n) + m by omega, pow_add I (l+n), mul_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow ha (l+n)) hy
  · rintro ⟨s, hs⟩
    have h := frac_mem I N (a := a) hs
    have e : frac a (n + s) (a ^ s • x) = frac a n x := by
      rw [frac, frac, pow_add]
      simpa only [Submonoid.smul_def, den_pow] using
        LocalizedModule.mk_cancel_common_right (den a ^ n) (den a ^ s) x
    rwa [e] at h


/-- 除子在环境局部化模上可消去，因此图上的等式给出统一的扭性界。 -/
lemma chartExponent {a : R} (ha : a ∈ I) (h : chartArtinRees I N a) :
    ∃ k : ℕ, ∀ (n : ℕ) (x : M), x ∈ I ^ n • (⊤ : Submodule R M) →
      (∃ j : ℕ, onChart I N a n (a ^ j • x)) → onChart I N a n (a ^ k • x) := by
  let c := algebraMap R (chart I a) a
  let P := transform I a (⊤ : Submodule R M)
  let Q := transform I a N
  unfold chartArtinRees at h
  rw [(principal I a ha).1] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rintro n x hx ⟨j, hj⟩
  let z := frac a n x
  have act (i : ℕ) : c ^ i • z = frac a n (a ^ i • x) := by
    dsimp only [c, z]
    rw [← map_pow, algebraMap_smul, frac, frac, LocalizedModule.smul'_mk]
  have mem : c ^ j • z ∈ Q := by
    rw [act]
    exact (frac_iff I N ha n _).mpr hj
  have m : c ^ (j+k) • z ∈ (Ideal.span {c}) ^ (j+k) • P ⊓ Q := by
    refine ⟨Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.subset_span
      (Set.mem_singleton c)) _) (frac_mem I ⊤ hx), ?_⟩
    rw [add_comm, pow_add, mul_smul]
    exact Q.smul_mem _ mem
  have eq := hk (j+k) (by omega)
  rw [Nat.add_sub_cancel] at eq
  change (Ideal.span {c}) ^ (j+k) • P ⊓ Q =
    (Ideal.span {c}) ^ j • ((Ideal.span {c}) ^ k • P ⊓ Q) at eq
  rw [eq, Ideal.span_singleton_pow c j, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at m
  obtain ⟨y, hy, ey⟩ := m
  rw [pow_add, mul_smul] at ey
  have hu : IsUnit ((c ^ j : chart I a) : Localization.Away a) :=
    IsLocalization.Away.algebraMap_pow_isUnit a j
  have e : y = c ^ k • z := hu.smul_left_cancel.mp ey
  rw [← frac_iff I N ha, ← act, ← e]
  exact hy.2

/- 将分母条件按分子次数分级。F 和 G 分别约束分子和乘以 S 后的分子。 -/
def test (F G : I.Filtration M) (S : Set R) : I.Filtration M where
  N n :=
    { carrier := { x | x ∈ F.N n ∧ ∀ b ∈ S, b • x ∈ G.N n }
      zero_mem' := ⟨(F.N n).zero_mem, fun b _ => by simp⟩
      add_mem' := fun hx hy => ⟨(F.N n).add_mem hx.1 hy.1, fun b hb => by
        rw [smul_add]
        exact (G.N n).add_mem (hx.2 b hb) (hy.2 b hb)⟩
      smul_mem' := fun c _ hx => ⟨(F.N n).smul_mem c hx.1, fun b hb => by
        rw [smul_comm]
        exact (G.N n).smul_mem c (hx.2 b hb)⟩ }
  mono n := fun _ hx => ⟨F.mono n hx.1, fun b hb => G.mono n (hx.2 b hb)⟩
  smul_le n := by
    apply Submodule.smul_le.mpr
    intro r hr x hx
    refine ⟨F.smul_le n (Submodule.smul_mem_smul hr hx.1), fun b hb => ?_⟩
    rw [smul_comm]
    exact G.smul_le n (Submodule.smul_mem_smul hr (hx.2 b hb))

def levels (a : R) (j k : ℕ) : I.Filtration M :=
  test I (I.stableFiltration ⊤) (I.stableFiltration (I ^ k • N)) {a ^ (k + j)}

lemma level_iff (a : R) (j k n : ℕ) (x : M) :
    x ∈ (levels I N a j k).N n ↔ x ∈ I ^ n • (⊤ : Submodule R M) ∧
      a ^ (k + j) • x ∈ I ^ (n + k) • N := by
  change (_ ∧ ∀ b ∈ ({a ^ (k+j)} : Set R), b • x ∈ I ^ n • (I ^ k • N)) ↔ _
  rw [pow_add I, mul_smul]
  simp

variable [IsNoetherianRing R] [Module.Finite R M]

/-- 在 Rees 模内取升链上界，只用有限生成性和逐次系数投影。 -/
lemma boundedChain (F : ℕ → I.Filtration M) (hm : Monotone F)
    (hF : ∀ k, F k ≤ I.stableFiltration ⊤) :
    ∃ k, ∀ t, F t ≤ F k := by
  let U : ℕ →o Submodule (reesAlgebra I) (PolynomialModule R M) :=
    ⟨fun k => (F k).submodule, fun _ _ h _ hx i => hm h i (hx i)⟩
  have fg := ((I.stableFiltration (⊤ : Submodule R M)).submodule_fg_iff_stable
    (fun _ => IsNoetherian.noetherian _)).mpr (I.stableFiltration_stable _)
  have hle : iSup U ≤ (I.stableFiltration (⊤ : Submodule R M)).submodule :=
    iSup_le fun k _ hx i => hF k i (hx i)
  obtain ⟨k, hk⟩ := (fg.of_le hle).stabilizes_of_iSup_eq U rfl
  refine ⟨k, fun t i x hx => ?_⟩
  have hx' : PolynomialModule.single R i x ∈ U t := by
    intro j
    rw [PolynomialModule.coeff_single, Finsupp.single_apply]
    split_ifs with e
    · rwa [← e]
    · exact Submodule.zero_mem _
  have h := (show U t ≤ U k from hk ▸ le_iSup U t) hx' i
  simpa only [PolynomialModule.coeff_single, Finsupp.single_eq_same] using h

/-- 先在图上用 Cartier 等式固定 j，再在 Rees 模中统一分母次数。 -/
lemma chartTorsion (a : R) (ha : a ∈ I) (h : chartArtinRees I N a) :
    chartBound I N a := by
  obtain ⟨j, hj⟩ := chartExponent I N ha h
  have hm : Monotone (levels I N a j) := by
    apply monotone_nat_of_le_succ
    intro k n x hx
    obtain ⟨hx₁, hx₂⟩ := (level_iff I N a j k n x).mp hx
    refine (level_iff I N a j (k+1) n x).mpr ⟨hx₁, ?_⟩
    rw [show k+1+j = 1+(k+j) by omega, show n+(k+1) = 1+(n+k) by omega,
      pow_add a, pow_add I, pow_one, pow_one, mul_smul, mul_smul]
    exact Submodule.smul_mem_smul ha hx₂
  obtain ⟨k, hk⟩ := boundedChain I (levels I N a j) hm (fun _ _ _ h => h.1)
  refine ⟨j, k, ?_⟩
  intro n x hx ht
  obtain ⟨s, hs⟩ := hj n x hx ht
  rw [← mul_smul, ← pow_add] at hs
  exact ((level_iff I N a j k n x).mp
    (hk s n ((level_iff I N a j s n x).mpr ⟨hx, hs⟩))).2

def interFil : I.Filtration M := I.stableFiltration ⊤ ⊓ I.trivialFiltration N

/- 对分母检验所定义的辅助模取有限生成元，按次数给出界。 -/
lemma testBound (P : Submodule R M) (G : I.Filtration M) (S : Set R) :
    ∃ t, ∀ n, (test I (I.stableFiltration P) G S).N (t + n) =
        I ^ n • (test I (I.stableFiltration P) G S).N t := by
  let F := test I (I.stableFiltration P) G S
  have h : F.submodule ≤ (I.stableFiltration P).submodule :=
    fun _ hx n => (hx n).1
  have fg := ((I.stableFiltration P).submodule_fg_iff_stable
    (fun _ => IsNoetherian.noetherian _)).mpr (I.stableFiltration_stable _)
  exact ((F.submodule_fg_iff_stable (fun _ => IsNoetherian.noetherian _)).mp
    (fg.of_le h)).exists_pow_smul_eq

/-- J 的生成元对应的图能清除分母，d 是清分母所需的次数。 -/
def clears (D : I.Filtration M) (J : Ideal R) : Prop :=
  ∃ l d : ℕ, ∀ n : ℕ, J ^ d • D.N (n + l) ≤ I ^ (n + d) • D.N l

lemma singleChart (a : R) (ha : a ∈ I) (hc : chartBound I N a) :
    clears I (interFil I N) (Ideal.span {a}) := by
  obtain ⟨j, k, hk⟩ := hc
  let F := levels I N a j k
  let D := interFil I N
  let J : Ideal R := Ideal.span {a}
  let d := k + j
  have hDF : D ≤ F := by
    intro n x hx
    refine (level_iff I N a j k n x).mpr ⟨hx.1, hk n x hx.1 ⟨n, 0, ?_⟩⟩
    rw [pow_zero, one_smul, add_zero]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow ha n) hx.2
  have shift (t : ℕ) : J ^ d • F.N t ≤ D.N (t + d) := by
    dsimp only [J]
    rw [Ideal.span_singleton_pow]
    apply Submodule.smul_le.mpr
    intro b hb x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [mul_comm, mul_smul]
    apply (D.N (t + d)).smul_mem
    obtain ⟨h₁, h₂⟩ := (level_iff I N a j k t x).mp hx
    refine ⟨?_, Submodule.smul_le_right h₂⟩
    change a ^ d • x ∈ I ^ (t + d) • (⊤ : Submodule R M)
    rw [add_comm, pow_add, mul_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow ha d) h₁
  obtain ⟨t, ht⟩ := testBound I (⊤ : Submodule R M)
    (I.stableFiltration (I ^ k • N)) {a ^ d}
  change ∀ n, F.N (t + n) = I ^ n • F.N t at ht
  refine ⟨t + d, d, fun n => ?_⟩
  change J ^ d • D.N (n + (t + d)) ≤ I ^ (n + d) • D.N (t + d)
  refine (Submodule.smul_mono le_rfl (hDF _)).trans ?_
  change J ^ d • F.N (n + (t + d)) ≤ I ^ (n + d) • D.N (t + d)
  rw [show n + (t + d) = t + (n + d) by omega, ht, ← mul_smul, mul_comm, mul_smul]
  exact Submodule.smul_mono le_rfl (shift t)

omit [IsNoetherianRing R] [Module.Finite R M] in
lemma later (D : I.Filtration M) (J : Ideal R) {l d L : ℕ} (hl : l ≤ L)
    (h : ∀ n : ℕ, J ^ d • D.N (n + l) ≤ I ^ (n + d) • D.N l) (n : ℕ) :
    J ^ d • D.N (n + L) ≤ I ^ (n + d) • D.N L := by
  have e := h (n + (L - l))
  rw [show n + (L - l) + l = n + L by omega,
    show n + (L - l) + d = n + d + (L - l) by omega, pow_add I (n+d), mul_smul] at e
  have g := D.pow_smul_le (L - l) l
  rw [Nat.sub_add_cancel hl] at g
  exact e.trans (Submodule.smul_mono le_rfl g)

/- 有限覆盖的合并。二项式展开时保留每一项的总次数。 -/
omit [IsNoetherianRing R] in
lemma splitPower {J K : Ideal R} (hJ : J ≤ I) (hK : K ≤ I) (d e : ℕ) :
    (J ⊔ K) ^ (d + e) ≤ I ^ e * J ^ d ⊔ I ^ d * K ^ e := by
  rw [← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  refine Ideal.mul_le_left.trans ?_
  by_cases h : d ≤ i
  · refine le_trans ?_ le_sup_left
    rw [show J ^ i = J ^ d * J ^ (i - d) by rw [← pow_add, Nat.add_sub_of_le h],
      mul_assoc, mul_comm (J ^ d)]
    have h' := Ideal.mul_mono (Ideal.pow_right_mono hJ (i - d))
      (Ideal.pow_right_mono hK (d + e - i))
    rw [← pow_add, show i - d + (d + e - i) = e by omega] at h'
    exact Ideal.mul_mono h' le_rfl
  · refine le_trans ?_ le_sup_right
    rw [show d + e - i = (d - i) + e by omega, pow_add K, ← mul_assoc]
    have h' := Ideal.mul_mono (Ideal.pow_right_mono hJ i) (Ideal.pow_right_mono hK (d - i))
    rw [← pow_add, show i + (d - i) = d by omega] at h'
    exact Ideal.mul_mono h' le_rfl


omit [IsNoetherianRing R] [Module.Finite R M] in
lemma joinCharts (D : I.Filtration M) {J K : Ideal R} (hJ : J ≤ I) (hK : K ≤ I)
    (cJ : clears I D J) (cK : clears I D K) : clears I D (J ⊔ K) := by
  obtain ⟨l, d, hd⟩ := cJ
  obtain ⟨m, e, he⟩ := cK
  refine ⟨max l m, d + e, fun n => ?_⟩
  refine (Submodule.smul_mono (splitPower I hJ hK d e) le_rfl).trans ?_
  rw [Submodule.sup_smul, mul_smul, mul_smul]
  apply sup_le
  · refine (Submodule.smul_mono le_rfl (later I D J (le_max_left l m) hd n)).trans ?_
    rw [← mul_smul, ← pow_add, show e + (n + d) = n + (d + e) by omega]
  · refine (Submodule.smul_mono le_rfl (later I D K (le_max_right l m) he n)).trans ?_
    rw [← mul_smul, ← pow_add, show d + (n + e) = n + (d + e) by omega]

lemma cover (h : ∀ a ∈ I, chartBound I N a) : clears I (interFil I N) I := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  suffices aux : ∀ u : Finset R, Ideal.span (u : Set R) ≤ I →
      clears I (interFil I N) (Ideal.span (u : Set R)) by
    have hs' : Ideal.span (s : Set R) = I := hs
    exact hs' ▸ aux s hs'.le
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨0, 1, fun n => ?_⟩
    simp
  | @insert a u _ ih =>
    rw [Finset.coe_insert, Ideal.span_insert, sup_le_iff]
    rintro ⟨ha, hu⟩
    have ha' : a ∈ I := ha (Ideal.subset_span (Set.mem_singleton a))
    exact joinCharts I _ ha hu (singleChart I N a ha' (h a ha')) (ih hu)


/- 降回原环。E 是对已知的有界次数部分取一次齐次冒号模。
D 在 E 内，而 Iᵈ 将 E 送回 D。取 E 的生成元次数界后，多留 d 次即可消除差异。 -/
lemma descend (hc : clears I (interFil I N) I) :
    ∃ k : ℕ, ∀ n ≥ k, I ^ n • ⊤ ⊓ N = I ^ (n - k) • (I ^ k • ⊤ ⊓ N) := by
  let D := interFil I N
  obtain ⟨l, d, hd⟩ := hc
  let P := I ^ l • (⊤ : Submodule R M)
  let G := I.stableFiltration (I ^ d • D.N l)
  let E := test I (I.stableFiltration P) G (I ^ d : Ideal R)
  have inside (n : ℕ) : D.N (n + l) ≤ E.N n := by
    intro x hx
    constructor
    · change x ∈ I ^ n • (I ^ l • (⊤ : Submodule R M))
      rw [← mul_smul, ← pow_add]
      exact hx.1
    · intro b hb
      change b • x ∈ I ^ n • (I ^ d • D.N l)
      rw [← mul_smul, ← pow_add]
      exact hd n (Submodule.smul_mem_smul hb hx)
  obtain ⟨t, ht⟩ := testBound I P G (I ^ d : Ideal R)
  change ∀ n, E.N (t + n) = I ^ n • E.N t at ht
  have back : I ^ d • E.N t ≤ D.N (t + d + l) := by
    refine le_trans ?_ (D.pow_smul_le (t+d) l)
    rw [pow_add, mul_smul]
    exact Submodule.smul_le.mpr fun b hb x hx => hx.2 b hb
  let k := t + d + l
  refine ⟨k, fun n hn => ?_⟩
  change D.N n = I ^ (n - k) • D.N k
  apply le_antisymm
  · have hn' : n = t + (n - k + d) + l := by dsimp [k] at *; omega
    refine (show D.N n ≤ E.N (t + (n - k + d)) from
      (congrArg D.N hn').le.trans (inside _)).trans ?_
    rw [ht, pow_add, mul_smul]
    exact Submodule.smul_mono le_rfl back
  · exact (D.pow_smul_le (n - k) k).trans (by rw [Nat.sub_add_cancel hn])

lemma artinRees (h : ∀ a ∈ I, chartBound I N a) :
    ∃ k : ℕ, ∀ n ≥ k, I ^ n • ⊤ ⊓ N = I ^ (n - k) • (I ^ k • ⊤ ⊓ N) :=
  descend I N (cover I N h)

lemma krull [IsLocalRing R] : (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥ := by
  let m := IsLocalRing.maximalIdeal R
  let L : Ideal R := ⨅ n : ℕ, m ^ n
  obtain ⟨k, hk⟩ := artinRees m L fun a ha =>
    chartTorsion m L a ha (localAR m L a (principal m a ha).1)
  have eq (n : ℕ) : m ^ n • (⊤ : Submodule R R) ⊓ L = L := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact inf_eq_right.mpr (iInf_le (fun i : ℕ => m ^ i) n)
  have h := hk (k+1) (Nat.le_succ k)
  rw [eq, eq, Nat.add_sub_cancel_left, pow_one] at h
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m L
    (IsNoetherian.noetherian L) h.le (IsLocalRing.maximalIdeal_le_jacobson _)

end Blowup

theorem OMA.solution : type_of% @OMA.S_mo_404084_c2.main := by
  intro R _ _
  constructor
  · intro I M _ _ _ N
    have localEq (a : R) (ha : a ∈ I) := Blowup.localAR I N a (Blowup.principal I a ha).1
    have h (a : R) (ha : a ∈ I) := Blowup.chartTorsion I N a ha (localEq a ha)
    refine ⟨fun a ha => ?_, Blowup.artinRees I N h⟩
    obtain ⟨he, hr⟩ := Blowup.principal I a ha
    exact ⟨he, hr, localEq a ha, h a ha⟩
  · intro _
    exact Blowup.krull



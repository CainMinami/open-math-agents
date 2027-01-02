import OMAStatements.S_mo_66279_c2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Filter MvPolynomial

noncomputable section
namespace MO66279

/-!
反例采用 Laurent Moret-Bailly 在 https://mathoverflow.net/a/66949 给出的构造。
在可数变量多项式环的谱中，取各坐标点处由极大理想的 n+1 次幂定义的闭子概形，
再取它们的不交并。基本开集 D(Xₙ) 将第 n 个分支与其余分支隔开。

关键在于，任何包含所有充分靠后分支的开集上，截面都由这些分支上的限制唯一确定。
若截面非零，在一个非空基本开集上清分母，由整性可将等式推广到原开集，
得到一个非零全局多项式，其限制是原截面的倍数。这与非零多项式不能在所有充分靠后的分支上消失矛盾。
-/

abbrev R := MvPolynomial ℕ ℚ
abbrev A := Spec (.of R)

def coord (n i : ℕ) : ℚ := if i = n then 1 else 0
def m (n : ℕ) : Ideal R := RingHom.ker (eval (coord n))
abbrev I (n : ℕ) : Ideal R := m n ^ (n + 1)
abbrev Q (n : ℕ) := R ⧸ I n
abbrev Z (n : ℕ) := Spec (.of (Q n))
abbrev j (n : ℕ) : Z n ⟶ A := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I n)))

lemma maximal (n : ℕ) : (m n).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun a => ⟨C a, by simp⟩

lemma proper (n : ℕ) : I n ≠ ⊤ := by
  have h : I n ≤ m n := by
    exact Ideal.pow_le_self (Nat.succ_ne_zero _)
  exact fun ht => (maximal n).ne_top (top_unique (ht ▸ h))

lemma inhabitedZ (n : ℕ) : Nonempty (Z n) := by
  have : Nontrivial (Q n) := Ideal.Quotient.nontrivial_iff.mpr (proper n)
  exact inferInstanceAs (Nonempty (PrimeSpectrum (Q n)))

def point (n : ℕ) : PrimeSpectrum R := ⟨m n, (maximal n).isPrime⟩
def origin : PrimeSpectrum R := ⟨RingHom.ker (eval (fun _ => 0)), RingHom.ker_isPrime _⟩

lemma j_point (n : ℕ) (z : Z n) : j n z = point n := by
  change PrimeSpectrum.comap (Ideal.Quotient.mk (I n)) z = point n
  apply PrimeSpectrum.ext
  symm
  apply (maximal n).eq_of_le (PrimeSpectrum.comap _ z).isPrime.ne_top
  intro p hp
  apply (PrimeSpectrum.comap (Ideal.Quotient.mk (I n)) z).isPrime.mem_of_pow_mem (n+1)
  change Ideal.Quotient.mk (I n) (p ^ (n+1)) ∈ z.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hp (n+1))]
  exact Ideal.zero_mem _

def D (n : ℕ) : A.Opens := PrimeSpectrum.basicOpen (X n : R)

lemma mem_D (k n : ℕ) : point k ∈ D n ↔ n = k := by
  change eval (coord k) (X n) ≠ (0 : ℚ) ↔ _
  simp [coord]

lemma eventually_mem (U : A.Opens) (h : origin ∈ U) :
    ∀ᶠ n in atTop, point n ∈ U := by
  obtain ⟨_, ⟨p, rfl⟩, hp, hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open
      (show origin ∈ U.1 from h) U.isOpen
  have he : ∀ᶠ n in atTop, eval (coord n) p = eval (fun _ => 0) p := by
    clear hp hsub
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      filter_upwards [hp, hq] with n hn hn' using by rw [map_add, map_add, hn, hn']
    | mul_X p i hp =>
      filter_upwards [eventually_gt_atTop i] with n hn
      simp [coord, hn.ne]
  filter_upwards [he] with n hn
  apply hsub
  change eval (coord n) p ≠ 0
  rw [hn]
  exact hp

/-- 将第 n 个变量代为 1，保留其余变量。 -/
def shift (n : ℕ) : R →+* R := eval₂Hom C (fun i => if i = n then 1 else X i)

lemma shift_mem (n : ℕ) : Ideal.map (shift n) (m n) ≤ idealOfVars ℕ ℚ := by
  let q := Ideal.Quotient.mk (idealOfVars ℕ ℚ)
  have e : q.comp (shift n) = (q.comp C).comp (eval (coord n)) := by
    ext i
    · simp [shift]
    · have h : q (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_range_self i))
      by_cases hi : i = n <;> simp [shift, coord, hi, h]
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  change eval (coord n) p = 0 at hp
  change shift n p ∈ idealOfVars ℕ ℚ
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (q.comp (shift n)) p = 0
  rw [e, RingHom.comp_apply, hp, map_zero]

lemma shift_eventually (p : R) : ∀ᶠ n in atTop, shift n p = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add p q hp hq =>
    filter_upwards [hp, hq] with n hn hn' using by rw [map_add, hn, hn']
  | mul_X p i hp =>
    filter_upwards [hp, eventually_gt_atTop i] with n hn hi
    rw [map_mul, hn]
    simp [shift, hi.ne]

lemma polynomial_zero (p : R) (h : ∀ᶠ n in atTop, p ∈ I n) : p = 0 := by
  ext d
  obtain ⟨n, hn, hs, hd⟩ := (h.and ((shift_eventually p).and
    (eventually_gt_atTop (Finsupp.degree d)))).exists
  have hm : shift n p ∈ Ideal.map (shift n) (m n ^ (n+1)) :=
    Ideal.mem_map_of_mem _ hn
  rw [hs, Ideal.map_pow] at hm
  have hm' : p ∈ idealOfVars ℕ ℚ ^ (n+1) :=
    Ideal.pow_right_mono (shift_mem n) _ hm
  rw [coeff_zero]
  exact (mem_pow_idealOfVars_iff' _ _).mp hm' d (by omega)

local instance j_closed (n : ℕ) : IsClosedImmersion (j n) :=
  IsClosedImmersion.spec_of_quotient_mk (R := .of R) (I n)

abbrev B := ∐ Z
abbrev incl : B ⟶ A := Sigma.desc j

lemma decomp (z : B) : ∃ n, ∃ x : Z n, Sigma.ι Z n x = z := by
  obtain ⟨⟨n, x⟩, hx⟩ := (sigmaMk Z).surjective z
  exact ⟨n, x, (sigmaMk_mk Z n x).symm.trans hx⟩

lemma incl_ι (n : ℕ) (x : Z n) : incl (Sigma.ι Z n x) = point n := by
  rw [← Scheme.Hom.comp_apply, show Sigma.ι Z n ≫ incl = j n from Sigma.ι_desc j n]
  exact j_point n x

lemma incl_mem (z : B) : ∃ n, incl z = point n := by
  obtain ⟨n, x, rfl⟩ := decomp z
  exact ⟨n, incl_ι n x⟩

lemma incl_embedding : Topology.IsEmbedding incl := by
  refine Topology.IsInducing.isEmbedding
    ⟨le_antisymm (continuous_iff_le_induced.mp incl.continuous) ?_⟩
  refine le_trans (eq_bot_of_singletons_open ?_).le bot_le
  intro z
  obtain ⟨n, x, rfl⟩ := decomp z
  refine isOpen_induced_iff.mpr ⟨(D n).1, (D n).isOpen, ?_⟩
  ext w
  constructor
  · obtain ⟨k, y, rfl⟩ := decomp w
    change incl (Sigma.ι Z k y) ∈ D n → Sigma.ι Z k y = Sigma.ι Z n x
    rw [incl_ι]
    intro hh
    obtain rfl := (mem_D k n).mp hh
    have hy : y = x := (j n).isEmbedding.injective ((j_point n y).trans (j_point n x).symm)
    rw [hy]
  · rintro rfl
    change incl (Sigma.ι Z n x) ∈ D n
    rw [incl_ι]
    exact (mem_D n n).mpr rfl

lemma incl_locallyClosed : IsLocallyClosed (Set.range incl) := by
  apply ((isLocallyClosed_tfae _).out 0 3).mpr
  rintro _ ⟨z, rfl⟩
  obtain ⟨n, hn⟩ := incl_mem z
  refine ⟨(D n).1, hn.symm ▸ (mem_D n n).mpr rfl, (D n).isOpen, ?_⟩
  have hc : IsClosed ({point n} : Set A) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (maximal n)
  have hs : (D n).1 ∩ Set.range incl ⊆ {point n} := by
    rintro _ ⟨hx, w, rfl⟩
    obtain ⟨k, hk⟩ := incl_mem w
    rw [hk] at hx
    exact hk.trans (congrArg point ((mem_D k n).mp hx).symm)
  refine (D n).isOpen.inter_closure.trans ((closure_minimal hs hc).trans ?_)
  exact Set.singleton_subset_iff.mpr ⟨z, hn⟩

lemma immersion : IsImmersion incl where
  toSurjectiveOnStalks := IsZariskiLocalAtSource.sigmaDesc (P := @SurjectiveOnStalks)
    (f := j) (fun n => (inferInstance : IsClosedImmersion (j n)).toSurjectiveOnStalks)
  isEmbedding := incl_embedding
  isLocallyClosed_range := incl_locallyClosed

lemma generic_not_mem : genericPoint A ∉ Set.range incl := by
  rintro ⟨z, hz⟩
  obtain ⟨n, hn⟩ := incl_mem z
  have hm : genericPoint A ∈ D (n+1) :=
    (genericPoint_specializes (α := A) (point (n+1))).mem_open (D (n+1)).isOpen
      ((mem_D _ _).mpr rfl)
  rw [← hz, hn] at hm
  exact Nat.succ_ne_self n ((mem_D n _).mp hm)

/-- 整仿射概形任意非空开集上的非零截面都有非零的全局倍数，无须假设开集拟紧。 -/
lemma global_multiple {T : Scheme.{0}} [IsAffine T] [AlgebraicGeometry.IsIntegral T]
    (V : T.Opens) [Nonempty V] (s : Γ(T, V)) (hs : s ≠ 0) :
    ∃ (y : Γ(T, ⊤)) (b : Γ(T, V)), y ≠ 0 ∧
      T.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op y = b * s := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨a, ha, hxa⟩ := (isAffineOpen_top T).exists_basicOpen_le x trivial
  have : Nonempty (T.basicOpen a) := ⟨⟨x.val, hxa⟩⟩
  have ha0 : a ≠ 0 := by
    intro he
    rw [(basicOpen_eq_bot_iff a).mpr he] at hxa
    exact hxa
  obtain ⟨n, y, hy⟩ := exists_eq_pow_mul_of_isAffineOpen T ⊤ (isAffineOpen_top T) a
    (T.presheaf.map (homOfLE ha).op s)
  let t := homOfLE (show V ≤ ⊤ from le_top)
  let u := homOfLE (show T.basicOpen a ≤ ⊤ from le_top)
  have hs' : T.presheaf.map (homOfLE ha).op s ≠ 0 := by
    rw [← map_zero (T.presheaf.map (homOfLE ha).op).hom]
    exact (map_injective_of_isIntegral T (homOfLE ha)).ne hs
  have ha' : T.presheaf.map u.op a ≠ 0 := by
    rw [← map_zero (T.presheaf.map u.op).hom]
    exact (map_injective_of_isIntegral T u).ne ha0
  change T.presheaf.map u.op y =
    (T.presheaf.map u.op a) ^ n * T.presheaf.map (homOfLE ha).op s at hy
  refine ⟨y, (T.presheaf.map t.op a) ^ n, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hy
    exact mul_ne_zero (pow_ne_zero n ha') hs' hy.symm
  · apply map_injective_of_isIntegral T (homOfLE ha)
    rw [map_mul, map_pow, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      ← Functor.map_comp]
    exact hy

lemma global_zero (s : Γ(A, ⊤)) (h : ∀ᶠ n in atTop, (j n).appTop s = 0) : s = 0 := by
  let e := Scheme.ΓSpecIso (.of R)
  have hs : e.hom s = 0 := by
    apply polynomial_zero
    filter_upwards [h] with n hn
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (Ideal.Quotient.mk (I n)))) s
    change (Scheme.ΓSpecIso (.of (Q n))).hom ((j n).appTop s) =
      Ideal.Quotient.mk (I n) (e.hom s) at hnat
    rw [← hnat, hn, map_zero]
  exact (ConcreteCategory.bijective_of_isIso e.hom).1 (hs.trans (map_zero e.hom.hom).symm)

lemma section_zero (W : A.Opens) [Nonempty W] (s : Γ(A, W))
    (h : ∀ᶠ n in atTop, ∃ e : ⊤ ≤ (j n) ⁻¹ᵁ W, (j n).appLE W ⊤ e s = 0) : s = 0 := by
  by_contra hs
  obtain ⟨y, b, hy, hyb⟩ := global_multiple W s hs
  apply hy
  apply global_zero
  filter_upwards [h] with n hn
  obtain ⟨e, he⟩ := hn
  have eq : A.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ≫
      (j n).appLE W ⊤ e = (j n).appTop := by
    rw [Scheme.Hom.map_appLE]
    exact (j n).appLE_eq_app (U := ⊤)
  rw [← eq, CommRingCat.comp_apply, hyb, map_mul, he, mul_zero]

lemma appLE_equal {T Y : Scheme.{0}} {a b : T ⟶ Y} (h : a = b) (U : Y.Opens)
    (e : ⊤ ≤ a ⁻¹ᵁ U) (e' : ⊤ ≤ b ⁻¹ᵁ U) :
    a.appLE U ⊤ e = b.appLE U ⊤ e' := by
  subst b
  rfl

/-- 取 f 在原点的像的仿射开邻域。若 f 和 g 在各无穷小邻域上相等，
则该仿射开集的两个原像的交包含所有充分靠后的分支，从而 f 和 g 在此交集上相等。 -/
lemma agree_open {Y : Scheme.{0}} (f g : A ⟶ Y) (h : incl ≫ f = incl ≫ g) :
    ∃ W : A.Opens, genericPoint A ∈ W ∧ W.ι ≫ f = W.ι ≫ g := by
  have hj (n : ℕ) : j n ≫ f = j n ≫ g := by
    rw [← show Sigma.ι Z n ≫ incl = j n from Sigma.ι_desc j n, Category.assoc, h,
      Category.assoc]
  obtain ⟨U, hU, ho, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f origin ∈ (⊤ : Y.Opens) from trivial)
  let W := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ U
  have hf : W ≤ f ⁻¹ᵁ U := inf_le_left
  have hg : W ≤ g ⁻¹ᵁ U := inf_le_right
  have hW : ∀ᶠ n in atTop, ⊤ ≤ (j n) ⁻¹ᵁ W := by
    filter_upwards [eventually_mem (f ⁻¹ᵁ U) ho] with n hn
    intro z _
    have hz : f (j n z) ∈ U := by rw [j_point]; exact hn
    refine ⟨hz, ?_⟩
    change g (j n z) ∈ U
    rw [← Scheme.Hom.comp_apply, ← hj]
    exact hz
  obtain ⟨n, hn⟩ := hW.exists
  obtain ⟨z⟩ := inhabitedZ n
  have hz : j n z ∈ W := hn (show z ∈ (⊤ : (Z n).Opens) from trivial)
  have : Nonempty W := ⟨⟨_, hz⟩⟩
  refine ⟨W, (genericPoint_specializes (j n z)).mem_open W.isOpen hz, ?_⟩
  have heq : f.appLE U W hf = g.appLE U W hg := by
    ext s
    apply sub_eq_zero.mp
    apply section_zero W
    filter_upwards [hW] with k hk
    refine ⟨hk, ?_⟩
    have he : f.appLE U W hf ≫ (j k).appLE W ⊤ hk =
        g.appLE U W hg ≫ (j k).appLE W ⊤ hk := by
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact appLE_equal (hj k) U _ _
    rw [map_sub]
    exact sub_eq_zero.mpr (ConcreteCategory.congr_hom he s)
  have : IsAffine U.toScheme := hU
  have hr : f.resLE U W hf = g.resLE U W hg := by
    apply ext_of_isAffine
    rw [Scheme.Hom.appTop, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top,
      Scheme.Hom.resLE_app_top, heq]
  rw [← f.resLE_comp_ι hf, ← g.resLE_comp_ι hg, hr]

end MO66279

open MO66279 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66279_c2.main) := by
  intro h
  obtain ⟨Y, f, g, w, ⟨hl⟩⟩ := h B A incl immersion
  obtain ⟨W, hx, he⟩ := agree_open f g w
  obtain ⟨l, hl'⟩ := Fork.IsLimit.lift' hl W.ι he
  change l ≫ incl = W.ι at hl'
  apply generic_not_mem
  refine ⟨l ⟨genericPoint A, hx⟩, ?_⟩
  exact congrArg (fun a : W.toScheme ⟶ A => a ⟨genericPoint A, hx⟩) hl'

import OMAStatements.S_mo_335567_c2

/-!
在每个权分解上取对角块。沿余特征共轭后，每个矩阵坐标都是参数的多项式，
零点取值恰好保留对角块。逐位应用多项式恒等原理，既证明取块保持群的方程，
也证明粗 Levi 的有理特征在进一步取块时不变。
-/
namespace OMA.S_mo_335567_c2

noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing

variable {n : ℕ} {R : Type} [CommRing R] {v w : Weight n}

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def cut (w : Weight n) (a : Mat n R) : Mat n R :=
  Matrix.of fun i j => if w i = w j then a i j else 0

lemma cut_one (w : Weight n) : cut w (1 : Mat n R) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [cut, Matrix.one_apply, h]

lemma cut_mul {a b : Mat n R} (ha : a.BlockTriangular w) (hb : b.BlockTriangular w) :
    cut w (a * b) = cut w a * cut w b := by
  ext i j
  simp only [cut, Matrix.of_apply, Matrix.mul_apply]
  split
  next h =>
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : w i = w k
    · simp [hk, ← h]
    rcases lt_or_gt_of_ne hk with h' | h'
    · simp [hb (show w j < w k by omega), hk]
    · simp [ha h', hk]
  next h =>
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : w i = w k
    · simp [show w k ≠ w j by omega]
    · simp [hk]

def diagPart (w : Weight n) (x : GLmat n R) (hx : x ∈ upper w) : GLmat n R where
  val := cut w x.val
  inv := cut w (x⁻¹).val
  val_inv := by rw [← cut_mul hx.1 hx.2, Units.mul_inv, cut_one]
  inv_val := by rw [← cut_mul hx.2 hx.1, Units.inv_mul, cut_one]

lemma cut_of_both {a : Mat n R} (h : a.BlockTriangular w)
    (h' : a.BlockTriangular (-w)) : cut w a = a := by
  ext i j
  simp only [cut, Matrix.of_apply]
  split
  · rfl
  next hne =>
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (h' (neg_lt_neg hlt)).symm
    · exact (h hlt).symm

lemma cut_upper (w : Weight n) (a : Mat n R) : (cut w a).BlockTriangular w := by
  intro i j h
  simp [cut, ne_of_gt h]

lemma cut_lower (w : Weight n) (a : Mat n R) : (cut w a).BlockTriangular (-w) := by
  intro i j h
  simp only [Pi.neg_apply, neg_lt_neg_iff] at h
  simp [cut, ne_of_lt h]

lemma upper_refine (h : Refines v w) : upper (R := R) v ≤ upper w :=
  fun _ hx => ⟨fun _ _ hij => hx.1 (h hij), fun _ _ hij => hx.2 (h hij)⟩

lemma levi_refine {G : Subgroup (GLmat n R)} (h : Refines v w) :
    levi G v ≤ levi G w := by
  have hn : Refines (-v) (-w) := by
    intro i j hij
    simp only [Pi.neg_apply, neg_lt_neg_iff] at *
    exact h hij
  exact fun _ hx => ⟨⟨hx.1.1, upper_refine h hx.1.2⟩, upper_refine hn hx.2⟩

lemma cut_twice (h : Refines v w) (a : Mat n R) : cut v (cut w a) = cut v a := by
  ext i j
  by_cases he : v i = v j
  · have hw : w i = w j := by
      rcases lt_trichotomy (w i) (w j) with h' | h' | h'
      · exact False.elim ((h h').ne he)
      · exact h'
      · exact False.elim ((h h').ne he.symm)
    simp [cut, hw]
  · simp [cut, he]

lemma torus_upper (w v : Weight n) (t : Rˣ) : torus v t ∈ upper w :=
  ⟨Matrix.blockTriangular_diagonal _, Matrix.blockTriangular_diagonal _⟩

lemma conj_entry (t : Rˣ) {a : Mat n R} (ha : a.BlockTriangular w) (i j : Fin n) :
    ((torus w t).val * a * ((torus w t)⁻¹).val) i j =
    a i j * t.val ^ (w j - w i).toNat := by
  change (Matrix.diagonal (fun k => (t ^ (-w k)).val) * a *
    Matrix.diagonal (fun k => (t ^ w k).val)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases lt_or_ge (w j) (w i) with h | h
  · simp [ha h]
  rw [mul_comm _ (a i j), mul_assoc, ← Units.val_mul, ← zpow_add,
    show -w i + w j = ((w j - w i).toNat : ℤ) by omega, zpow_natCast, Units.val_pow_eq_pow_val]

lemma conj_entries (t : Rˣ) (x : GLmat n R) (hx : x ∈ upper w) (s : Coord n) :
    entries (torus w t * x * (torus w t)⁻¹) s =
    entries x s * t.val ^ (w s.2.2 - w s.2.1).toNat := by
  rcases s with ⟨b,i,j⟩
  cases b
  · simp only [entries, Bool.false_eq_true, ↓reduceIte, mul_inv_rev, inv_inv,
      ← mul_assoc, Units.val_mul]
    exact conj_entry t hx.2 i j
  · exact conj_entry t hx.1 i j

lemma zero_entries (x : GLmat n R) (hx : x ∈ upper w) (s : Coord n) :
    entries (diagPart w x hx) s = entries x s * (0 : R) ^ (w s.2.2 - w s.2.1).toNat := by
  have aux : ∀ (a : Mat n R), a.BlockTriangular w → ∀ i j,
      cut w a i j = a i j * (0 : R) ^ (w j - w i).toNat := by
    intro a ha i j
    rcases lt_trichotomy (w i) (w j) with h | h | h
    · simp [cut, h.ne, zero_pow (show (w j - w i).toNat ≠ 0 by omega)]
    · simp [cut, h]
    · simp [cut, h.ne', ha h]
  rcases s with ⟨b,i,j⟩
  cases b
  · exact aux _ hx.2 i j
  · exact aux _ hx.1 i j

lemma polynomial_curve {ι : Type} (a : ι → R) (e : ι → ℕ) (f : MvPolynomial ι R) :
    ∃ p : Polynomial R, ∀ t : R,
      p.eval t = MvPolynomial.eval (fun i => a i * t ^ e i) f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, fun t => by simp⟩
  | add f g hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p + q, fun t => by simp [hp, hq]⟩
  | mul_X f i hf =>
    obtain ⟨p,hp⟩ := hf
    exact ⟨p * (Polynomial.C (a i) * Polynomial.X ^ e i), fun t => by simp [hp]⟩

variable {F : Type} [Field F] [NumberField F]

def arch (v : InfinitePlace F) : 𝔸[F] →+* v.Completion where
  toFun x := x.1 v
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def nonarch (v : HeightOneSpectrum (𝓞 F)) : 𝔸[F] →+* v.adicCompletion F where
  toFun x := x.2 v
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma specialize (p : Polynomial 𝔸[F]) (a : 𝔸[F]) (h : ∀ t : (𝔸[F])ˣ, p.eval t.val = a) :
    p.eval 0 = a := by
  have aux : ∀ {L : Type} [Field L] (π : 𝔸[F] →+* L), π (p.eval 0) = π a := by
    intro L _ π
    let φ := π.comp (algebraMap F 𝔸[F])
    have eq : p.map π = Polynomial.C (π a) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply ((Set.infinite_range_of_injective φ.injective).sdiff (Set.finite_singleton 0)).mono
      rintro _ ⟨⟨t,rfl⟩, ht⟩
      have ht' : t ≠ 0 := fun he => ht (by simp [he])
      change (p.map π).eval (π (algebraMap F 𝔸[F] t)) = _
      rw [Polynomial.eval_map_apply, Polynomial.eval_C]
      exact congrArg π (h (Units.map (algebraMap F 𝔸[F]).toMonoidHom (Units.mk0 t ht')))
    rw [← Polynomial.eval_map_apply, eq, Polynomial.eval_C]
  apply Prod.ext
  · funext v
    exact aux (arch v)
  · exact FiniteAdeleRing.ext F fun v => aux (nonarch v)

lemma invariant (x : GLmat n 𝔸[F]) (hx : x ∈ upper w)
    (f : MvPolynomial (Coord n) F)
    (h : ∀ t : (𝔸[F])ˣ, regular f (torus w t * x * (torus w t)⁻¹) = regular f x) :
    regular f (diagPart w x hx) = regular f x := by
  obtain ⟨p, hp⟩ := polynomial_curve (entries x)
    (fun s => (w s.2.2 - w s.2.1).toNat) (MvPolynomial.map (algebraMap F 𝔸[F]) f)
  unfold regular at *
  rw [funext (zero_entries x hx), ← hp]
  apply specialize
  intro t
  rw [hp, ← funext (conj_entries t x hx)]
  exact h t

/- 有限位的对数只有有限多项非零。 -/
lemma finite_logs (u : (𝔸[F])ˣ) :
    Function.HasFiniteSupport (fun v : HeightOneSpectrum (𝓞 F) => Real.log ‖u.val.2 v‖) := by
  have hu : IsUnit u.val.2 :=
    u.isUnit.map (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
  have he := (FiniteAdeleRing.isUnit_iff.mp hu).2
  suffices ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, Real.log ‖u.val.2 v‖ = 0 from
    Filter.eventually_cofinite.mp this
  filter_upwards [he] with v hv
  rw [FinitePlace.norm_def, hv]
  simp

lemma local_log_mul {L : Type} [NormedField L] (π : 𝔸[F] →+* L) (u z : (𝔸[F])ˣ) :
    Real.log ‖π (u * z).val‖ = Real.log ‖π u.val‖ + Real.log ‖π z.val‖ := by
  rw [Units.val_mul, map_mul, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (u.isUnit.map π).ne_zero)
    (norm_ne_zero_iff.mpr (z.isUnit.map π).ne_zero)]

lemma log_mul (u z : (𝔸[F])ˣ) : logModule (u * z) = logModule u + logModule z := by
  have hi (v : InfinitePlace F) :
      Real.log ‖(u * z).val.1 v‖ = Real.log ‖u.val.1 v‖ + Real.log ‖z.val.1 v‖ :=
    local_log_mul (arch v) u z
  have hf (v : HeightOneSpectrum (𝓞 F)) :
      Real.log ‖(u * z).val.2 v‖ = Real.log ‖u.val.2 v‖ + Real.log ‖z.val.2 v‖ :=
    local_log_mul (nonarch v) u z
  unfold logModule
  simp only [hi, hf, mul_add, Finset.sum_add_distrib, finsum_add_distrib (finite_logs u) (finite_logs z)]
  abel

lemma log_one : logModule (1 : (𝔸[F])ˣ) = 0 := by
  have h := log_mul (1 : (𝔸[F])ˣ) 1
  rw [one_mul] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

variable {G : LinearGroup F n}

def evalHeight (m : levi (pts G) w) : Space G w where
  toFun c := logModule (adelic c m)
  map_zero' := log_one
  map_add' a b := log_mul (adelic a m) (adelic b m)

omit [NumberField F] in
lemma incl_of_refines (G : LinearGroup F n) (h : Refines v w) : LeviInclusion G v w :=
  fun _ => levi_refine h

/- 从群的定义方程推出取对角块在群中有值。 -/
lemma diag_mem (hw : Cocharacter G w) (p : parabolic (pts G) w) :
    diagPart w p.val p.property.2 ∈ levi (pts G) w := by
  refine ⟨⟨?_, cut_upper w _ , cut_upper w _⟩, cut_lower w _, cut_lower w _⟩
  apply (G.mem _ _).mpr
  intro f hf
  have hz := (G.mem _ _).mp p.property.1 f hf
  refine (invariant p.val p.property.2 f ?_).trans hz
  intro t
  rw [hz]
  exact (G.mem _ _).mp ((pts G).mul_mem ((pts G).mul_mem (hw (CommAlgCat.of F 𝔸[F]) t) p.property.1)
    ((pts G).inv_mem (hw (CommAlgCat.of F 𝔸[F]) t))) f hf

def retract (hw : Cocharacter G w) : parabolic (pts G) w →* levi (pts G) w where
  toFun p := ⟨diagPart w p.val p.property.2, diag_mem hw p⟩
  map_one' := Subtype.ext (Units.ext (cut_one w))
  map_mul' x y := Subtype.ext (Units.ext (cut_mul x.property.2.1 y.property.2.1))

lemma nmk (hw : Cocharacter G w) (p : parabolic (pts G) w) :
    ∃ u, radical (pts G) w u ∧ p.val = u * (retract hw p).val := by
  let m := retract hw p
  let q : parabolic (pts G) w := ⟨m.val, m.property.1⟩
  have hq : retract hw q = m := by
    exact Subtype.ext (Units.ext (cut_of_both m.property.1.2.1 m.property.2.1))
  have hu : retract hw (p * q⁻¹) = 1 := by
    rw [map_mul, map_inv, hq]
    exact mul_inv_cancel m
  refine ⟨(p * q⁻¹).val, ⟨(p * q⁻¹).property, ?_⟩, ?_⟩
  · intro i j hij
    have e := congrArg (fun a : levi (pts G) w => a.val.val i j) hu
    change cut w (p * q⁻¹).val.val i j = (1 : Mat n 𝔸[F]) i j at e
    simpa [cut, hij] using e
  · exact (inv_mul_cancel_right p.val m.val).symm

lemma retract_nmk (hw : Cocharacter G w) (p : parabolic (pts G) w)
    {u : GLmat n 𝔸[F]} (hu : radical (pts G) w u)
    (m : levi (pts G) w) (hp : p.val = u * m.val) : retract hw p = m := by
  let a : parabolic (pts G) w := ⟨u, hu.1⟩
  let b : parabolic (pts G) w := ⟨m.val, m.property.1⟩
  have ha : retract hw a = 1 := by
    apply Subtype.ext
    apply Units.ext
    change cut w u.val = 1
    rw [← cut_one (R := 𝔸[F]) w]
    ext i j
    by_cases h : w i = w j
    · simp [cut, h, hu.2 i j h]
    · simp [cut, h]
  have hb : retract hw b = m :=
    Subtype.ext (Units.ext (cut_of_both m.property.1.2.1 m.property.2.1))
  rw [show p = a * b from Subtype.ext hp, map_mul, ha, hb, one_mul]

lemma compare (hv : Cocharacter G v) (hw : Cocharacter G w) (h : Refines v w)
    (p : parabolic (pts G) v) (q : parabolic (pts G) w) (hpq : p.val = q.val)
    (c : X G w) :
    adelic (restriction (incl_of_refines G h) c) (retract hv p) = adelic c (retract hw q) := by
  let m := retract hw q
  have hm : m.val ∈ upper v := by
    have hx : q.val ∈ upper v := hpq ▸ p.property.2
    refine ⟨?_, ?_⟩
    · intro i j hij
      change cut w q.val.val i j = 0
      simp [cut, hx.1 hij]
    · intro i j hij
      change cut w (q.val⁻¹).val i j = 0
      simp only [cut, Matrix.of_apply, hx.2 hij, ite_self]
  have hd : diagPart v m.val hm = (retract hv p).val := by
    apply Units.ext
    change cut v (cut w q.val.val) = cut v p.val.val
    rw [cut_twice h, hpq]
  obtain ⟨f,_,hf⟩ := c.toMul.property
  specialize hf (CommAlgCat.of F 𝔸[F])
  apply Units.ext
  change (adelic c (Subgroup.inclusion (levi_refine h) (retract hv p))).val =
    (adelic c m).val
  rw [(hf _).1, (hf m).1]
  change regular f (retract hv p).val = regular f m.val
  rw [← hd]
  apply invariant
  intro t
  let d : levi (pts G) w := ⟨torus v t, ⟨⟨hv (CommAlgCat.of F 𝔸[F]) t, torus_upper _ _ _⟩, torus_upper _ _ _⟩⟩
  change regular f (d * m * d⁻¹).val = regular f m.val
  rw [← (hf _).1, ← (hf _).1, map_mul, map_mul, map_inv, mul_comm _ (adelic c m),
    mul_inv_cancel_right]

/- 在整个矩阵群上延拓取块后的正则函数，用紧性同时控制正幂和负幂。 -/
def cutEntries (w : Weight n) (x : GLmat n R) (s : Coord n) : R :=
  if w s.2.1 = w s.2.2 then entries x s else 0

lemma continuous_cut [TopologicalSpace R] [IsTopologicalRing R] (w : Weight n) :
    Continuous (cutEntries (R := R) w) := by
  apply continuous_pi
  rintro ⟨b,i,j⟩
  by_cases he : w i = w j
  · cases b
    · simpa only [cutEntries, he, entries, Bool.false_eq_true, ↓reduceIte] using
        (Units.continuous_coe_inv (M := Mat n R)).matrix_elem i j
    · simpa only [cutEntries, he, entries, ↓reduceIte] using
        (Units.continuous_val (M := Mat n R)).matrix_elem i j
  · simp only [cutEntries, he, ↓reduceIte]
    exact continuous_const

lemma cut_entries_eq (x : GLmat n R) (hx : x ∈ upper w) :
    entries (diagPart w x hx) = cutEntries w x := by
  funext s
  rcases s with ⟨b,i,j⟩
  cases b <;> rfl

variable {K : Subgroup (GLmat n 𝔸[F])}

lemma local_unit (hw : Cocharacter G w) (hK : IsCompact (K : Set (GLmat n 𝔸[F])))
    (c : X G w) (p : parabolic (pts G) w) (hk : p.val ∈ K)
    {L : Type} [NormedField L] (π : 𝔸[F] →+* L) (hπ : Continuous π) :
    ‖π (adelic c (retract hw p)).val‖ = 1 := by
  obtain ⟨f, _, hf⟩ := c.toMul.property
  specialize hf (CommAlgCat.of F 𝔸[F])
  let P := MvPolynomial.map (algebraMap F 𝔸[F]) f
  let b : GLmat n 𝔸[F] → ℝ := fun x => ‖π (MvPolynomial.eval (cutEntries w x) P)‖
  have hb : Continuous b :=
    (hπ.comp ((MvPolynomial.continuous_eval P).comp (continuous_cut w))).norm
  obtain ⟨B, hB⟩ := hK.bddAbove_image hb.continuousOn
  have bound (q : parabolic (pts G) w) (hq : q.val ∈ K) :
      ‖π (adelic c (retract hw q)).val‖ ≤ 1 := by
    by_contra! h
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt B h
    have hle : b (q ^ r).val ≤ B := hB ⟨_, K.pow_mem hq r, rfl⟩
    apply hr.not_ge
    rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, (hf _).1]
    change ‖π (MvPolynomial.eval (entries (diagPart w (q ^ r).val (q ^ r).property.2)) P)‖ ≤ B
    rw [cut_entries_eq]
    exact hle
  apply le_antisymm (bound p hk)
  have hb' := bound p⁻¹ (K.inv_mem hk)
  let u := adelic c (retract hw p)
  rw [map_inv, map_inv] at hb'
  calc
    1 = ‖π u.val‖ * ‖π (u⁻¹).val‖ := by
      rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    _ ≤ ‖π u.val‖ := mul_le_of_le_one_right (norm_nonneg _) hb'

lemma continuous_arch (v : InfinitePlace F) : Continuous (arch v) := by
  exact (continuous_apply v (A := fun w : InfinitePlace F => w.Completion)).comp
    (continuous_fst (X := InfiniteAdeleRing F) (Y := FiniteAdeleRing (𝓞 F) F))

lemma continuous_nonarch (v : HeightOneSpectrum (𝓞 F)) : Continuous (nonarch v) := by
  have hc : Continuous (fun x : FiniteAdeleRing (𝓞 F) F => x v) :=
    RestrictedProduct.continuous_eval (R := fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
      (A := fun w => (w.adicCompletionIntegers F : Set (w.adicCompletion F)))
      (𝓕 := Filter.cofinite) v
  exact hc.comp (continuous_snd (X := InfiniteAdeleRing F) (Y := FiniteAdeleRing (𝓞 F) F))

lemma compact_zero (hw : Cocharacter G w) (hK : IsCompact (K : Set (GLmat n 𝔸[F])))
    (c : X G w) (p : parabolic (pts G) w) (hk : p.val ∈ K) :
    logModule (adelic c (retract hw p)) = 0 := by
  have hi (v : InfinitePlace F) : ‖(adelic c (retract hw p)).val.1 v‖ = 1 :=
    local_unit hw hK c p hk (arch v) (continuous_arch v)
  have hf (v : HeightOneSpectrum (𝓞 F)) : ‖(adelic c (retract hw p)).val.2 v‖ = 1 :=
    local_unit hw hK c p hk (nonarch v) (continuous_nonarch v)
  simp [logModule, hi, hf]

lemma independent (hw : Cocharacter G w) (hK : IsCompact (K : Set (GLmat n 𝔸[F])))
    (p q : parabolic (pts G) w) (k l : K) (e : p.val * k.val = q.val * l.val)
    (c : X G w) :
    logModule (adelic c (retract hw p)) = logModule (adelic c (retract hw q)) := by
  have hd : (q⁻¹ * p).val ∈ K := by
    have he : q.val⁻¹ * p.val = l.val * k.val⁻¹ := by
      rw [← eq_mul_inv_iff_mul_eq] at e
      rw [e, ← mul_assoc, inv_mul_cancel_left]
    change q.val⁻¹ * p.val ∈ K
    rw [he]
    exact K.mul_mem l.property (K.inv_mem k.property)
  have hz := compact_zero hw hK c (q⁻¹ * p) hd
  calc
    _ = logModule (adelic c (retract hw (q * (q⁻¹ * p)))) := by rw [mul_inv_cancel_left]
    _ = _ := by rw [map_mul, map_mul, log_mul, hz, add_zero]

/- 由最细旗标的覆盖得到其他旗标上的分解，再构造高度并证明其唯一性。 -/
lemma covers_of_refines (h : Refines v w) (hc : Covers (pts G) K v) :
    Covers (pts G) K w := by
  intro x
  obtain ⟨p,k,he⟩ := hc x
  exact ⟨⟨p.val,p.property.1,upper_refine h p.property.2⟩,k,he⟩

lemma decomposition (hw : Cocharacter G w) (hc : Covers (pts G) K w) :
    Iwasawa (pts G) K w := by
  intro x
  obtain ⟨p,k,e⟩ := hc x
  obtain ⟨u,hu,hp⟩ := nmk hw p
  exact ⟨u,hu,retract hw p,k,by rw [e, hp]⟩

lemma height_unique (hw : Cocharacter G w) (hK : IsCompact (K : Set (GLmat n 𝔸[F])))
    (hc : Covers (pts G) K w) :
    ∃! H : pts G → Space G w, IsHeight K w H := by
  have hi := decomposition hw hc
  choose p k he using hc
  let H : pts G → Space G w := fun x => evalHeight (retract hw (p x))
  have hH : IsHeight K w H := by
    intro x u hu m l e c
    let q : parabolic (pts G) w :=
      ⟨u * m.val, (parabolic (pts G) w).mul_mem hu.1 m.property.1⟩
    have eq := independent hw hK (p x) q (k x) l ((he x).symm.trans e) c
    rw [retract_nmk hw q hu m rfl] at eq
    exact eq
  refine ⟨H,hH,?_⟩
  intro J hJ
  funext x
  obtain ⟨u,hu,m,l,e⟩ := hi x
  apply AddMonoidHom.ext
  intro c
  exact (hJ x u hu m l e c).trans (hH x u hu m l e c).symm

lemma projected (hv : Cocharacter G v) (hw : Cocharacter G w) (h : Refines v w)
    (hc : Covers (pts G) K v)
    (H₁ : pts G → Space G v) (H : pts G → Space G w)
    (h₁ : IsHeight K v H₁) (h₂ : IsHeight K w H) (x : pts G) :
    projection (incl_of_refines G h) (H₁ x) = H x := by
  obtain ⟨p,k,he⟩ := hc x
  let q : parabolic (pts G) w := ⟨p.val,p.property.1,upper_refine h p.property.2⟩
  obtain ⟨u,hu,hp⟩ := nmk hv p
  obtain ⟨a,ha,hq⟩ := nmk hw q
  have e₁ : x.val = u * (retract hv p).val * k.val := by rw [he, hp]
  have e₂ : x.val = a * (retract hw q).val * k.val := by rw [← hq]; exact he
  apply AddMonoidHom.ext
  intro c
  change H₁ x (restriction (incl_of_refines G h) c) = H x c
  rw [h₁ x u hu _ k e₁, h₂ x a ha _ k e₂, compare hv hw h p q rfl c]

end
end OMA.S_mo_335567_c2

open OMA.S_mo_335567_c2

theorem OMA.solution : type_of% @OMA.S_mo_335567_c2.main := by
  intro F _ _ n G _ w₀ w₁ w _ hv hw h₀ h K _ hK hc
  have h₁ := covers_of_refines (G := G) h₀ hc
  have h₂ := covers_of_refines (G := G) h h₁
  exact ⟨fun _ _ hp => ⟨hp.1, upper_refine h hp.2⟩,
    decomposition hv h₁, decomposition hw h₂, height_unique hv hK h₁,
    height_unique hw hK h₂, incl_of_refines G h, projected hv hw h h₁⟩

import OMAStatements.S_mo_512692_c2
open OMA.S_mo_512692_c2
open Polynomial

namespace Census
noncomputable section

variable {K A L : Type} [Field K] [CommRing A] [Algebra K A]

private lemma doubleRoot [IsAlgClosed K] (h f : K) (he : h^2 + 4*f = 0) :
    ∃ y : K, y^2 + h*y = f ∧ 2*y + h = 0 := by
  by_cases h2 : (2 : K) = 0
  · have h4 : (4 : K) = 0 := by linear_combination 2 * h2
    rw [h4, zero_mul, add_zero] at he
    have hz : h = 0 := sq_eq_zero_iff.mp he
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq f (show 0 < 2 by decide)
    exact ⟨y, by simp [hy, hz], by simp [h2, hz]⟩
  · refine ⟨-h / 2, ?_, ?_⟩
    · field_simp
      linear_combination -he
    · field_simp
      ring

private lemma elimination [IsAlgClosed K] (h f dh df : K) :
    (h^2 + 4*f ≠ 0 ∨ df^2 + h*dh*df - f*dh^2 ≠ 0) ↔
    ∀ y : K, y^2 + h*y = f → 2*y + h ≠ 0 ∨ dh*y ≠ df := by
  constructor
  · intro ht y hy
    by_contra! bad
    rcases bad with ⟨e, e'⟩
    rcases ht with ht | ht
    · apply ht
      linear_combination (2*y+h)*e - 4*hy
    · apply ht
      rw [← e', ← hy]
      ring
  · intro ht
    by_contra! bad
    obtain ⟨y, hy, hz⟩ := doubleRoot h f bad.1
    apply (ht y hy).resolve_left (not_not.mpr hz)
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination bad.2 - dh*df*hz - dh^2*hy + dh^2*y*hz

private lemma chart (h f : K[X]) : chartTest h f ↔ regularChart h f := by
  unfold chartTest regularChart
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)]
  refine forall_congr' fun x => ?_
  simp only [map_add, map_pow, map_ofNat, map_mul, map_sub]
  exact elimination _ _ _ _

private lemma test (M : Model K) : passes M ↔ Smooth M :=
  and_congr (chart _ _) (chart _ _)

private lemma specialize {M N : Model K} {a b c d u : K} {r : OMA.S_mo_512692_c2.Cubic K}
    (e : identities M N a b c d u r (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)
      (MvPolynomial.X 1)) (x z : A) : identities M N a b c d u r x z := by
  let g := MvPolynomial.aeval ![x,z] (R := K)
  have e₁ := congrArg g e.1
  have e₂ := congrArg g e.2
  simp [g, H, F, MvPolynomial.aeval_X] at e₁ e₂
  exact ⟨e₁, e₂⟩

private def pull (a b c d : K) (r : OMA.S_mo_512692_c2.Cubic K) : OMA.S_mo_512692_c2.Cubic K :=
  ![r 0*d^3 + r 1*b*d^2 + r 2*b^2*d + r 3*b^3,
    3*r 0*c*d^2 + r 1*(a*d^2 + 2*b*c*d) + r 2*(2*a*b*d + b^2*c) + 3*r 3*a*b^2,
    3*r 0*c^2*d + r 1*(2*a*c*d + b*c^2) + r 2*(a^2*d + 2*a*b*c) + 3*r 3*a^2*b,
    r 0*c^3 + r 1*a*c^2 + r 2*a^2*c + r 3*a^3]

private lemma hPull (a b c d : K) (r : OMA.S_mo_512692_c2.Cubic K) (x z : A) :
    H (pull a b c d r) x z =
      H r (algebraMap K A a*x + algebraMap K A b*z)
        (algebraMap K A c*x + algebraMap K A d*z) := by
  simp [H, pull, map_ofNat]
  ring

private lemma hScale (u : K) (r : OMA.S_mo_512692_c2.Cubic K) (x z : A) :
    H (u • r) x z = algebraMap K A u * H r x z := by
  simp [H]
  ring

private lemma hAdd (r s : OMA.S_mo_512692_c2.Cubic K) (x z : A) :
    H (r + s) x z = H r x z + H s x z := by
  simp [H]
  ring

private lemma reflIso (M : Model K) : Isomorphic M M := by
  refine ⟨1,0,0,1,1, by simp, one_ne_zero, 0, ?_⟩
  simp [identities, H]

private lemma composeAt {M N P : Model K} {a b c d u e f g j v : K}
    {r s : OMA.S_mo_512692_c2.Cubic K} (x z : A)
    (h₁ : identities M N a b c d u r x z)
    (h₂ : identities N P e f g j v s (algebraMap K A a*x + algebraMap K A b*z)
      (algebraMap K A c*x + algebraMap K A d*z)) :
    identities M P (e*a+f*c) (e*b+f*d) (g*a+j*c) (g*b+j*d) (v*u)
      (v • r + pull a b c d s) x z := by
  let i := algebraMap K A
  have aux (m n : K) : i (m*a+n*c)*x + i (m*b+n*d)*z =
      i m*(i a*x+i b*z)+i n*(i c*x+i d*z) := by
    simp only [map_add, map_mul]
    ring
  dsimp only [identities] at h₁ h₂ ⊢
  rw [aux, aux, hAdd, hScale, hPull, map_mul]
  constructor
  · linear_combination h₂.1 + i v * h₁.1
  · linear_combination h₂.2 + (i v)^2 * h₁.2 - i v * H r x z * h₂.1

private lemma transIso {M N P : Model K} (h : Isomorphic M N) (k : Isomorphic N P) :
    Isomorphic M P := by
  obtain ⟨a,b,c,d,u,hd,hu,r,hr⟩ := h
  obtain ⟨e,f,g,j,v,hj,hv,s,hs⟩ := k
  refine ⟨e*a+f*c, e*b+f*d, g*a+j*c, g*b+j*d, v*u, ?_, mul_ne_zero hv hu,
    v • r + pull a b c d s, composeAt _ _ hr (specialize hs _ _)⟩
  convert mul_ne_zero hj hd using 1
  ring

private lemma undo {h f k g r u v : A} (hu : v*u = 1)
    (e : k + 2*r = u*h) (w : g = u^2*f + r^2 + k*r) :
    h + 2*(-v*r) = v*k ∧ f = v^2*g + (-v*r)^2 + h*(-v*r) := by
  have hk : k = u*h - 2*r := by linear_combination e
  rw [w,hk]
  constructor
  · linear_combination -h * hu
  · linear_combination -(v*u*f + f + v*h*r) * hu

private lemma inverseAt {M N : Model K} {a b c d u e f g j : K}
    {r : OMA.S_mo_512692_c2.Cubic K} (x z : A) (hu : u ≠ 0)
    (ha : a*e+b*g = 1) (hb : a*f+b*j = 0)
    (hc : c*e+d*g = 0) (hd : c*f+d*j = 1)
    (h : identities M N a b c d u r (algebraMap K A e*x + algebraMap K A f*z)
      (algebraMap K A g*x + algebraMap K A j*z)) :
    identities N M e f g j u⁻¹ ((-u⁻¹) • pull e f g j r) x z := by
  let i := algebraMap K A
  have aux (m n : K) : i m*(i e*x+i f*z)+i n*(i g*x+i j*z) =
      i (m*e+n*g)*x + i (m*f+n*j)*z := by
    simp only [map_add, map_mul]
    ring
  dsimp only [identities] at h ⊢
  rw [aux, aux, ha, hb, hc, hd, map_zero, map_one] at h
  simp only [zero_mul, one_mul, add_zero, zero_add] at h
  rw [hScale, map_neg, hPull]
  exact undo (by rw [← map_mul, inv_mul_cancel₀ hu, map_one]) h.1 h.2

private lemma symmIso {M N : Model K} (h : Isomorphic M N) : Isomorphic N M := by
  obtain ⟨a,b,c,d,u,hd,hu,r,hr⟩ := h
  let D := a*d-b*c
  have hD : D ≠ 0 := hd
  refine ⟨d/D, -b/D, -c/D, a/D, u⁻¹, ?_, inv_ne_zero hu,
    (-u⁻¹) • pull (d/D) (-b/D) (-c/D) (a/D) r,
    inverseAt _ _ hu ?_ ?_ ?_ ?_ (specialize hr _ _)⟩
  · have e : d/D*(a/D)-(-b/D)*(-c/D) = D/D^2 := by
      field_simp
      dsimp [D]
      ring
    rw [e]
    exact div_ne_zero hD (pow_ne_zero _ hD)
  all_goals
    field_simp
    try dsimp [D]
    ring

private def normal (M : Model K) : Model K :=
  let h := M.1
  let f := M.2
  (0, ![4*f 0 + h 0^2,
    4*f 1 + 2*h 0*h 1,
    4*f 2 + 2*h 0*h 2 + h 1^2,
    4*f 3 + 2*h 0*h 3 + 2*h 1*h 2,
    4*f 4 + 2*h 1*h 3 + h 2^2,
    4*f 5 + 2*h 2*h 3,
    4*f 6 + h 3^2])

private lemma normalH (M : Model K) (x z : A) : H (normal M).1 x z = 0 := by
  simp [normal, H]

private lemma normalF (M : Model K) (x z : A) :
    F (normal M).2 x z = (H M.1 x z)^2 + 4*F M.2 x z := by
  simp [normal, F, H, map_ofNat]
  ring

private lemma normalIso (M : Model K) (h2 : (2 : K) ≠ 0) : Isomorphic M (normal M) := by
  refine ⟨1,0,0,1,2, by simp, h2, M.1, ?_⟩
  simp [identities, normalH, normalF, map_ofNat]
  ring

private lemma twoMap {B : Type} [Field B] [Algebra K B] (h : (2 : K) ≠ 0) :
    (2 : B) ≠ 0 := by
  simpa only [map_ofNat, map_zero] using ((algebraMap K B).injective.ne h : algebraMap K B 2 ≠ algebraMap K B 0)

private lemma normalChart (h f : K[X]) (h2 : (2 : K) ≠ 0) (hs : regularChart h f) :
    regularChart 0 (h^2 + 4*f) := by
  intro x y hy
  have ht : (2 : AlgebraicClosure K) ≠ 0 := twoMap h2
  by_contra! bad
  have hz : y = 0 := by
    simpa [ht] using bad.1
  have h1 := bad.2
  simp only [hz, map_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
    map_add, map_pow, map_mul, map_ofNat] at hy
  simp [derivative_pow, derivative_mul, map_ofNat] at h1
  apply (hs x (-(aeval x h)/2) ?_).resolve_left ?_
  · field_simp
    apply mul_left_cancel₀ ht
    linear_combination h1
  · field_simp
    linear_combination hy
  · apply not_not.mpr
    field_simp
    ring

private lemma normalSmooth (M : Model K) (h2 : (2 : K) ≠ 0) (hs : Smooth M) :
    Smooth (normal M) := by
  unfold Smooth
  simp only [normalH, normalF]
  exact ⟨normalChart _ _ h2 hs.1, normalChart _ _ h2 hs.2⟩

variable [Field L] [Fintype L] [Algebra K L]

open Classical in
private lemma fibre (h f : L) (h2 : (2 : L) ≠ 0) :
    (Finset.univ.filter fun y : L => y^2 + h*y = f).card =
    (Finset.univ.filter fun y : L => y^2 + (0 : L)*y = h^2 + 4*f).card := by
  classical
  refine Finset.card_bij (fun y _ => 2*y+h) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    linear_combination 4*hy
  · intro y _ z _ e
    exact mul_left_cancel₀ h2 (add_right_cancel e)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_mul, add_zero] at hy ⊢
    refine ⟨(y-h)/2, ?_, ?_⟩
    · field_simp
      linear_combination hy
    · field_simp
      ring

private lemma normalPoints (L : Type) [Field L] [Fintype L] [Algebra K L]
    (M : Model K) (h2 : (2 : K) ≠ 0) :
    points L (normal M) = points L M := by
  classical
  let n (h f : L) := (Finset.univ.filter fun y : L => y^2 + h*y = f).card
  have aux (x z : L) : n (H (normal M).1 x z) (F (normal M).2 x z) =
      n (H M.1 x z) (F M.2 x z) := by
    rw [normalH, normalF]
    exact (fibre _ _ (twoMap h2)).symm
  unfold points
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => aux x 1) (aux 1 0)

private lemma constantDerivative (f : K[X]) (h2 : (2 : K) = 0)
    (h : regularChart 0 f) : IsUnit (derivative f) := by
  have h4 : (4 : K[X]) = 0 := by
    have h4' : (4 : K) = 0 := by linear_combination 2*h2
    simpa only [map_ofNat, map_zero] using congrArg (C : K →+* K[X]) h4'
  have ht := (chart 0 f).mpr h
  simpa [chartTest, h4, isCoprime_zero_left, isUnit_pow_iff] using ht

private lemma noPure (M : Model K) (h2 : (2 : K) = 0) (hs : Smooth M) :
    M.1 ≠ 0 := by
  intro e
  have hh (x z : K[X]) : H M.1 x z = 0 := by simp [e,H]
  simp only [Smooth, hh] at hs
  have hu := constantDerivative _ h2 hs.1
  have hv := constantDerivative _ h2 hs.2
  have t := congrArg (fun p : K[X] => p.coeff 4)
    (eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu))
  have h4 : (4 : K) = 0 := by linear_combination 2*h2
  rw [coeff_derivative, coeff_C] at t
  norm_num [F, Polynomial.algebraMap_eq, coeff_mul_X, coeff_C, h4] at t
  have c := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hv)
  rw [c, coeff_derivative] at hv
  simp [F, Polynomial.algebraMap_eq] at hv
  have e5 : (5 : K) = 0 := t.resolve_left hv
  exact one_ne_zero (show (1 : K) = 0 by linear_combination e5 - 2*h2)

variable {p : ℕ} [Fact p.Prime]

private lemma keyInj : Function.Injective (key (p := p)) := by
  intro M N h
  have t := congrArg ofLex h
  have h₁ : (fun j => (M.1 j).val) = (fun j => (N.1 j).val) :=
    List.ofFn_injective (congrArg Prod.fst t)
  have h₂ : (fun j => (M.2 j).val) = (fun j => (N.2 j).val) :=
    List.ofFn_injective (congrArg Prod.snd t)
  exact Prod.ext (funext fun j => ZMod.val_injective p (congrFun h₁ j))
    (funext fun j => ZMod.val_injective p (congrFun h₂ j))

private lemma memOrbit {s : Finset (Model K)} {M N : Model K} :
    N ∈ orbitIn s M ↔ N ∈ s ∧ Isomorphic M N := by
  classical
  exact Finset.mem_filter

private lemma memCat {s : Finset (Model (ZMod p))} {M : Model (ZMod p)} :
    M ∈ catalogue s ↔ M ∈ s ∧ ∀ N ∈ s, Isomorphic M N → key M ≤ key N := by
  classical
  exact Finset.mem_filter

private lemma sameCat {s : Finset (Model (ZMod p))} {M N : Model (ZMod p)}
    (hm : M ∈ catalogue s) (hn : N ∈ catalogue s) (e : Isomorphic M N) : M = N := by
  obtain ⟨hu,hv⟩ := memCat.mp hm
  obtain ⟨hw,hx⟩ := memCat.mp hn
  exact keyInj (le_antisymm (hv _ hw e) (hx _ hu (symmIso e)))

private lemma selectRep {s : Finset (Model (ZMod p))} (M : Model (ZMod p))
    (h : (orbitIn s M).Nonempty) : ∃! N, N ∈ catalogue s ∧ Isomorphic M N := by
  obtain ⟨N,hn,hm⟩ := Finset.exists_min_image _ key h
  obtain ⟨hs,he⟩ := memOrbit.mp hn
  have hc : N ∈ catalogue s := memCat.mpr ⟨hs, fun P hp ep =>
    hm _ (memOrbit.mpr ⟨hp, transIso he ep⟩)⟩
  exact ⟨N, ⟨hc,he⟩, fun P hp => sameCat hp.1 hc (transIso (symmIso hp.2) he)⟩

variable [Algebra (ZMod p) L] {a b : ℤ}

private lemma candidatesSpec {M : Model (ZMod p)} :
    M ∈ candidates p L a b ↔ M ∈ equations p ∧ Smooth M ∧ Weil L a b M := by
  simp only [candidates, Finset.mem_filter, test]

private lemma cover {M : Model (ZMod p)} (hs : Smooth M) (hw : Weil L a b M) :
    (orbitIn (candidates p L a b) M).Nonempty := by
  by_cases hp : p = 2
  · exact ⟨M, memOrbit.mpr ⟨candidatesSpec.mpr
      ⟨by simp [equations, hp], hs, hw⟩, reflIso M⟩⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hd := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).not.mpr hp
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 2 p).not.mpr hd
  refine ⟨normal M, memOrbit.mpr ⟨candidatesSpec.mpr ⟨?_, normalSmooth M h2 hs, ?_⟩,
    normalIso M h2⟩⟩
  · rw [equations, if_neg hp]
    exact Finset.mem_image.mpr ⟨(normal M).2, Finset.mem_univ _, rfl⟩
  · unfold Weil
    rw [normalPoints _ _ h2, normalPoints _ _ h2]
    exact hw

private lemma catSpec {M : Model (ZMod p)} (hm : M ∈ catalogue (candidates p L a b)) :
    Smooth M ∧ Weil L a b M ∧ (p ≠ 2 → M.1 = 0) := by
  obtain ⟨he,hs,hw⟩ := candidatesSpec.mp (memCat.mp hm).1
  refine ⟨hs, hw, fun hp => ?_⟩
  rw [equations, if_neg hp] at he
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp he
  rfl

private lemma countCat (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Fintype L]
    [Algebra (ZMod p) L] (a b : ℤ) :
    classCount (ZMod p) L a b = (catalogue (candidates p L a b)).card := by
  let B := {M : Model (ZMod p) // Smooth M ∧ Weil L a b M}
  let R : B → B → Prop := fun M N => Isomorphic M.1 N.1
  let C := catalogue (candidates p L a b)
  let rep : ↥C → B := fun N => ⟨N.val, (catSpec N.property).1, (catSpec N.property).2.1⟩
  let q : ↥C → Quot R := fun N => Quot.mk R (rep N)
  have inj : Function.Injective q := by
    intro M N e
    let testIso : Quot R → Prop := Quot.lift (fun T : B => Isomorphic M.val T.val)
      (fun _ _ h => propext ⟨fun k => transIso k h, fun k => transIso k (symmIso h)⟩)
    have he : Isomorphic M.val M.val = Isomorphic M.val N.val := congrArg testIso e
    exact Subtype.ext (sameCat M.property N.property (he.mp (reflIso _)))
  have sur : Function.Surjective q := by
    intro Q
    refine Quot.inductionOn Q ?_
    intro M
    obtain ⟨N,⟨hn,he⟩,_⟩ := selectRep M.val (cover M.property.1 M.property.2)
    exact ⟨⟨N,hn⟩, Quot.sound (symmIso he)⟩
  change Nat.card (Quot R) = C.card
  rw [Nat.card_congr (Equiv.ofBijective q ⟨inj,sur⟩).symm, Nat.card_eq_fintype_card,
    Fintype.card_coe]

private lemma massCat (s : Finset (Model (ZMod p))) :
    (∑ M ∈ s, ((orbitIn s M).card : ℚ)⁻¹) = ((catalogue s).card : ℚ) := by
  classical
  let w := fun M => ((orbitIn s M).card : ℚ)⁻¹
  have part (M) (hm : M ∈ s) :
      w M = ∑ N ∈ catalogue s, if Isomorphic N M then w M else 0 := by
    obtain ⟨N,⟨hn,e⟩,hu⟩ := selectRep M (s := s) ⟨M, memOrbit.mpr ⟨hm,reflIso M⟩⟩
    rw [Finset.sum_eq_single_of_mem N hn, if_pos (symmIso e)]
    intro P hp hne
    exact if_neg fun h => hne (hu P ⟨hp,symmIso h⟩)
  change ∑ M ∈ s, w M = _
  rw [Finset.sum_congr rfl part, Finset.sum_comm]
  have one (N) (hn : N ∈ catalogue s) :
      (∑ M ∈ s, if Isomorphic N M then w M else 0) = 1 := by
    have hn' := (memCat.mp hn).1
    have pos : (orbitIn s N).card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨N, memOrbit.mpr ⟨hn',reflIso N⟩⟩
    rw [← Finset.sum_filter]
    change (∑ M ∈ orbitIn s N, w M) = 1
    have const (M) (hm : M ∈ orbitIn s N) : w M = w N := by
      have e := (memOrbit.mp hm).2
      have eq : orbitIn s M = orbitIn s N := by
        ext T
        rw [memOrbit, memOrbit]
        exact and_congr_right fun _ =>
          ⟨fun k => transIso e k, fun k => transIso (symmIso e) k⟩
      simp only [w, eq]
    rw [Finset.sum_congr rfl const, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast pos)
  rw [Finset.sum_congr rfl one]
  simp

section ProjectiveLine
variable {B : Type} [Field B] [Fintype B]

private def px : Option B → B
  | none => 1
  | some x => x

private def pz : Option B → B
  | none => 0
  | some _ => 1

private lemma lineMap (a b c d : B) (hd : a*d-b*c ≠ 0) :
    ∃ (σ : Equiv.Perm (Option B)) (w : Option B → B), ∀ t, w t ≠ 0 ∧
      a*px t+b*pz t = w t*px (σ t) ∧ c*px t+d*pz t = w t*pz (σ t) := by
  have ex (t : Option B) : ∃ (q : Option B) (v : B), v ≠ 0 ∧
      a*px t+b*pz t = v*px q ∧ c*px t+d*pz t = v*pz q := by
    by_cases h : c*px t+d*pz t = 0
    · refine ⟨none, a*px t+b*pz t, ?_, by simp [px], by rw [h]; simp [pz]⟩
      intro e
      apply hd
      cases t with
      | none =>
        simp only [px,pz] at h e
        linear_combination d*e - b*h
      | some x =>
        simp only [px,pz] at h e
        linear_combination a*h - c*e
    · refine ⟨some ((a*px t+b*pz t)/(c*px t+d*pz t)), c*px t+d*pz t, h, ?_, by simp [pz]⟩
      exact (mul_div_cancel₀ _ h).symm
  choose σ w hw using ex
  have inj : Function.Injective σ := by
    intro x y h
    obtain ⟨_,hx,hz⟩ := hw x
    obtain ⟨_,hy,ht⟩ := hw y
    rw [h] at hx hz
    have eq : (a*d-b*c)*(px x*pz y-pz x*px y) = 0 := by
      calc
        _ = (a*px x+b*pz x)*(c*px y+d*pz y) -
            (c*px x+d*pz x)*(a*px y+b*pz y) := by ring
        _ = 0 := by rw [hx,hz,hy,ht]; ring
    have e := (mul_eq_zero.mp eq).resolve_left hd
    cases x <;> cases y <;> simp_all only [px,pz,mul_zero,mul_one,zero_mul,one_mul,
      sub_zero,zero_sub,neg_eq_zero,one_ne_zero,sub_eq_zero]
  have sur := Finite.surjective_of_injective inj
  exact ⟨Equiv.ofBijective σ ⟨inj,sur⟩, w, hw⟩

private lemma scaleH (h : OMA.S_mo_512692_c2.Cubic K) (x z v : A) :
    H h (v*x) (v*z) = v^3 * H h x z := by unfold H; ring

private lemma scaleF (f : Sextic K) (x z v : A) :
    F f (v*x) (v*z) = v^6 * F f x z := by unfold F; ring

open Classical in
private def roots (h f : B) := (Finset.univ.filter fun y : B => y^2+h*y=f).card

private lemma rootsChange (h f k g u r v : B) (hu : u ≠ 0) (hv : v ≠ 0)
    (eh : v^3*k+2*r = u*h) (ef : v^6*g = u^2*f + r^2 + v^3*k*r) :
    roots h f = roots k g := by
  classical
  have id (x y : B) (he : v^3*y = u*x+r) :
      v^6*(y^2+k*y-g) = u^2*(x^2+h*x-f) := by
    calc
      _ = (v^3*y)^2 + (v^3*k)*(v^3*y) - v^6*g := by ring
      _ = _ := by rw [he,ef]; linear_combination u*x*eh
  unfold roots
  refine Finset.card_bij (fun x _ => (u*x+r)/v^3) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (pow_ne_zero 6 hv)
    rw [id x _ (mul_div_cancel₀ _ (pow_ne_zero 3 hv)), hx, sub_self, mul_zero, mul_zero]
  · intro x _ y _ e
    exact mul_left_cancel₀ hu (add_right_cancel ((div_left_inj' (pow_ne_zero 3 hv)).mp e))
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have he : v^3*y = u*((v^3*y-r)/u)+r := by rw [mul_div_cancel₀ _ hu]; ring
    refine ⟨(v^3*y-r)/u, ?_, ?_⟩
    · apply sub_eq_zero.mp
      apply mul_left_cancel₀ (pow_ne_zero 2 hu)
      rw [← id _ _ he, hy, sub_self, mul_zero, mul_zero]
    · rw [← he, mul_div_cancel_left₀ _ (pow_ne_zero 3 hv)]
end ProjectiveLine

private lemma projectiveSum (L : Type) [Field L] [Fintype L] [Algebra K L] (M : Model K) :
    points L M = ∑ t : Option L, roots (H M.1 (px t) (pz t)) (F M.2 (px t) (pz t)) := by
  rw [Fintype.sum_option, add_comm]
  rfl

private lemma isoPoints (L : Type) [Field L] [Fintype L] [Algebra K L]
    {M N : Model K} (e : Isomorphic M N) : points L M = points L N := by
  obtain ⟨a,b,c,d,u,hd,hu,r,hr⟩ := e
  let i := algebraMap K L
  have hd' : i a*i d-i b*i c ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (map_ne_zero i).mpr hd
  obtain ⟨σ,w,hw⟩ := lineMap _ _ _ _ hd'
  rw [projectiveSum, projectiveSum, ← Equiv.sum_comp σ
    (fun t => roots (H N.1 (px t) (pz t)) (F N.2 (px t) (pz t)))]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨hv,hx,hz⟩ := hw t
  have he := specialize hr (px t) (pz t)
  dsimp only [identities] at he
  rw [hx,hz,scaleH,scaleF] at he
  exact rootsChange _ _ _ _ (i u) _ _ ((map_ne_zero i).mpr hu) hv he.1 he.2

private lemma isoWeil [Fintype K] {M N : Model K} (e : Isomorphic M N) :
    Weil L a b M ↔ Weil L a b N := by
  unfold Weil
  rw [isoPoints K e, isoPoints L e]

open Classical in
private lemma filterWeil :
    candidates p L a b = (smoothList p).filter (Weil L a b) := by
  classical
  ext M
  simp [candidates, smoothList, and_assoc]

private lemma coeffCensus (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Fintype L]
    [Algebra (ZMod p) L] (a b : ℤ)
    (hne : Nonempty {M : Model (ZMod p) // Smooth M ∧ Weil L a b M}) :
    ((censusPolynomial p L).coeff ((p : ℤ) + 1 + a).toNat).coeff
      ((p : ℤ)^2 + 1 + 2*b - a^2).toNat =
      ((catalogue (candidates p L a b)).card : ℚ) := by
  classical
  obtain ⟨⟨T,_,hT⟩⟩ := hne
  simp only [Weil, ZMod.card] at hT
  have crit (M : Model (ZMod p)) :
      Weil L a b M ↔ points (ZMod p) M = ((p : ℤ) + 1 + a).toNat ∧
        points L M = ((p : ℤ)^2 + 1 + 2*b - a^2).toNat := by
    simp only [Weil, ZMod.card, ← hT.1, ← hT.2, Int.toNat_natCast, Int.natCast_inj]
  have eqOrbit (M) (hm : M ∈ candidates p L a b) :
      orbitIn (candidates p L a b) M = orbitIn (smoothList p) M := by
    have hw := (candidatesSpec.mp hm).2.2
    ext N
    rw [memOrbit, memOrbit, filterWeil, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,(isoWeil h.2).mp hw⟩,h.2⟩⟩
  rw [← massCat]
  calc
    _ = ∑ M ∈ candidates p L a b, ((orbitIn (smoothList p) M).card : ℚ)⁻¹ := by
      rw [filterWeil, Finset.sum_filter, censusPolynomial, finsetSum_coeff, finsetSum_coeff]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [crit, coeff_monomial]
      split <;> simp_all only [coeff_monomial, coeff_zero, true_and, false_and,
        if_false]
    _ = _ := Finset.sum_congr rfl fun M hm => by rw [eqOrbit M hm]

private lemma splitCriterion (q u v t : ℚ) (hq : 0 ≤ q) :
    let r := u - q - 1
    let s := (v - q^2 - 1 + r^2) / 2
    (X^4 + C r * X^3 + C s * X^2 + C (q*r) * X + C (q^2) =
      (X^2 - C t*X + C q) * (X^2 + C t*X + C q)) ↔
    u = q + 1 ∧ v = q^2 + 1 + 2*(2*q - t^2) := by
  intro r s
  constructor
  · intro h
    have ep := congrArg (Polynomial.eval (1 : ℚ)) h
    have em := congrArg (Polynomial.eval (-1 : ℚ)) h
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at ep em
    have hr : (q+1)*r = 0 := by linear_combination (ep - em) / 2
    have hr' := (mul_eq_zero.mp hr).resolve_left (by positivity)
    have hs : s = 2*q - t^2 := by linear_combination (ep + em) / 2
    dsimp [s] at hs
    rw [hr'] at hs
    exact ⟨by unfold r at hr'; linarith, by linarith⟩
  · rintro ⟨hu,hv⟩
    have hr : r = 0 := by unfold r; rw [hu]; ring
    have hs : s = 2*q - t^2 := by unfold s; rw [hr,hv]; ring
    rw [hr, hs]
    simp only [map_zero, map_sub, map_mul, map_pow, map_ofNat, mul_zero]
    ring

private lemma twistCriterion (t : ℤ) (M : Model (ZMod p)) :
    frobeniusPolynomial L M = twistProduct p t ↔ Weil L 0 (2 * (p : ℤ) - t^2) M := by
  unfold frobeniusPolynomial twistProduct Weil
  simp only [ZMod.card, add_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
  refine (splitCriterion (p : ℚ) (points (ZMod p) M) (points L M) t (by positivity)).trans ?_
  norm_cast

end
end Census

open Census

theorem OMA.solution : type_of% @OMA.S_mo_512692_c2.main := by
  intro p inst L _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro hp M hs
    have h2 : (2 : ZMod p) = 0 := by
      simpa only [hp, Nat.cast_ofNat] using CharP.cast_eq_zero (ZMod p) p
    exact noPure M h2 hs
  · intro t
    dsimp only
    simp only [twistCriterion]
    refine ⟨fun _ hn => catSpec hn, fun M hs => ⟨fun hw => selectRep M (cover hs hw), ?_⟩⟩
    rintro ⟨N,⟨hn,e⟩,_⟩
    exact (isoWeil e).mpr (catSpec hn).2.1
  · intro a b
    dsimp only
    rw [countCat]
    exact ⟨rfl, fun h => (coeffCensus p L a b h).symm⟩

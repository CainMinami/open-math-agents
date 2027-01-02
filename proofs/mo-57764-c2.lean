import OMAStatements.S_mo_57764_c2
import Mathlib

namespace OMA.S_mo_57764_c2.Pf

open OMA.S_mo_57764_c2

noncomputable section

variable {k G : Type} [Field k] [Monoid G]

abbrev rep {V : Type} [AddCommGroup V] [Module k V] (ρ : G →* Module.End k V) :
    A k G →ₐ[k] Module.End k V := MonoidAlgebra.lift k (Module.End k V) G ρ

lemma rep_of {V : Type} [AddCommGroup V] [Module k V] (ρ : G →* Module.End k V) (g : G) :
    rep ρ (MonoidAlgebra.of k G g) = ρ g := MonoidAlgebra.lift_of ρ g

lemma of_sub_one_mem (g : G) : MonoidAlgebra.of k G g - 1 ∈ I k G := by
  rw [RingHom.mem_ker, map_sub, map_one, aug, MonoidAlgebra.lift_of, MonoidHom.one_apply,
    sub_self]

lemma pow_succ_left (J : Ideal (A k G)) [J.IsTwoSided] (n : ℕ) : J ^ (n + 1) = J * J ^ n := by
  rcases n with _ | n
  · rw [Submodule.pow_one, Submodule.pow_zero]
    apply le_antisymm
    · intro x hx
      have h1 : (1 : A k G) ∈ (1 : Ideal (A k G)) := by rw [Ideal.one_eq_top]; trivial
      simpa only [mul_one] using Submodule.mul_mem_mul hx h1
    · exact Submodule.mul_le.2 (fun m hm n _ => Ideal.mul_mem_right n J hm)
  · exact Submodule.pow_succ' J (by omega)

lemma mul_mem_succ {J : Ideal (A k G)} [J.IsTwoSided] {n : ℕ} {x y : A k G} (hx : x ∈ J) (hy : y ∈ J ^ n) :
    x * y ∈ J ^ (n + 1) := by
  rw [pow_succ_left]; exact Submodule.mul_mem_mul hx hy

lemma one_mem_pow_zero (J : Ideal (A k G)) : (1 : A k G) ∈ J ^ 0 := by
  rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial

lemma mem_pow_zero (J : Ideal (A k G)) (x : A k G) : x ∈ J ^ 0 := by
  rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial

lemma aug_single (g : G) (c : k) : aug k G (MonoidAlgebra.single g c) = c := by
  rw [aug, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]

lemma memI_span (x : A k G) (hx : x ∈ I k G) :
    x ∈ Submodule.span k (Set.range fun g : G => MonoidAlgebra.of k G g - 1) := by
  have key : ∀ y : A k G, y - algebraMap k (A k G) (aug k G y) ∈
      Submodule.span k (Set.range fun g : G => MonoidAlgebra.of k G g - 1) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg =>
      have : (f + g) - algebraMap k (A k G) (aug k G (f + g)) =
          (f - algebraMap k (A k G) (aug k G f)) + (g - algebraMap k (A k G) (aug k G g)) := by
        rw [map_add, map_add]; abel
      rw [this]; exact Submodule.add_mem _ hf hg
    | single g c =>
      have : MonoidAlgebra.single g c - algebraMap k (A k G) (aug k G (MonoidAlgebra.single g c))
          = c • (MonoidAlgebra.of k G g - 1) := by
        rw [aug_single, smul_sub, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.of_apply,
          MonoidAlgebra.smul_single', mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have h0 : aug k G x = 0 := hx
  have := key x
  rwa [h0, map_zero, sub_zero] at this

lemma vanish_iff {V : Type} [AddCommGroup V] [Module k V] (ρ : G →* Module.End k V) :
    ∀ (n : ℕ) (T : Module.End k V), Vanish ρ n T ↔ ∀ a ∈ I k G ^ n, T * rep ρ a = 0 := by
  intro n
  induction n with
  | zero =>
    intro T
    simp only [Vanish]
    constructor
    · rintro rfl a _; simp
    · intro h; simpa using h 1 (one_mem_pow_zero _)
  | succ n ih =>
    intro T
    simp only [Vanish, ih]
    constructor
    · intro h a ha
      rw [pow_succ_left] at ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro r hr s hs
        rw [map_mul]
        have hr' := memI_span r hr
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hr'
        · rintro _ ⟨g, rfl⟩
          rw [map_sub, map_one, rep_of, ← mul_assoc]
          exact h g s hs
        · simp
        · intro x y _ _ hx hy
          rw [map_add, add_mul, mul_add, hx, hy, add_zero]
        · intro c x _ hx
          rw [map_smul, smul_mul_assoc, mul_smul_comm, hx, smul_zero]
      · intro x y hx hy
        rw [map_add, mul_add, hx, hy, add_zero]
    · intro h g a ha
      have hmem : (MonoidAlgebra.of k G g - 1) * a ∈ I k G ^ (n + 1) :=
        mul_mem_succ (of_sub_one_mem g) ha
      have := h _ hmem
      rwa [map_mul, map_sub, map_one, rep_of, ← mul_assoc] at this

lemma rep_vanish {n : ℕ} (X : System k G n) : ∀ a ∈ I k G ^ n, rep X.hol a = 0 := by
  intro a ha
  have := (vanish_iff X.hol n 1).1 X.unipotent a ha
  simpa using this

lemma proj_eq_zero {n : ℕ} {a : A k G} (h : a ∈ I k G ^ n) : proj k G n a = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).2 h

lemma proj_eq_iff {n : ℕ} (x y : A k G) :
    proj k G n x = proj k G n y ↔ x - y ∈ I k G ^ n :=
  Ideal.Quotient.eq

def phiX {n : ℕ} (X : System k G n) : Jet k G n →ₐ[k] Module.End k X.V :=
  Ideal.Quotient.liftₐ (I k G ^ n) (rep X.hol) (rep_vanish X)

def Phi (n : ℕ) : Jet k G n →ₐ[k] Family k G n :=
  Pi.algHom k (fun X : System k G n => Module.End k X.V) (fun X => phiX X)

lemma Phi_proj {n : ℕ} (a : A k G) (X : System k G n) :
    Phi n (proj k G n a) X = rep X.hol a := rfl

lemma Phi_of {n : ℕ} (g : G) (X : System k G n) :
    Phi n (proj k G n (MonoidAlgebra.of k G g)) X = X.hol g := by
  rw [Phi_proj, rep_of]

abbrev regHol (n : ℕ) : G →* Module.End k (Jet k G n) :=
  (Algebra.lmul k (Jet k G n)).toMonoidHom.comp
    ((proj k G n).toMonoidHom.comp (MonoidAlgebra.of k G))

lemma rep_reg (n : ℕ) (a : A k G) (x : Jet k G n) :
    rep (regHol n) a x = proj k G n a * x := by
  induction a using MonoidAlgebra.induction_on generalizing x with
  | of m => rw [rep_of]; rfl
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add, add_mul]
  | smul c a ha => rw [map_smul, LinearMap.smul_apply, ha, map_smul, smul_mul_assoc]

abbrev regSys (n : ℕ) : System k G n where
  V := ModuleCat.of k (Jet k G n)
  hol := regHol n
  unipotent := by
    rw [vanish_iff]
    intro a ha
    apply LinearMap.ext
    intro x
    rw [one_mul]
    show rep (regHol n) a x = 0
    rw [rep_reg, proj_eq_zero ha, zero_mul]

lemma Phi_reg (n : ℕ) (z : Jet k G n) : Phi n z (regSys n) (1 : Jet k G n) = z := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (I k G ^ n) z
  show rep (regHol n) a 1 = _
  rw [rep_reg, mul_one]

lemma Phi_injective (n : ℕ) : Function.Injective (Phi (k := k) (G := G) n) := by
  intro x y h
  rw [← Phi_reg n x, ← Phi_reg n y, h]

lemma isUnit_hol {n : ℕ} (X : System k G n) (g : G) : IsUnit (X.hol g) := by
  have h : (X.hol g - 1) ^ n = 0 := by
    have hm : (MonoidAlgebra.of k G g - 1) ^ n ∈ I k G ^ n :=
      Ideal.pow_mem_pow (of_sub_one_mem g) n
    have := rep_vanish X _ hm
    rwa [map_pow, map_sub, map_one, rep_of] at this
  have := IsNilpotent.isUnit_add_one ⟨n, h⟩
  rwa [sub_add_cancel] at this

lemma rep_intertwine {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : G →* Module.End k V) (σ : G →* Module.End k W) (f : V →ₗ[k] W)
    (hf : ∀ g v, f (ρ g v) = σ g (f v)) (b : A k G) (v : V) :
    f (rep ρ b v) = rep σ b (f v) := by
  induction b using MonoidAlgebra.induction_on generalizing v with
  | of m => rw [rep_of, rep_of, hf]
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
      hx, hy]
  | smul c x hx => rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, hx]

lemma natAt_eq {n : ℕ} (T : Family k G n) (hT : NaturalAt T) :
    Phi n (T (regSys n) (1 : Jet k G n)) = T := by
  funext Y
  apply LinearMap.ext
  intro v
  let fv : (regSys n).V →ₗ[k] Y.V :=
    { toFun := fun z => Phi n z Y v
      map_add' := fun x y => by dsimp only; rw [map_add]; rfl
      map_smul' := fun c x => by dsimp only; rw [map_smul]; rfl }
  have hf : ∀ g z, fv ((regSys n).hol g z) = Y.hol g (fv z) := by
    intro g z
    show Phi n (proj k G n (MonoidAlgebra.of k G g) * z) Y v = Y.hol g (Phi n z Y v)
    rw [map_mul, Pi.mul_apply, Module.End.mul_apply, Phi_of]
  have := hT (regSys n) Y fv hf (1 : Jet k G n)
  change Phi n (T (regSys n) (1 : Jet k G n)) Y v = T Y (Phi n 1 Y v) at this
  rw [this, map_one, Pi.one_apply, Module.End.one_apply]

lemma natAt_iff {n : ℕ} (T : Family k G n) : NaturalAt T ↔ ∃ a, Phi n a = T := by
  constructor
  · intro hT
    exact ⟨_, natAt_eq T hT⟩
  · rintro ⟨a, rfl⟩ X Y f hf v
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (I k G ^ n) a
    rw [Phi_proj, Phi_proj]
    exact rep_intertwine X.hol Y.hol f hf b v

lemma natAll_iff (T : ∀ n, Family k G n) :
    NaturalAll T ↔ ∃! s, Compatible k G s ∧ ∀ n, Phi n (s n) = T n := by
  constructor
  · intro hT
    have hAt : ∀ n, NaturalAt (T n) := fun n X Y => hT n n X Y
    refine ⟨fun n => T n (regSys n) (1 : Jet k G n),
      ⟨?_, fun n => natAt_eq (T n) (hAt n)⟩, ?_⟩
    · intro m n hmn
      let f : (regSys n).V →ₗ[k] (regSys m).V :=
        (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (I := I k G) hmn)).toLinearMap
      have hf : ∀ g z, f ((regSys n).hol g z) = (regSys m).hol g (f z) := by
        intro g z
        show Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (I := I k G) hmn)
            (proj k G n (MonoidAlgebra.of k G g) * z) =
          proj k G m (MonoidAlgebra.of k G g) *
            Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (I := I k G) hmn) z
        rw [map_mul]; rfl
      have := hT n m (regSys n) (regSys m) f hf (1 : Jet k G n)
      change Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (I := I k G) hmn)
          (T n (regSys n) (1 : Jet k G n)) =
        T m (regSys m) (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (I := I k G) hmn)
          (1 : Jet k G n)) at this
      have e : Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (I := I k G) hmn)
          (1 : Jet k G n) = (1 : Jet k G m) := map_one _
      rw [e] at this
      exact this
    · rintro s' ⟨_, hs'⟩
      funext n
      apply Phi_injective n
      rw [hs' n, natAt_eq (T n) (hAt n)]
  · rintro ⟨s, ⟨hcomp, hs⟩, _⟩ m n X Y f hf v
    rw [← hs m, ← hs n]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mkₐ_surjective k (I k G ^ (m + n)) (s (m + n))
    have hm : s m = proj k G m b := by
      rw [← hcomp m (m + n) (Nat.le_add_right m n), ← hb]; rfl
    have hn : s n = proj k G n b := by
      rw [← hcomp n (m + n) (Nat.le_add_left n m), ← hb]; rfl
    rw [hm, hn, Phi_proj, Phi_proj]
    exact rep_intertwine X.hol Y.hol f hf b v

lemma mul_mem_pow {a b c : ℕ} {x y : A k G} (hx : x ∈ I k G ^ a) (hy : y ∈ I k G ^ b)
    (h : a + b = c) : x * y ∈ I k G ^ c := by
  subst h
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; exact Ideal.mul_mem_right y _ hx
  · rw [Submodule.pow_add _ (by omega)]; exact Submodule.mul_mem_mul hx hy

lemma symbolRep_mem {n : ℕ} (p : Expr k G n) : symbolRep p ∈ I k G ^ n := by
  induction p with
  | zero n => exact (I k G ^ n).zero_mem
  | gen g =>
    show MonoidAlgebra.of k G g - 1 ∈ I k G ^ 1
    rw [Submodule.pow_one]; exact of_sub_one_mem g
  | add p q hp hq => exact (I k G ^ _).add_mem hp hq
  | scale c p hp =>
    show c • symbolRep p ∈ _
    rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hp
  | bracket p q hp hq =>
    show symbolRep p * symbolRep q - symbolRep q * symbolRep p ∈ _
    exact sub_mem (mul_mem_pow hp hq rfl) (mul_mem_pow hq hp (add_comm _ _))

lemma eval_map {R S : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S] (φ : R →ₐ[k] S)
    (x : G → R) {n : ℕ} (p : Expr k G n) : φ (eval x p) = eval (fun g => φ (x g)) p := by
  induction p with
  | zero n => exact map_zero φ
  | gen g => rfl
  | add p q hp hq =>
    show φ (eval x p + eval x q) = eval _ p + eval _ q
    rw [map_add, hp, hq]
  | scale c p hp =>
    show φ (c • eval x p) = c • eval _ p
    rw [map_smul, hp]
  | bracket p q hp hq =>
    show φ (eval x p * eval x q - eval x q * eval x p) = eval _ p * eval _ q - eval _ q * eval _ p
    rw [map_sub, map_mul, map_mul, hp, hq]

lemma transport_eq {n : ℕ} (p : Expr k G n) :
    Phi (n + 1) (proj k G (n + 1) (symbolRep p)) = transport p := by
  funext X
  rw [Phi_proj]
  show rep X.hol (eval (fun g => MonoidAlgebra.of k G g - 1) p) = eval (fun g => X.hol g - 1) p
  rw [eval_map]
  simp only [map_sub, map_one, rep_of]

lemma sub_iff {n : ℕ} (p q : Expr k G n) :
    symbolRep p - symbolRep q ∈ I k G ^ (n + 1) ↔ transport p = transport q := by
  rw [← transport_eq p, ← transport_eq q, (Phi_injective (n + 1)).eq_iff, proj_eq_iff]

lemma bracket_congr {m n : ℕ} (p q : Expr k G m) (r s : Expr k G n)
    (h1 : transport p = transport q) (h2 : transport r = transport s) :
    transport (Expr.bracket p r) = transport (Expr.bracket q s) := by
  rw [← sub_iff] at h1 h2 ⊢
  have hp := symbolRep_mem p
  have hq := symbolRep_mem q
  have hr := symbolRep_mem r
  have hs := symbolRep_mem s
  show (symbolRep p * symbolRep r - symbolRep r * symbolRep p) -
    (symbolRep q * symbolRep s - symbolRep s * symbolRep q) ∈ I k G ^ (m + n + 1)
  have e : (symbolRep p * symbolRep r - symbolRep r * symbolRep p) -
      (symbolRep q * symbolRep s - symbolRep s * symbolRep q) =
      ((symbolRep p - symbolRep q) * symbolRep r + symbolRep q * (symbolRep r - symbolRep s)) -
      ((symbolRep r - symbolRep s) * symbolRep p + symbolRep s * (symbolRep p - symbolRep q)) := by
    noncomm_ring
  rw [e]
  refine sub_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
  · exact mul_mem_pow h1 hr (by omega)
  · exact mul_mem_pow hq h2 (by omega)
  · exact mul_mem_pow h2 hp (by omega)
  · exact mul_mem_pow hs h1 (by omega)

lemma vanish_comp {H : Type} [Monoid H] {V : Type} [AddCommGroup V] [Module k V]
    (f : G →* H) (ρ : H →* Module.End k V) :
    ∀ (n : ℕ) (T : Module.End k V), Vanish ρ n T → Vanish (ρ.comp f) n T := by
  intro n
  induction n with
  | zero => intro T h; exact h
  | succ n ih =>
    intro T h g
    exact ih _ (h (f g))

abbrev mapHom {H : Type} [Monoid H] (f : G →* H) : A k G →ₐ[k] A k H :=
  MonoidAlgebra.lift k (A k H) G ((MonoidAlgebra.of k H).comp f)

lemma aug_map {H : Type} [Monoid H] (f : G →* H) (a : A k G) :
    aug k H (mapHom f a) = aug k G a := by
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    rw [mapHom, MonoidAlgebra.lift_of, MonoidHom.comp_apply, aug, aug, MonoidAlgebra.lift_of,
      MonoidAlgebra.lift_of]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, map_smul, hx]

lemma map_mem_pow {H : Type} [Monoid H] (f : G →* H) :
    ∀ (n : ℕ) (a : A k G), a ∈ I k G ^ n → mapHom f a ∈ I k H ^ n := by
  intro n
  induction n with
  | zero => intro a _; exact mem_pow_zero _ _
  | succ n ih =>
    intro a ha
    rw [pow_succ_left] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro r hr s hs
      rw [map_mul]
      refine mul_mem_succ ?_ (ih s hs)
      rw [RingHom.mem_ker, aug_map]
      exact hr
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy

lemma functorial {H : Type} [Monoid H] (f : G →* H) (n : ℕ) :
    ∃! J : Jet k G n →ₐ[k] Jet k H n,
        (∀ g, J (proj k G n (MonoidAlgebra.of k G g)) =
          proj k H n (MonoidAlgebra.of k H (f g))) ∧
        (∀ Y : System k H n, ∃ h : Vanish (Y.hol.comp f) n 1,
          ∀ a, Phi n (J a) Y = Phi n a ⟨Y.V, Y.hol.comp f, h⟩) := by
  let J : Jet k G n →ₐ[k] Jet k H n :=
    Ideal.Quotient.liftₐ (I k G ^ n) ((proj k H n).comp (mapHom f))
      (fun a ha => proj_eq_zero (map_mem_pow f n a ha))
  have hJ1 : ∀ g, J (proj k G n (MonoidAlgebra.of k G g)) =
      proj k H n (MonoidAlgebra.of k H (f g)) := by
    intro g
    show proj k H n (mapHom f (MonoidAlgebra.of k G g)) = _
    rw [mapHom, MonoidAlgebra.lift_of, MonoidHom.comp_apply]
  refine ⟨J, ⟨hJ1, ?_⟩, ?_⟩
  · intro Y
    refine ⟨vanish_comp f Y.hol n 1 Y.unipotent, ?_⟩
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (I k G ^ n) a
    show rep Y.hol (mapHom f b) = rep (Y.hol.comp f) b
    induction b using MonoidAlgebra.induction_on with
    | of m => rw [mapHom, MonoidAlgebra.lift_of, MonoidHom.comp_apply, rep_of, rep_of,
        MonoidHom.comp_apply]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | smul c x hx => rw [map_smul, map_smul, map_smul, hx]
  · rintro J' ⟨h1, -⟩
    apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro b
    induction b using MonoidAlgebra.induction_on with
    | of m => rw [AlgHom.comp_apply, AlgHom.comp_apply]; exact (h1 m).trans (hJ1 m).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul c x hx => rw [map_smul, map_smul, hx]

end

end OMA.S_mo_57764_c2.Pf

open OMA.S_mo_57764_c2.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_57764_c2.main := by
  intro k _ _
  refine ⟨fun G _ n => Phi n, fun G _ => ⟨fun n X g => isUnit_hol X g,
    fun n => Phi_injective n, fun n g X => Phi_of g X, fun n T => natAt_iff T,
    fun T => natAll_iff T, fun n p => ⟨symbolRep_mem p, transport_eq p⟩,
    fun n p q => sub_iff p q, ?_, fun m n p q r s h1 h2 => bracket_congr p q r s h1 h2⟩,
    fun G H _ _ f n => functorial f n⟩
  intro n
  rw [← Set.range_comp]
  congr 1
  funext p
  exact transport_eq p

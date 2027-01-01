import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Scalar moments for the ordered test

This specializes the ordered test of @William7743 (#406310) for the Hodge
problem of @Hennyrick. Both hypotheses use its singular chain conventions.

With torsion abelianization we ask for the whole product of fundamental
groups and scalar rank-one off-diagonal pairings for every number of factors.
Otherwise we ask only for rational Newton coefficients, a leading rank-one
identity and its tangent condition. Neither hypothesis requires producing
an auxiliary nilpotent algebra. We realize the coefficients by interpolation
on a truncated polynomial ring.
-/

noncomputable section
open scoped Classical BigOperators Topology
namespace OrderedMoments

open MvPolynomial
theorem descend {D E : Type} [AddCommGroup D] [Module ℚ D] [AddCommGroup E] [Module ℚ E]
    (p : D →ₗ[ℚ] E) (hp : Function.Surjective p) (h : D →ₗ[ℚ] ℚ)
    (hk : ∀ x, p x = 0 → h x = 0) :
    ∃ τ : E →ₗ[ℚ] ℚ, ∀ d, τ (p d) = h d := by
  let b := Module.Free.chooseBasis ℚ E
  choose s hs using hp
  let j : E →ₗ[ℚ] D := b.constr ℚ (fun i => s (b i))
  have hj : p.comp j = LinearMap.id := b.ext fun i => by
    simp only [j,LinearMap.comp_apply,Module.Basis.constr_basis,hs,LinearMap.id_apply]
  refine ⟨h.comp j,fun d => ?_⟩
  have he : p (j (p d)) = p d := DFunLike.congr_fun hj (p d)
  exact sub_eq_zero.mp (by rw [LinearMap.comp_apply,← map_sub]; exact hk _ (by rw [map_sub,he,sub_self]))

variable {S : Type}
theorem interpolate (g : ℕ) (f : (S →₀ ℕ) → ℚ)
   (hf : ∀ m, g < Finsupp.degree m → f m = 0) :
   ∃ τ : (MvPolynomial S ℚ ⧸ (idealOfVars S ℚ)^(g+1)) →ₗ[ℚ] ℚ, ∀ m, τ (Ideal.Quotient.mkₐ ℚ ((idealOfVars S ℚ)^(g+1)) (monomial m 1)) = f m := by
  let h := (basisMonomials S ℚ).constr ℚ f
  have hh (m) : h (monomial m 1) = f m :=
    (basisMonomials S ℚ).constr_basis ℚ f m
  have ker : ∀ p, (Ideal.Quotient.mkₐ ℚ ((idealOfVars S ℚ)^(g+1))).toLinearMap p = 0 → h p = 0 := by
    intro p hp
    change Ideal.Quotient.mk ((idealOfVars S ℚ)^(g+1)) p = 0 at hp
    rw [Ideal.Quotient.eq_zero_iff_mem] at hp
    rw [mem_pow_idealOfVars_iff] at hp
    rw [p.as_sum, map_sum]
    apply Finset.sum_eq_zero
    intro m hm
    have eq : monomial m (coeff m p) = coeff m p • monomial m (1 : ℚ) := by
      rw [← map_smul,smul_eq_mul,mul_one]
    rw [eq,map_smul,hh,hf m (hp m hm),smul_zero]
  obtain ⟨τ,e⟩ := descend _ (Ideal.Quotient.mkₐ_surjective ℚ _) h ker
  exact ⟨τ, fun m => (e _).trans (hh m)⟩


variable {I K : Type}
set_option maxHeartbeats 1400000 in
theorem encode (g : ℕ)
    (c : ℕ → ℚ) (u : ℕ → I → ℚ) (v : ℕ → K → ℚ) (w : ℕ → I → K → ℚ)
    (hc : ∀ n, g < n → c n = 0)
    (hu : ∀ n, g < n+1 → ∀ i, u n i = 0)
    (hv : ∀ n, g < n+1 → ∀ j, v n j = 0)
    (hw : ∀ n, g < n+2 → ∀ i j, w n i j = 0) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℚ B) (M : Ideal B) (z : B)
      (τ : B →ₗ[ℚ] ℚ) (A : I → ↥M) (Y : K → ↥M),
      z ∈ M ∧ M^(g+1) = ⊥ ∧ ∀ n, τ (z^n) = c n ∧
      (∀ i, τ ((A i).val * z^n) = u n i) ∧
      (∀ j, τ ((Y j).val * z^n) = v n j) ∧
      (∀ i j, τ ((A i).val * (Y j).val * z^n) = w n i j) := by
  let L := fun i : I => (some (Sum.inl i) : Option (I ⊕ K))
  let R := fun j : K => (some (Sum.inr j) : Option (I ⊕ K))
  let code := fun (p : ℕ × Option I × Option K) =>
    Finsupp.single (none : Option (I ⊕ K)) p.1 + (p.2.1.elim 0 fun i => Finsupp.single (L i) 1) +
      (p.2.2.elim 0 fun k => Finsupp.single (R k) 1)
  have inj : Function.Injective code := by
    rintro ⟨n,i,j⟩ ⟨m,k,l⟩ e
    have e0 := DFunLike.congr_fun e none
    have e1 (u : I) := DFunLike.congr_fun e (L u)
    have e2 (v : K) := DFunLike.congr_fun e (R v)
    have h0 : n = m := by
      cases i <;> cases j <;> cases k <;> cases l <;>
        simpa [code, L, R, Finsupp.single_apply] using e0
    have h1 : i = k := by
      cases i with
      | none =>
        cases k with
        | none => rfl
        | some a =>
           specialize e1 a
           cases j <;> cases l <;> simp [code,L,R] at e1
      | some a =>
        specialize e1 a
        cases k with
        | none => cases j <;> cases l <;> simp [code,L,R] at e1
        | some b =>
          by_contra h
          have ne : b ≠ a := fun x => h (congrArg some x.symm)
          cases j <;> cases l <;> simp [code,L,R,Ne.symm ne] at e1
    subst k
    have h2 : j = l := by
      cases j with
      | none =>
        cases l with
        | none => rfl
        | some a =>
           specialize e2 a
           cases i <;> simp [code,L,R] at e2
      | some a =>
        specialize e2 a
        cases l with
        | none => cases i <;> simp [code,L,R] at e2
        | some b =>
          by_contra h
          have ne : b ≠ a := fun x => h (congrArg some x.symm)
          cases i <;> simp [code,L,R,Ne.symm ne] at e2
    rw [h0,h2]
  
  let f : ℕ × Option I × Option K → ℚ
    | (n,none,none) => c n
    | (n,some i,none) => u n i
    | (n,none,some j) => v n j
    | (n,some i,some j) => w n i j
  have hf (m) (e : g < Finsupp.degree m) : Function.extend code f 0 m = 0 := by
    by_cases h : ∃ a : ℕ × Option I × Option K, code a = m
    · obtain ⟨⟨n,(_|i),(_|j)⟩,rfl⟩ := h <;> rw [inj.extend_apply] <;>
        simp [code] at e
      · exact hc n e
      · exact hv n (by omega) j
      · exact hu n (by omega) i
      · exact hw n (by omega) i j
    · exact Function.extend_apply' _ _ _ h
  obtain ⟨τ,e⟩ := interpolate g _ hf
  let J := idealOfVars (Option (I ⊕ K)) ℚ
  let π := Ideal.Quotient.mkₐ ℚ (J^(g+1))
  let M := Ideal.map π J
  have mem (s : Option (I ⊕ K)) : π (X s) ∈ M :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self s))
  have nilp : M^(g+1) = ⊥ := by
    unfold M
    rw [← Ideal.map_pow]
    apply bot_unique
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change Ideal.Quotient.mk _ p = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  refine ⟨_,inferInstance,inferInstance,M,π (X none),τ,
    (fun i => ⟨_,mem (L i)⟩),(fun j => ⟨_,mem (R j)⟩),mem _,nilp,?_⟩
  intro n
  have h (a : Option I) (b : Option K) :
      τ (π (monomial (code (n,a,b)) 1)) = f (n,a,b) :=
    (e _).trans (inj.extend_apply _ _ _)
  refine ⟨?_,fun i => ?_,fun j => ?_,fun i j => ?_⟩
  · rw [← map_pow,X_pow_eq_monomial]
    simpa [code,f] using h none none
  · rw [mul_comm,← map_pow,← map_mul,X_pow_eq_monomial,X,monomial_mul_monomial,one_mul]
    simpa [code,f] using h (some i) none
  · rw [mul_comm,← map_pow,← map_mul,X_pow_eq_monomial,X,monomial_mul_monomial,one_mul]
    simpa [code,f] using h none (some j)
  · rw [mul_comm,← mul_assoc,← map_pow,← map_mul,← map_mul,
      X_pow_eq_monomial,X,X,monomial_mul_monomial,monomial_mul_monomial,one_mul,one_mul]
    simpa [code,f] using h (some i) (some j)

open Module
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
lemma linear_basis (b : Basis I ℚ V) (f : V → ℚ) (h : V →ₗ[ℚ] ℚ)
    (add : ∀ x y, f (x+y) = f x + f y)
    (smul : ∀ r : ℚ, ∀ x, f (r • x) = r * f x)
    (e : ∀ i, f (b i) = h (b i)) (x : V) : f x = h x := by
  let l : V →ₗ[ℚ] ℚ := {toFun := f, map_add' := add, map_smul' := smul}
  exact DFunLike.congr_fun (show l = h from b.ext e) x

theorem moments (g : ℕ) (c : ℕ → ℚ) (u : ℕ → V →ₗ[ℚ] ℚ)
    (v : ℕ → W →ₗ[ℚ] ℚ) (w : ℕ → V →ₗ[ℚ] W →ₗ[ℚ] ℚ)
    (hc : ∀ n, g < n → c n = 0)
    (hu : ∀ n, g < n+1 → u n = 0)
    (hv : ∀ n, g < n+1 → v n = 0)
    (hw : ∀ n, g < n+2 → w n = 0) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℚ B) (M : Ideal B) (z : B)
      (τ : B →ₗ[ℚ] ℚ) (U : V →ₗ[ℚ] ↥M) (Y : W →ₗ[ℚ] ↥M),
      z ∈ M ∧ M^(g+1) = ⊥ ∧ ∀ n, τ (z^n) = c n ∧
      (∀ a, τ ((U a).val * z^n) = u n a) ∧
      (∀ b, τ ((Y b).val * z^n) = v n b) ∧
      (∀ a b, τ ((U a).val * (Y b).val * z^n) = w n a b) := by
  let I := Module.Free.ChooseBasisIndex ℚ V
  let K := Module.Free.ChooseBasisIndex ℚ W
  let b : Basis I ℚ V := Module.Free.chooseBasis ℚ V
  let d : Basis K ℚ W := Module.Free.chooseBasis ℚ W
  obtain ⟨B,ringB,algB,M,z,τ,X,Y,hz,hm,E⟩ := encode g c (fun n i => u n (b i)) (fun n j => v n (d j))
    (fun n i j => w n (b i) (d j)) hc
    (fun n h i => by rw [hu n h]; rfl)
    (fun n h j => by rw [hv n h]; rfl)
    (fun n h i j => by rw [hw n h]; rfl)
  let U := b.constr ℚ X
  let Z := d.constr ℚ Y
  have eu (i : I) : U (b i) = X i := by simp [U]
  have ey (j : K) : Z (d j) = Y j := by simp [Z]
  refine ⟨B,ringB,algB,M,z,τ,U,Z,hz,hm,?_⟩
  intro n
  obtain ⟨c₀,u₀,v₀,w₀⟩ := E n
  refine ⟨c₀,?_,?_,?_⟩
  · refine linear_basis b _ _ ?_ ?_ ?_
    · intros; simp [add_mul]
    · intros; simp
    · intro i; rw [eu]; exact u₀ i
  · refine linear_basis d _ _ ?_ ?_ ?_
    · intros; simp [add_mul]
    · intros; simp
    · intro j; rw [ey]; exact v₀ j
  · intro a l
    refine linear_basis b (fun a => τ ((U a).val * (Z l).val * z ^ n)) ((w n).flip l) ?_ ?_ ?_ a
    · intros; simp [add_mul]
    · intros; simp
    · intro i
      refine linear_basis d (fun l => τ ((U (b i)).val * (Z l).val * z ^ n)) (w n (b i)) ?_ ?_ ?_ l
      · intros; simp [mul_add, add_mul]
      · intros; simp
      · intro j; rw [eu,ey]; exact w₀ i j

lemma splitter (a : V →ₗ[ℚ] ℚ) : ∃ x, ∀ v, a (v - a v • x) = 0 := by
  by_cases h : ∀ x, a x = 0
  · exact ⟨0,fun _ => h _⟩
  push Not at h
  obtain ⟨x,hx⟩ := h
  exact ⟨(a x)⁻¹ • x,fun v => by simp [hx]⟩

/-- The next coefficient is constrained exactly on the product of the kernels. -/
theorem tangent (a : V →ₗ[ℚ] ℚ) (b : W →ₗ[ℚ] ℚ) (T : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) :
    (∀ v f, a v = 0 → b f = 0 → T v f = 0) ↔
    ∃ (U : V →ₗ[ℚ] ℚ) (Y : W →ₗ[ℚ] ℚ), ∀ v f, T v f = b f * U v + a v * Y f := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := splitter a
    obtain ⟨y,hy⟩ := splitter b
    refine ⟨T.flip y - T x y • a, T x, ?_⟩
    intro v f
    have e := h _ _ (hx v) (hy f)
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.flip_apply,smul_eq_mul] at e ⊢
    linear_combination e
  · rintro ⟨U,Y,h⟩ v f hv hf
    rw [h,hv,hf,zero_mul,zero_mul,add_zero]

variable {B : Type} [CommRing B] [Algebra ℚ B]
lemma expand (τ : B →ₗ[ℚ] ℚ) (z w : B) (t : ℕ) :
  τ (w * (1+z)^t) = ∑ i ∈ Finset.range (t+1), (t.choose i : ℚ) * τ (w*z^i) := by
  rw [add_comm,add_pow,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow,mul_one,← mul_assoc,mul_comm _ (t.choose i : B),← nsmul_eq_mul,map_nsmul,
    nsmul_eq_mul]

lemma mix (τ : B →ₗ[ℚ] ℚ) (z x y : B) (a b : ℚ) (n : ℕ) :
    τ ((algebraMap ℚ B a + x)*(algebraMap ℚ B b + y)*z^n) =
      a*b*τ (z^n) + b*τ (x*z^n) + a*τ (y*z^n) + τ (x*y*z^n) := by
  have e : (algebraMap ℚ B a + x)*(algebraMap ℚ B b + y)*z^n =
     (a*b) • z^n + b • (x*z^n) + a • (y*z^n) + x*y*z^n := by
    simp only [Algebra.smul_def,map_mul]; ring
  rw [e,map_add,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

set_option maxHeartbeats 1000000 in
theorem recognize (a : V →ₗ[ℚ] ℚ) (b : W →ₗ[ℚ] ℚ) (g : ℕ) (c : ℕ → ℚ)
    (P : ℕ → V →ₗ[ℚ] W →ₗ[ℚ] ℚ)
    (ct : c g ≠ 0) (hc : ∀ n, g < n → c n = 0)
    (hP : ∀ n, g < n → P n = 0)
    (ht : ∀ v f, P g v f = a v * b f * c g)
    (htan : ∀ n, g = n+1 → ∀ v f, a v = 0 → b f = 0 → P n v f = 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (M : Ideal A) (z : A)
      (τ : A →ₗ[ℚ] ℚ) (X : V →ₗ[ℚ] ↥M) (Z : W →ₗ[ℚ] ↥M),
      let N := fun (r : ℕ → ℚ) (t : ℕ) => ∑ i ∈ Finset.range (t+1), (t.choose i : ℚ) * r i
      z ∈ M ∧ M^(g+1) = ⊥ ∧ τ (z^g) ≠ 0 ∧
      (∀ t d, τ (algebraMap ℚ A d * (1+z)^t) = d*N c t) ∧
      ∀ t v f, τ ((algebraMap ℚ A (a v)+(X v).val)*(algebraMap ℚ A (b f)+(Z f).val)*(1+z)^t) =
        N (fun i => P i v f) t := by
  let outer (s : V →ₗ[ℚ] ℚ) (r : W →ₗ[ℚ] ℚ) : V →ₗ[ℚ] W →ₗ[ℚ] ℚ :=
    LinearMap.mk₂ ℚ (fun v f => s v * r f)
      (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
      (by intros; simp [mul_add]) (by intros; simp; ring)
  have val (s : V →ₗ[ℚ] ℚ) (r : W →ₗ[ℚ] ℚ) (v : V) (f : W) :
      outer s r v f = s v * r f := rfl
  let R := fun n => P n - c n • outer a b
  have h : ∀ n, ∃ (U : V →ₗ[ℚ] ℚ) (Y : W →ₗ[ℚ] ℚ),
      (g<n+1 → U = 0 ∧ Y = 0) ∧
      (g<n+2 → ∀ v f, R n v f = b f * U v + a v * Y f) := by
    intro n
    by_cases he : g = n+1
    · obtain ⟨U,Y,h⟩ := (tangent a b (R n)).mp fun v f hv hf => by simp [val,R,hv,htan n he v f hv hf]
      exact ⟨U,Y,fun _ => by omega,fun _ => h⟩
    refine ⟨0,0,fun _ => ⟨rfl,rfl⟩,fun i v f => ?_⟩
    by_cases eq : g = n
    · subst n; simp [val,R,ht]; ring
    have lt : g < n := by omega
    simp [R,hP n lt,hc n lt]
  choose U Y e using h
  let w := fun n => R n - outer (U n) b - outer a (Y n)
  have hw : ∀ n, g<n+2 → w n = 0 := by
    intro n hn
    refine LinearMap.ext fun v => LinearMap.ext fun f => ?_
    simp [val,w,(e n).2 hn]
    ring
  obtain ⟨A,ra,aa,M,z,τ,X,Z,hz,hm,ev⟩ :=
    moments g c U Y w hc (fun n hn => ((e n).1 hn).1) (fun n hn => ((e n).1 hn).2) hw
  refine ⟨A,ra,aa,M,z,τ,X,Z,hz,hm,(ev g).1.trans_ne ct,?_,?_⟩
  · intro t d
    rw [← Algebra.smul_def, map_smul,smul_eq_mul]
    have h := expand τ z 1 t
    simp only [one_mul] at h
    rw [h]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg _ (ev i).1
  · intro t v f
    rw [expand]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨ec,eu,ey,ew⟩ := ev i
    rw [mix,ec,eu,ey,ew]
    apply congrArg (fun x => (t.choose i : ℚ) * x)
    simp [w,R,val]
    ring

end OrderedMoments

open OMA.S_wp_hodge_conjecture Set Finsupp Module
open FundamentalGroup
open _root_.stdSimplex (continuous_map)
open Abelianization (of)
open OrderedMoments
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n d X, SmoothProj n d X → 2≤d → (∀ o : ↥X, ∀ a : Abelianization (FundamentalGroup ↥X o), IsOfFinOrder a) → ∀ k ≤ d,
  let a:=2*(d-k)
  let b:=2*k
  let m:=a+b
  let D:=fun j=>Dual ℚ (Chain j (HSpace n))
  let Z:=fun j (v:D j)=>∀ c, ChainIn X c → v (boundary j c)=0
  let I:=fun j (h:Fin (j+1)→Fin (m+1))=>(⟨_root_.stdSimplex.map h,continuous_map h⟩:C(BarySimplex j,BarySimplex m))
  let P:=fun (E:Type) [TopologicalSpace E] (F G:C(E,HSpace n)) (v:D a) (f:D b)=>
    linearCombination ℚ (fun s:Simplex m E=>
      v (single (F.comp (s.comp (I a fun i=>⟨i.val,by omega⟩))) 1) *
      f (single (G.comp (s.comp (I b fun i=>⟨a+i.val,by omega⟩))) 1))
  let p:=P _ (.id _) (.id _)
  ∃ u:Chain m (HSpace n), ChainIn X u ∧ IsCycle u ∧ (¬∃ c, ChainIn X c ∧ boundary m c=u) ∧
  ∃ e:Chain b (HSpace n), ChainIn X e ∧ IsSmoothChain e ∧ IsCycle e ∧
  (∀ η, OffDiagonalTest X d k η → period η e=0) ∧ ∃ l:D b, Z b l ∧ l e≠0 ∧
  ∀ t:ℕ, let r:=t+2
  let E:=Fin r→HSpace n
  let F:=fun i:Fin r=>(⟨fun x=>x i,continuous_apply i⟩:C(E,HSpace n))
  ∃ (S:Set E) (h:∀ x∈S,∀ i,x i∈X), (∀ x∈S,∀ σ:Equiv.Perm (Fin r),x ∘ σ∈S) ∧
  (∃ (N:ℕ) (h:Fin (N+1)≃(Fin r→Fin (n+1))), SmoothProj N d
    ((fun x:E=>fun ij=>∏ i,x i (h ij.1 i,h ij.2 i)) '' S)) ∧
  (∀ i j,∃ x∈S,x i=x j) ∧
  (∀ (b:↥S) (o:↥X) (u:∀i,Path (⟨b.val i,h _ b.property i⟩:↥X) o),
    let G:=FundamentalGroup ↥X o
    let f:=fun x:FundamentalGroup ↥S b=>fun i=>
      fundamentalGroupMulEquivOfPath (u i)
        (FundamentalGroup.map (⟨fun z:↥S=>⟨z.val i,h _ z.property i⟩,((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩:C(↥S,↥X)) b x)
    Function.Bijective f) ∧
  ∃ z:Chain m E, ChainIn S z ∧ IsCycle z ∧
  ∀ v f, Z a v → Z b f →
    ∀ c i,(r:ℚ)*P E (F c) (F i) v f z =
    if c=i then p v f u else p v l u * f e

def H2 : Prop :=
  ∀ n d X, SmoothProj n d X→2≤d→(∃ o:↥X,∃ a:Abelianization (FundamentalGroup ↥X o),¬IsOfFinOrder a)→∀ k≤d,
  let N:=fun (c:ℕ→ℚ) (t:ℕ)=>∑ i∈Finset.range (t+1),(t.choose i:ℚ)*c i
  let a:=2*(d-k)
  let b:=2*k
  let m:=a+b
  let Y:=HSpace n
  let D:=fun j=>Dual ℚ (Chain j Y)
  let Z:=fun j (v:D j)=>∀ c, ChainIn X c→v (boundary j c)=0
  let I:=fun j (h:Fin (j+1)→Fin (m+1))=>(⟨_root_.stdSimplex.map h,continuous_map h⟩:C(BarySimplex j,BarySimplex m))
  let P:=fun (E:Type) [TopologicalSpace E] (F G:C(E,Y)) (v:D a) (f:D b)=>
    linearCombination ℚ (fun s:Simplex m E=>
      v (single (F.comp (s.comp (I a fun i=>⟨i.val,by omega⟩))) 1) *
      f (single (G.comp (s.comp (I b fun i=>⟨a+i.val,by omega⟩))) 1))
  let p:=P _ (.id _) (.id _)
  ∃ u:Chain m Y, ChainIn X u∧IsCycle u∧(¬∃ c, ChainIn X c∧boundary m c=u)∧
  ∃ e:Chain b Y, ChainIn X e∧IsSmoothChain e∧IsCycle e∧
  (∀ η, OffDiagonalTest X d k η→period η e=0)∧∃ l:D b, Z b l∧l e≠0∧
  ∃ (t₀:ℕ) (g:ℕ) (C:ℕ→ℚ) (R:ℕ→D a →ₗ[ℚ] D b →ₗ[ℚ] ℚ),
  C g≠0∧(∀ j, g<j→C j=0)∧(∀ j, g<j→R j=0)∧
  (∀ v f, R g v f=p v l u*f e*C g)∧
  (∀ j, g=j+1→∀ v f, p v l u=0→f e=0→R j v f=0)∧
  ∀ t≥t₀, let r:=t+2
  let E:=Fin r→Y
  let F:=fun i:Fin r=>(⟨fun x=>x i,continuous_apply i⟩:C(E,Y))
  ∃ (S:Set E) (h:∀ x∈S,∀ i,x i∈X), (∀ x∈S,∀ σ:Equiv.Perm (Fin r),x ∘ σ∈S)∧
  (∃ (N:ℕ) (h:Fin (N+1)≃(Fin r→Fin (n+1))), SmoothProj N d
    ((fun x:E=>fun ij=>∏ i,x i (h ij.1 i,h ij.2 i)) '' S))∧
  (∀ i j,∃ x∈S,x i=x j)∧
  (∀ (b:↥S) (o:↥X) (u:∀i,Path (⟨b.val i,h _ b.property i⟩:↥X) o),
    let f:=fun x:FundamentalGroup ↥S b=>fun i=>
      fundamentalGroupMulEquivOfPath (u i)
        (FundamentalGroup.map (⟨fun z:↥S=>⟨z.val i,h _ z.property i⟩,((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩:C(↥S,↥X)) b x)
    Function.Injective f∧∀ x,x∈range f ↔ IsOfFinOrder (∏i,of (x i)))∧
  ∃ z:Chain m E, ChainIn S z∧IsCycle z∧
  ∀ v f, Z a v→Z b f →
    ∀ c i,(r:ℚ)*P E (F c) (F i) v f z =
    if c=i then (p v f u)*N C (t+1) else N (fun j => R j v f) t

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro full infinite n d X sv hd k hk
  by_cases h : ∃ o : ↥X, ∃ a : Abelianization (FundamentalGroup ↥X o), ¬IsOfFinOrder a
  · let a := 2*(d-k)
    let b := 2*k
    let m := a+b
    let D := fun j => Dual ℚ (Chain j (HSpace n))
    let I:=fun j (h:Fin (j+1)→Fin (m+1))=>(⟨_root_.stdSimplex.map h,continuous_map h⟩:C(BarySimplex j,BarySimplex m))
    obtain ⟨u,iu,cu,nu,e,ie,se,ce,pe,l,cl,nl,t₀,g,C,R,top,hc,hr,ht,hk2,all⟩ := infinite n d X sv hd h k hk
    let A : D a →ₗ[ℚ] ℚ := {
      toFun := fun v => linearCombination ℚ (fun s:Simplex m (HSpace n) =>
        v (single ((ContinuousMap.id _).comp (s.comp (I a fun i=>⟨i.val,by omega⟩))) 1) *
        l (single ((ContinuousMap.id _).comp (s.comp (I b fun i=>⟨a+i.val,by omega⟩))) 1)) u
      map_add' := by intros; simp [D,Module.Dual,LinearMap.add_apply,linearCombination_apply,Finsupp.sum,add_mul,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp [D,Module.Dual,LinearMap.smul_apply,linearCombination_apply,Finsupp.sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring }
    let B : D b →ₗ[ℚ] ℚ := {toFun := fun f => f e, map_add' := by intros; rfl, map_smul' := by intros; rfl}

    obtain ⟨T,ra,aa,J,q,τ,U,V,hq,hj,top,diag,off⟩ := recognize A B g C R top hc hr ht hk2
    refine ⟨u,iu,cu,nu,e,ie,se,ce,pe,l,cl,nl,g,t₀,T,ra,aa,J,q,τ,U,V,hq,hj,top,?_⟩
    intro t ht
    obtain ⟨S,h,pm,sm,meet,pi,z,hz,cz,formula⟩ := all t ht
    refine ⟨S,h,pm,sm,meet,pi,z,hz,cz,?_⟩
    intro v f cv cf c i
    refine (formula v f cv cf c i).trans ?_
    by_cases eq : c = i
    · rw [ite_eq_left eq,ite_eq_left eq]
      exact (diag _ _).symm
    · rw [ite_eq_right eq,ite_eq_right eq]
      exact (off t v f).symm
  have tors : ∀ o : ↥X, ∀ a : Abelianization (FundamentalGroup ↥X o), IsOfFinOrder a :=
    fun o a => Classical.byContradiction fun no => h ⟨o,a,no⟩
  obtain ⟨u,iu,cu,nu,e,ie,se,ce,pe,l,cl,nl,all⟩ := full n d X sv hd tors k hk
  refine ⟨u,iu,cu,nu,e,ie,se,ce,pe,l,cl,nl,0,0,ℚ,inferInstance,inferInstance,⊥,0,
    LinearMap.id,0,0,by simp,by simp,by simp,?_⟩
  intro t _
  obtain ⟨S,b,st,sm,co,bij,z,iz,cz,formula⟩ := all t
  refine ⟨S,b,st,sm,co,?_,z,iz,cz,?_⟩
  · intro x o v
    exact ⟨(bij x o v).1,fun y => ⟨fun _ => tors o _,fun _ => (bij x o v).2 y⟩⟩
  · intro v w hv hw i j
    simpa using formula v w hv hw i j

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
end

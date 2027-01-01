import OMAStatements.S_mo_326179_c2

open OMA.S_mo_326179_c2 Finset Finset.HasAntidiagonal

namespace Flattening

variable {F A B C : Type} [AddCommGroup F] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
/-- The coefficient of the quadratic term at order ℏⁿ⁺². -/
private def curvatureTerm (D : Calculus F A B C) (a : ℕ → A) (n : ℕ) : B :=
  ∑ p ∈ antidiagonal n, D.mul (a p.1) (a p.2)

private def Solves (D : Calculus F A B C) (a : ℕ → A) : Prop :=
  D.d (a 0) = 0 ∧ ∀ n, D.d (a (n+1)) = -curvatureTerm D a n

private def Gauge (D : Calculus F A B C) (a : ℕ → A) : Prop :=
  ∀ n, ∃ f, a (n+1) = D.c₀ f

variable (D : Calculus F A B C) (H : Hodge D)

/- Both sides sum over i + j + k = n. Peel off the face i = 0. -/
private theorem regroup (n : ℕ) (f : ℕ → ℕ → ℕ → C) :
    (∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, f q.1 q.2 p.2) =
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2, f p.1 q.1 q.2 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ
      (f := fun p => ∑ q ∈ antidiagonal p.2, f p.1 q.1 q.2)]
    simp only [Finset.Nat.sum_antidiagonal_succ, sum_add_distrib, Finset.Nat.antidiagonal_zero,
      sum_singleton]
    rw [ih (fun i j k => f (i+1) j k), add_assoc]

private theorem applySum {ι : Type} (s : Finset ι) (f : ι → A →+ C) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (AddMonoidHom.eval a) f s

private theorem triple (a : ℕ → A) (n : ℕ) :
    (∑ p ∈ antidiagonal n, D.left (curvatureTerm D a p.1) (a p.2)) =
    ∑ p ∈ antidiagonal n, D.right (a p.1) (curvatureTerm D a p.2) := by
  simp only [curvatureTerm, map_sum, applySum, D.assoc]
  exact regroup n (fun i j k => D.right (a i) (D.mul (a j) (a k)))

/- The Bianchi identity at the next order uses only lower curvature equations. -/
private theorem closed (a : ℕ → A) (ha : D.d (a 0) = 0) (n : ℕ)
    (prev : ∀ i < n, D.d (a (i+1)) = -curvatureTerm D a i) :
    D.d₂ (curvatureTerm D a n) = 0 := by
  unfold curvatureTerm
  rw [map_sum]
  simp only [D.deriv, sum_sub_distrib, sub_eq_zero]
  cases n with
  | zero => simp [ha]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ'
      (f := fun p => D.right (a p.1) (D.d (a p.2)))]
    simp only [ha, map_zero, AddMonoidHom.zero_apply, zero_add]
    calc
      _ = -(∑ p ∈ antidiagonal n, D.left (curvatureTerm D a p.1) (a p.2)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun p hp => ?_
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [prev p.1 (by omega), map_neg, AddMonoidHom.neg_apply]
      _ = _ := by
        rw [triple D a n, ← sum_neg_distrib]
        refine sum_congr rfl fun p hp => ?_
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [prev p.2 (by omega), map_neg]

private noncomputable def series (η : A) : ℕ → A
  | 0 => η
  | n+1 => -H.h₂ (∑ p ∈ (antidiagonal n).attach,
      D.mul (series η p.val.1) (series η p.val.2))
termination_by n => n
decreasing_by
  all_goals
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp p.property
    omega

private theorem step (η : A) (n : ℕ) :
    series D H η (n+1) = -H.h₂ (curvatureTerm D (series D H η) n) := by
  rw [series, curvatureTerm, ← Finset.sum_attach (antidiagonal n)]

/- A closed, dᶜ-closed two-form with vanishing projection has a preferred
primitive in im dᶜ. This is the required degree of the ddᶜ lemma. -/
private theorem primitive (b : B) (hd : D.d₂ b = 0) (hc : D.c₂ b = 0)
    (hp : H.P₂ b = 0) :
    D.d (-H.h₂ b) = -b ∧ ∃ f, -H.h₂ b = D.c₀ f := by
  have h := H.split₂ b
  rw [hd, map_zero, hp, add_zero, add_zero] at h
  have g := H.mixed₂ b
  rw [hc, map_zero, add_zero] at g
  have t := H.splitC (H.h₂ b)
  rw [g, map_zero, H.Ph, add_zero, add_zero] at t
  exact ⟨by rw [map_neg, h], -H.k₁ (H.h₂ b), by rw [map_neg, t]⟩

include H in
private theorem obstruction (η : A) (hc : D.c η = 0)
    (hex : ∃ β, D.d β = D.mul η η) (a : ℕ → A) (ha : a 0 = η) (n : ℕ)
    (prev : ∀ i < n, ∃ f, a (i+1) = D.c₀ f) :
    D.c₂ (curvatureTerm D a n) = 0 ∧ H.P₂ (curvatureTerm D a n) = 0 := by
  have ca : ∀ i ≤ n, D.c (a i) = 0 := by
    rintro (_ | i) hi
    · rw [ha, hc]
    · obtain ⟨f,hf⟩ := prev i hi
      rw [hf, D.squareC]
  constructor
  · rw [curvatureTerm, map_sum]
    refine sum_eq_zero fun p hp => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [D.derivC, ca p.1 (by omega), ca p.2 (by omega), map_zero,
      AddMonoidHom.zero_apply, map_zero, sub_zero]
  · rw [curvatureTerm, map_sum]
    refine sum_eq_zero fun ⟨i,j⟩ hp => ?_
    have h : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    change H.P₂ (D.mul (a i) (a j)) = 0
    cases i with
    | zero =>
      cases j with
      | zero =>
        obtain ⟨β,hβ⟩ := hex
        rw [ha, ← hβ, H.Pd]
      | succ j =>
        obtain ⟨f,hf⟩ := prev j (by omega)
        have t := H.Pc (D.af η f)
        rw [D.derivAF, hc, D.bf_zero, zero_sub, map_neg, neg_eq_zero] at t
        rw [ha, hf, t]
    | succ i =>
      obtain ⟨f,hf⟩ := prev i (by omega)
      have t := H.Pc (D.fa f (a j))
      rw [D.derivFA, ca j (by omega), D.fb_zero, add_zero] at t
      rw [hf, t]

include H in
private theorem construct (η : A) (hd : D.d η = 0) (hc : D.c η = 0)
    (hex : ∃ β, D.d β = D.mul η η) :
    ∃ a : ℕ → A, a 0 = η ∧ Solves D a ∧ Gauge D a := by
  let a := series D H η
  have ha : a 0 = η := by unfold a; rw [series]
  have h0 : D.d (a 0) = 0 := by rw [ha, hd]
  have aux : ∀ n, D.d (a (n+1)) = -curvatureTerm D a n ∧ ∃ f, a (n+1) = D.c₀ f := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have cl := closed D a h0 n (fun i hi => (ih i hi).1)
      obtain ⟨cc,pp⟩ := obstruction D H η hc hex a ha n (fun i hi => (ih i hi).2)
      have hs : a (n+1) = -H.h₂ (curvatureTerm D a n) := step D H η n
      rw [hs]
      exact primitive D H _ cl cc pp
  exact ⟨a, ha, ⟨h0, fun n => (aux n).1⟩, fun n => (aux n).2⟩

include H in
private theorem unique (a b : ℕ → A) (h0 : a 0 = b 0)
    (ha : Solves D a) (hb : Solves D b) (na : Gauge D a) (nb : Gauge D b) :
    a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      have eq : curvatureTerm D a n = curvatureTerm D b n := by
        refine sum_congr rfl fun p hp => ?_
        have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [ih p.1 (by omega), ih p.2 (by omega)]
      have hd := (ha.2 n).trans ((congrArg Neg.neg eq).trans (hb.2 n).symm)
      obtain ⟨f,hf⟩ := na n
      obtain ⟨g,hg⟩ := nb n
      rw [hf,hg] at hd ⊢
      have u := H.split₁ (D.c₀ f)
      have v := H.split₁ (D.c₀ g)
      rw [H.mixed₀, H.Pc₀, hd] at u
      rw [H.mixed₀, H.Pc₀] at v
      exact u.symm.trans v

open scoped Matrix.Norms.Elementwise Manifold

variable {M : Type} {m r k : ℕ} [TopologicalSpace M] [ChartedSpace (Coord m) M]
    {Ω : LocalForms M m 2 ℝ} {D H}
    (G : Geometry Ω r D H)

private theorem globalRep (P : Presentation M m r k A) (u : A) : GlobalForm (P.rep u) :=
  (P.full _).mp ⟨u, rfl⟩

private theorem rep_ext (P : Presentation M m r k A) (u v : A)
    (h : ∀ p x, x ∈ (chartAt (Coord m) p).target → P.rep u p x = P.rep v p x) :
    u = v := by
  apply P.faithful
  funext p x
  by_cases hx : x ∈ (chartAt (Coord m) p).target
  · exact h p x hx
  · rw [(globalRep P u).2.1 p x hx, (globalRep P v).2.1 p x hx]

private theorem two_ext (P : Presentation M m r 2 B) (u v : B)
    (h : ∀ p x, x ∈ (chartAt (Coord m) p).target →
      ∀ y z, P.rep u p x ![y,z] = P.rep v p x ![y,z]) : u = v := by
  refine rep_ext P u v fun p x hx => ?_
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
  rw [hw]
  exact h p x hx (w 0) (w 1)

private theorem dc_eq {u : LocalForms M m k (Mat r)}
    {v w : LocalForms M m (k+1) (Mat r)} (hv : IsDc u v) (hw : IsDc u w)
    (p : M) (x : Coord m) (hx : x ∈ (chartAt (Coord m) p).target) :
    v p x = w p x := by
  obtain ⟨s,hs,hs'⟩ := hv
  obtain ⟨t,ht,ht'⟩ := hw
  have hst : s = t := by
    funext q y
    apply ContinuousAlternatingMap.ext
    intro z
    rw [hs,ht]
  subst t
  apply ContinuousAlternatingMap.ext
  intro z
  have h := (hs' p x hx (fun i => (-Complex.I) • z i)).trans
    (ht' p x hx (fun i => (-Complex.I) • z i)).symm
  simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using h

private theorem isD_zero (u : A) : IsD (G.a.rep u) 0 ↔ D.d u = 0 := by
  constructor
  · intro h
    refine rep_ext G.b _ _ fun p x hx => ?_
    rw [G.d u p x hx, ← h p x hx, map_zero]
  · intro h p x hx
    rw [← G.d u p x hx, h, map_zero]

private theorem exact_iff (u : A) :
    ExactSquare (G.a.rep u) ↔ ∃ b, D.d b = D.mul u u := by
  constructor
  · rintro ⟨β,hβ,h⟩
    obtain ⟨b,rfl⟩ := (G.a.full β).mpr hβ
    refine ⟨b, two_ext G.b _ _ fun p x hx y z => ?_⟩
    rw [G.d b p x hx, G.wedge, h p x hx]
  · rintro ⟨b,h⟩
    refine ⟨G.a.rep b, globalRep G.a b, fun p x hx y z => ?_⟩
    rw [← G.d b p x hx, h, G.wedge]

private theorem flat_iff (a : ℕ → A) : Flat (fun n => G.a.rep (a n)) ↔ Solves D a := by
  constructor
  · rintro ⟨_,h0,h⟩
    refine ⟨(isD_zero G _).mp h0, fun n => two_ext G.b _ _ fun p x hx y z => ?_⟩
    rw [G.d _ p x hx, h n p x hx]
    simp only [curvatureTerm, map_neg, map_sum, Pi.neg_apply, Finset.sum_apply,
      ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply, G.wedge]
  · rintro ⟨h0,h⟩
    refine ⟨fun n => globalRep G.a _, (isD_zero G _).mpr h0, fun n p x hx y z => ?_⟩
    rw [← G.d _ p x hx, h n]
    simp only [curvatureTerm, map_neg, map_sum, Pi.neg_apply, Finset.sum_apply,
      ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply, G.wedge]

private theorem gauge_iff (a : ℕ → A) : Normalized (fun n => G.a.rep (a n)) ↔ Gauge D a := by
  constructor
  · intro h n
    obtain ⟨f,hf,hc⟩ := h n
    obtain ⟨u,rfl⟩ := (G.f.full f).mpr hf
    exact ⟨u, rep_ext G.a _ _ (dc_eq hc (G.c₀ u))⟩
  · intro h n
    obtain ⟨f,hf⟩ := h n
    refine ⟨G.f.rep f, globalRep G.f f, ?_⟩
    change IsDc (G.f.rep f) (G.a.rep (a (n+1)))
    rw [hf]
    exact G.c₀ f

private theorem lift_series (a : ℕ → LocalForms M m 1 (Mat r)) (h : Flat a) :
    ∃ b : ℕ → A, (fun n => G.a.rep (b n)) = a := by
  choose b hb using fun n => (G.a.full _).mpr (h.1 n)
  exact ⟨b, funext hb⟩

end Flattening

open Flattening

theorem OMA.solution : type_of% @OMA.S_mo_326179_c2.main := by
  intro m r M _ _ _ _ _ Ω _ data η hη
  obtain ⟨F,A,B,C,iF,iA,iB,iC,D,H,⟨G⟩⟩ := data
  obtain ⟨hg,hd,b,hb,prim⟩ := hη
  obtain ⟨u,rfl⟩ := (G.a.full η).mpr hg
  have hdu := (isD_zero G u).mp hd
  have hp : H.P₁ u = u := by
    refine (G.harmonic u).mpr ⟨hdu, fun p x hx => ?_⟩
    rw [dc_eq (G.c u) hb p x hx]
    exact prim p x hx
  have hc := H.cP u
  rw [hp] at hc
  rw [exact_iff G u]
  constructor
  · constructor
    · rintro ⟨a,ha,hf⟩
      obtain ⟨v,rfl⟩ := lift_series G a hf
      have h0 : v 0 = u := G.a.faithful ha
      have h := (flat_iff G v).mp hf
      refine ⟨-v 1, ?_⟩
      rw [map_neg, h.2 0, neg_neg]
      simp [curvatureTerm,h0]
    · intro hex
      obtain ⟨a,ha,hf,_⟩ := construct D H u hdu hc hex
      exact ⟨_, congrArg G.a.rep ha, (flat_iff G a).mpr hf⟩
  · intro hex
    obtain ⟨a,ha,hf,hn⟩ := construct D H u hdu hc hex
    refine ⟨fun n => G.a.rep (a n),
      ⟨congrArg G.a.rep ha, (flat_iff G a).mpr hf, (gauge_iff G a).mpr hn⟩, ?_⟩
    rintro z ⟨hz,hzf,hzn⟩
    obtain ⟨v,rfl⟩ := lift_series G z hzf
    have hv : v 0 = u := G.a.faithful hz
    have eq := Flattening.unique D H v a (hv.trans ha.symm)
      ((flat_iff G v).mp hzf) hf ((gauge_iff G v).mp hzn) hn
    subst v
    rfl

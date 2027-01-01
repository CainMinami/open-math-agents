import OMAStatements.S_mo_326179_c2

section
open OMA.S_mo_326179_c2 Finset HasAntidiagonal Nat

variable {F A B C : Type} [AddCommGroup F] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {D : Calculus F A B C} {H : Hodge D}

/- Both sides sum over i + j + k = n. Peel off the face i = 0. -/
theorem regroup (n : ℕ) (f : ℕ → ℕ → ℕ → C) :
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, f q.1 q.2 p.2 =
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2, f p.1 q.1 q.2 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih => simp [sum_antidiagonal_succ, sum_add_distrib, ih fun i => f (i+1), add_assoc]

/-- The coefficient of the quadratic term at order ℏⁿ⁺². -/
def curv (D : Calculus F A B C) (a : ℕ → A) (n : ℕ) : B :=
  ∑ p ∈ antidiagonal n, D.mul (a p.1) (a p.2)

noncomputable def series (H : Hodge D) (η : A) : ℕ → A
  | 0 => η
  | n+1 => -H.h₂ (∑ i : Fin (n+1), D.mul (series H η i) (series H η (n-i)))

open scoped Matrix.Norms.Elementwise
variable {M : Type} {m r k : ℕ} [TopologicalSpace M] [ChartedSpace (Coord m) M]
  {Ω : LocalForms M m 2 ℝ} (G : Geometry Ω r D H)

theorem rep_ext (P : Presentation M m r k A) (u v : A)
    (h : ∀ p x, x ∈ (chartAt (Coord m) p).target → P.rep u p x = P.rep v p x) : u = v := by
  apply P.faithful
  funext p x
  have g := fun u => (P.full (P.rep u)).mp ⟨u, rfl⟩
  by_cases hx : x ∈ (chartAt (Coord m) p).target
  · exact h p x hx
  · rw [(g u).2.1 p x hx, (g v).2.1 p x hx]

theorem dc_eq {u : LocalForms M m k (Mat r)} {v w : LocalForms M m (k+1) (Mat r)}
    (hv : IsDc u v) (hw : IsDc u w) (p : M) (x : Coord m)
    (hx : x ∈ (chartAt (Coord m) p).target) : v p x = w p x := by
  obtain ⟨s,hs,hs'⟩ := hv
  obtain ⟨t,ht,ht'⟩ := hw
  obtain rfl : s = t := by ext; rw [hs,ht]
  ext1 z
  simpa [smul_smul] using (hs' p x hx fun i => (-Complex.I) • z i).trans (ht' p x hx _).symm

theorem d_eq (b : A) (v : B) : D.d b = v ↔ ∀ p x, x ∈ (chartAt (Coord m) p).target → ∀ y z,
    extDeriv (G.a.rep b p) x ![y,z] = G.b.rep v p x ![y,z] := by
  refine ⟨fun h p x hx y z => by rw [← h, G.d b p x hx], fun h => rep_ext G.b _ _ fun p x hx => ?_⟩
  ext1 w
  rw [G.d b p x hx, show w = ![w 0,w 1] by ext1 i; fin_cases i <;> rfl]
  apply h p x hx

theorem flat_iff (a : ℕ → A) : Flat (fun n => G.a.rep (a n)) ↔
    IsD (G.a.rep (a 0)) 0 ∧ ∀ n, D.d (a (n+1)) = -curv D a n := by
  simp [Flat, d_eq G, curv, G.wedge, ← G.a.full]

theorem OMA.solution : type_of% @OMA.S_mo_326179_c2.main := by
  intro m r M _ _ _ _ _ Ω _ ⟨F,A,B,C,_,_,_,_,D,H,⟨G⟩⟩ η ⟨hg,hd,b,hb,prim⟩
  obtain ⟨u,rfl⟩ := (G.a.full η).mpr hg
  have hdu : D.d u = 0 := (d_eq G u 0).mpr fun p x hx y z => by simp [← hd p x hx]
  have hc : D.c u = 0 := (G.harmonic u).mpr
    ⟨hdu, fun p x hx => dc_eq (G.c u) hb p x hx ▸ prim p x hx⟩ ▸ H.cP u
  rw [show ExactSquare (G.a.rep u) ↔ ∃ b, D.d b = D.mul u u by
    simp [ExactSquare, d_eq G, G.wedge, ← G.a.full]]
  have key : (∃ b, D.d b = D.mul u u) → ∃! a, a 0 = G.a.rep u ∧ Flat a ∧ Normalized a := by
    intro ⟨β,hβ⟩
    let a := series H u
    have ha : a 0 = u := by simp [a, series]
    have hs : ∀ n, a (n+1) = -H.h₂ (curv D a n) := fun n => by
      simp only [a, series, curv, sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
    have aux : ∀ n, D.d (a (n+1)) = -curv D a n ∧ ∃ f, a (n+1) = D.c₀ f := by
      refine fun n => n.strong_induction_on fun n ih => ?_
      have ca : ∀ i ≤ n, D.c (a i) = 0 := fun
        | 0, _ => ha ▸ hc
        | i+1, hi => let ⟨_,hf⟩ := (ih i hi).2; hf ▸ D.squareC _
      have cl : D.d₂ (curv D a n) = 0 := by
        simp only [curv, map_sum, D.deriv, sum_sub_distrib, sub_eq_zero]
        rcases n with _|n
        · simp [ha, hdu]
        rw [sum_antidiagonal_succ, sum_antidiagonal_succ']
        simp +contextual [ha, hdu, ih, antidiagonal.fst_le, antidiagonal.snd_le, curv, D.assoc]
        exact regroup n fun i j k => D.right (a i) (D.mul (a j) (a k))
      have cc : D.c₂ (curv D a n) = 0 := by
        simp +contextual [curv, D.derivC, ca, antidiagonal.fst_le, antidiagonal.snd_le]
      have pp : H.P₂ (curv D a n) = 0 := by
        rw [curv, map_sum]
        exact sum_eq_zero fun
          | (0,0), _ => by simp [ha, ← hβ, H.Pd]
          | (0,j+1), h => by
            obtain ⟨f,hf⟩ := (ih j (by simp at h; omega)).2
            simpa [D.derivAF, hc, D.bf_zero, ha, hf] using H.Pc (D.af u f)
          | (i+1,j), h => by
            simp at h
            obtain ⟨f,hf⟩ := (ih i (by omega)).2
            simpa [D.derivFA, ca j (by omega), D.fb_zero, hf] using H.Pc (D.fa f (a j))
      rw [hs]
      generalize curv D a n = b at cl cc pp ⊢
      have h := H.split₂ b
      have g := H.mixed₂ b
      have t := H.splitC (H.h₂ b)
      simp [cl, pp, cc] at h g
      simp [g, H.Ph] at t
      exact ⟨by simp [h], -H.k₁ (H.h₂ b), by simp [t]⟩
    refine ⟨fun n => G.a.rep (a n), ⟨by simp only [ha],
      (flat_iff G a).mpr ⟨ha ▸ hd, fun n => (aux n).1⟩, fun n => ?_⟩, fun z ⟨hz,hzf,hzn⟩ => ?_⟩
    · obtain ⟨f,hf⟩ := (aux n).2
      exact ⟨_, (G.f.full _).mp ⟨f,rfl⟩, by simpa [hf] using G.c₀ f⟩
    choose v hv using fun n => (G.a.full _).mpr (hzf.1 n)
    obtain rfl : (fun n => G.a.rep (v n)) = z := funext hv
    have h := (flat_iff G v).mp hzf
    suffices v = a by rw [this]
    funext n
    refine n.strong_induction_on fun n ih => ?_
    rcases n with _|n
    · exact (G.a.faithful hz).trans ha.symm
    obtain ⟨f,hf,hc⟩ := hzn n
    obtain ⟨w,rfl⟩ := (G.f.full f).mpr hf
    rw [hs, ← map_neg, show curv D a n = curv D v n by
      simp +contextual [curv, ih, antidiagonal.fst_le, antidiagonal.snd_le], ← h.2 n,
      rep_ext G.a _ _ (dc_eq hc (G.c₀ w))]
    simpa [H.mixed₀, H.Pc₀] using (H.split₁ (D.c₀ w)).symm
  refine ⟨⟨fun ⟨a,ha,hf⟩ => ?_, fun h => (key h).exists.imp fun _ h => ⟨h.1,h.2.1⟩⟩, key⟩
  choose v hv using fun n => (G.a.full _).mpr (hf.1 n)
  obtain rfl : (fun n => G.a.rep (v n)) = a := funext hv
  exact ⟨-v 1, by simp [((flat_iff G v).mp hf).2, curv, G.a.faithful ha]⟩

end

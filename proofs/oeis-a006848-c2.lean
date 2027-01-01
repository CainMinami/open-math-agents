import OMAStatements.S_oeis_a006848_c2
open OMA.S_oeis_a006848_c2 Filter Topology
noncomputable section
private def M (a b c x y z : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![a,x,y], ![x,b,z], ![y,z,c]]

private lemma small (u v : ℝ) (h : 0 ≤ u) (k : u = 0 → v = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ u + t*v := by
  rcases h.eq_or_lt with e|e
  · simp [k e.symm, ← e]
  exact (show Continuous (fun t : ℝ => u + t*v) by fun_prop).continuousAt.eventually
    (le_mem_nhds (by simpa using e))

private def ok (a b c x y z : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
  a+x+y ≤ 1 ∧ b+x+z ≤ 1 ∧ c+y+z ≤ 1

private lemma fits (a b c x y z : ℝ) (h : ok a b c x y z) :
    feasible 3 (M a b c x y z) := by
  obtain ⟨ha,hb,hc,hx,hy,hz,h1,h2,h3⟩ := h
  simp [feasible, M, Fin.forall_fin_succ, Fin.sum_univ_three]
  grind

set_option maxHeartbeats 1200000 in
private lemma rigid {a b c x y z : ℝ} (h : vertex 3 (M a b c x y z))
    (o : ok a b c x y z) (d e f p q r : ℝ)
    (ha : a = 0 → d = 0) (hb : b = 0 → e = 0) (hc : c = 0 → f = 0)
    (hx : x = 0 → p = 0) (hy : y = 0 → q = 0) (hz : z = 0 → r = 0)
    (h1 : a+x+y = 1 → d+p+q = 0) (h2 : b+x+z = 1 → e+p+r = 0)
    (h3 : c+y+z = 1 → f+q+r = 0) :
    d = 0 ∧ e = 0 ∧ f = 0 ∧ p = 0 ∧ q = 0 ∧ r = 0 := by
  obtain ⟨A,B,C,X,Y,Z,U,V,W⟩ := o
  let g := fun t : ℝ => M (a+t*d) (b+t*e) (c+t*f) (x+t*p) (y+t*q) (z+t*r)
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), feasible 3 (g t) := by
    filter_upwards [small a d A ha, small b e B hb, small c f C hc,
      small x p X hx, small y q Y hy, small z r Z hz,
      small (1-(a+x+y)) (-(d+p+q)) (by linarith) (by intro i; rw [h1 (by linarith), neg_zero]),
      small (1-(b+x+z)) (-(e+p+r)) (by linarith) (by intro i; rw [h2 (by linarith), neg_zero]),
      small (1-(c+y+z)) (-(f+q+r)) (by linarith) (by intro i; rw [h3 (by linarith), neg_zero])]
      with t i j k l m n u v w
    exact fits _ _ _ _ _ _ ⟨i,j,k,l,m,n,by linarith only [u],by linarith only [v],by linarith only [w]⟩
  have ev' : ∀ᶠ t : ℝ in 𝓝 0, feasible 3 (g (-t)) :=
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by simpa using
      (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto).eventually ev
  obtain ⟨t,⟨ht,hs⟩,hn⟩ := (((ev.and ev').filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  have ne : t ≠ 0 := hn
  have E := h.2 (g t) (g (-t)) ht hs (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [g,M] <;> ring)
  simp [g,M, funext_iff, Fin.forall_fin_succ, ne] at E
  tauto

private lemma edges (x y z : ℝ) (X : 0 ≤ x) (Y : 0 ≤ y) (_Z : 0 ≤ z)
    (U : x+y ≤ 1) (V : x+z ≤ 1) (W : y+z ≤ 1)
    (H : ∀ p q r : ℝ, (x = 0 → p = 0) → (y = 0 → q = 0) → (z = 0 → r = 0) →
      (x+y = 1 → p+q = 0) → (x+z = 1 → p+r = 0) → (y+z = 1 → q+r = 0) →
      p = 0 ∧ q = 0 ∧ r = 0) :
    (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 0) ∨
    (x = 0 ∧ y = 1 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ z = 1) ∨
    (x = 1/2 ∧ y = 1/2 ∧ z = 1/2) := by
  have i := H 1 0 0
  have j := H 0 1 0
  have k := H 0 0 1
  have l := H 1 (-1) 0
  have m := H 1 0 (-1)
  have n := H 0 1 (-1)
  have t := H 1 1 (-1)
  have u := H 1 (-1) 1
  have v := H (-1) 1 1
  norm_num at i j k l m n t u v
  clear H
  grind

private def adj (a s : ℝ) := if a = 0 then 0 else -s

private lemma adjust {a x y s : ℝ} (h : x+y = 1 → s = 0)
    (e : a+x+y = 1) : adj a s + s = 0 := by
  unfold adj
  split <;> grind

private def candidates : List (Fin 3 → Fin 3 → ℝ) :=
  [M 0 0 0 0 0 0,
   M 0 0 0 0 0 1,
   M 0 0 0 0 1 0,
   M 0 0 0 1 0 0,
   M 0 0 1 0 0 0,
   M 0 0 1 1 0 0,
   M 0 1 0 0 0 0,
   M 0 1 0 0 1 0,
   M 0 1 1 0 0 0,
   M 1 0 0 0 0 0,
   M 1 0 0 0 0 1,
   M 1 0 1 0 0 0,
   M 1 1 0 0 0 0,
   M 1 1 1 0 0 0,
   M 0 0 0 (1/2) (1/2) (1/2)]

set_option maxHeartbeats 1000000 in
private lemma classify {a b c x y z : ℝ} (h : vertex 3 (M a b c x y z))
    (o : ok a b c x y z) : M a b c x y z ∈ candidates := by
  have R := rigid h o
  obtain ⟨A,B,C,X,Y,Z,U,V,W⟩ := o
  have da : a = 0 ∨ a+x+y = 1 := by
    by_contra! hn
    exact one_ne_zero (R 1 0 0 0 0 0 (by grind) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by grind) (by simp) (by simp)).1
  have db : b = 0 ∨ b+x+z = 1 := by
    by_contra! hn
    exact one_ne_zero (R 0 1 0 0 0 0 (by simp) (by grind) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by grind) (by simp)).2.1
  have dc : c = 0 ∨ c+y+z = 1 := by
    by_contra! hn
    exact one_ne_zero (R 0 0 1 0 0 0 (by simp) (by simp) (by grind) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by grind)).2.2.1
  have cases' := edges x y z X Y Z (by linarith) (by linarith) (by linarith) (by
    intro p q r i j k l m n
    exact (R (adj a (p+q)) (adj b (p+r)) (adj c (q+r)) p q r
      (by simp [adj] <;> grind) (by simp [adj] <;> grind) (by simp [adj] <;> grind) i j k
      (by intro w; rw [add_assoc]; exact adjust l w) (by intro w; rw [add_assoc]; exact adjust m w)
      (by intro w; rw [add_assoc]; exact adjust n w)).2.2.2)
  clear R h
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false]
  rcases cases' with h|h|h|h|h <;> grind

private lemma bound : a 3 ≤ 15 := by
  classical
  change Nat.card ↥{A | vertex 3 A} ≤ 15
  rw [Nat.card_coe_set_eq]
  have sub : {A | vertex 3 A} ⊆ (↑candidates.toFinset : Set _) := by
    intro A h
    change vertex 3 A at h
    obtain ⟨s,n,r⟩ := h.1
    have E : A = M (A 0 0) (A 1 1) (A 2 2) (A 0 1) (A 0 2) (A 1 2) := by
      funext i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact s _ _
    simp only [Fin.sum_univ_three] at r
    simp only [Finset.mem_coe, List.mem_toFinset]
    rw [E]
    apply classify (E ▸ h : vertex 3 (M (A 0 0) (A 1 1) (A 2 2) (A 0 1) (A 0 2) (A 1 2)))
    exact ⟨n _ _,n _ _,n _ _,n _ _,n _ _,n _ _,r 0,
      by linarith only [r 1,s 1 0],by linarith only [r 2,s 2 0,s 2 1]⟩
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [Set.ncard_coe_finset]
  exact (List.toFinset_card_le candidates).trans (show candidates.length ≤ 15 by decide)

open PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006848_c2.main) := by
  rintro ⟨hu, he⟩
  have nz := (isUnit_iff_constantCoeff.mp hu).ne_zero
  rw [← coeff_zero_eq_constantCoeff] at nz
  norm_num [f, coeff_mk] at nz
  have pos : (1 : ℚ) ≤ a 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz
  have eq :
      derivative ℚ f - (X^2 * derivative ℚ f + X^2 * derivative ℚ f) +
        X^4 * derivative ℚ f =
      f + f + X^1 * f + X^4 * f + X^5 * f - (X^3 * f + X^3 * f) -
        (X^2 * f + X^2 * f) := by
    convert he using 1 <;> ring
  have e0 := congrArg (coeff 0) eq
  have e1 := congrArg (coeff 1) eq
  have e2 := congrArg (coeff 2) eq
  simp only [map_add, map_sub, coeff_X_pow_mul', coeff_derivative] at e0 e1 e2
  norm_num [f, coeff_mk, Nat.factorial] at e0 e1 e2
  have b : (a 3 : ℚ) ≤ 15 := by exact_mod_cast bound
  linarith

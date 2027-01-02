import OMAStatements.S_mo_191451

/-!
The hyperplane `K = {u ∈ ℓ_∞^4 : u 0 + u 3 = u 1 + u 2}` (isometric to `ℓ_1^3`,
Hanner's octahedron space) is `4`-hyperconvex (any three pairwise intersecting balls
meet) but not `5`-hyperconvex.
-/

namespace OMA.P_mo_191451

lemma four (P Q S T r : Fin 3 → ℝ) (hc : ∀ i, P i + T i = Q i + S i)
    (hP : ∀ i j, P i - P j ≤ r i + r j) (hQ : ∀ i j, Q i - Q j ≤ r i + r j)
    (hS : ∀ i j, S i - S j ≤ r i + r j) (hT : ∀ i j, T i - T j ≤ r i + r j)
    (a b c d : Fin 3) (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
    P a - r a + (T b - r b) ≤ Q c + r c + (S d + r d) := by
  rcases h with h | h | h | h | h | h <;> subst h
  · linarith [hc a, hQ a c, hS a d]
  · linarith [hc a, hS a d, hT b a]
  · linarith [hc a, hQ a c, hT b a]
  · linarith [hc b, hP a b, hS b d]
  · linarith [hc b, hP a b, hQ b c]
  · linarith [hc c, hP a c, hT b c]

lemma pigeon : ∀ a b c d : Fin 3, a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  decide

lemma box (lo hi : Fin 4 → ℝ) (h : ∀ k, lo k ≤ hi k) (h1 : lo 0 + lo 3 ≤ hi 1 + hi 2)
    (h2 : lo 1 + lo 2 ≤ hi 0 + hi 3) :
    ∃ u : Fin 4 → ℝ, u 0 + u 3 = u 1 + u 2 ∧ ∀ k, lo k ≤ u k ∧ u k ≤ hi k := by
  let s := max (lo 0+lo 3) (lo 1+lo 2)
  have pair (i j : Fin 4) (hl : lo i + lo j ≤ s) (hh : s ≤ hi i + hi j) :
      ∃ x, (lo i ≤ x ∧ x ≤ hi i) ∧ (lo j ≤ s-x ∧ s-x ≤ hi j) := by
    refine ⟨max (lo i) (s-hi j), ?_⟩
    rw [max_def]
    split <;> constructor <;> constructor <;> linarith [h i,h j]
  obtain ⟨x,hx,hw⟩ := pair 0 3 (le_max_left _ _) (max_le (add_le_add (h 0) (h 3)) h2)
  obtain ⟨y,hy,hz⟩ := pair 1 2 (le_max_right _ _) (max_le h1 (add_le_add (h 1) (h 2)))
  refine ⟨![x,y,s-y,s-x],by simp,fun k => ?_⟩
  fin_cases k
  exacts [hx,hy,hz,hw]

lemma three (c : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ)
    (hc : ∀ i, c i 0 + c i 3 = c i 1 + c i 2) (hd : ∀ i j k, c i k - c j k ≤ r i + r j) :
    ∃ u : Fin 4 → ℝ, u 0 + u 3 = u 1 + u 2 ∧ ∀ i k, c i k - r i ≤ u k ∧ u k ≤ c i k + r i := by
  choose a ha using fun k => Finite.exists_max (fun i => c i k-r i)
  choose b hb using fun k => Finite.exists_min (fun i => c i k+r i)
  let lo k := c (a k) k-r (a k)
  let hi k := c (b k) k+r (b k)
  have mix (i j k l : Fin 4) (he : ∀ u, c u i + c u l = c u j + c u k) :
      lo i + lo l ≤ hi j + hi k :=
    four (fun u => c u i) (fun u => c u j) (fun u => c u k) (fun u => c u l) r he
      (fun u v => hd u v i) (fun u v => hd u v j) (fun u v => hd u v k) (fun u v => hd u v l)
      (a i) (a l) (b j) (b k) (pigeon _ _ _ _)
  obtain ⟨u,hu,hu'⟩ := box lo hi (fun k => by dsimp [lo,hi]; linarith [hd (a k) (b k) k])
    (mix 0 1 2 3 hc) (mix 1 0 3 2 fun i => (hc i).symm)
  exact ⟨u,hu,fun i k => ⟨(ha k i).trans (hu' k).1,(hu' k).2.trans (hb k i)⟩⟩

/-- The hyperplane `u 0 + u 3 = u 1 + u 2` in `ℓ_∞^4`. -/
def K : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {u | u 0 + u 3 = u 1 + u 2}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Pi.add_apply] at *
    linarith
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at *
    rw [← mul_add, ← mul_add, hx]

lemma mem_K (u : Fin 4 → ℝ) : u ∈ K ↔ u 0 + u 3 = u 1 + u 2 := Iff.rfl

lemma coord_le (x y : K) (k : Fin 4) : (x : Fin 4 → ℝ) k - (y : Fin 4 → ℝ) k ≤ dist x y := by
  rw [Subtype.dist_eq]
  have := dist_le_pi_dist (x : Fin 4 → ℝ) (y : Fin 4 → ℝ) k
  rw [Real.dist_eq] at this
  exact (le_abs_self _).trans this

lemma dist_le_of (x y : K) (r : ℝ) (h : ∀ k, |(x : Fin 4 → ℝ) k - (y : Fin 4 → ℝ) k| ≤ r) :
    dist x y ≤ r := by
  rw [Subtype.dist_eq, dist_pi_le_iff']
  intro k
  rw [Real.dist_eq]
  exact h k

end OMA.P_mo_191451

open OMA.P_mo_191451 in
theorem OMA.solution : type_of% @OMA.S_mo_191451.main := by
  refine ⟨4, le_rfl, K, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro A hA f hf
    rcases isEmpty_or_nonempty A with hA0 | hA0
    · exact ⟨0, fun x => isEmptyElim x⟩
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (hA.trans (Cardinal.nat_lt_aleph0 4))
    have hn4 : n < 4 := by
      have := hA; rw [hn] at this; exact_mod_cast this
    have hle : Cardinal.mk A ≤ Cardinal.mk (Fin 3) := by
      rw [Cardinal.mk_fin, hn]; exact_mod_cast (by omega : n ≤ 3)
    obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hle
    set g := Function.invFun e with hg
    have hgs : Function.Surjective g := Function.invFun_surjective e.injective
    obtain ⟨u, hu, hub⟩ := three (fun i k => ((g i : K) : Fin 4 → ℝ) k) (fun i => f (g i))
      (fun i => (mem_K _).1 (g i : K).2)
      (fun i j k => (coord_le _ _ k).trans (hf (g i) (g j)))
    refine ⟨⟨u, (mem_K u).2 hu⟩, fun x => ?_⟩
    obtain ⟨i, rfl⟩ := hgs x
    apply dist_le_of
    intro k
    rw [abs_le]
    have := hub i k
    constructor <;> linarith [this.1, this.2]
  · intro H
    let w : Fin 4 → Fin 4 → ℝ := ![![3, 1, 1, -1], ![-1, 1, 1, 3], ![-1, 1, -3, -1],
      ![-1, -3, 1, -1]]
    have hwK : ∀ i, w i ∈ K := by
      intro i; rw [mem_K]; fin_cases i <;> simp [w] <;> norm_num
    let v : Fin 4 → K := fun i => ⟨w i, hwK i⟩
    have hb : ∀ i k, ![(-1 : ℝ), -3, -3, -1] k ≤ w i k ∧ w i k ≤ ![(-1 : ℝ), -3, -3, -1] k + 4 := by
      intro i k; fin_cases i <;> fin_cases k <;> simp [w] <;> norm_num
    have hcard : Cardinal.mk (Set.range v) < ((4 + 1 : ℕ) : Cardinal) := by
      refine (Cardinal.mk_range_le).trans_lt ?_
      rw [Cardinal.mk_fin]; exact_mod_cast (by norm_num : 4 < 4 + 1)
    obtain ⟨a, ha⟩ := H (Set.range v) hcard (fun _ => 2) (by
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      apply dist_le_of
      intro k
      rw [abs_le]
      have h1 := hb i k
      have h2 := hb j k
      simp only [v]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    have e0 := coord_le (v 0) a 0
    have e1 := coord_le (v 1) a 3
    have e2 := coord_le a (v 2) 2
    have e3 := coord_le a (v 3) 1
    have d0 := ha ⟨v 0, 0, rfl⟩
    have d1 := ha ⟨v 1, 1, rfl⟩
    have d2 := ha ⟨v 2, 2, rfl⟩
    have d3 := ha ⟨v 3, 3, rfl⟩
    rw [dist_comm] at d0 d1
    have hak := (mem_K _).1 a.2
    simp [v, w] at e0 e1 e2 e3 d0 d1 d2 d3
    linarith

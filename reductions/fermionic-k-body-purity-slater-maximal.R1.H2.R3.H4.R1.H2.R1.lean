import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1

-- Reduction fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1.H2.R1 of step fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1.H2
-- Credit: @0thomas
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400483
-- The simultaneous dual certificate is due to @bigdog69-lab.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423532

open OMA.S_fermionic_k_body_purity_slater_maximal
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
namespace OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H2_R1
open Finset

open private JohnsonGenerating.Word JohnsonGenerating.wordSize JohnsonGenerating.wordDist
  JohnsonGenerating.bit JohnsonGenerating.lost JohnsonGenerating.Vertex
  from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open JohnsonGenerating


/- Signed Gram matrices for the central cuts with 47 ≤ k ≤ 55.

Each hypothesis concerns a real function on nine nonnegative integers,
read as the three rows (x,y,a), (z,w,b), (u,v,l) of a grid. The two
adjacent row swaps and transposition generate the required symmetries.
Only grids with row and column sums n=2k occur in the bound and matrix
entries. The diagonal is normalized to 1.

For each s from 0 to n the indices are subsets P of n+s coordinates
with s ≤ |P| ≤ (n+s)/2. At sizes s+c ≤ s+f put r = |P minus Q|.
The signed entry is (-1)^(n-s+f-c) times the value at shape n s c f r.
Positive semidefiniteness is expressed by finite Gram vectors Z.
Thus the remaining numerical problems do not refer to an orbital space,
a wave function, a marginal, or the two states of the parent step.

The theorem gram_bound works at every k. It constructs the actual
Gram vectors and determines their signs by rearranging tagged words.
The two distinguished grids evaluate to the norm and signed purity.
The last step uses ExteriorCuts.necessary from the parent reduction. -/

/-- Finite Gram inequality for k = 47. -/
def H1 : Prop :=
  let k : ℕ := 47
  let Grid (α : Type) := α × α × α × α × α × α × α × α × α
  let Lens := Grid ℕ
  let upSwap {α : Type} (T : Grid α) : Grid α := ⟨T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1,T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  let lowSwap {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2,T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1⟩
  let mirror {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.2.2.1,T.2.2.2.2.2.2.1,T.2.1,T.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.1,T.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  let shape (n s c f r : ℕ) : Lens :=
    ⟨s+c-r,r,n-(s+c),r+f-c,n-f-r,c,n-(s+f),f,s⟩
  let diagGrid (n : ℕ) : Lens := ⟨n,0,0,0,n,0,0,0,n⟩
  let midGrid (k : ℕ) : Lens := ⟨k,0,k,0,k+k,0,k,0,k⟩
  let n := k+k
  let wt {v : ℕ} (P : Fin v → Bool) := ∑ i, if P i then 1 else (0 : ℕ)
  let dist {v : ℕ} (P Q : Fin v → Bool) := ∑ i, if P i && !Q i then 1 else (0 : ℕ)
  ∀ F : Lens → ℝ, F (diagGrid n)=1 →
    (∀ T, F (upSwap T)=F T ∧ F (lowSwap T)=F T ∧ F (mirror T)=F T) →
    (∀ s : ℕ, s ≤ n →
      ∃ (m : ℕ) (Z : (Fin (n+s) → Bool) → Fin m → ℂ),
      ∀ c f : ℕ, c ≤ f → f+f ≤ n-s →
        ∀ P Q, wt P=s+c → wt Q=s+f →
        (∑ i, (star (Z P i) * Z Q i).re) =
          (-1:ℝ)^(n-s+(f-c)) * F (shape n s c f (dist P Q))) →
    (-1:ℝ)^k * F (midGrid k) ≤ 1 / (n.choose k : ℝ)

/-- Finite Gram inequality for 48 ≤ k ≤ 49. -/
def H2 : Prop :=
  ∀ k : ℕ, 48 ≤ k → k ≤ 49 →
  let Grid (α : Type) := α × α × α × α × α × α × α × α × α
  let Lens := Grid ℕ
  let upSwap {α : Type} (T : Grid α) : Grid α := ⟨T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1,T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  let lowSwap {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2,T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1⟩
  let mirror {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.2.2.1,T.2.2.2.2.2.2.1,T.2.1,T.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.1,T.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  let shape (n s c f r : ℕ) : Lens :=
    ⟨s+c-r,r,n-(s+c),r+f-c,n-f-r,c,n-(s+f),f,s⟩
  let diagGrid (n : ℕ) : Lens := ⟨n,0,0,0,n,0,0,0,n⟩
  let midGrid (k : ℕ) : Lens := ⟨k,0,k,0,k+k,0,k,0,k⟩
  let n := k+k
  let wt {v : ℕ} (P : Fin v → Bool) := ∑ i, if P i then 1 else (0 : ℕ)
  let dist {v : ℕ} (P Q : Fin v → Bool) := ∑ i, if P i && !Q i then 1 else (0 : ℕ)
  ∀ F : Lens → ℝ, F (diagGrid n)=1 →
    (∀ T, F (upSwap T)=F T ∧ F (lowSwap T)=F T ∧ F (mirror T)=F T) →
    (∀ s : ℕ, s ≤ n →
      ∃ (m : ℕ) (Z : (Fin (n+s) → Bool) → Fin m → ℂ),
      ∀ c f : ℕ, c ≤ f → f+f ≤ n-s →
        ∀ P Q, wt P=s+c → wt Q=s+f →
        (∑ i, (star (Z P i) * Z Q i).re) =
          (-1:ℝ)^(n-s+(f-c)) * F (shape n s c f (dist P Q))) →
    (-1:ℝ)^k * F (midGrid k) ≤ 1 / (n.choose k : ℝ)

/-- Finite Gram inequality for 50 ≤ k ≤ 52. -/
def H3 : Prop :=
  ∀ k : ℕ, 50 ≤ k → k ≤ 52 →
  let Grid (α : Type) := α × α × α × α × α × α × α × α × α
  let Lens := Grid ℕ
  let upSwap {α : Type} (T : Grid α) : Grid α := ⟨T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1,T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  let lowSwap {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2,T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1⟩
  let mirror {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.2.2.1,T.2.2.2.2.2.2.1,T.2.1,T.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.1,T.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  let shape (n s c f r : ℕ) : Lens :=
    ⟨s+c-r,r,n-(s+c),r+f-c,n-f-r,c,n-(s+f),f,s⟩
  let diagGrid (n : ℕ) : Lens := ⟨n,0,0,0,n,0,0,0,n⟩
  let midGrid (k : ℕ) : Lens := ⟨k,0,k,0,k+k,0,k,0,k⟩
  let n := k+k
  let wt {v : ℕ} (P : Fin v → Bool) := ∑ i, if P i then 1 else (0 : ℕ)
  let dist {v : ℕ} (P Q : Fin v → Bool) := ∑ i, if P i && !Q i then 1 else (0 : ℕ)
  ∀ F : Lens → ℝ, F (diagGrid n)=1 →
    (∀ T, F (upSwap T)=F T ∧ F (lowSwap T)=F T ∧ F (mirror T)=F T) →
    (∀ s : ℕ, s ≤ n →
      ∃ (m : ℕ) (Z : (Fin (n+s) → Bool) → Fin m → ℂ),
      ∀ c f : ℕ, c ≤ f → f+f ≤ n-s →
        ∀ P Q, wt P=s+c → wt Q=s+f →
        (∑ i, (star (Z P i) * Z Q i).re) =
          (-1:ℝ)^(n-s+(f-c)) * F (shape n s c f (dist P Q))) →
    (-1:ℝ)^k * F (midGrid k) ≤ 1 / (n.choose k : ℝ)

/-- Finite Gram inequality for 53 ≤ k ≤ 55. -/
def H4 : Prop :=
  ∀ k : ℕ, 53 ≤ k → k ≤ 55 →
  let Grid (α : Type) := α × α × α × α × α × α × α × α × α
  let Lens := Grid ℕ
  let upSwap {α : Type} (T : Grid α) : Grid α := ⟨T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1,T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  let lowSwap {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2,T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1⟩
  let mirror {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.2.2.1,T.2.2.2.2.2.2.1,T.2.1,T.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.1,T.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  let shape (n s c f r : ℕ) : Lens :=
    ⟨s+c-r,r,n-(s+c),r+f-c,n-f-r,c,n-(s+f),f,s⟩
  let diagGrid (n : ℕ) : Lens := ⟨n,0,0,0,n,0,0,0,n⟩
  let midGrid (k : ℕ) : Lens := ⟨k,0,k,0,k+k,0,k,0,k⟩
  let n := k+k
  let wt {v : ℕ} (P : Fin v → Bool) := ∑ i, if P i then 1 else (0 : ℕ)
  let dist {v : ℕ} (P Q : Fin v → Bool) := ∑ i, if P i && !Q i then 1 else (0 : ℕ)
  ∀ F : Lens → ℝ, F (diagGrid n)=1 →
    (∀ T, F (upSwap T)=F T ∧ F (lowSwap T)=F T ∧ F (mirror T)=F T) →
    (∀ s : ℕ, s ≤ n →
      ∃ (m : ℕ) (Z : (Fin (n+s) → Bool) → Fin m → ℂ),
      ∀ c f : ℕ, c ≤ f → f+f ≤ n-s →
        ∀ P Q, wt P=s+c → wt Q=s+f →
        (∑ i, (star (Z P i) * Z Q i).re) =
          (-1:ℝ)^(n-s+(f-c)) * F (shape n s c f (dist P Q))) →
    (-1:ℝ)^k * F (midGrid k) ≤ 1 / (n.choose k : ℝ)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
/-- Alternating list amplitudes and the finite sums over words of a given length. -/
theorem word_laws :
  let Amp (n d : ℕ) := (Fin n → Fin d) → ℂ
  let ampL {n d : ℕ} (ψ : Amp n d) (U : List (Fin d)) : ℂ :=
    if h : U.length=n then ψ (fun i => U[i.val]'(by omega)) else 0
  let pool (d n : ℕ) : Finset (List (Fin d)) :=
    (univ : Finset (Fin n → Fin d)).map ⟨List.ofFn,List.ofFn_injective⟩
  (∀ {n d : ℕ} (ψ : Amp n d) (x : Fin n → Fin d),
    ampL ψ (List.ofFn x) = ψ x) ∧
  (∀ {n d : ℕ} {ψ : Amp n d} {U : List (Fin d)} (_h : ampL ψ U ≠ 0),
    U.length=n) ∧
  (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ)
      (U : List (Fin d)) (a b : Fin d) (V : List (Fin d)),
    ampL ψ (U ++ a :: b :: V) = -ampL ψ (U ++ b :: a :: V)) ∧
  (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (U A B V : List (Fin d)),
    ampL ψ (U ++ A ++ B ++ V) =
          (-1:ℂ)^(A.length*B.length) * ampL ψ (U ++ B ++ A ++ V)) ∧
  (∀ {d n : ℕ} {U : List (Fin d)} (_h : U ∈ pool d n),
    U.length=n) ∧
  (∀ (d : ℕ),
    pool d 0 = {[]}) ∧
  (∀ {α : Type} {p q : ℕ} (X : Fin p → α) (Y : Fin q → α),
    List.ofFn (Fin.append X Y) = List.ofFn X ++ List.ofFn Y) ∧
  (∀ {d : ℕ} {β : Type} [AddCommMonoid β] (n : ℕ) (f : List (Fin d) → β),
    (∑ U ∈ pool d n, f U) = ∑ u : Fin n → Fin d, f (List.ofFn u)) ∧
  (∀ {d n : ℕ} (ψ : Amp n d) (_hu : ∑ f, ‖ψ f‖^2=1),
    ∑ U ∈ pool d n, ‖ampL ψ U‖^2=1) := by
  intro Amp ampL pool

  have amp_ofFn {n d : ℕ} (ψ : Amp n d) (x : Fin n → Fin d) : ampL ψ (List.ofFn x) = ψ x := by
    simp [ampL]

  have amp_nonzero {n d : ℕ} {ψ : Amp n d} {U : List (Fin d)} (h : ampL ψ U ≠ 0) : U.length=n := by
    by_contra e
    exact h (by simp [ampL,e])

  have swap_letters {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ)
      (U : List (Fin d)) (a b : Fin d) (V : List (Fin d)) :
      ampL ψ (U ++ a :: b :: V) = -ampL ψ (U ++ b :: a :: V) := by
    by_cases h : (U ++ a :: b :: V).length=n
    · have h' : (U ++ b :: a :: V).length=n := by simpa using h
      let i : Fin n := ⟨U.length, by simp only [List.length_append,List.length_cons] at h; omega⟩
      let j : Fin n := ⟨U.length+1, by simp only [List.length_append,List.length_cons] at h; omega⟩
      have hij : i≠j := by simp [i,j]
      let x := fun k : Fin n => (U ++ a :: b :: V)[k.val]'(by omega)
      let y := fun k : Fin n => (U ++ b :: a :: V)[k.val]'(by omega)
      have he : x=y ∘ Equiv.swap i j := by
        funext k
        rw [Function.comp_apply]
        by_cases hki : k=i
        · subst k
          rw [Equiv.swap_apply_left]
          simp [x,y,i,j,List.getElem_append_right]
        by_cases hkj : k=j
        · subst k
          rw [Equiv.swap_apply_right]
          simp [x,y,i,j,List.getElem_append_right]
        rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        by_cases hl : k.val<U.length
        · exact (List.getElem_append_left hl).trans (List.getElem_append_left hl).symm
        have hk1 : k.val ≠ U.length := fun t => hki (Fin.ext t)
        have hk2 : k.val ≠ U.length+1 := fun t => hkj (Fin.ext t)
        have hr : U.length ≤ k.val := by omega
        have hs : k.val-U.length=(k.val-U.length-2)+1+1 := by omega
        dsimp only [x,y]
        rw [List.getElem_append_right hr,List.getElem_append_right hr]
        obtain ⟨r,hk⟩ : ∃ r, k.val-U.length=r+1+1 := ⟨_,hs⟩
        simp only [hk,List.getElem_cons_succ]
      unfold ampL
      rw [dif_pos h,dif_pos h']
      change ψ x = -ψ y
      rw [he,ha,Equiv.Perm.sign_swap hij]
      simp
    · have h' : (U ++ b :: a :: V).length≠n := by simpa using h
      unfold ampL
      rw [dif_neg h,dif_neg h',neg_zero]

  have cross_letter {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ)
      (U : List (Fin d)) (a : Fin d) (B V : List (Fin d)) :
      ampL ψ (U ++ a :: (B ++ V)) = (-1:ℂ)^B.length * ampL ψ (U ++ B ++ a :: V) := by
    induction B generalizing U with
    | nil => simp
    | cons b B ih =>
      rw [List.cons_append,swap_letters ψ ha]
      have h := ih (U++[b])
      simp only [List.append_assoc,List.cons_append,List.nil_append] at h ⊢
      rw [h,List.length_cons,pow_succ]
      ring

  have cross_blocks {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (U A B V : List (Fin d)) :
      ampL ψ (U ++ A ++ B ++ V) =
        (-1:ℂ)^(A.length*B.length) * ampL ψ (U ++ B ++ A ++ V) := by
    induction A generalizing U with
    | nil => simp
    | cons a A ih =>
      have h := ih (U++[a])
      have h' := cross_letter ψ ha U a B (A++V)
      simp only [List.append_assoc,List.cons_append,List.nil_append] at h h' ⊢
      rw [h,h',List.length_cons,Nat.succ_mul,pow_add]
      ring

  have pool_len {d n : ℕ} {U : List (Fin d)} (h : U ∈ pool d n) : U.length=n := by
    obtain ⟨f,_,rfl⟩ := mem_map.mp h
    exact List.length_ofFn

  have mem_pool {d n : ℕ} {U : List (Fin d)} : U ∈ pool d n ↔ U.length=n := by
    constructor
    · exact pool_len
    intro h
    subst n
    exact mem_map.mpr ⟨U.get,mem_univ _,List.ofFn_get _⟩

  have pool_empty (d : ℕ) : pool d 0 = {[]} := by
    ext U
    rw [mem_pool]
    simp

  have ofFn_join {α : Type} {p q : ℕ} (X : Fin p → α) (Y : Fin q → α) :
      List.ofFn (Fin.append X Y) = List.ofFn X ++ List.ofFn Y := by
    have he (i : Fin p) : Fin.castLE (show p ≤ p+q by omega) i = Fin.castAdd q i := rfl
    rw [List.ofFn_add]
    simp only [he,Fin.append_left,Fin.append_right]

  have pool_sum {d : ℕ} {β : Type} [AddCommMonoid β] (n : ℕ) (f : List (Fin d) → β) :
      (∑ U ∈ pool d n, f U) = ∑ u : Fin n → Fin d, f (List.ofFn u) := by
    unfold pool
    rw [sum_map]
    rfl

  have pool_split {d : ℕ} {β : Type} [AddCommMonoid β] (p q : ℕ) (f : List (Fin d) → β) :
      (∑ U ∈ pool d (p+q), f U) =
        ∑ X ∈ pool d p, ∑ Y ∈ pool d q, f (X++Y) := by
    simp_rw [pool_sum]
    rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) p q),Fintype.sum_prod_type]
    simp only [Fin.appendEquiv,Equiv.coe_fn_mk,ofFn_join]

  have pool_norm {d n : ℕ} (ψ : Amp n d) (hu : ∑ f, ‖ψ f‖^2=1) :
      ∑ U ∈ pool d n, ‖ampL ψ U‖^2=1 := by
    simp only [pool_sum,amp_ofFn,hu]

  exact ⟨@amp_ofFn, @amp_nonzero, @swap_letters, @cross_blocks, @pool_len, @pool_empty, @ofFn_join, @pool_sum, @pool_norm⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
/-- Permuting tagged coordinates leaves the paired contraction unchanged. -/
theorem exchange_tags :
  let Amp (n d : ℕ) := (Fin n → Fin d) → ℂ
  let ampL {n d : ℕ} (ψ : Amp n d) (U : List (Fin d)) : ℂ :=
    if h : U.length=n then ψ (fun i => U[i.val]'(by omega)) else 0
  let pool (d n : ℕ) : Finset (List (Fin d)) :=
    (univ : Finset (Fin n → Fin d)).map ⟨List.ofFn,List.ofFn_injective⟩
  let pick {d : ℕ} (a : Bool) (U : List (Bool × Fin d)) : List (Fin d) :=
    (U.filter fun x => x.1 == a).map Prod.snd
  let turns {d : ℕ} (U : List (Bool × Fin d)) : ℕ :=
    List.rec (motive := fun _ => ℕ) 0
      (fun x V t => t + if x.1 then 0 else (pick true V).length) U
  let mark {d : ℕ} (a : Bool) (U : List (Fin d)) : List (Bool × Fin d) := U.map (Prod.mk a)
  let atom {n d : ℕ} (ψ : Amp n d) (U : List (Bool × Fin d)) (A B : List (Fin d)) : ℂ :=
    (-1:ℂ)^turns U * ampL ψ (pick true U ++ A) * ampL ψ (B ++ pick false U)
  let taggedZ {n d : ℕ} (ψ : Amp n d) (s c : ℕ) (U : List (Bool × Fin d)) (L : List (Fin d)) : ℂ :=
    (-1:ℂ)^(s*c) * ∑ A ∈ pool d (n-(s+c)), ∑ B ∈ pool d c,
      atom ψ U A B * star (ampL ψ (B++L++A))
  let T3 (d : ℕ) := Bool × Bool × Fin d
  let takeP {d : ℕ} (r : T3 d) : Bool × Fin d := (r.1,r.2.2)
  let takeQ {d : ℕ} (r : T3 d) : Bool × Fin d := (r.2.1,r.2.2)
  let jointZ {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (L : List (Fin d)) (U : List (T3 d)) : ℂ :=
    star (taggedZ ψ s c (U.map takeP) L) * taggedZ ψ s f (U.map takeQ) L
  (∀ {d : ℕ} (a : Bool) (U V : List (Bool × Fin d)),
    pick a (U++V) = pick a U ++ pick a V) ∧
  (∀ {d : ℕ} (a b : Bool) (U : List (Fin d)),
    pick a (mark b U) = if b=a then U else []) ∧
  (∀ {d : ℕ} (U V : List (Bool × Fin d)),
    turns (U++V) = turns U + turns V + (pick false U).length * (pick true V).length) ∧
  (∀ {d : ℕ} (a : Bool) (U : List (Fin d)),
    turns (mark a U)=0) ∧
  (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (s c f : ℕ)
      (L : List (Fin d)) {U V : List (T3 d)} (_h : U.Perm V) (front : List (T3 d)),
    jointZ ψ s c f L (front++U) = jointZ ψ s c f L (front++V)) := by
  intro Amp ampL pool pick turns mark atom taggedZ T3 takeP takeQ jointZ

  obtain ⟨amp_ofFn, amp_nonzero, swap_letters, cross_blocks, pool_len, pool_empty, ofFn_join, pool_sum, pool_norm⟩ :
    (∀ {n d : ℕ} (ψ : Amp n d) (x : Fin n → Fin d),
      ampL ψ (List.ofFn x) = ψ x) ∧
    (∀ {n d : ℕ} {ψ : Amp n d} {U : List (Fin d)} (_h : ampL ψ U ≠ 0),
      U.length=n) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ)
        (U : List (Fin d)) (a b : Fin d) (V : List (Fin d)),
      ampL ψ (U ++ a :: b :: V) = -ampL ψ (U ++ b :: a :: V)) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (U A B V : List (Fin d)),
      ampL ψ (U ++ A ++ B ++ V) =
            (-1:ℂ)^(A.length*B.length) * ampL ψ (U ++ B ++ A ++ V)) ∧
    (∀ {d n : ℕ} {U : List (Fin d)} (_h : U ∈ pool d n),
      U.length=n) ∧
    (∀ (d : ℕ),
      pool d 0 = {[]}) ∧
    (∀ {α : Type} {p q : ℕ} (X : Fin p → α) (Y : Fin q → α),
      List.ofFn (Fin.append X Y) = List.ofFn X ++ List.ofFn Y) ∧
    (∀ {d : ℕ} {β : Type} [AddCommMonoid β] (n : ℕ) (f : List (Fin d) → β),
      (∑ U ∈ pool d n, f U) = ∑ u : Fin n → Fin d, f (List.ofFn u)) ∧
    (∀ {d n : ℕ} (ψ : Amp n d) (_hu : ∑ f, ‖ψ f‖^2=1),
      ∑ U ∈ pool d n, ‖ampL ψ U‖^2=1) := word_laws

  have turns_nil {d : ℕ} : turns ([] : List (Bool × Fin d))=0 := rfl

  have turns_cons {d : ℕ} (a : Bool) (x : Fin d) (V : List (Bool × Fin d)) :
      turns ((a,x)::V) = turns V + if a then 0 else (pick true V).length := rfl

  have pick_append {d : ℕ} (a : Bool) (U V : List (Bool × Fin d)) :
      pick a (U++V) = pick a U ++ pick a V := by
    simp only [pick,List.filter_append,List.map_append]

  have pick_cons {d : ℕ} (a b : Bool) (i : Fin d) (U : List (Bool × Fin d)) :
      pick a ((b,i)::U) = if b=a then i::pick a U else pick a U := by
    by_cases h : b=a <;> simp [pick,h]

  have pick_mark {d : ℕ} (a b : Bool) (U : List (Fin d)) :
      pick a (mark b U) = if b=a then U else [] := by
    induction U with
    | nil => simp [pick,mark]
    | cons u U ih =>
      change pick a ((b,u)::mark b U)=_
      rw [pick_cons,ih]
      split <;> rfl

  have turns_append {d : ℕ} (U V : List (Bool × Fin d)) :
      turns (U++V) = turns U + turns V + (pick false U).length * (pick true V).length := by
    induction U with
    | nil => simp [turns_nil,pick]
    | cons x U ih =>
      obtain ⟨a,u⟩ := x
      cases a <;> simp [turns_cons,pick_cons,pick_append,ih,Nat.succ_mul]
      omega

  have turns_mark {d : ℕ} (a : Bool) (U : List (Fin d)) : turns (mark a U)=0 := by
    induction U with
    | nil => rfl
    | cons u U ih =>
      change turns ((a,u)::mark a U)=0
      cases a <;> simp [turns_cons,pick_mark,ih]

  have turns_same {d : ℕ} (U V : List (Bool × Fin d)) (a : Bool) (x y : Fin d) :
      turns (U++(a,x)::(a,y)::V) = turns (U++(a,y)::(a,x)::V) := by
    simp only [turns_append,turns_cons,pick_cons]
    cases a <;> simp

  have turns_diff {d : ℕ} (U V : List (Bool × Fin d)) (x y : Fin d) :
      turns (U++(false,x)::(true,y)::V) = turns (U++(true,y)::(false,x)::V)+1 := by
    simp [turns_append,turns_cons,pick_cons]
    omega

  have atom_swap {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (U V : List (Bool × Fin d))
      (a b : Bool × Fin d) (A B : List (Fin d)) :
      atom ψ (U++a::b::V) A B = -atom ψ (U++b::a::V) A B := by
    obtain ⟨a,x⟩ := a
    obtain ⟨b,y⟩ := b
    unfold atom
    cases a <;> cases b
    · rw [turns_same]
      have h := swap_letters ψ ha (B++pick false U) x y (pick false V)
      simp only [List.append_assoc] at h
      simp [pick_append,pick_cons,h]
    · rw [turns_diff,pow_succ]
      simp [pick_append,pick_cons]
    · rw [turns_diff _ _ y x,pow_succ]
      simp [pick_append,pick_cons]
    · rw [turns_same]
      have h := swap_letters ψ ha (pick true U) x y (pick true V++A)
      simp [pick_append,pick_cons,h]

  have tagged_swap {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (s c : ℕ)
      (U V : List (Bool × Fin d)) (a b : Bool × Fin d) (L : List (Fin d)) :
      taggedZ ψ s c (U++a::b::V) L = -taggedZ ψ s c (U++b::a::V) L := by
    unfold taggedZ
    simp only [atom_swap ψ ha U V a b,neg_mul,sum_neg_distrib,mul_neg]

  have joint_perm {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (s c f : ℕ)
      (L : List (Fin d)) {U V : List (T3 d)} (h : U.Perm V) (front : List (T3 d)) :
      jointZ ψ s c f L (front++U) = jointZ ψ s c f L (front++V) := by
    induction h generalizing front with
    | nil => rfl
    | cons a _ ih => simpa only [List.append_assoc,List.singleton_append] using ih (front++[a])
    | swap a b U =>
      unfold jointZ
      simp only [List.map_append,List.map_cons]
      rw [tagged_swap ψ ha s c _ _ (takeP b) (takeP a),
        tagged_swap ψ ha s f _ _ (takeQ b) (takeQ a),star_neg,neg_mul_neg]
    | trans _ _ ih ih' => exact (ih front).trans (ih' front)

  exact ⟨@pick_append, @pick_mark, @turns_append, @turns_mark, @joint_perm⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
/-- The two Boolean words give four blocks determined by their sizes and directed distance. -/
theorem aligned_blocks :
  let Amp (n d : ℕ) := (Fin n → Fin d) → ℂ
  let ampL {n d : ℕ} (ψ : Amp n d) (U : List (Fin d)) : ℂ :=
    if h : U.length=n then ψ (fun i => U[i.val]'(by omega)) else 0
  let pool (d n : ℕ) : Finset (List (Fin d)) :=
    (univ : Finset (Fin n → Fin d)).map ⟨List.ofFn,List.ofFn_injective⟩
  let pick {d : ℕ} (a : Bool) (U : List (Bool × Fin d)) : List (Fin d) :=
    (U.filter fun x => x.1 == a).map Prod.snd
  let turns {d : ℕ} (U : List (Bool × Fin d)) : ℕ :=
    List.rec (motive := fun _ => ℕ) 0
      (fun x V t => t + if x.1 then 0 else (pick true V).length) U
  let atom {n d : ℕ} (ψ : Amp n d) (U : List (Bool × Fin d)) (A B : List (Fin d)) : ℂ :=
    (-1:ℂ)^turns U * ampL ψ (pick true U ++ A) * ampL ψ (B ++ pick false U)
  let taggedZ {n d : ℕ} (ψ : Amp n d) (s c : ℕ) (U : List (Bool × Fin d)) (L : List (Fin d)) : ℂ :=
    (-1:ℂ)^(s*c) * ∑ A ∈ pool d (n-(s+c)), ∑ B ∈ pool d c,
      atom ψ U A B * star (ampL ψ (B++L++A))
  let T3 (d : ℕ) := Bool × Bool × Fin d
  let takeP {d : ℕ} (r : T3 d) : Bool × Fin d := (r.1,r.2.2)
  let takeQ {d : ℕ} (r : T3 d) : Bool × Fin d := (r.2.1,r.2.2)
  let jointZ {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (L : List (Fin d)) (U : List (T3 d)) : ℂ :=
    star (taggedZ ψ s c (U.map takeP) L) * taggedZ ψ s f (U.map takeQ) L
  let labels {d v : ℕ} (P Q : JohnsonGenerating.Word v) (u : Fin v → Fin d) : List (T3 d) :=
    List.ofFn fun i => (P i,Q i,u i)
  let both {d : ℕ} (a b : Bool) (X : List (Fin d)) : List (T3 d) :=
    X.map fun x => (a,b,x)
  let moment {n d v : ℕ} (ψ : Amp n d) (s c f : ℕ) (P Q : JohnsonGenerating.Word v) : ℂ :=
    ∑ L ∈ pool d s, ∑ u : Fin v → Fin d, jointZ ψ s c f L (labels P Q u)
  let fourTags {d : ℕ} (X Y Z W : List (Fin d)) : List (T3 d) :=
    both true true X ++ both true false Y ++ both false true Z ++ both false false W
  let grouped {n d : ℕ} (ψ : Amp n d) (s c f x y z w : ℕ) : ℂ :=
    ∑ L ∈ pool d s, ∑ X ∈ pool d x, ∑ Y ∈ pool d y, ∑ Z ∈ pool d z, ∑ W ∈ pool d w,
      jointZ ψ s c f L (fourTags X Y Z W)
  (∀ {n d v : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (s c f x y z w : ℕ)
      (P Q : JohnsonGenerating.Word v) (_hv : x+y+z+w=v)
      (_hp : JohnsonGenerating.wordSize P=x+y) (_hq : JohnsonGenerating.wordSize Q=x+z) (_hb : JohnsonGenerating.wordDist P Q=y),
    moment ψ s c f P Q = grouped ψ s c f x y z w) := by
  intro Amp ampL pool pick turns atom taggedZ T3 takeP takeQ jointZ labels both moment fourTags grouped

  let mark {d : ℕ} (a : Bool) (U : List (Fin d)) : List (Bool × Fin d) := U.map (Prod.mk a)
  let masks (x y z w : ℕ) (a b c d : Bool) : JohnsonGenerating.Word (x+y+z+w) :=
    Fin.append (Fin.append (Fin.append (fun _ : Fin x => a) (fun _ : Fin y => b))
      (fun _ : Fin z => c)) (fun _ : Fin w => d)

  obtain ⟨amp_ofFn, amp_nonzero, swap_letters, cross_blocks, pool_len, pool_empty, ofFn_join, pool_sum, pool_norm⟩ :
    (∀ {n d : ℕ} (ψ : Amp n d) (x : Fin n → Fin d),
      ampL ψ (List.ofFn x) = ψ x) ∧
    (∀ {n d : ℕ} {ψ : Amp n d} {U : List (Fin d)} (_h : ampL ψ U ≠ 0),
      U.length=n) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ)
        (U : List (Fin d)) (a b : Fin d) (V : List (Fin d)),
      ampL ψ (U ++ a :: b :: V) = -ampL ψ (U ++ b :: a :: V)) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (U A B V : List (Fin d)),
      ampL ψ (U ++ A ++ B ++ V) =
            (-1:ℂ)^(A.length*B.length) * ampL ψ (U ++ B ++ A ++ V)) ∧
    (∀ {d n : ℕ} {U : List (Fin d)} (_h : U ∈ pool d n),
      U.length=n) ∧
    (∀ (d : ℕ),
      pool d 0 = {[]}) ∧
    (∀ {α : Type} {p q : ℕ} (X : Fin p → α) (Y : Fin q → α),
      List.ofFn (Fin.append X Y) = List.ofFn X ++ List.ofFn Y) ∧
    (∀ {d : ℕ} {β : Type} [AddCommMonoid β] (n : ℕ) (f : List (Fin d) → β),
      (∑ U ∈ pool d n, f U) = ∑ u : Fin n → Fin d, f (List.ofFn u)) ∧
    (∀ {d n : ℕ} (ψ : Amp n d) (_hu : ∑ f, ‖ψ f‖^2=1),
      ∑ U ∈ pool d n, ‖ampL ψ U‖^2=1) := word_laws

  obtain ⟨pick_append, pick_mark, turns_append, turns_mark, joint_perm⟩ :
    (∀ {d : ℕ} (a : Bool) (U V : List (Bool × Fin d)),
      pick a (U++V) = pick a U ++ pick a V) ∧
    (∀ {d : ℕ} (a b : Bool) (U : List (Fin d)),
      pick a (mark b U) = if b=a then U else []) ∧
    (∀ {d : ℕ} (U V : List (Bool × Fin d)),
      turns (U++V) = turns U + turns V + (pick false U).length * (pick true V).length) ∧
    (∀ {d : ℕ} (a : Bool) (U : List (Fin d)),
      turns (mark a U)=0) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (s c f : ℕ)
        (L : List (Fin d)) {U V : List (T3 d)} (_h : U.Perm V) (front : List (T3 d)),
      jointZ ψ s c f L (front++U) = jointZ ψ s c f L (front++V)) := exchange_tags

  have labels_join {d : ℕ} {p q : ℕ} (P Q : JohnsonGenerating.Word p) (R S : JohnsonGenerating.Word q)
      (u : Fin p → Fin d) (w : Fin q → Fin d) :
      labels (Fin.append P R) (Fin.append Q S) (Fin.append u w) =
        labels P Q u ++ labels R S w := by
    unfold labels
    rw [← ofFn_join]
    congr 1
    funext i
    cases i using Fin.addCases <;> simp

  have labels_const {d v : ℕ} (a b : Bool) (u : Fin v → Fin d) :
      labels (fun _ => a) (fun _ => b) u = both a b (List.ofFn u) := by
    unfold both
    rw [List.map_ofFn]
    rfl

  have moment_perm {n d v : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (s c f : ℕ)
      (P Q : JohnsonGenerating.Word v) (σ : Equiv.Perm (Fin v)) :
      moment ψ s c f (P ∘ σ) (Q ∘ σ) = moment ψ s c f P Q := by
    unfold moment
    apply sum_congr rfl
    intro L _
    let e := Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))
    symm
    apply Fintype.sum_equiv e
    intro u
    symm
    exact joint_perm ψ ha s c f L (σ.ofFn_comp_perm (fun i => (P i,Q i,u i))) []

  have moment_class {n d v : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (s c f : ℕ)
      (P Q R S : JohnsonGenerating.Word v) (hp : JohnsonGenerating.wordSize P=JohnsonGenerating.wordSize R) (hq : JohnsonGenerating.wordSize Q=JohnsonGenerating.wordSize S)
      (hb : JohnsonGenerating.wordDist P Q=JohnsonGenerating.wordDist R S) :
      moment ψ s c f P Q = moment ψ s c f R S := by
    obtain ⟨σ,rfl,rfl⟩ := pair_align P Q R S hp hq hb
    exact moment_perm ψ ha s c f R S σ

  have wsize_join {p q : ℕ} (P : JohnsonGenerating.Word p) (Q : JohnsonGenerating.Word q) :
      JohnsonGenerating.wordSize (Fin.append P Q) = JohnsonGenerating.wordSize P + JohnsonGenerating.wordSize Q := by
    unfold JohnsonGenerating.wordSize
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]

  have dist_join {p q : ℕ} (P Q : JohnsonGenerating.Word p) (R S : JohnsonGenerating.Word q) :
      JohnsonGenerating.wordDist (Fin.append P R) (Fin.append Q S) = JohnsonGenerating.wordDist P Q + JohnsonGenerating.wordDist R S := by
    unfold JohnsonGenerating.wordDist
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]

  have mask_params (x y z w : ℕ) :
      JohnsonGenerating.wordSize (masks x y z w true true false false) = x+y ∧
      JohnsonGenerating.wordSize (masks x y z w true false true false) = x+z ∧
      JohnsonGenerating.wordDist (masks x y z w true true false false) (masks x y z w true false true false) = y := by
    simp only [masks,wsize_join,dist_join]
    simp [JohnsonGenerating.wordSize,JohnsonGenerating.wordDist,
      JohnsonGenerating.bit,JohnsonGenerating.lost]

  have moment_masks {n d : ℕ} (ψ : Amp n d) (s c f x y z w : ℕ) :
      moment ψ s c f (masks x y z w true true false false)
        (masks x y z w true false true false) = grouped ψ s c f x y z w := by
    unfold moment grouped
    apply sum_congr rfl
    intro L _
    rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) (x+y+z) w),Fintype.sum_prod_type,
      ← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) (x+y) z),Fintype.sum_prod_type,
      ← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) x y),Fintype.sum_prod_type]
    simp only [pool_sum,Fin.appendEquiv,Equiv.coe_fn_mk,masks,labels_join,labels_const,fourTags]

  have four_blocks {n d v : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (s c f x y z w : ℕ)
      (P Q : JohnsonGenerating.Word v) (hv : x+y+z+w=v)
      (hp : JohnsonGenerating.wordSize P=x+y) (hq : JohnsonGenerating.wordSize Q=x+z) (hb : JohnsonGenerating.wordDist P Q=y) :
      moment ψ s c f P Q = grouped ψ s c f x y z w := by
    subst v
    obtain ⟨hP,hQ,hb'⟩ := mask_params x y z w
    rw [moment_class ψ ha s c f P Q _ _ (hp.trans hP.symm) (hq.trans hQ.symm) (hb.trans hb'.symm)]
    exact moment_masks ψ s c f x y z w

  exact @four_blocks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
/-- Expand the paired contraction in nine blocks. -/
theorem expand_six :
  let Amp (n d : ℕ) := (Fin n → Fin d) → ℂ
  let ampL {n d : ℕ} (ψ : Amp n d) (U : List (Fin d)) : ℂ :=
    if h : U.length=n then ψ (fun i => U[i.val]'(by omega)) else 0
  let pool (d n : ℕ) : Finset (List (Fin d)) :=
    (univ : Finset (Fin n → Fin d)).map ⟨List.ofFn,List.ofFn_injective⟩
  let pick {d : ℕ} (a : Bool) (U : List (Bool × Fin d)) : List (Fin d) :=
    (U.filter fun x => x.1 == a).map Prod.snd
  let turns {d : ℕ} (U : List (Bool × Fin d)) : ℕ :=
    List.rec (motive := fun _ => ℕ) 0
      (fun x V t => t + if x.1 then 0 else (pick true V).length) U
  let atom {n d : ℕ} (ψ : Amp n d) (U : List (Bool × Fin d)) (A B : List (Fin d)) : ℂ :=
    (-1:ℂ)^turns U * ampL ψ (pick true U ++ A) * ampL ψ (B ++ pick false U)
  let taggedZ {n d : ℕ} (ψ : Amp n d) (s c : ℕ) (U : List (Bool × Fin d)) (L : List (Fin d)) : ℂ :=
    (-1:ℂ)^(s*c) * ∑ A ∈ pool d (n-(s+c)), ∑ B ∈ pool d c,
      atom ψ U A B * star (ampL ψ (B++L++A))
  let T3 (d : ℕ) := Bool × Bool × Fin d
  let takeP {d : ℕ} (r : T3 d) : Bool × Fin d := (r.1,r.2.2)
  let takeQ {d : ℕ} (r : T3 d) : Bool × Fin d := (r.2.1,r.2.2)
  let jointZ {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (L : List (Fin d)) (U : List (T3 d)) : ℂ :=
    star (taggedZ ψ s c (U.map takeP) L) * taggedZ ψ s f (U.map takeQ) L
  let both {d : ℕ} (a b : Bool) (X : List (Fin d)) : List (T3 d) :=
    X.map fun x => (a,b,x)
  let fourTags {d : ℕ} (X Y Z W : List (Fin d)) : List (T3 d) :=
    both true true X ++ both true false Y ++ both false true Z ++ both false false W
  let Grid (α : Type) := α × α × α × α × α × α × α × α × α
  let Lens := Grid ℕ
  let Cells (d : ℕ) := Grid (List (Fin d))
  let dims {d : ℕ} (X : Cells d) : Lens :=
    ⟨X.1.length,X.2.1.length,X.2.2.1.length,X.2.2.2.1.length,X.2.2.2.2.1.length,X.2.2.2.2.2.1.length,
      X.2.2.2.2.2.2.1.length,X.2.2.2.2.2.2.2.1.length,X.2.2.2.2.2.2.2.2.length⟩
  let nineSum {β : Type} [AddCommMonoid β] (d : ℕ) (T : Lens)
      (F : Cells d → β) : β :=
    ∑ L ∈ pool d T.2.2.2.2.2.2.2.2, ∑ X ∈ pool d T.1, ∑ Y ∈ pool d T.2.1, ∑ Z ∈ pool d T.2.2.2.1,
      ∑ W ∈ pool d T.2.2.2.2.1, ∑ A ∈ pool d T.2.2.1, ∑ B ∈ pool d T.2.2.2.2.2.1,
        ∑ U ∈ pool d T.2.2.2.2.2.2.1, ∑ V ∈ pool d T.2.2.2.2.2.2.2.1, F ⟨X,Y,A,Z,W,B,U,V,L⟩
  let raw {n d : ℕ} (ψ : Amp n d) (X : Cells d) : ℂ :=
    star (ampL ψ (X.1++X.2.1++X.2.2.1) * ampL ψ (X.2.2.2.2.2.1++(X.2.2.2.1++X.2.2.2.2.1)) *
      star (ampL ψ (X.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2++X.2.2.1))) *
    (ampL ψ (X.1++X.2.2.2.1++X.2.2.2.2.2.2.1) * ampL ψ (X.2.2.2.2.2.2.2.1++(X.2.1++X.2.2.2.2.1)) * star (ampL ψ (X.2.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2++X.2.2.2.2.2.2.1)))
  (∀ {d : ℕ} {β : Type} [AddCommMonoid β] (T : Lens)
      {F G : Cells d → β} (_h : ∀ X, dims X=T → F X=G X),
    nineSum d T F=nineSum d T G) ∧
  (∀ {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (X Y Z W L : List (Fin d)),
    jointZ ψ s c f L (fourTags X Y Z W) =
          (-1:ℂ)^(s*c+(s*f+Y.length*Z.length)) *
          ∑ A ∈ pool d (n-(s+c)), ∑ B ∈ pool d c, ∑ U ∈ pool d (n-(s+f)), ∑ V ∈ pool d f,
            raw ψ ⟨X,Y,A,Z,W,B,U,V,L⟩) := by
  intro Amp ampL pool pick turns atom taggedZ T3 takeP takeQ jointZ both fourTags Grid Lens Cells dims nineSum raw

  let mark {d : ℕ} (a : Bool) (U : List (Fin d)) : List (Bool × Fin d) := U.map (Prod.mk a)
  let component {n d : ℕ} (ψ : Amp n d) (s c : ℕ) (U V L : List (Fin d)) : ℂ :=
    ∑ A ∈ pool d (n-(s+c)), ∑ B ∈ pool d c,
      ampL ψ (U++A) * ampL ψ (B++V) * star (ampL ψ (B++L++A))

  obtain ⟨amp_ofFn, amp_nonzero, swap_letters, cross_blocks, pool_len, pool_empty, ofFn_join, pool_sum, pool_norm⟩ :
    (∀ {n d : ℕ} (ψ : Amp n d) (x : Fin n → Fin d),
      ampL ψ (List.ofFn x) = ψ x) ∧
    (∀ {n d : ℕ} {ψ : Amp n d} {U : List (Fin d)} (_h : ampL ψ U ≠ 0),
      U.length=n) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ)
        (U : List (Fin d)) (a b : Fin d) (V : List (Fin d)),
      ampL ψ (U ++ a :: b :: V) = -ampL ψ (U ++ b :: a :: V)) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (U A B V : List (Fin d)),
      ampL ψ (U ++ A ++ B ++ V) =
            (-1:ℂ)^(A.length*B.length) * ampL ψ (U ++ B ++ A ++ V)) ∧
    (∀ {d n : ℕ} {U : List (Fin d)} (_h : U ∈ pool d n),
      U.length=n) ∧
    (∀ (d : ℕ),
      pool d 0 = {[]}) ∧
    (∀ {α : Type} {p q : ℕ} (X : Fin p → α) (Y : Fin q → α),
      List.ofFn (Fin.append X Y) = List.ofFn X ++ List.ofFn Y) ∧
    (∀ {d : ℕ} {β : Type} [AddCommMonoid β] (n : ℕ) (f : List (Fin d) → β),
      (∑ U ∈ pool d n, f U) = ∑ u : Fin n → Fin d, f (List.ofFn u)) ∧
    (∀ {d n : ℕ} (ψ : Amp n d) (_hu : ∑ f, ‖ψ f‖^2=1),
      ∑ U ∈ pool d n, ‖ampL ψ U‖^2=1) := word_laws

  obtain ⟨pick_append, pick_mark, turns_append, turns_mark, joint_perm⟩ :
    (∀ {d : ℕ} (a : Bool) (U V : List (Bool × Fin d)),
      pick a (U++V) = pick a U ++ pick a V) ∧
    (∀ {d : ℕ} (a b : Bool) (U : List (Fin d)),
      pick a (mark b U) = if b=a then U else []) ∧
    (∀ {d : ℕ} (U V : List (Bool × Fin d)),
      turns (U++V) = turns U + turns V + (pick false U).length * (pick true V).length) ∧
    (∀ {d : ℕ} (a : Bool) (U : List (Fin d)),
      turns (mark a U)=0) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (s c f : ℕ)
        (L : List (Fin d)) {U V : List (T3 d)} (_h : U.Perm V) (front : List (T3 d)),
      jointZ ψ s c f L (front++U) = jointZ ψ s c f L (front++V)) := exchange_tags

  have nine_congr {d : ℕ} {β : Type} [AddCommMonoid β] (T : Lens)
      {F G : Cells d → β} (h : ∀ X, dims X=T → F X=G X) :
      nineSum d T F=nineSum d T G := by
    unfold nineSum
    refine sum_congr rfl fun L hl => sum_congr rfl fun X hx => sum_congr rfl fun Y hy =>
      sum_congr rfl fun Z hz => sum_congr rfl fun W hw => sum_congr rfl fun A ha =>
      sum_congr rfl fun B hb => sum_congr rfl fun U hu => sum_congr rfl fun V hv => ?_
    apply h
    simp only [dims,pool_len hx,pool_len hy,pool_len hz,pool_len hw,pool_len ha,
      pool_len hb,pool_len hu,pool_len hv,pool_len hl]
    rfl

  have take_four {d : ℕ} (X Y Z W : List (Fin d)) :
      (fourTags X Y Z W).map takeP =
        mark true X ++ mark true Y ++ mark false Z ++ mark false W ∧
      (fourTags X Y Z W).map takeQ =
        mark true X ++ mark false Y ++ mark true Z ++ mark false W := by
    simp only [fourTags,both,mark,List.map_append,List.map_map]
    exact ⟨rfl,rfl⟩

  have z_first {n d : ℕ} (ψ : Amp n d) (s c : ℕ) (X Y Z W L : List (Fin d)) :
      taggedZ ψ s c ((fourTags X Y Z W).map takeP) L =
        (-1:ℂ)^(s*c) * component ψ s c (X++Y) (Z++W) L := by
    rw [(take_four X Y Z W).1]
    simp [taggedZ,component,atom,turns_append,pick_append,turns_mark,pick_mark]

  have z_second {n d : ℕ} (ψ : Amp n d) (s f : ℕ) (X Y Z W L : List (Fin d)) :
      taggedZ ψ s f ((fourTags X Y Z W).map takeQ) L =
        (-1:ℂ)^(s*f+Y.length*Z.length) * component ψ s f (X++Z) (Y++W) L := by
    rw [(take_four X Y Z W).2]
    simp [taggedZ,component,atom,turns_append,pick_append,turns_mark,pick_mark,pow_add,
      mul_sum,mul_assoc]

  have joint_four {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (X Y Z W L : List (Fin d)) :
      jointZ ψ s c f L (fourTags X Y Z W) =
        (-1:ℂ)^(s*c+(s*f+Y.length*Z.length)) *
        ∑ A ∈ pool d (n-(s+c)), ∑ B ∈ pool d c, ∑ U ∈ pool d (n-(s+f)), ∑ V ∈ pool d f,
          raw ψ ⟨X,Y,A,Z,W,B,U,V,L⟩ := by
    unfold jointZ
    rw [z_first,z_second]
    simp only [star_mul,star_pow,star_neg,star_one,pow_add]
    rw [show ∀ x y z w : ℂ, x*y*(z*w)=y*z*(x*w) from by intros; ring]
    congr 1
    unfold component
    simp only [star_sum,sum_mul]
    simp only [mul_sum,raw]

  exact ⟨@nine_congr, @joint_four⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
/-- Recover the sign of the contraction from the grid of block lengths. -/
theorem parity_of_grid :
  let Amp (n d : ℕ) := (Fin n → Fin d) → ℂ
  let ampL {n d : ℕ} (ψ : Amp n d) (U : List (Fin d)) : ℂ :=
    if h : U.length=n then ψ (fun i => U[i.val]'(by omega)) else 0
  let Grid (α : Type) := α × α × α × α × α × α × α × α × α
  let Lens := Grid ℕ
  let Cells (d : ℕ) := Grid (List (Fin d))
  let inversions (T : Lens) : ℕ :=
    T.2.1*(T.2.2.2.1+T.2.2.2.2.2.2.1) + T.2.2.1*(T.2.2.2.1+T.2.2.2.2.1+T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1) + T.2.2.2.2.1*T.2.2.2.2.2.2.1 + T.2.2.2.2.2.1*(T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1)
  let scaledSign (T : Lens) : ℂ := (-1:ℂ)^(inversions T)
  let tensor9 {n d : ℕ} (ψ : Amp n d) (X : Cells d) : ℂ :=
    star (ampL ψ (X.1++X.2.1++X.2.2.1) * ampL ψ (X.2.2.2.1++X.2.2.2.2.1++X.2.2.2.2.2.1) * ampL ψ (X.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2)) *
    (ampL ψ (X.1++X.2.2.2.1++X.2.2.2.2.2.2.1) * ampL ψ (X.2.1++X.2.2.2.2.1++X.2.2.2.2.2.2.2.1) * ampL ψ (X.2.2.1++X.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2))
  let shape (n s c f r : ℕ) : Lens :=
    ⟨s+c-r,r,n-(s+c),r+f-c,n-f-r,c,n-(s+f),f,s⟩
  let raw {n d : ℕ} (ψ : Amp n d) (X : Cells d) : ℂ :=
    star (ampL ψ (X.1++X.2.1++X.2.2.1) * ampL ψ (X.2.2.2.2.2.1++(X.2.2.2.1++X.2.2.2.2.1)) *
      star (ampL ψ (X.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2++X.2.2.1))) *
    (ampL ψ (X.1++X.2.2.2.1++X.2.2.2.2.2.2.1) * ampL ψ (X.2.2.2.2.2.2.2.1++(X.2.1++X.2.2.2.2.1)) * star (ampL ψ (X.2.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2++X.2.2.2.2.2.2.1)))
  (∀ (a b : ℕ) (_h : (a:ZMod 2)=b),
    (-1:ℂ)^a=(-1:ℂ)^b) ∧
  (∀ {n : ℕ} (_hn : Even n),
    (n:ZMod 2)=0) ∧
  (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (_hn : Even n)
      (A B : List (Fin d)),
    ampL ψ (A++B)=(-1:ℂ)^A.length * ampL ψ (B++A)) ∧
  (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (_hn : Even n) (X : Cells d),
    raw ψ X=tensor9 ψ X) ∧
  (∀ (n s c f r : ℕ) (_hn : Even n) (_hs : s ≤ n)
      (_hc : c ≤ f) (_hf : f+f ≤ n-s) (_hr : r ≤ s+c),
    (-1:ℂ)^(s*c+(s*f+r*(r+f-c))) =
        (-1:ℂ)^(n-s+(f-c)) * scaledSign (shape n s c f r)) := by
  intro Amp ampL Grid Lens Cells inversions scaledSign tensor9 shape raw

  let pool (d n : ℕ) : Finset (List (Fin d)) :=
    (univ : Finset (Fin n → Fin d)).map ⟨List.ofFn,List.ofFn_injective⟩

  obtain ⟨amp_ofFn, amp_nonzero, swap_letters, cross_blocks, pool_len, pool_empty, ofFn_join, pool_sum, pool_norm⟩ :
    (∀ {n d : ℕ} (ψ : Amp n d) (x : Fin n → Fin d),
      ampL ψ (List.ofFn x) = ψ x) ∧
    (∀ {n d : ℕ} {ψ : Amp n d} {U : List (Fin d)} (_h : ampL ψ U ≠ 0),
      U.length=n) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ)
        (U : List (Fin d)) (a b : Fin d) (V : List (Fin d)),
      ampL ψ (U ++ a :: b :: V) = -ampL ψ (U ++ b :: a :: V)) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (U A B V : List (Fin d)),
      ampL ψ (U ++ A ++ B ++ V) =
            (-1:ℂ)^(A.length*B.length) * ampL ψ (U ++ B ++ A ++ V)) ∧
    (∀ {d n : ℕ} {U : List (Fin d)} (_h : U ∈ pool d n),
      U.length=n) ∧
    (∀ (d : ℕ),
      pool d 0 = {[]}) ∧
    (∀ {α : Type} {p q : ℕ} (X : Fin p → α) (Y : Fin q → α),
      List.ofFn (Fin.append X Y) = List.ofFn X ++ List.ofFn Y) ∧
    (∀ {d : ℕ} {β : Type} [AddCommMonoid β] (n : ℕ) (f : List (Fin d) → β),
      (∑ U ∈ pool d n, f U) = ∑ u : Fin n → Fin d, f (List.ofFn u)) ∧
    (∀ {d n : ℕ} (ψ : Amp n d) (_hu : ∑ f, ‖ψ f‖^2=1),
      ∑ U ∈ pool d n, ‖ampL ψ U‖^2=1) := word_laws

  have parity_eq (a b : ℕ) (h : (a:ZMod 2)=b) : (-1:ℂ)^a=(-1:ℂ)^b := by
    rw [neg_one_pow_eq_pow_mod_two a,neg_one_pow_eq_pow_mod_two b]
    exact congrArg (fun j => (-1:ℂ)^j) ((ZMod.natCast_eq_natCast_iff a b 2).mp h)

  have cast_even {n : ℕ} (hn : Even n) : (n:ZMod 2)=0 :=
    (ZMod.natCast_eq_zero_iff n 2).mpr (even_iff_two_dvd.mp hn)

  have cyclic_sign (a b : ℕ) (h : Even (a+b)) : (-1:ℂ)^(a*b)=(-1:ℂ)^a := by
    apply parity_eq
    have he := cast_even h
    rw [Nat.cast_add] at he
    have hn : (b:ZMod 2)=a := by
      have := eq_neg_of_add_eq_zero_right he
      rw [this]
      exact (by decide : ∀ x : ZMod 2, -x=x) _
    rw [Nat.cast_mul,hn,← sq,ZMod.pow_card]

  have roll {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (hn : Even n)
      (A B : List (Fin d)) :
      ampL ψ (A++B)=(-1:ℂ)^A.length * ampL ψ (B++A) := by
    have e := cross_blocks ψ ha [] A B []
    simp only [List.nil_append,List.append_nil] at e
    by_cases h : (B++A).length=n
    · have hh : Even (A.length+B.length) := by
        rw [add_comm,← List.length_append,h]
        exact hn
      rw [e,cyclic_sign _ _ hh]
    · have hz : ampL ψ (B++A)=0 := by
        unfold ampL
        rw [dif_neg h]
      rw [e,hz,mul_zero,mul_zero]

  have raw_eq {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (hn : Even n) (X : Cells d) :
      raw ψ X=tensor9 ψ X := by
    have h : (-1:ℂ)^X.2.2.2.2.2.1.length * (-1:ℂ)^(X.2.2.2.2.2.1.length+X.2.2.2.2.2.2.2.2.length) *
        (-1:ℂ)^X.2.2.2.2.2.2.2.1.length * (-1:ℂ)^(X.2.2.2.2.2.2.2.1.length+X.2.2.2.2.2.2.2.2.length) = 1 := by
      rw [← pow_add,← pow_add,← pow_add]
      exact Even.neg_one_pow ⟨X.2.2.2.2.2.1.length + X.2.2.2.2.2.2.2.1.length + X.2.2.2.2.2.2.2.2.length,by omega⟩
    unfold raw tensor9
    rw [roll ψ ha hn X.2.2.2.2.2.1 (X.2.2.2.1++X.2.2.2.2.1),roll ψ ha hn X.2.2.2.2.2.2.2.1 (X.2.1++X.2.2.2.2.1),
      roll ψ ha hn (X.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2) X.2.2.1,roll ψ ha hn (X.2.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2) X.2.2.2.2.2.2.1]
    simp only [star_mul,star_star,star_pow,star_neg,star_one,List.length_append,List.append_assoc]
    linear_combination
      star (ampL ψ (X.1++(X.2.1++X.2.2.1))) * star (ampL ψ (X.2.2.2.1++(X.2.2.2.2.1++X.2.2.2.2.2.1))) *
      star (ampL ψ (X.2.2.2.2.2.2.1++(X.2.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2))) * ampL ψ (X.1++(X.2.2.2.1++X.2.2.2.2.2.2.1)) *
      ampL ψ (X.2.1++(X.2.2.2.2.1++X.2.2.2.2.2.2.2.1)) * ampL ψ (X.2.2.1++(X.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2)) * h

  have shape_sign (n s c f r : ℕ) (hn : Even n) (hs : s ≤ n)
      (hc : c ≤ f) (hf : f+f ≤ n-s) (hr : r ≤ s+c) :
      (-1:ℂ)^(s*c+(s*f+r*(r+f-c))) =
      (-1:ℂ)^(n-s+(f-c)) * scaledSign (shape n s c f r) := by
    unfold scaledSign
    rw [← pow_add]
    apply parity_eq
    simp only [inversions,shape,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub (show c ≤ r+f by omega),Nat.cast_sub (show s+c ≤ n by omega),
      Nat.cast_sub (show s+f ≤ n by omega),Nat.cast_sub (show r ≤ n-f by omega),
      Nat.cast_sub (show f ≤ n by omega),Nat.cast_sub hs,Nat.cast_sub hc,cast_even hn]
    ring_nf
    simp only [ZMod.pow_card]
    have htwo : (2:ZMod 2)=0 := by decide
    linear_combination -(f:ZMod 2)*htwo

  exact ⟨@parity_eq, @cast_even, @roll, @raw_eq, @shape_sign⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
/-- Realize all entries of a layer as real parts of complex inner products. -/
theorem gram_formula :
  let Amp (n d : ℕ) := (Fin n → Fin d) → ℂ
  let ampL {n d : ℕ} (ψ : Amp n d) (U : List (Fin d)) : ℂ :=
    if h : U.length=n then ψ (fun i => U[i.val]'(by omega)) else 0
  let pool (d n : ℕ) : Finset (List (Fin d)) :=
    (univ : Finset (Fin n → Fin d)).map ⟨List.ofFn,List.ofFn_injective⟩
  let pick {d : ℕ} (a : Bool) (U : List (Bool × Fin d)) : List (Fin d) :=
    (U.filter fun x => x.1 == a).map Prod.snd
  let turns {d : ℕ} (U : List (Bool × Fin d)) : ℕ :=
    List.rec (motive := fun _ => ℕ) 0
      (fun x V t => t + if x.1 then 0 else (pick true V).length) U
  let atom {n d : ℕ} (ψ : Amp n d) (U : List (Bool × Fin d)) (A B : List (Fin d)) : ℂ :=
    (-1:ℂ)^turns U * ampL ψ (pick true U ++ A) * ampL ψ (B ++ pick false U)
  let taggedZ {n d : ℕ} (ψ : Amp n d) (s c : ℕ) (U : List (Bool × Fin d)) (L : List (Fin d)) : ℂ :=
    (-1:ℂ)^(s*c) * ∑ A ∈ pool d (n-(s+c)), ∑ B ∈ pool d c,
      atom ψ U A B * star (ampL ψ (B++L++A))
  let T3 (d : ℕ) := Bool × Bool × Fin d
  let takeP {d : ℕ} (r : T3 d) : Bool × Fin d := (r.1,r.2.2)
  let takeQ {d : ℕ} (r : T3 d) : Bool × Fin d := (r.2.1,r.2.2)
  let jointZ {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (L : List (Fin d)) (U : List (T3 d)) : ℂ :=
    star (taggedZ ψ s c (U.map takeP) L) * taggedZ ψ s f (U.map takeQ) L
  let labels {d v : ℕ} (P Q : JohnsonGenerating.Word v) (u : Fin v → Fin d) : List (T3 d) :=
    List.ofFn fun i => (P i,Q i,u i)
  let moment {n d v : ℕ} (ψ : Amp n d) (s c f : ℕ) (P Q : JohnsonGenerating.Word v) : ℂ :=
    ∑ L ∈ pool d s, ∑ u : Fin v → Fin d, jointZ ψ s c f L (labels P Q u)
  let Grid (α : Type) := α × α × α × α × α × α × α × α × α
  let Lens := Grid ℕ
  let Cells (d : ℕ) := Grid (List (Fin d))
  let inversions (T : Lens) : ℕ :=
    T.2.1*(T.2.2.2.1+T.2.2.2.2.2.2.1) + T.2.2.1*(T.2.2.2.1+T.2.2.2.2.1+T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1) + T.2.2.2.2.1*T.2.2.2.2.2.2.1 + T.2.2.2.2.2.1*(T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1)
  let scaledSign (T : Lens) : ℂ := (-1:ℂ)^(inversions T)
  let tensor9 {n d : ℕ} (ψ : Amp n d) (X : Cells d) : ℂ :=
    star (ampL ψ (X.1++X.2.1++X.2.2.1) * ampL ψ (X.2.2.2.1++X.2.2.2.2.1++X.2.2.2.2.2.1) * ampL ψ (X.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2)) *
    (ampL ψ (X.1++X.2.2.2.1++X.2.2.2.2.2.2.1) * ampL ψ (X.2.1++X.2.2.2.2.1++X.2.2.2.2.2.2.2.1) * ampL ψ (X.2.2.1++X.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2))
  let nineSum {β : Type} [AddCommMonoid β] (d : ℕ) (T : Lens)
      (F : Cells d → β) : β :=
    ∑ L ∈ pool d T.2.2.2.2.2.2.2.2, ∑ X ∈ pool d T.1, ∑ Y ∈ pool d T.2.1, ∑ Z ∈ pool d T.2.2.2.1,
      ∑ W ∈ pool d T.2.2.2.2.1, ∑ A ∈ pool d T.2.2.1, ∑ B ∈ pool d T.2.2.2.2.2.1,
        ∑ U ∈ pool d T.2.2.2.2.2.2.1, ∑ V ∈ pool d T.2.2.2.2.2.2.2.1, F ⟨X,Y,A,Z,W,B,U,V,L⟩
  let net {n d : ℕ} (ψ : Amp n d) (T : Lens) : ℂ :=
    scaledSign T * nineSum d T (tensor9 ψ)
  let shape (n s c f r : ℕ) : Lens :=
    ⟨s+c-r,r,n-(s+c),r+f-c,n-f-r,c,n-(s+f),f,s⟩
  let pairR {α : Type} [Fintype α] (u v : α → ℂ) : ℝ :=
    ∑ r, (star (u r) * v r).re
  let Zvec {n d : ℕ} (ψ : Amp n d) (s : ℕ) (P : JohnsonGenerating.Word (n+s))
      (arg : (Fin (n+s) → Fin d) × (Fin s → Fin d)) : ℂ :=
    taggedZ ψ s (JohnsonGenerating.wordSize P-s)
      (List.ofFn fun i => (P i,arg.1 i)) (List.ofFn arg.2)
  (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (_hn : Even n)
      (s c f : ℕ) (_hs : s ≤ n) (_hc : c ≤ f) (_hf : f+f ≤ n-s)
      (P Q : JohnsonGenerating.Word (n+s)) (_hp : JohnsonGenerating.wordSize P=s+c) (_hq : JohnsonGenerating.wordSize Q=s+f),
    moment ψ s c f P Q =
          (-1:ℂ)^(n-s+(f-c)) * net ψ (shape n s c f (JohnsonGenerating.wordDist P Q))) ∧
  (∀ {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (P Q : JohnsonGenerating.Word (n+s))
      (_hp : JohnsonGenerating.wordSize P=s+c) (_hq : JohnsonGenerating.wordSize Q=s+f),
    pairR (Zvec ψ s P) (Zvec ψ s Q) = (moment ψ s c f P Q).re) := by
  intro Amp ampL pool pick turns atom taggedZ T3 takeP takeQ jointZ labels moment Grid Lens Cells inversions scaledSign tensor9 nineSum net shape pairR Zvec

  let both {d : ℕ} (a b : Bool) (X : List (Fin d)) : List (T3 d) :=
    X.map fun x => (a,b,x)
  let fourTags {d : ℕ} (X Y Z W : List (Fin d)) : List (T3 d) :=
    both true true X ++ both true false Y ++ both false true Z ++ both false false W
  let grouped {n d : ℕ} (ψ : Amp n d) (s c f x y z w : ℕ) : ℂ :=
    ∑ L ∈ pool d s, ∑ X ∈ pool d x, ∑ Y ∈ pool d y, ∑ Z ∈ pool d z, ∑ W ∈ pool d w,
      jointZ ψ s c f L (fourTags X Y Z W)
  let dims {d : ℕ} (X : Cells d) : Lens :=
    ⟨X.1.length,X.2.1.length,X.2.2.1.length,X.2.2.2.1.length,X.2.2.2.2.1.length,X.2.2.2.2.2.1.length,
      X.2.2.2.2.2.2.1.length,X.2.2.2.2.2.2.2.1.length,X.2.2.2.2.2.2.2.2.length⟩
  let raw {n d : ℕ} (ψ : Amp n d) (X : Cells d) : ℂ :=
    star (ampL ψ (X.1++X.2.1++X.2.2.1) * ampL ψ (X.2.2.2.2.2.1++(X.2.2.2.1++X.2.2.2.2.1)) *
      star (ampL ψ (X.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2++X.2.2.1))) *
    (ampL ψ (X.1++X.2.2.2.1++X.2.2.2.2.2.2.1) * ampL ψ (X.2.2.2.2.2.2.2.1++(X.2.1++X.2.2.2.2.1)) * star (ampL ψ (X.2.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2++X.2.2.2.2.2.2.1)))

  obtain ⟨amp_ofFn, amp_nonzero, swap_letters, cross_blocks, pool_len, pool_empty, ofFn_join, pool_sum, pool_norm⟩ :
    (∀ {n d : ℕ} (ψ : Amp n d) (x : Fin n → Fin d),
      ampL ψ (List.ofFn x) = ψ x) ∧
    (∀ {n d : ℕ} {ψ : Amp n d} {U : List (Fin d)} (_h : ampL ψ U ≠ 0),
      U.length=n) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ)
        (U : List (Fin d)) (a b : Fin d) (V : List (Fin d)),
      ampL ψ (U ++ a :: b :: V) = -ampL ψ (U ++ b :: a :: V)) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (U A B V : List (Fin d)),
      ampL ψ (U ++ A ++ B ++ V) =
            (-1:ℂ)^(A.length*B.length) * ampL ψ (U ++ B ++ A ++ V)) ∧
    (∀ {d n : ℕ} {U : List (Fin d)} (_h : U ∈ pool d n),
      U.length=n) ∧
    (∀ (d : ℕ),
      pool d 0 = {[]}) ∧
    (∀ {α : Type} {p q : ℕ} (X : Fin p → α) (Y : Fin q → α),
      List.ofFn (Fin.append X Y) = List.ofFn X ++ List.ofFn Y) ∧
    (∀ {d : ℕ} {β : Type} [AddCommMonoid β] (n : ℕ) (f : List (Fin d) → β),
      (∑ U ∈ pool d n, f U) = ∑ u : Fin n → Fin d, f (List.ofFn u)) ∧
    (∀ {d n : ℕ} (ψ : Amp n d) (_hu : ∑ f, ‖ψ f‖^2=1),
      ∑ U ∈ pool d n, ‖ampL ψ U‖^2=1) := word_laws

  have four_blocks :
    ∀ {n d v : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (s c f x y z w : ℕ)
        (P Q : JohnsonGenerating.Word v) (hv : x+y+z+w=v)
        (_hp : JohnsonGenerating.wordSize P=x+y) (_hq : JohnsonGenerating.wordSize Q=x+z) (_hb : JohnsonGenerating.wordDist P Q=y),
      moment ψ s c f P Q = grouped ψ s c f x y z w := aligned_blocks

  obtain ⟨nine_congr, joint_four⟩ :
    (∀ {d : ℕ} {β : Type} [AddCommMonoid β] (T : Lens)
        {F G : Cells d → β} (_h : ∀ X, dims X=T → F X=G X),
      nineSum d T F=nineSum d T G) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (X Y Z W L : List (Fin d)),
      jointZ ψ s c f L (fourTags X Y Z W) =
            (-1:ℂ)^(s*c+(s*f+Y.length*Z.length)) *
            ∑ A ∈ pool d (n-(s+c)), ∑ B ∈ pool d c, ∑ U ∈ pool d (n-(s+f)), ∑ V ∈ pool d f,
              raw ψ ⟨X,Y,A,Z,W,B,U,V,L⟩) := expand_six

  obtain ⟨parity_eq, cast_even, roll, raw_eq, shape_sign⟩ :
    (∀ (a b : ℕ) (_h : (a:ZMod 2)=b),
      (-1:ℂ)^a=(-1:ℂ)^b) ∧
    (∀ {n : ℕ} (_hn : Even n),
      (n:ZMod 2)=0) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (_hn : Even n)
        (A B : List (Fin d)),
      ampL ψ (A++B)=(-1:ℂ)^A.length * ampL ψ (B++A)) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (_hn : Even n) (X : Cells d),
      raw ψ X=tensor9 ψ X) ∧
    (∀ (n s c f r : ℕ) (_hn : Even n) (_hs : s ≤ n)
        (_hc : c ≤ f) (_hf : f+f ≤ n-s) (_hr : r ≤ s+c),
      (-1:ℂ)^(s*c+(s*f+r*(r+f-c))) =
          (-1:ℂ)^(n-s+(f-c)) * scaledSign (shape n s c f r)) := parity_of_grid

  have grouped_net {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (hn : Even n)
      (s c f r : ℕ) (hs : s ≤ n) (hc : c ≤ f) (hf : f+f ≤ n-s) (hr : r ≤ s+c) :
      grouped ψ s c f (s+c-r) r (r+f-c) (n-f-r) =
        (-1:ℂ)^(n-s+(f-c)) * net ψ (shape n s c f r) := by
    unfold net
    rw [← mul_assoc,← shape_sign n s c f r hn hs hc hf hr]
    simp only [grouped,nineSum,shape,mul_sum]
    refine sum_congr rfl fun L _ => sum_congr rfl fun X _ => sum_congr rfl fun Y hy =>
      sum_congr rfl fun Z hz => sum_congr rfl fun W _ => ?_
    rw [joint_four,pool_len hy,pool_len hz]
    simp only [raw_eq ψ ha hn,mul_sum]

  have signed_moment {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (hn : Even n)
      (s c f : ℕ) (hs : s ≤ n) (hc : c ≤ f) (hf : f+f ≤ n-s)
      (P Q : JohnsonGenerating.Word (n+s)) (hp : JohnsonGenerating.wordSize P=s+c) (hq : JohnsonGenerating.wordSize Q=s+f) :
      moment ψ s c f P Q =
        (-1:ℂ)^(n-s+(f-c)) * net ψ (shape n s c f (JohnsonGenerating.wordDist P Q)) := by
    have hr := (wordDist_le_size P Q).trans_eq hp
    rw [← grouped_net ψ ha hn s c f _ hs hc hf hr]
    apply four_blocks ψ ha <;> omega

  have zvec_moment {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (P Q : JohnsonGenerating.Word (n+s))
      (hp : JohnsonGenerating.wordSize P=s+c) (hq : JohnsonGenerating.wordSize Q=s+f) :
      pairR (Zvec ψ s P) (Zvec ψ s Q) = (moment ψ s c f P Q).re := by
    unfold pairR moment
    rw [Fintype.sum_prod_type,sum_comm,pool_sum]
    simp only [Complex.re_sum,jointZ,labels,List.map_ofFn,takeP,takeQ,Zvec,
      Function.comp_def,hp,hq,Nat.add_sub_cancel_left]

  exact ⟨@signed_moment, @zvec_moment⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
/-- Row swaps and transposition preserve the sums over all nine blocks. -/
theorem permuted_sums :
  let pool (d n : ℕ) : Finset (List (Fin d)) :=
    (univ : Finset (Fin n → Fin d)).map ⟨List.ofFn,List.ofFn_injective⟩
  let Grid (α : Type) := α × α × α × α × α × α × α × α × α
  let Lens := Grid ℕ
  let Cells (d : ℕ) := Grid (List (Fin d))
  let dims {d : ℕ} (X : Cells d) : Lens :=
    ⟨X.1.length,X.2.1.length,X.2.2.1.length,X.2.2.2.1.length,X.2.2.2.2.1.length,X.2.2.2.2.2.1.length,
      X.2.2.2.2.2.2.1.length,X.2.2.2.2.2.2.2.1.length,X.2.2.2.2.2.2.2.2.length⟩
  let inversions (T : Lens) : ℕ :=
    T.2.1*(T.2.2.2.1+T.2.2.2.2.2.2.1) + T.2.2.1*(T.2.2.2.1+T.2.2.2.2.1+T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1) + T.2.2.2.2.1*T.2.2.2.2.2.2.1 + T.2.2.2.2.2.1*(T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1)
  let scaledSign (T : Lens) : ℂ := (-1:ℂ)^(inversions T)
  let nineSum {β : Type} [AddCommMonoid β] (d : ℕ) (T : Lens)
      (F : Cells d → β) : β :=
    ∑ L ∈ pool d T.2.2.2.2.2.2.2.2, ∑ X ∈ pool d T.1, ∑ Y ∈ pool d T.2.1, ∑ Z ∈ pool d T.2.2.2.1,
      ∑ W ∈ pool d T.2.2.2.2.1, ∑ A ∈ pool d T.2.2.1, ∑ B ∈ pool d T.2.2.2.2.2.1,
        ∑ U ∈ pool d T.2.2.2.2.2.2.1, ∑ V ∈ pool d T.2.2.2.2.2.2.2.1, F ⟨X,Y,A,Z,W,B,U,V,L⟩
  let upSwap {α : Type} (T : Grid α) : Grid α := ⟨T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1,T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  let lowSwap {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2,T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1⟩
  let mirror {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.2.2.1,T.2.2.2.2.2.2.1,T.2.1,T.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.1,T.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  (∀ {d : ℕ} (X : Cells d),
    dims (upSwap X)=upSwap (dims X)) ∧
  (∀ {β : Type} {d : ℕ} [AddCommMonoid β] (T : Lens) (F : Cells d → β),
    nineSum d (upSwap T) F = nineSum d T (fun X => F (upSwap X))) ∧
  (∀ {d : ℕ} (X : Cells d),
    dims (lowSwap X)=lowSwap (dims X)) ∧
  (∀ {β : Type} {d : ℕ} [AddCommMonoid β] (T : Lens) (F : Cells d → β),
    nineSum d (lowSwap T) F = nineSum d T (fun X => F (lowSwap X))) ∧
  (∀ {d : ℕ} (X : Cells d),
    dims (mirror X)=mirror (dims X)) ∧
  (∀ {β : Type} {d : ℕ} [AddCommMonoid β] (T : Lens) (F : Cells d → β),
    nineSum d (mirror T) F = nineSum d T (fun X => F (mirror X))) ∧
  (∀ (T : Lens) (_h : Even (T.1+T.2.1+T.2.2.1)),
    scaledSign (upSwap T) * (-1:ℂ)^(T.2.2.2.1*T.1) * (-1:ℂ)^(T.2.2.2.2.1*T.2.1) *
          (-1:ℂ)^(T.2.2.2.2.2.1*T.2.2.1) = scaledSign T) ∧
  (∀ (T : Lens) (_h : Even (T.2.2.2.1+T.2.2.2.2.1+T.2.2.2.2.2.1)),
    scaledSign (lowSwap T) * (-1:ℂ)^(T.2.2.2.2.2.2.1*T.2.2.2.1) * (-1:ℂ)^(T.2.2.2.2.2.2.2.1*T.2.2.2.2.1) *
          (-1:ℂ)^(T.2.2.2.2.2.2.2.2*T.2.2.2.2.2.1) = scaledSign T) ∧
  (∀ (T : Lens),
    scaledSign (mirror T)=scaledSign T) := by
  intro pool Grid Lens Cells dims inversions scaledSign nineSum upSwap lowSwap mirror
  clear_value pool

  have dims_upSwap {d : ℕ} (X : Cells d) : dims (upSwap X)=upSwap (dims X) := rfl

  have sum_upSwap {β : Type} {d : ℕ} [AddCommMonoid β] (T : Lens) (F : Cells d → β) :
      nineSum d (upSwap T) F = nineSum d T (fun X => F (upSwap X)) := by
    simp only [nineSum,upSwap]
    generalize pool d T.1 = Dx,
      pool d T.2.1 = Dy,
      pool d T.2.2.1 = Da,
      pool d T.2.2.2.1 = Dz,
      pool d T.2.2.2.2.1 = Dw,
      pool d T.2.2.2.2.2.1 = Db
    simp_rw [sum_comm (s:=Dw) (t:=Dx),
      sum_comm (s:=Dz) (t:=Dx),
      sum_comm (s:=Dw) (t:=Dy),
      sum_comm (s:=Dz) (t:=Dy),
      sum_comm (s:=Db) (t:=Da)]

  have dims_lowSwap {d : ℕ} (X : Cells d) : dims (lowSwap X)=lowSwap (dims X) := rfl

  have sum_lowSwap {β : Type} {d : ℕ} [AddCommMonoid β] (T : Lens) (F : Cells d → β) :
      nineSum d (lowSwap T) F = nineSum d T (fun X => F (lowSwap X)) := by
    simp only [nineSum,lowSwap]
    generalize pool d T.1 = Dx,
      pool d T.2.1 = Dy,
      pool d T.2.2.1 = Da,
      pool d T.2.2.2.1 = Dz,
      pool d T.2.2.2.2.1 = Dw,
      pool d T.2.2.2.2.2.1 = Db,
      pool d T.2.2.2.2.2.2.1 = Du,
      pool d T.2.2.2.2.2.2.2.1 = Dv,
      pool d T.2.2.2.2.2.2.2.2 = Dl
    simp_rw [sum_comm (s:=Da) (t:=Dl),
      sum_comm (s:=Dv) (t:=Dl),
      sum_comm (s:=Du) (t:=Dl),
      sum_comm (s:=Dy) (t:=Dl),
      sum_comm (s:=Dx) (t:=Dl),
      sum_comm (s:=Db) (t:=Dl),
      sum_comm (s:=Db) (t:=Dx),
      sum_comm (s:=Db) (t:=Dy),
      sum_comm (s:=Da) (t:=Dz),
      sum_comm (s:=Dv) (t:=Dz),
      sum_comm (s:=Du) (t:=Dz),
      sum_comm (s:=Db) (t:=Dz),
      sum_comm (s:=Da) (t:=Dw),
      sum_comm (s:=Dv) (t:=Dw),
      sum_comm (s:=Du) (t:=Dw),
      sum_comm (s:=Db) (t:=Dw),
      sum_comm (s:=Dv) (t:=Da),
      sum_comm (s:=Du) (t:=Da),
      sum_comm (s:=Db) (t:=Da)]

  have dims_mirror {d : ℕ} (X : Cells d) : dims (mirror X)=mirror (dims X) := rfl

  have sum_mirror {β : Type} {d : ℕ} [AddCommMonoid β] (T : Lens) (F : Cells d → β) :
      nineSum d (mirror T) F = nineSum d T (fun X => F (mirror X)) := by
    simp only [nineSum,mirror]
    generalize pool d T.2.1 = Dy,
      pool d T.2.2.1 = Da,
      pool d T.2.2.2.1 = Dz,
      pool d T.2.2.2.2.2.1 = Db,
      pool d T.2.2.2.2.2.2.1 = Du,
      pool d T.2.2.2.2.2.2.2.1 = Dv
    simp_rw [sum_comm (s:=Dz) (t:=Dy),
      sum_comm (s:=Dv) (t:=Da),
      sum_comm (s:=Du) (t:=Da),
      sum_comm (s:=Dv) (t:=Db),
      sum_comm (s:=Du) (t:=Db)]

  have sign_from_sum (a b : ℕ) (h : Even (a+b)) : (-1:ℂ)^a=(-1:ℂ)^b := by
    apply mul_right_cancel₀ (show (-1:ℂ)^b≠0 from pow_ne_zero b (by norm_num))
    rw [← pow_add,← pow_add,h.neg_one_pow]
    exact (Even.neg_one_pow (show Even (b+b) from ⟨b,rfl⟩)).symm

  have up_sign (T : Lens) (h : Even (T.1+T.2.1+T.2.2.1)) :
      scaledSign (upSwap T) * (-1:ℂ)^(T.2.2.2.1*T.1) * (-1:ℂ)^(T.2.2.2.2.1*T.2.1) *
        (-1:ℂ)^(T.2.2.2.2.2.1*T.2.2.1) = scaledSign T := by
    simp only [scaledSign,← pow_add]
    apply sign_from_sum
    have he : inversions (upSwap T)+T.2.2.2.1*T.1+T.2.2.2.2.1*T.2.1+T.2.2.2.2.2.1*T.2.2.1 + inversions T =
        (T.1+T.2.1+T.2.2.1)*(T.2.2.2.1+T.2.2.2.2.1+T.2.2.2.2.2.1) +
          2*(T.2.1*T.2.2.2.2.2.2.1+T.2.2.1*(T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1)+T.2.2.2.2.1*T.2.2.2.2.2.2.1+T.2.2.2.2.2.1*(T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1)) := by
      simp only [inversions,upSwap]
      ring
    rw [he]
    exact (h.mul_right _).add (even_two_mul _)

  have low_sign (T : Lens) (h : Even (T.2.2.2.1+T.2.2.2.2.1+T.2.2.2.2.2.1)) :
      scaledSign (lowSwap T) * (-1:ℂ)^(T.2.2.2.2.2.2.1*T.2.2.2.1) * (-1:ℂ)^(T.2.2.2.2.2.2.2.1*T.2.2.2.2.1) *
        (-1:ℂ)^(T.2.2.2.2.2.2.2.2*T.2.2.2.2.2.1) = scaledSign T := by
    simp only [scaledSign,← pow_add]
    apply sign_from_sum
    have he : inversions (lowSwap T)+T.2.2.2.2.2.2.1*T.2.2.2.1+T.2.2.2.2.2.2.2.1*T.2.2.2.2.1+T.2.2.2.2.2.2.2.2*T.2.2.2.2.2.1 + inversions T =
        (T.2.2.2.1+T.2.2.2.2.1+T.2.2.2.2.2.1)*(T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.2) +
          2*(T.2.1*(T.2.2.2.1+T.2.2.2.2.2.2.1)+T.2.2.1*(T.2.2.2.1+T.2.2.2.2.1+T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1)) := by
      simp only [inversions,lowSwap]
      ring
    rw [he]
    exact (h.mul_right _).add (even_two_mul _)

  have mirror_sign (T : Lens) : scaledSign (mirror T)=scaledSign T := by
    unfold scaledSign
    congr 1
    simp only [inversions,mirror]
    ring

  exact ⟨@dims_upSwap, @sum_upSwap, @dims_lowSwap, @sum_lowSwap, @dims_mirror, @sum_mirror, @up_sign, @low_sign, @mirror_sign⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
/-- Apply the permutation signs to get the three moves on the contraction. -/
theorem invariant_grid :
  let Amp (n d : ℕ) := (Fin n → Fin d) → ℂ
  let ampL {n d : ℕ} (ψ : Amp n d) (U : List (Fin d)) : ℂ :=
    if h : U.length=n then ψ (fun i => U[i.val]'(by omega)) else 0
  let pool (d n : ℕ) : Finset (List (Fin d)) :=
    (univ : Finset (Fin n → Fin d)).map ⟨List.ofFn,List.ofFn_injective⟩
  let Grid (α : Type) := α × α × α × α × α × α × α × α × α
  let Lens := Grid ℕ
  let Cells (d : ℕ) := Grid (List (Fin d))
  let inversions (T : Lens) : ℕ :=
    T.2.1*(T.2.2.2.1+T.2.2.2.2.2.2.1) + T.2.2.1*(T.2.2.2.1+T.2.2.2.2.1+T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1) + T.2.2.2.2.1*T.2.2.2.2.2.2.1 + T.2.2.2.2.2.1*(T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1)
  let scaledSign (T : Lens) : ℂ := (-1:ℂ)^(inversions T)
  let tensor9 {n d : ℕ} (ψ : Amp n d) (X : Cells d) : ℂ :=
    star (ampL ψ (X.1++X.2.1++X.2.2.1) * ampL ψ (X.2.2.2.1++X.2.2.2.2.1++X.2.2.2.2.2.1) * ampL ψ (X.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2)) *
    (ampL ψ (X.1++X.2.2.2.1++X.2.2.2.2.2.2.1) * ampL ψ (X.2.1++X.2.2.2.2.1++X.2.2.2.2.2.2.2.1) * ampL ψ (X.2.2.1++X.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2))
  let nineSum {β : Type} [AddCommMonoid β] (d : ℕ) (T : Lens)
      (F : Cells d → β) : β :=
    ∑ L ∈ pool d T.2.2.2.2.2.2.2.2, ∑ X ∈ pool d T.1, ∑ Y ∈ pool d T.2.1, ∑ Z ∈ pool d T.2.2.2.1,
      ∑ W ∈ pool d T.2.2.2.2.1, ∑ A ∈ pool d T.2.2.1, ∑ B ∈ pool d T.2.2.2.2.2.1,
        ∑ U ∈ pool d T.2.2.2.2.2.2.1, ∑ V ∈ pool d T.2.2.2.2.2.2.2.1, F ⟨X,Y,A,Z,W,B,U,V,L⟩
  let net {n d : ℕ} (ψ : Amp n d) (T : Lens) : ℂ :=
    scaledSign T * nineSum d T (tensor9 ψ)
  let upSwap {α : Type} (T : Grid α) : Grid α := ⟨T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1,T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  let lowSwap {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2,T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1⟩
  let mirror {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.2.2.1,T.2.2.2.2.2.2.1,T.2.1,T.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.1,T.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (_hn : Even n) (T : Lens),
    net ψ (upSwap T)=net ψ T ∧ net ψ (lowSwap T)=net ψ T ∧
        net ψ (mirror T)=star (net ψ T)) := by
  intro Amp ampL pool Grid Lens Cells inversions scaledSign tensor9 nineSum net upSwap lowSwap mirror

  let pick {d : ℕ} (a : Bool) (U : List (Bool × Fin d)) : List (Fin d) :=
    (U.filter fun x => x.1 == a).map Prod.snd
  let turns {d : ℕ} (U : List (Bool × Fin d)) : ℕ :=
    List.rec (motive := fun _ => ℕ) 0
      (fun x V t => t + if x.1 then 0 else (pick true V).length) U
  let atom {n d : ℕ} (ψ : Amp n d) (U : List (Bool × Fin d)) (A B : List (Fin d)) : ℂ :=
    (-1:ℂ)^turns U * ampL ψ (pick true U ++ A) * ampL ψ (B ++ pick false U)
  let taggedZ {n d : ℕ} (ψ : Amp n d) (s c : ℕ) (U : List (Bool × Fin d)) (L : List (Fin d)) : ℂ :=
    (-1:ℂ)^(s*c) * ∑ A ∈ pool d (n-(s+c)), ∑ B ∈ pool d c,
      atom ψ U A B * star (ampL ψ (B++L++A))
  let T3 (d : ℕ) := Bool × Bool × Fin d
  let takeP {d : ℕ} (r : T3 d) : Bool × Fin d := (r.1,r.2.2)
  let takeQ {d : ℕ} (r : T3 d) : Bool × Fin d := (r.2.1,r.2.2)
  let jointZ {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (L : List (Fin d)) (U : List (T3 d)) : ℂ :=
    star (taggedZ ψ s c (U.map takeP) L) * taggedZ ψ s f (U.map takeQ) L
  let both {d : ℕ} (a b : Bool) (X : List (Fin d)) : List (T3 d) :=
    X.map fun x => (a,b,x)
  let fourTags {d : ℕ} (X Y Z W : List (Fin d)) : List (T3 d) :=
    both true true X ++ both true false Y ++ both false true Z ++ both false false W
  let dims {d : ℕ} (X : Cells d) : Lens :=
    ⟨X.1.length,X.2.1.length,X.2.2.1.length,X.2.2.2.1.length,X.2.2.2.2.1.length,X.2.2.2.2.2.1.length,
      X.2.2.2.2.2.2.1.length,X.2.2.2.2.2.2.2.1.length,X.2.2.2.2.2.2.2.2.length⟩
  let raw {n d : ℕ} (ψ : Amp n d) (X : Cells d) : ℂ :=
    star (ampL ψ (X.1++X.2.1++X.2.2.1) * ampL ψ (X.2.2.2.2.2.1++(X.2.2.2.1++X.2.2.2.2.1)) *
      star (ampL ψ (X.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2++X.2.2.1))) *
    (ampL ψ (X.1++X.2.2.2.1++X.2.2.2.2.2.2.1) * ampL ψ (X.2.2.2.2.2.2.2.1++(X.2.1++X.2.2.2.2.1)) * star (ampL ψ (X.2.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2++X.2.2.2.2.2.2.1)))
  let signed9 {n d : ℕ} (ψ : Amp n d) (X : Cells d) : ℂ :=
    scaledSign (dims X) * tensor9 ψ X

  obtain ⟨amp_ofFn, amp_nonzero, swap_letters, cross_blocks, pool_len, pool_empty, ofFn_join, pool_sum, pool_norm⟩ :
    (∀ {n d : ℕ} (ψ : Amp n d) (x : Fin n → Fin d),
      ampL ψ (List.ofFn x) = ψ x) ∧
    (∀ {n d : ℕ} {ψ : Amp n d} {U : List (Fin d)} (_h : ampL ψ U ≠ 0),
      U.length=n) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ)
        (U : List (Fin d)) (a b : Fin d) (V : List (Fin d)),
      ampL ψ (U ++ a :: b :: V) = -ampL ψ (U ++ b :: a :: V)) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (U A B V : List (Fin d)),
      ampL ψ (U ++ A ++ B ++ V) =
            (-1:ℂ)^(A.length*B.length) * ampL ψ (U ++ B ++ A ++ V)) ∧
    (∀ {d n : ℕ} {U : List (Fin d)} (_h : U ∈ pool d n),
      U.length=n) ∧
    (∀ (d : ℕ),
      pool d 0 = {[]}) ∧
    (∀ {α : Type} {p q : ℕ} (X : Fin p → α) (Y : Fin q → α),
      List.ofFn (Fin.append X Y) = List.ofFn X ++ List.ofFn Y) ∧
    (∀ {d : ℕ} {β : Type} [AddCommMonoid β] (n : ℕ) (f : List (Fin d) → β),
      (∑ U ∈ pool d n, f U) = ∑ u : Fin n → Fin d, f (List.ofFn u)) ∧
    (∀ {d n : ℕ} (ψ : Amp n d) (_hu : ∑ f, ‖ψ f‖^2=1),
      ∑ U ∈ pool d n, ‖ampL ψ U‖^2=1) := word_laws

  obtain ⟨nine_congr, joint_four⟩ :
    (∀ {d : ℕ} {β : Type} [AddCommMonoid β] (T : Lens)
        {F G : Cells d → β} (_h : ∀ X, dims X=T → F X=G X),
      nineSum d T F=nineSum d T G) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (X Y Z W L : List (Fin d)),
      jointZ ψ s c f L (fourTags X Y Z W) =
            (-1:ℂ)^(s*c+(s*f+Y.length*Z.length)) *
            ∑ A ∈ pool d (n-(s+c)), ∑ B ∈ pool d c, ∑ U ∈ pool d (n-(s+f)), ∑ V ∈ pool d f,
              raw ψ ⟨X,Y,A,Z,W,B,U,V,L⟩) := expand_six

  obtain ⟨dims_upSwap, sum_upSwap, dims_lowSwap, sum_lowSwap, dims_mirror, sum_mirror, up_sign, low_sign, mirror_sign⟩ :
    (∀ {d : ℕ} (X : Cells d),
      dims (upSwap X)=upSwap (dims X)) ∧
    (∀ {β : Type} {d : ℕ} [AddCommMonoid β] (T : Lens) (F : Cells d → β),
      nineSum d (upSwap T) F = nineSum d T (fun X => F (upSwap X))) ∧
    (∀ {d : ℕ} (X : Cells d),
      dims (lowSwap X)=lowSwap (dims X)) ∧
    (∀ {β : Type} {d : ℕ} [AddCommMonoid β] (T : Lens) (F : Cells d → β),
      nineSum d (lowSwap T) F = nineSum d T (fun X => F (lowSwap X))) ∧
    (∀ {d : ℕ} (X : Cells d),
      dims (mirror X)=mirror (dims X)) ∧
    (∀ {β : Type} {d : ℕ} [AddCommMonoid β] (T : Lens) (F : Cells d → β),
      nineSum d (mirror T) F = nineSum d T (fun X => F (mirror X))) ∧
    (∀ (T : Lens) (_h : Even (T.1+T.2.1+T.2.2.1)),
      scaledSign (upSwap T) * (-1:ℂ)^(T.2.2.2.1*T.1) * (-1:ℂ)^(T.2.2.2.2.1*T.2.1) *
            (-1:ℂ)^(T.2.2.2.2.2.1*T.2.2.1) = scaledSign T) ∧
    (∀ (T : Lens) (_h : Even (T.2.2.2.1+T.2.2.2.2.1+T.2.2.2.2.2.1)),
      scaledSign (lowSwap T) * (-1:ℂ)^(T.2.2.2.2.2.2.1*T.2.2.2.1) * (-1:ℂ)^(T.2.2.2.2.2.2.2.1*T.2.2.2.2.1) *
            (-1:ℂ)^(T.2.2.2.2.2.2.2.2*T.2.2.2.2.2.1) = scaledSign T) ∧
    (∀ (T : Lens),
      scaledSign (mirror T)=scaledSign T) := permuted_sums

  have front_flip {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (X Y Z : List (Fin d)) :
      ampL ψ (X++Y++Z)=(-1:ℂ)^(X.length*Y.length)*ampL ψ (Y++X++Z) :=
    by simpa only [List.nil_append] using cross_blocks ψ ha [] X Y Z

  have back_flip {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (X Y Z : List (Fin d)) :
      ampL ψ (X++Y++Z)=(-1:ℂ)^(Y.length*Z.length)*ampL ψ (X++Z++Y) :=
    by simpa only [List.append_nil] using cross_blocks ψ ha X Y Z []

  have up_term {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (hn : Even n) (X : Cells d) :
      signed9 ψ (upSwap X)=signed9 ψ X := by
    unfold signed9
    rw [dims_upSwap]
    by_cases h : ampL ψ (X.1++X.2.1++X.2.2.1)=0
    · simp only [upSwap,tensor9,h,zero_mul,mul_zero,star_zero]
    have hw : Even ((dims X).1+(dims X).2.1+(dims X).2.2.1) := by
      have hh := amp_nonzero h
      simp only [List.length_append] at hh
      simpa only [dims,hh] using hn
    rw [← up_sign _ hw]
    simp only [tensor9,upSwap,dims]
    rw [front_flip ψ ha X.2.2.2.1 X.1 X.2.2.2.2.2.2.1,front_flip ψ ha X.2.2.2.2.1 X.2.1 X.2.2.2.2.2.2.2.1,
      front_flip ψ ha X.2.2.2.2.2.1 X.2.2.1 X.2.2.2.2.2.2.2.2]
    simp only [star_mul]
    ring

  have low_term {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (hn : Even n) (X : Cells d) :
      signed9 ψ (lowSwap X)=signed9 ψ X := by
    unfold signed9
    rw [dims_lowSwap]
    by_cases h : ampL ψ (X.2.2.2.1++X.2.2.2.2.1++X.2.2.2.2.2.1)=0
    · simp only [lowSwap,tensor9,h,zero_mul,mul_zero,star_zero]
    have hw : Even ((dims X).2.2.2.1+(dims X).2.2.2.2.1+(dims X).2.2.2.2.2.1) := by
      have hh := amp_nonzero h
      simp only [List.length_append] at hh
      simpa only [dims,hh] using hn
    rw [← low_sign _ hw]
    simp only [tensor9,lowSwap,dims]
    rw [back_flip ψ ha X.1 X.2.2.2.2.2.2.1 X.2.2.2.1,back_flip ψ ha X.2.1 X.2.2.2.2.2.2.2.1 X.2.2.2.2.1,
      back_flip ψ ha X.2.2.1 X.2.2.2.2.2.2.2.2 X.2.2.2.2.2.1]
    simp only [star_mul]
    ring

  have mirror_term {n d : ℕ} (ψ : Amp n d) (X : Cells d) :
      signed9 ψ (mirror X) = star (signed9 ψ X) := by
    unfold signed9
    rw [dims_mirror,mirror_sign]
    simp only [tensor9,mirror,scaledSign,star_mul,star_star,star_pow,star_neg,star_one]
    ring

  have net_signed {n d : ℕ} (ψ : Amp n d) (T : Lens) : net ψ T=nineSum d T (signed9 ψ) := by
    have he : nineSum d T (fun X => scaledSign T * tensor9 ψ X) =
        nineSum d T (signed9 ψ) :=
      nine_congr (d:=d) (β:=ℂ) T
        (F:=fun X => scaledSign T * tensor9 ψ X) (G:=signed9 ψ)
        (by intro X h; unfold signed9; rw [h])
    rw [← he]
    unfold net
    simp only [nineSum,mul_sum]

  have net_moves {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ) (hn : Even n) (T : Lens) :
      net ψ (upSwap T)=net ψ T ∧ net ψ (lowSwap T)=net ψ T ∧
      net ψ (mirror T)=star (net ψ T) := by
    simp only [net_signed,sum_upSwap,sum_lowSwap,sum_mirror,
      up_term ψ ha hn,low_term ψ ha hn,mirror_term,true_and]
    simp only [nineSum,star_sum]

  exact @net_moves

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
/-- The two prescribed grids give the norm and the purity. -/
theorem two_entries :
  let Amp (n d : ℕ) := (Fin n → Fin d) → ℂ
  let ampL {n d : ℕ} (ψ : Amp n d) (U : List (Fin d)) : ℂ :=
    if h : U.length=n then ψ (fun i => U[i.val]'(by omega)) else 0
  let pool (d n : ℕ) : Finset (List (Fin d)) :=
    (univ : Finset (Fin n → Fin d)).map ⟨List.ofFn,List.ofFn_injective⟩
  let Grid (α : Type) := α × α × α × α × α × α × α × α × α
  let Lens := Grid ℕ
  let Cells (d : ℕ) := Grid (List (Fin d))
  let inversions (T : Lens) : ℕ :=
    T.2.1*(T.2.2.2.1+T.2.2.2.2.2.2.1) + T.2.2.1*(T.2.2.2.1+T.2.2.2.2.1+T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1) + T.2.2.2.2.1*T.2.2.2.2.2.2.1 + T.2.2.2.2.2.1*(T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1)
  let scaledSign (T : Lens) : ℂ := (-1:ℂ)^(inversions T)
  let tensor9 {n d : ℕ} (ψ : Amp n d) (X : Cells d) : ℂ :=
    star (ampL ψ (X.1++X.2.1++X.2.2.1) * ampL ψ (X.2.2.2.1++X.2.2.2.2.1++X.2.2.2.2.2.1) * ampL ψ (X.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2)) *
    (ampL ψ (X.1++X.2.2.2.1++X.2.2.2.2.2.2.1) * ampL ψ (X.2.1++X.2.2.2.2.1++X.2.2.2.2.2.2.2.1) * ampL ψ (X.2.2.1++X.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2))
  let nineSum {β : Type} [AddCommMonoid β] (d : ℕ) (T : Lens)
      (F : Cells d → β) : β :=
    ∑ L ∈ pool d T.2.2.2.2.2.2.2.2, ∑ X ∈ pool d T.1, ∑ Y ∈ pool d T.2.1, ∑ Z ∈ pool d T.2.2.2.1,
      ∑ W ∈ pool d T.2.2.2.2.1, ∑ A ∈ pool d T.2.2.1, ∑ B ∈ pool d T.2.2.2.2.2.1,
        ∑ U ∈ pool d T.2.2.2.2.2.2.1, ∑ V ∈ pool d T.2.2.2.2.2.2.2.1, F ⟨X,Y,A,Z,W,B,U,V,L⟩
  let diagGrid (n : ℕ) : Lens := ⟨n,0,0,0,n,0,0,0,n⟩
  let midGrid (k : ℕ) : Lens := ⟨k,0,k,0,k+k,0,k,0,k⟩
  (∀ {n d : ℕ} (ψ : Amp n d) (_hu : ∑ f, ‖ψ f‖^2=1),
    nineSum d (diagGrid n) (tensor9 ψ) = 1) ∧
  (∀ {k d : ℕ} (ψ : Amp (k+k) d) (_ha : Antisymmetric ψ) (_hu : ∑ f, ‖ψ f‖^2=1),
    nineSum d (midGrid k) (tensor9 ψ) = (purity ψ:ℂ)) ∧
  (∀ (k : ℕ),
    scaledSign (midGrid k)=(-1:ℂ)^k) := by
  intro Amp ampL pool Grid Lens Cells inversions scaledSign tensor9 nineSum diagGrid midGrid

  let shape (n s c f r : ℕ) : Lens :=
    ⟨s+c-r,r,n-(s+c),r+f-c,n-f-r,c,n-(s+f),f,s⟩
  let raw {n d : ℕ} (ψ : Amp n d) (X : Cells d) : ℂ :=
    star (ampL ψ (X.1++X.2.1++X.2.2.1) * ampL ψ (X.2.2.2.2.2.1++(X.2.2.2.1++X.2.2.2.2.1)) *
      star (ampL ψ (X.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2++X.2.2.1))) *
    (ampL ψ (X.1++X.2.2.2.1++X.2.2.2.2.2.2.1) * ampL ψ (X.2.2.2.2.2.2.2.1++(X.2.1++X.2.2.2.2.1)) * star (ampL ψ (X.2.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2++X.2.2.2.2.2.2.1)))

  obtain ⟨amp_ofFn, amp_nonzero, swap_letters, cross_blocks, pool_len, pool_empty, ofFn_join, pool_sum, pool_norm⟩ :
    (∀ {n d : ℕ} (ψ : Amp n d) (x : Fin n → Fin d),
      ampL ψ (List.ofFn x) = ψ x) ∧
    (∀ {n d : ℕ} {ψ : Amp n d} {U : List (Fin d)} (_h : ampL ψ U ≠ 0),
      U.length=n) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ)
        (U : List (Fin d)) (a b : Fin d) (V : List (Fin d)),
      ampL ψ (U ++ a :: b :: V) = -ampL ψ (U ++ b :: a :: V)) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (U A B V : List (Fin d)),
      ampL ψ (U ++ A ++ B ++ V) =
            (-1:ℂ)^(A.length*B.length) * ampL ψ (U ++ B ++ A ++ V)) ∧
    (∀ {d n : ℕ} {U : List (Fin d)} (_h : U ∈ pool d n),
      U.length=n) ∧
    (∀ (d : ℕ),
      pool d 0 = {[]}) ∧
    (∀ {α : Type} {p q : ℕ} (X : Fin p → α) (Y : Fin q → α),
      List.ofFn (Fin.append X Y) = List.ofFn X ++ List.ofFn Y) ∧
    (∀ {d : ℕ} {β : Type} [AddCommMonoid β] (n : ℕ) (f : List (Fin d) → β),
      (∑ U ∈ pool d n, f U) = ∑ u : Fin n → Fin d, f (List.ofFn u)) ∧
    (∀ {d n : ℕ} (ψ : Amp n d) (_hu : ∑ f, ‖ψ f‖^2=1),
      ∑ U ∈ pool d n, ‖ampL ψ U‖^2=1) := word_laws

  obtain ⟨parity_eq, cast_even, roll, raw_eq, shape_sign⟩ :
    (∀ (a b : ℕ) (_h : (a:ZMod 2)=b),
      (-1:ℂ)^a=(-1:ℂ)^b) ∧
    (∀ {n : ℕ} (_hn : Even n),
      (n:ZMod 2)=0) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (_hn : Even n)
        (A B : List (Fin d)),
      ampL ψ (A++B)=(-1:ℂ)^A.length * ampL ψ (B++A)) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (_hn : Even n) (X : Cells d),
      raw ψ X=tensor9 ψ X) ∧
    (∀ (n s c f r : ℕ) (_hn : Even n) (_hs : s ≤ n)
        (_hc : c ≤ f) (_hf : f+f ≤ n-s) (_hr : r ≤ s+c),
      (-1:ℂ)^(s*c+(s*f+r*(r+f-c))) =
          (-1:ℂ)^(n-s+(f-c)) * scaledSign (shape n s c f r)) := parity_of_grid

  have abs_complex (z : ℂ) : star z * z = (‖z‖^2:ℝ) := by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.sq_norm]

  have unit_words {n d : ℕ} (ψ : Amp n d) (hu : ∑ f, ‖ψ f‖^2=1) :
      (∑ U ∈ pool d n, star (ampL ψ U)*ampL ψ U) = 1 := by
    simp only [abs_complex,← Complex.ofReal_sum,pool_norm ψ hu,Complex.ofReal_one]

  have diag_total {n d : ℕ} (ψ : Amp n d) (hu : ∑ f, ‖ψ f‖^2=1) :
      nineSum d (diagGrid n) (tensor9 ψ) = 1 := by
    have he (X W L : ℂ) :
        star (X*W*L)*(X*W*L) = (star X*X)*(star W*W)*(star L*L) := by
      simp only [star_mul]
      ring
    simp only [nineSum,diagGrid,pool_empty,sum_singleton,tensor9,List.append_nil,
      List.nil_append,he]
    simp only [← mul_sum,← sum_mul,unit_words ψ hu,mul_one,one_mul]

  have block_roll {k d : ℕ} (ψ : Amp (k+k) d) (ha : Antisymmetric ψ)
      (I J : Fin k → Fin d) : ψ (Fin.append I J)=(-1:ℂ)^k * ψ (Fin.append J I) := by
    have h := roll ψ ha (show Even (k+k) from ⟨k,rfl⟩) (List.ofFn I) (List.ofFn J)
    simpa only [← ofFn_join,amp_ofFn,List.length_ofFn] using h

  have mid_term {k d : ℕ} (ψ : Amp (k+k) d) (ha : Antisymmetric ψ)
      (X L A U : Fin k → Fin d) (W : Fin (k+k) → Fin d) :
      star (ψ (Fin.append X A) * ψ W * ψ (Fin.append U L)) *
          (ψ (Fin.append X U) * ψ W * ψ (Fin.append A L)) =
        (star (ψ W) * ψ W) *
         (star (ψ (Fin.append X A) * star (ψ (Fin.append L A))) *
          (ψ (Fin.append X U) * star (ψ (Fin.append L U)))) := by
    rw [block_roll ψ ha U L,block_roll ψ ha A L]
    simp only [star_mul,star_star,star_pow,star_neg,star_one]
    have h : (-1:ℂ)^k * (-1:ℂ)^k=1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨k,rfl⟩
    linear_combination
      star (ψ W) * ψ W * ψ (Fin.append L A) * star (ψ (Fin.append X A)) *
        ψ (Fin.append X U) * star (ψ (Fin.append L U)) * h

  have mid_total {k d : ℕ} (ψ : Amp (k+k) d) (ha : Antisymmetric ψ) (hu : ∑ f, ‖ψ f‖^2=1) :
      nineSum d (midGrid k) (tensor9 ψ) = (purity ψ:ℂ) := by
    have hunit : ∑ W, star (ψ W)*ψ W = 1 := by
      simp only [abs_complex,← Complex.ofReal_sum,hu,Complex.ofReal_one]
    simp only [nineSum,midGrid,pool_empty,sum_singleton,tensor9,List.append_nil,
      List.nil_append]
    simp only [pool_sum,← ofFn_join,amp_ofFn,mid_term ψ ha]
    rw [sum_comm]
    unfold purity
    simp only [Complex.ofReal_sum]
    apply sum_congr rfl
    intro X _
    apply sum_congr rfl
    intro L _
    rw [← abs_complex,rdm,star_sum]
    simp only [sum_mul,mul_sum]
    simp only [← mul_sum]
    rw [← sum_mul,hunit,one_mul]
    simp only [← sum_mul,← mul_sum]

  have center_sign (k : ℕ) : scaledSign (midGrid k)=(-1:ℂ)^k := by
    apply parity_eq
    simp only [midGrid,inversions,Nat.cast_add,Nat.cast_mul,add_zero,zero_add,zero_mul]
    have h : (k:ZMod 2)+k=0 := by
      rw [← Nat.cast_add]
      exact cast_even ⟨k,rfl⟩
    rw [h,zero_add,zero_mul,add_zero,← sq,ZMod.pow_card]

  exact ⟨@diag_total, @mid_total, @center_sign⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 18000 in
/-- Derive the balanced bound in arbitrary orbital dimension from finite
Gram tests indexed by words of lengths 2k through 4k. -/
theorem gram_bound {k₀ d₀ : ℕ}
    (bound :
      let Grid (α : Type) := α × α × α × α × α × α × α × α × α
      let Lens := Grid ℕ
      let upSwap {α : Type} (T : Grid α) : Grid α := ⟨T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1,T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
      let lowSwap {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2,T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1⟩
      let mirror {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.2.2.1,T.2.2.2.2.2.2.1,T.2.1,T.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.1,T.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
      let shape (n s c f r : ℕ) : Lens :=
        ⟨s+c-r,r,n-(s+c),r+f-c,n-f-r,c,n-(s+f),f,s⟩
      let diagGrid (n : ℕ) : Lens := ⟨n,0,0,0,n,0,0,0,n⟩
      let midGrid (k₀ : ℕ) : Lens := ⟨k₀,0,k₀,0,k₀+k₀,0,k₀,0,k₀⟩
      let n := k₀+k₀
      let wt {v : ℕ} (P : Fin v → Bool) := ∑ i, if P i then 1 else (0 : ℕ)
      let dist {v : ℕ} (P Q : Fin v → Bool) := ∑ i, if P i && !Q i then 1 else (0 : ℕ)
      ∀ F : Lens → ℝ, F (diagGrid n)=1 →
        (∀ T, F (upSwap T)=F T ∧ F (lowSwap T)=F T ∧ F (mirror T)=F T) →
        (∀ s : ℕ, s ≤ n →
          ∃ (m : ℕ) (Z : (Fin (n+s) → Bool) → Fin m → ℂ),
          ∀ c f : ℕ, c ≤ f → f+f ≤ n-s →
            ∀ P Q, wt P=s+c → wt Q=s+f →
            (∑ i, (star (Z P i) * Z Q i).re) =
              (-1:ℝ)^(n-s+(f-c)) * F (shape n s c f (dist P Q))) →
        (-1:ℝ)^k₀ * F (midGrid k₀) ≤ 1 / (n.choose k₀ : ℝ))
    (ψ₀ : (Fin (k₀+k₀) → Fin d₀) → ℂ) (ha₀ : Antisymmetric ψ₀) (hu₀ : ∑ f, ‖ψ₀ f‖^2=1) :
    purity ψ₀ ≤ 1 / ((k₀+k₀).choose k₀ : ℝ) := by
  let Amp (n d : ℕ) := (Fin n → Fin d) → ℂ
  let ampL {n d : ℕ} (ψ : Amp n d) (U : List (Fin d)) : ℂ :=
    if h : U.length=n then ψ (fun i => U[i.val]'(by omega)) else 0
  let pool (d n : ℕ) : Finset (List (Fin d)) :=
    (univ : Finset (Fin n → Fin d)).map ⟨List.ofFn,List.ofFn_injective⟩
  let pick {d : ℕ} (a : Bool) (U : List (Bool × Fin d)) : List (Fin d) :=
    (U.filter fun x => x.1 == a).map Prod.snd
  let turns {d : ℕ} (U : List (Bool × Fin d)) : ℕ :=
    List.rec (motive := fun _ => ℕ) 0
      (fun x V t => t + if x.1 then 0 else (pick true V).length) U
  let atom {n d : ℕ} (ψ : Amp n d) (U : List (Bool × Fin d)) (A B : List (Fin d)) : ℂ :=
    (-1:ℂ)^turns U * ampL ψ (pick true U ++ A) * ampL ψ (B ++ pick false U)
  let taggedZ {n d : ℕ} (ψ : Amp n d) (s c : ℕ) (U : List (Bool × Fin d)) (L : List (Fin d)) : ℂ :=
    (-1:ℂ)^(s*c) * ∑ A ∈ pool d (n-(s+c)), ∑ B ∈ pool d c,
      atom ψ U A B * star (ampL ψ (B++L++A))
  let T3 (d : ℕ) := Bool × Bool × Fin d
  let takeP {d : ℕ} (r : T3 d) : Bool × Fin d := (r.1,r.2.2)
  let takeQ {d : ℕ} (r : T3 d) : Bool × Fin d := (r.2.1,r.2.2)
  let jointZ {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (L : List (Fin d)) (U : List (T3 d)) : ℂ :=
    star (taggedZ ψ s c (U.map takeP) L) * taggedZ ψ s f (U.map takeQ) L
  let labels {d v : ℕ} (P Q : JohnsonGenerating.Word v) (u : Fin v → Fin d) : List (T3 d) :=
    List.ofFn fun i => (P i,Q i,u i)
  let moment {n d v : ℕ} (ψ : Amp n d) (s c f : ℕ) (P Q : JohnsonGenerating.Word v) : ℂ :=
    ∑ L ∈ pool d s, ∑ u : Fin v → Fin d, jointZ ψ s c f L (labels P Q u)
  let Grid (α : Type) := α × α × α × α × α × α × α × α × α
  let Lens := Grid ℕ
  let Cells (d : ℕ) := Grid (List (Fin d))
  let inversions (T : Lens) : ℕ :=
    T.2.1*(T.2.2.2.1+T.2.2.2.2.2.2.1) + T.2.2.1*(T.2.2.2.1+T.2.2.2.2.1+T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1) + T.2.2.2.2.1*T.2.2.2.2.2.2.1 + T.2.2.2.2.2.1*(T.2.2.2.2.2.2.1+T.2.2.2.2.2.2.2.1)
  let scaledSign (T : Lens) : ℂ := (-1:ℂ)^(inversions T)
  let tensor9 {n d : ℕ} (ψ : Amp n d) (X : Cells d) : ℂ :=
    star (ampL ψ (X.1++X.2.1++X.2.2.1) * ampL ψ (X.2.2.2.1++X.2.2.2.2.1++X.2.2.2.2.2.1) * ampL ψ (X.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2)) *
    (ampL ψ (X.1++X.2.2.2.1++X.2.2.2.2.2.2.1) * ampL ψ (X.2.1++X.2.2.2.2.1++X.2.2.2.2.2.2.2.1) * ampL ψ (X.2.2.1++X.2.2.2.2.2.1++X.2.2.2.2.2.2.2.2))
  let nineSum {β : Type} [AddCommMonoid β] (d : ℕ) (T : Lens)
      (F : Cells d → β) : β :=
    ∑ L ∈ pool d T.2.2.2.2.2.2.2.2, ∑ X ∈ pool d T.1, ∑ Y ∈ pool d T.2.1, ∑ Z ∈ pool d T.2.2.2.1,
      ∑ W ∈ pool d T.2.2.2.2.1, ∑ A ∈ pool d T.2.2.1, ∑ B ∈ pool d T.2.2.2.2.2.1,
        ∑ U ∈ pool d T.2.2.2.2.2.2.1, ∑ V ∈ pool d T.2.2.2.2.2.2.2.1, F ⟨X,Y,A,Z,W,B,U,V,L⟩
  let net {n d : ℕ} (ψ : Amp n d) (T : Lens) : ℂ :=
    scaledSign T * nineSum d T (tensor9 ψ)
  let shape (n s c f r : ℕ) : Lens :=
    ⟨s+c-r,r,n-(s+c),r+f-c,n-f-r,c,n-(s+f),f,s⟩
  let pairR {α : Type} [Fintype α] (u v : α → ℂ) : ℝ :=
    ∑ r, (star (u r) * v r).re
  let Zvec {n d : ℕ} (ψ : Amp n d) (s : ℕ) (P : JohnsonGenerating.Word (n+s))
      (arg : (Fin (n+s) → Fin d) × (Fin s → Fin d)) : ℂ :=
    taggedZ ψ s (JohnsonGenerating.wordSize P-s)
      (List.ofFn fun i => (P i,arg.1 i)) (List.ofFn arg.2)
  let upSwap {α : Type} (T : Grid α) : Grid α := ⟨T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1,T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  let lowSwap {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.1,T.2.2.1,T.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2,T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2.1⟩
  let mirror {α : Type} (T : Grid α) : Grid α := ⟨T.1,T.2.2.2.1,T.2.2.2.2.2.2.1,T.2.1,T.2.2.2.2.1,T.2.2.2.2.2.2.2.1,T.2.2.1,T.2.2.2.2.2.1,T.2.2.2.2.2.2.2.2⟩
  let diagGrid (n : ℕ) : Lens := ⟨n,0,0,0,n,0,0,0,n⟩
  let midGrid (k : ℕ) : Lens := ⟨k,0,k,0,k+k,0,k,0,k⟩

  obtain ⟨signed_moment, zvec_moment⟩ :
    (∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (_hn : Even n)
        (s c f : ℕ) (_hs : s ≤ n) (_hc : c ≤ f) (_hf : f+f ≤ n-s)
        (P Q : JohnsonGenerating.Word (n+s)) (_hp : JohnsonGenerating.wordSize P=s+c) (_hq : JohnsonGenerating.wordSize Q=s+f),
      moment ψ s c f P Q =
            (-1:ℂ)^(n-s+(f-c)) * net ψ (shape n s c f (JohnsonGenerating.wordDist P Q))) ∧
    (∀ {n d : ℕ} (ψ : Amp n d) (s c f : ℕ) (P Q : JohnsonGenerating.Word (n+s))
        (_hp : JohnsonGenerating.wordSize P=s+c) (_hq : JohnsonGenerating.wordSize Q=s+f),
      pairR (Zvec ψ s P) (Zvec ψ s Q) = (moment ψ s c f P Q).re) := gram_formula

  have net_moves :
    ∀ {n d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ) (_hn : Even n) (T : Lens),
      net ψ (upSwap T)=net ψ T ∧ net ψ (lowSwap T)=net ψ T ∧
          net ψ (mirror T)=star (net ψ T) := invariant_grid

  obtain ⟨diag_total, mid_total, center_sign⟩ :
    (∀ {n d : ℕ} (ψ : Amp n d) (_hu : ∑ f, ‖ψ f‖^2=1),
      nineSum d (diagGrid n) (tensor9 ψ) = 1) ∧
    (∀ {k d : ℕ} (ψ : Amp (k+k) d) (_ha : Antisymmetric ψ) (_hu : ∑ f, ‖ψ f‖^2=1),
      nineSum d (midGrid k) (tensor9 ψ) = (purity ψ:ℂ)) ∧
    (∀ (k : ℕ),
      scaledSign (midGrid k)=(-1:ℂ)^k) := two_entries

  have even₀ : Even (k₀+k₀) := ⟨k₀,rfl⟩
  let F (T : Lens) := (net ψ₀ T).re
  have diag : F (diagGrid (k₀+k₀)) = 1 := by
    simp [F,net,diag_total ψ₀ hu₀]
    simp [scaledSign,inversions,diagGrid]
  have moves (T : Lens) : F (upSwap T)=F T ∧ F (lowSwap T)=F T ∧ F (mirror T)=F T := by
    obtain ⟨h₁,h₂,h₃⟩ := net_moves ψ₀ ha₀ even₀ T
    simp [F,h₁,h₂,h₃]
  have steps (s : ℕ) (hs : s ≤ k₀+k₀) :
      ∃ (m : ℕ) (Z : (Fin (k₀+k₀+s) → Bool) → Fin m → ℂ),
        ∀ c f : ℕ, c ≤ f → f+f ≤ k₀+k₀-s →
        ∀ P Q, JohnsonGenerating.wordSize P=s+c → JohnsonGenerating.wordSize Q=s+f →
        (∑ i, (star (Z P i) * Z Q i).re) =
          (-1:ℝ)^(k₀+k₀-s+(f-c)) * F (shape (k₀+k₀) s c f (JohnsonGenerating.wordDist P Q)) := by
    let E := (Fin (k₀+k₀+s) → Fin d₀) × (Fin s → Fin d₀)
    let e := (Fintype.equivFin E).symm
    refine ⟨Fintype.card E,fun P i => Zvec ψ₀ s P (e i),?_⟩
    intro c f hc hf P Q hp hq
    have he : (∑ i, (star (Zvec ψ₀ s P (e i)) * Zvec ψ₀ s Q (e i)).re) =
        pairR (Zvec ψ₀ s P) (Zvec ψ₀ s Q) :=
      Equiv.sum_comp e (fun i => (star (Zvec ψ₀ s P i) * Zvec ψ₀ s Q i).re)
    rw [he,zvec_moment ψ₀ s c f P Q hp hq,signed_moment ψ₀ ha₀ even₀ s c f hs hc hf P Q hp hq]
    simp only [← Complex.ofReal_one,← Complex.ofReal_neg,← Complex.ofReal_pow,
      Complex.re_ofReal_mul,F]
  have hmid : F (midGrid k₀) = (-1:ℝ)^k₀ * purity ψ₀ := by
    unfold F net
    rw [center_sign,mid_total ψ₀ ha₀ hu₀]
    simp only [← Complex.ofReal_one,← Complex.ofReal_neg,← Complex.ofReal_pow,
      Complex.re_ofReal_mul,Complex.ofReal_re]
  have hb := bound F diag moves steps
  rw [hmid,← mul_assoc,← pow_add,Even.neg_one_pow even₀,one_mul] at hb
  exact hb

theorem panel_bounds (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {k d : ℕ} (hl : 47 ≤ k) (hh : k ≤ 55)
    (ψ : (Fin (k+k) → Fin d) → ℂ) (ha : Antisymmetric ψ) (hu : ∑ f, ‖ψ f‖^2=1) :
    purity ψ ≤ 1 / ((k+k).choose k : ℝ) := by
  by_cases he : k=47
  · subst k
    exact gram_bound h1 ψ ha hu
  by_cases h : k ≤ 49
  · exact gram_bound (h2 k (by omega) h) ψ ha hu
  by_cases g : k ≤ 52
  · exact gram_bound (h3 k (by omega) g) ψ ha hu
  exact gram_bound (h4 k (by omega) hh) ψ ha hu

theorem main : H1 → H2 → H3 → H4 → OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1.H2 := by
  intro h1 h2 h3 h4 d k hl hu _ z X Y hx hy hno has _ _ B a b P Q Z _ _ _
  exact ExteriorCuts.necessary (panel_bounds h1 h2 h3 h4 hl hu) z X Y hx hy hno has

end OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H2_R1

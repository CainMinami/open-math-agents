import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R2

/-!
Source: Fang and Xia, https://arxiv.org/abs/2506.00360, Conjecture 4.1.
Credit: @djinyus. We use @kumagi's folding and oddWalk in PR 404133.

M is the folded incidence matrix. The coloring becomes a ternary vector
with Mf=f and M(f²)=2-f² on the even half. H1 asks only about the linear
equation, for unrestricted integer vectors. The predicted zero marginals
have order up to n/2-1. The proof below turns them into a local bound:
every nonempty slice fixing r positions has at least 2^(n/2-r) points.
This applies separately to every union of support components.

H2 asks for a strict packing obstruction with these constraints.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R2_H2_R1
open OMA.S_arxiv_2506_00360 OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R2
open Equiv Perm Relation Finset
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → Even n → ∀ p ∈ transpositions n,
    ∀ f : SymmetricGroup n → ℤ, (∀ x, sign x ≠ 1 → f x = 0) →
      (∀ g, sign g = 1 →
        (∑ x : SymmetricGroup n, if g*p*x⁻¹ ∈ transpositions n then f x else 0) = f g) →
      ∀ (I : Finset (Fin n)) (b : Fin n → Fin n), I.card < n/2 →
        (∑ x : SymmetricGroup n, if ∀ i ∈ I, x i = b i then f x else 0) = 0

def H2 : Prop :=
  ∀ n : ℕ, 12 ≤ n → Even n →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 2) →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n / 2) * Nat.factorial (n - n / 2) →
    ∃ p ∈ transpositions n,
    let N := fun g x : SymmetricGroup n => g*p*x⁻¹ ∈ transpositions n
    ∀ f : SymmetricGroup n → ℤ,
      (∀ x, f x = 0 ∨ f x = 1 ∨ f x = -1) →
      (∀ x, sign x ≠ 1 → f x = 0) →
      (∀ g, sign g = 1 → (∑ x, if N g x then f x else 0) = f g) →
      (∀ U : Set (SymmetricGroup n), (∀ x ∈ U, f x ≠ 0) →
        (∀ g x y, sign g = 1 → N g x → N g y → x ∈ U → f y ≠ 0 → y ∈ U) →
        ∀ (I : Finset (Fin n)) (b : Fin n → Fin n),
          let S := univ.filter fun x : SymmetricGroup n => x ∈ U ∧ ∀ i ∈ I, x i = b i
          (I.card < n/2 → (∑ x ∈ S, f x) = 0) ∧
          (S.Nonempty → 2^(n/2-I.card) ≤ S.card)) →
      ∃ g, sign g = 1 ∧ (∑ x, if N g x then (f x)^2 else 0) + (f g)^2 ≠ 2

theorem slice_bound {n k : ℕ} (f : SymmetricGroup n → ℤ)
    (U : Set (SymmetricGroup n)) (nz : ∀ x ∈ U, f x ≠ 0)
    (cancel : ∀ (I : Finset (Fin n)) (b : Fin n → Fin n), I.card < k →
      (∑ x ∈ univ.filter (fun x : SymmetricGroup n => x ∈ U ∧ ∀ i ∈ I, x i = b i), f x) = 0)
    (d : ℕ) (I : Finset (Fin n)) (b : Fin n → Fin n) (le : I.card+d ≤ k) :
    let S := univ.filter fun x : SymmetricGroup n => x ∈ U ∧ ∀ i ∈ I, x i = b i
    S.Nonempty → 2^d ≤ S.card := by
  induction d generalizing I b with
  | zero =>
    intro S h
    simpa using card_pos.mpr h
  | succ d ih =>
    intro S h
    obtain ⟨x,hx⟩ := h
    have ux := (mem_filter.mp hx).2
    have other : ∃ y ∈ S, y ≠ x := by
      by_contra! h
      have singleton : S = {x} := by
        ext u
        exact ⟨fun hu => mem_singleton.mpr (h u hu),fun hu => (mem_singleton.mp hu).symm ▸ hx⟩
      have zero : ∑ u ∈ S, f u = 0 := cancel I b (by omega)
      rw [singleton,sum_singleton] at zero
      exact nz x ux.1 zero
    obtain ⟨y,hy,ne⟩ := other
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! same
      exact ne (Equiv.ext fun j => (same j).symm)
    let J := insert i I
    have room : J.card+d ≤ k := by
      have : J.card ≤ I.card+1 := card_insert_le _ _
      omega
    let T (u : SymmetricGroup n) := univ.filter fun v : SymmetricGroup n =>
      v ∈ U ∧ ∀ j ∈ J, v j = u j
    have sub (u) (hu : u ∈ S) : T u ⊆ S := by
      intro v hv
      have hv' := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨mem_univ _,hv'.1,?_⟩
      intro j hj
      exact (hv'.2 _ (mem_insert_of_mem hj)).trans ((mem_filter.mp hu).2.2 _ hj)
    have big (u) (hu : u ∈ S) : 2^d ≤ (T u).card := by
      apply ih J u room
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1,fun _ _ => rfl⟩⟩
    have dis : Disjoint (T x) (T y) := by
      apply disjoint_left.mpr
      intro v vx vy
      have h : i ∈ J := mem_insert_self _ _
      exact hi (((mem_filter.mp vx).2.2 _ h).symm.trans ((mem_filter.mp vy).2.2 _ h))
    have cap := card_le_card (union_subset (sub x hx) (sub y hy))
    rw [card_union_of_disjoint dis] at cap
    rw [pow_succ, Nat.mul_two]
    exact (Nat.add_le_add (big x hx) (big y hy)).trans cap

theorem components {n : ℕ} (hn : 12 ≤ n) (en : Even n) (mom : H1)
    {p : SymmetricGroup n} (hp : p ∈ transpositions n)
    (f : SymmetricGroup n → ℤ) (even : ∀ x, sign x ≠ 1 → f x = 0)
    (eigen : ∀ g, sign g = 1 →
      (∑ x : SymmetricGroup n, if g*p*x⁻¹ ∈ transpositions n then f x else 0) = f g)
    (U : Set (SymmetricGroup n)) (nz : ∀ x ∈ U, f x ≠ 0)
    (closed : ∀ g x y, sign g = 1 → g*p*x⁻¹ ∈ transpositions n →
      g*p*y⁻¹ ∈ transpositions n → x ∈ U → f y ≠ 0 → y ∈ U) :
    ∀ (I : Finset (Fin n)) (b : Fin n → Fin n),
      let S := univ.filter fun x : SymmetricGroup n => x ∈ U ∧ ∀ i ∈ I, x i = b i
      (I.card < n/2 → (∑ x ∈ S, f x) = 0) ∧ (S.Nonempty → 2^(n/2-I.card) ≤ S.card) := by
  let h := fun x => if x ∈ U then f x else 0
  have he (x) (hx : sign x ≠ 1) : h x = 0 := by simp [h,even x hx]
  have eig (g) (hg : sign g = 1) :
      (∑ x : SymmetricGroup n, if g*p*x⁻¹ ∈ transpositions n then h x else 0) = h g := by
    by_cases hit : ∃ x ∈ U, g*p*x⁻¹ ∈ transpositions n
    · obtain ⟨x,hx,nx⟩ := hit
      have agree (y) (ny : g*p*y⁻¹ ∈ transpositions n) : h y = f y := by
        by_cases z : f y = 0
        · simp [h,z]
        · exact if_pos (closed g x y hg nx ny hx z)
      rw [agree g (loop hp g), ← eigen g hg]
      apply sum_congr rfl
      intro y _
      split
      · exact agree y (by assumption)
      · rfl
    · push Not at hit
      have out : g ∉ U := fun h => hit _ h (loop hp g)
      rw [show h g = 0 from if_neg out]
      apply sum_eq_zero
      intro x _
      split
      · exact if_neg (fun m => hit _ m (by assumption))
      · rfl
  have cancel (I : Finset (Fin n)) (b : Fin n → Fin n) (l : I.card < n/2) :
      (∑ x ∈ univ.filter (fun x : SymmetricGroup n => x ∈ U ∧ ∀ i ∈ I, x i = b i), f x) = 0 := by
    rw [sum_filter]
    refine Eq.trans ?_ (mom n hn en p hp h he eig I b l)
    refine sum_congr rfl ?_
    intro x _
    by_cases hx : x ∈ U <;> simp [h,hx]
  intro I b S
  refine ⟨cancel I b,?_⟩
  by_cases lt : I.card ≤ n/2
  · exact slice_bound f U nz cancel _ I b (by omega)
  · intro non
    simpa [Nat.sub_eq_zero_of_le (lt_of_not_ge lt).le] using card_pos.mpr non

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R2.H2 := by
  intro mom obstruction n hn en d₁ d₂
  obtain ⟨p,hp,bad⟩ := obstruction n hn en d₁ d₂
  refine ⟨p,hp,?_⟩
  intro N E even one two R _
  have sym (x y) : R x y → R y x := by
    rintro ⟨hx,hy,ne,g,hg,ge,nx,ny⟩
    exact ⟨hy,hx,ne.symm,g,hg,ge,ny,nx⟩
  by_contra no
  obtain ⟨c,hc⟩ := (oddWalk R sym).mp no
  let f := fun x => if x ∈ E then (if c x then (1:ℤ) else -1) else 0
  have vals (x) : f x = 0 ∨ f x = 1 ∨ f x = -1 := by
    unfold f
    split_ifs <;> simp
  have outside (x) (hx : sign x ≠ 1) : f x = 0 :=
    if_neg fun m => hx (even x m)
  let A := fun g => univ.filter fun x => x ∈ E ∧ N g x
  have sum_on (g) (F : ℤ → ℤ) (zero : F 0 = 0) :
      (∑ x, if N g x then F (f x) else 0) = ∑ x ∈ A g, F (f x) := by
    unfold A
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro x _
    by_cases h : x ∈ E <;> simp [h,f,zero]
  have local_eq (g) (hg : sign g = 1) :
      (∑ x, if N g x then f x else 0) = f g ∧
      (∑ x, if N g x then (f x)^2 else 0) + (f g)^2 = 2 := by
    have lin := sum_on g (fun z => z) rfl
    have quad := sum_on g (fun z => z^2) (by decide)
    rw [lin,quad]
    by_cases m : g ∈ E
    · have h : A g = {g} := by
        ext x
        simp only [A,mem_filter,mem_univ,true_and,mem_singleton]
        exact ⟨fun h => one g hg m x h.1 h.2,by intro h; subst x; exact ⟨m,loop hp g⟩⟩
      rw [h,sum_singleton,sum_singleton]
      by_cases q : c g <;> simp [f,m,q]
    · obtain ⟨x,y,ne,pair⟩ := two g hg m
      have h : A g = {x,y} := by
        ext z
        simpa only [A,mem_filter,mem_univ,true_and,mem_insert,mem_singleton] using pair z
      obtain ⟨ex,nx⟩ := (pair x).mpr (Or.inl rfl)
      obtain ⟨ey,ny⟩ := (pair y).mpr (Or.inr rfl)
      have opp := hc x y ⟨ex,ey,ne,g,hg,m,nx,ny⟩
      simp only [h,sum_insert (notMem_singleton.mpr ne),sum_singleton]
      by_cases q : c y <;> simp [f,ex,ey,m,opp,q]
  have eig := fun g hg => (local_eq g hg).1
  obtain ⟨g,hg,h⟩ := bad f vals outside eig (components hn en mom hp f outside eig)
  exact h (local_eq g hg).2

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R2_H2_R1

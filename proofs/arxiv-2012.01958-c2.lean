import OMAStatements.S_arxiv_2012_01958_c2
import Mathlib

namespace P201201958
open MvPolynomial OMA.S_arxiv_2012_01958_c2

lemma gen {B : Type} [CommRing B] (l : List B) (r : B) :
    IsSMulRegular (B ⧸ (Ideal.ofList l • ⊤ : Submodule B B)) r ↔
      ∀ x, r * x ∈ Ideal.ofList l → x ∈ Ideal.ofList l := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, smul_eq_mul, Ideal.mul_top]
  rfl

lemma gen3 {B : Type} [CommRing B] (a b c : B) : RingTheory.Sequence.IsRegular B [a, b, c] ↔
    ((∀ x, a * x ∈ Ideal.ofList [] → x ∈ Ideal.ofList []) ∧
      (∀ x, b * x ∈ Ideal.ofList [a] → x ∈ Ideal.ofList [a]) ∧
      (∀ x, c * x ∈ Ideal.ofList [a, b] → x ∈ Ideal.ofList [a, b])) ∧
      (1 : B) ∉ Ideal.ofList [a, b, c] := by
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_iff_Fin]
  refine and_congr ?_ ?_
  · rw [← gen, ← gen, ← gen]
    constructor
    · intro H
      exact ⟨H ⟨0, by simp⟩, H ⟨1, by simp⟩, H ⟨2, by simp⟩⟩
    · rintro ⟨H0, H1, H2⟩ ⟨i, hi⟩
      have hi' : i < 3 := by simpa using hi
      interval_cases i
      · exact H0
      · exact H1
      · exact H2
  · rw [smul_eq_mul, Ideal.mul_top, ne_comm, Ne, Ideal.eq_top_iff_one]

section
variable {k : Type} [Field k] {d : ℕ} {A : Set (Fin 3 →₀ ℕ)}

lemma mono_mem {s : Fin 3 →₀ ℕ} (hs : s ∈ AddSubmonoid.closure A) (c : k) :
    monomial s c ∈ coordRing k A := by
  have h : monomial s (1 : k) ∈ coordRing k A := by
    induction hs using AddSubmonoid.closure_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | zero => exact Subalgebra.one_mem _
    | add x y _ _ hx hy =>
      have := Subalgebra.mul_mem _ hx hy
      rwa [monomial_mul, one_mul] at this
  have := Subalgebra.smul_mem _ h c
  rwa [smul_monomial, smul_eq_mul, mul_one] at this

lemma supp_mem {f : MvPolynomial (Fin 3) k} (hf : f ∈ coordRing k A) :
    ∀ s ∈ f.support, s ∈ AddSubmonoid.closure A := by
  classical
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    intro s hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton.1 this]
    exact AddSubmonoid.subset_closure ha
  | algebraMap r =>
    intro s hs
    have := support_monomial_subset (s := 0) (a := r) hs
    rw [Finset.mem_singleton.1 this]
    exact zero_mem _
  | add x y _ _ hx hy =>
    intro s hs
    rcases Finset.mem_union.1 (support_add hs) with h | h
    · exact hx s h
    · exact hy s h
  | mul x y _ _ hx hy =>
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul x y hs)
    exact add_mem (hx a ha) (hy b hb)

/-- `s` is divisible in the semigroup by one of the chosen powers. -/
def In (d : ℕ) (A : Set (Fin 3 →₀ ℕ)) (l : List (Fin 3)) (s : Fin 3 →₀ ℕ) : Prop :=
  ∃ i ∈ l, ∃ t ∈ AddSubmonoid.closure A, s = t + Finsupp.single i d

lemma ideal_mem (h : IsSystem d A) (l : List (Fin 3)) (f : coordRing k A) :
    f ∈ Ideal.ofList (l.map (pw k h)) ↔ ∀ s ∈ (f : MvPolynomial (Fin 3) k).support, In d A l s := by
  classical
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      intro s hs
      have := support_monomial_subset hs
      rw [Finset.mem_singleton.1 this]
      exact ⟨i, hi, 0, zero_mem _, by simp⟩
    | zero => intro s hs; simp at hs
    | add x y _ _ hx hy =>
      intro s hs
      rcases Finset.mem_union.1 (support_add hs) with h | h
      · exact hx s h
      · exact hy s h
    | smul a x _ hx =>
      intro s hs
      obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 (support_mul (a : MvPolynomial (Fin 3) k) x hs)
      obtain ⟨i, hi, t, ht, rfl⟩ := hx q hq
      exact ⟨i, hi, p + t, add_mem (supp_mem a.2 p hp) ht, (add_assoc _ _ _).symm⟩
  · intro hf
    have e : f = ∑ s ∈ (f : MvPolynomial (Fin 3) k).support.attach,
        (⟨monomial s.1 (coeff s.1 (f : MvPolynomial (Fin 3) k)), mono_mem (supp_mem f.2 _ s.2) _⟩ :
          coordRing k A) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      simp only
      rw [Finset.sum_attach _ (fun s => monomial s (coeff s (f : MvPolynomial (Fin 3) k)))]
      exact (support_sum_monomial_coeff _).symm
    rw [e]
    refine Ideal.sum_mem _ fun s _ => ?_
    obtain ⟨i, hi, t, ht, hst⟩ := hf s.1 s.2
    have : (⟨monomial s.1 (coeff s.1 (f : MvPolynomial (Fin 3) k)), mono_mem (supp_mem f.2 _ s.2) _⟩ :
        coordRing k A) = ⟨monomial t (coeff s.1 (f : MvPolynomial (Fin 3) k)), mono_mem ht _⟩ * pw k h i := by
      apply Subtype.ext
      change _ = monomial t _ * monomial (Finsupp.single i d) 1
      rw [monomial_mul, mul_one, ← hst]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_map.2 ⟨i, hi, rfl⟩))

lemma reg_iff (h : IsSystem d A) (l : List (Fin 3)) (j : Fin 3) :
    (∀ x : coordRing k A, pw k h j * x ∈ Ideal.ofList (l.map (pw k h)) → x ∈ Ideal.ofList (l.map (pw k h))) ↔
    ∀ s ∈ AddSubmonoid.closure A, In d A l (s + Finsupp.single j d) → In d A l s := by
  classical
  constructor
  · intro H s hs hIn
    have h1 := H ⟨monomial s 1, mono_mem hs _⟩ (by
      rw [ideal_mem]
      intro u hu
      have hu' : u ∈ (monomial (Finsupp.single j d) (1 : k) * monomial s 1).support := hu
      rw [monomial_mul] at hu'
      rw [Finset.mem_singleton.1 (support_monomial_subset hu'), add_comm]
      exact hIn)
    rw [ideal_mem] at h1
    exact h1 s (by simp [support_monomial])
  · intro H f hf
    rw [ideal_mem] at hf
    rw [ideal_mem]
    intro s hs
    refine H s (supp_mem f.2 s hs) (hf _ ?_)
    rw [mem_support_iff] at hs ⊢
    change coeff _ (monomial (Finsupp.single j d) (1 : k) * (f : MvPolynomial (Fin 3) k)) ≠ 0
    rw [add_comm, coeff_monomial_mul, one_mul]
    exact hs

lemma criterion (h : IsSystem d A) (hd : 0 < d) :
    RingTheory.Sequence.IsRegular (coordRing k A) [pw k h 0, pw k h 1, pw k h 2] ↔ Exchange d A := by
  have hw : RingTheory.Sequence.IsRegular (coordRing k A) [pw k h 0, pw k h 1, pw k h 2] ↔
      (∀ s ∈ AddSubmonoid.closure A, In d A [0] (s + Finsupp.single 1 d) → In d A [0] s) ∧
      (∀ s ∈ AddSubmonoid.closure A, In d A [0, 1] (s + Finsupp.single 2 d) → In d A [0, 1] s) := by
    rw [gen3]
    have h0 := reg_iff (k := k) h [] 0
    have h1 := reg_iff (k := k) h [0] 1
    have h2 := reg_iff (k := k) h [0, 1] 2
    constructor
    · rintro ⟨⟨-, H1, H2⟩, -⟩
      exact ⟨h1.1 H1, h2.1 H2⟩
    · rintro ⟨H1, H2⟩
      refine ⟨⟨h0.2 fun s _ hs => ?_, h1.2 H1, h2.2 H2⟩, ?_⟩
      · obtain ⟨i, hi, -⟩ := hs
        simp at hi
      · intro h3
        replace h3 : (1 : coordRing k A) ∈ Ideal.ofList ([0, 1, 2].map (pw k h)) := h3
        rw [ideal_mem] at h3
        obtain ⟨i, -, t, -, ht⟩ := h3 0 (by
          rw [mem_support_iff]
          change coeff 0 (1 : MvPolynomial (Fin 3) k) ≠ 0
          simp)
        have := congrArg (fun f => f i) ht
        simp at this
        omega
  rw [hw]
  have fin_cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  constructor
  · rintro ⟨H1, H2⟩
    have mem1 : ∀ i, Finsupp.single i d ∈ AddSubmonoid.closure A := fun i =>
      AddSubmonoid.subset_closure (h.2 i)
    have c01 : ∀ s ∈ AddSubmonoid.closure A, ∀ s' ∈ AddSubmonoid.closure A,
        s + Finsupp.single 1 d = s' + Finsupp.single 0 d →
        ∃ t ∈ AddSubmonoid.closure A, s = t + Finsupp.single 0 d := by
      intro s hs s' hs' e
      obtain ⟨i, hi, t, ht, e'⟩ := H1 s hs ⟨0, by simp, s', hs', e⟩
      rw [List.mem_singleton.1 hi] at e'
      exact ⟨t, ht, e'⟩
    have size : ∀ (t : Fin 3 →₀ ℕ) i, (t + Finsupp.single i d).degree = t.degree + d := by
      intro t i; rw [map_add, Finsupp.degree_single]
    have c02 : ∀ n, ∀ s ∈ AddSubmonoid.closure A, s.degree = n → ∀ s' ∈ AddSubmonoid.closure A,
        s + Finsupp.single 2 d = s' + Finsupp.single 0 d →
        ∃ t ∈ AddSubmonoid.closure A, s = t + Finsupp.single 0 d := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro s hs hn s' hs' e
        obtain ⟨i, hi, t, ht, e'⟩ := H2 s hs ⟨0, by simp, s', hs', e⟩
        have hi' : i = 0 ∨ i = 1 := by simpa using hi
        rcases hi' with rfl | rfl
        · exact ⟨t, ht, e'⟩
        · obtain ⟨u, hu, eu⟩ := c01 (t + Finsupp.single 2 d) (add_mem ht (mem1 2)) s' hs' (by
            rw [← e, e', add_right_comm])
          obtain ⟨v, hv, ev⟩ := ih t.degree (by rw [← hn, e', size]; omega) t ht rfl u hu eu
          exact ⟨v + Finsupp.single 1 d, add_mem hv (mem1 1), by rw [e', ev, add_right_comm]⟩
    have c12 : ∀ n, ∀ s ∈ AddSubmonoid.closure A, s.degree = n → ∀ s' ∈ AddSubmonoid.closure A,
        s + Finsupp.single 2 d = s' + Finsupp.single 1 d →
        ∃ t ∈ AddSubmonoid.closure A, s = t + Finsupp.single 1 d := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro s hs hn s' hs' e
        obtain ⟨i, hi, t, ht, e'⟩ := H2 s hs ⟨1, by simp, s', hs', e⟩
        have hi' : i = 0 ∨ i = 1 := by simpa using hi
        rcases hi' with rfl | rfl
        · obtain ⟨u, hu, eu⟩ := c01 s' hs' (t + Finsupp.single 2 d) (add_mem ht (mem1 2)) (by
            rw [← e, e', add_right_comm])
          have e3 : t + Finsupp.single 2 d = u + Finsupp.single 1 d := by
            apply add_right_cancel (b := Finsupp.single 0 d)
            rw [add_right_comm, ← e', e, eu, add_right_comm]
          obtain ⟨v, hv, ev⟩ := ih t.degree (by rw [← hn, e', size]; omega) t ht rfl u hu e3
          exact ⟨v + Finsupp.single 0 d, add_mem hv (mem1 0), by rw [e', ev, add_right_comm]⟩
        · exact ⟨t, ht, e'⟩
    have flip : ∀ i j : Fin 3, (∀ s ∈ AddSubmonoid.closure A, ∀ s' ∈ AddSubmonoid.closure A,
        s + Finsupp.single j d = s' + Finsupp.single i d →
        ∃ t ∈ AddSubmonoid.closure A, s = t + Finsupp.single i d) →
        ∀ s ∈ AddSubmonoid.closure A, ∀ s' ∈ AddSubmonoid.closure A,
        s + Finsupp.single i d = s' + Finsupp.single j d →
        ∃ t ∈ AddSubmonoid.closure A, s = t + Finsupp.single j d := by
      intro i j H s hs s' hs' e
      obtain ⟨t, ht, e'⟩ := H s' hs' s hs e.symm
      refine ⟨t, ht, add_right_cancel (b := Finsupp.single i d) ?_⟩
      rw [e, e', add_right_comm]
    intro i j hij
    have k02 := fun s hs s' hs' e => c02 _ s hs rfl s' hs' e
    have k12 := fun s hs s' hs' e => c12 _ s hs rfl s' hs' e
    rcases fin_cases3 i with rfl | rfl | rfl <;> rcases fin_cases3 j with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact c01
    · exact k02
    · exact flip _ _ c01
    · exact absurd rfl hij
    · exact k12
    · exact flip _ _ k02
    · exact flip _ _ k12
    · exact absurd rfl hij
  · intro H
    constructor
    · rintro s hs ⟨i, hi, t, ht, e⟩
      have hi' : i = 0 := by simpa using hi
      subst hi'
      obtain ⟨u, hu, e'⟩ := H 0 1 (by decide) s hs t ht e
      exact ⟨0, by simp, u, hu, e'⟩
    · rintro s hs ⟨i, hi, t, ht, e⟩
      have hi' : i = 0 ∨ i = 1 := by simpa using hi
      rcases hi' with rfl | rfl
      · obtain ⟨u, hu, e'⟩ := H 0 2 (by decide) s hs t ht e
        exact ⟨0, by simp, u, hu, e'⟩
      · obtain ⟨u, hu, e'⟩ := H 1 2 (by decide) s hs t ht e
        exact ⟨1, by simp, u, hu, e'⟩
end

@[simp] lemma ex0 (a b c : ℕ) : ex a b c 0 = a := by simp [ex]
@[simp] lemma ex1 (a b c : ℕ) : ex a b c 1 = b := by simp [ex]
@[simp] lemma ex2 (a b c : ℕ) : ex a b c 2 = c := by simp [ex]

lemma ext3 {s t : Fin 3 →₀ ℕ} (h0 : s 0 = t 0) (h1 : s 1 = t 1) (h2 : s 2 = t 2) : s = t := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma sing (d : ℕ) : Finsupp.single (0 : Fin 3) d = ex d 0 0 ∧ Finsupp.single (1 : Fin 3) d = ex 0 d 0 ∧
    Finsupp.single (2 : Fin 3) d = ex 0 0 d := by
  simp [ex]

lemma sys3 : IsSystem 3 A3 := by
  obtain ⟨h0, h1, h2⟩ := sing 3
  refine ⟨?_, fun i => ?_⟩
  · rintro a (rfl | rfl | rfl | rfl) <;> simp
  · fin_cases i
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))

lemma sys5 : IsSystem 5 A5 := by
  obtain ⟨h0, h1, h2⟩ := sing 5
  refine ⟨?_, fun i => ?_⟩
  · rintro a (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · fin_cases i
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))

lemma mem3 (s : Fin 3 →₀ ℕ) : s ∈ AddSubmonoid.closure A3 ↔
    ∃ a b c e, s 0 = 3 * a + e ∧ s 1 = 3 * b + e ∧ s 2 = 3 * c + e := by
  constructor
  · intro hs
    induction hs using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨1, 0, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp⟩
      · exact ⟨0, 0, 0, 1, by simp⟩
    | zero => exact ⟨0, 0, 0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, c, e, h0, h1, h2⟩ := hx
      obtain ⟨a', b', c', e', h0', h1', h2'⟩ := hy
      refine ⟨a + a', b + b', c + c', e + e', ?_, ?_, ?_⟩ <;> simp only [Finsupp.add_apply] <;> omega
  · rintro ⟨a, b, c, e, h0, h1, h2⟩
    have : s = a • ex 3 0 0 + b • ex 0 3 0 + c • ex 0 0 3 + e • ex 1 1 1 := by
      apply ext3 <;> simp <;> omega
    rw [this]
    have g : ∀ x ∈ A3, ∀ n : ℕ, n • x ∈ AddSubmonoid.closure A3 := fun x hx n =>
      nsmul_mem (AddSubmonoid.subset_closure hx) n
    exact add_mem (add_mem (add_mem (g _ (by simp [A3]) _) (g _ (by simp [A3]) _)) (g _ (by simp [A3]) _))
      (g _ (by simp [A3]) _)

lemma mem5 (s : Fin 3 →₀ ℕ) (hs : s ∈ AddSubmonoid.closure A5) :
    ∃ a b c e f g, s 0 = 5 * a + 4 * e + 4 * f + g ∧ s 1 = 5 * b + e + 4 * g ∧ s 2 = 5 * c + f := by
  induction hs using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 0, 0, 0, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, 0, 0, 0, by simp⟩
    · exact ⟨0, 0, 1, 0, 0, 0, by simp⟩
    · exact ⟨0, 0, 0, 1, 0, 0, by simp⟩
    · exact ⟨0, 0, 0, 0, 1, 0, by simp⟩
    · exact ⟨0, 0, 0, 0, 0, 1, by simp⟩
  | zero => exact ⟨0, 0, 0, 0, 0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, c, e, f, g, h0, h1, h2⟩ := hx
    obtain ⟨a', b', c', e', f', g', h0', h1', h2'⟩ := hy
    refine ⟨a + a', b + b', c + c', e + e', f + f', g + g', ?_, ?_, ?_⟩ <;>
      simp only [Finsupp.add_apply] <;> omega

lemma exch3 : Exchange 3 A3 := by
  intro i j hij s hs s' hs' e
  rw [mem3] at hs hs'
  obtain ⟨a, b, c, m, h0, h1, h2⟩ := hs
  obtain ⟨a', b', c', m', h0', h1', h2'⟩ := hs'
  have e0 := congrArg (fun f => f 0) e
  have e1 := congrArg (fun f => f 1) e
  have e2 := congrArg (fun f => f 2) e
  obtain ⟨z0, z1, z2⟩ := sing 3
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl
  · have hle : 3 ≤ s 0 := by
      rcases cases3 j with rfl | rfl | rfl
      · exact absurd rfl hij
      · simp [z0, z1] at e0; omega
      · simp [z0, z2] at e0; omega
    refine ⟨ex (s 0 - 3) (s 1) (s 2), ?_, ?_⟩
    · rw [mem3]
      by_cases ha : a = 0
      · exact ⟨0, b + 1, c + 1, m - 3, by simp; omega, by simp; omega, by simp; omega⟩
      · exact ⟨a - 1, b, c, m, by simp; omega, by simp; omega, by simp; omega⟩
    · rw [z0]; apply ext3 <;> simp; omega
  · have hle : 3 ≤ s 1 := by
      rcases cases3 j with rfl | rfl | rfl
      · simp [z0, z1] at e1; omega
      · exact absurd rfl hij
      · simp [z1, z2] at e1; omega
    refine ⟨ex (s 0) (s 1 - 3) (s 2), ?_, ?_⟩
    · rw [mem3]
      by_cases ha : b = 0
      · exact ⟨a + 1, 0, c + 1, m - 3, by simp; omega, by simp; omega, by simp; omega⟩
      · exact ⟨a, b - 1, c, m, by simp; omega, by simp; omega, by simp; omega⟩
    · rw [z1]; apply ext3 <;> simp; omega
  · have hle : 3 ≤ s 2 := by
      rcases cases3 j with rfl | rfl | rfl
      · simp [z0, z2] at e2; omega
      · simp [z1, z2] at e2; omega
      · exact absurd rfl hij
    refine ⟨ex (s 0) (s 1) (s 2 - 3), ?_, ?_⟩
    · rw [mem3]
      by_cases ha : c = 0
      · exact ⟨a + 1, b + 1, 0, m - 3, by simp; omega, by simp; omega, by simp; omega⟩
      · exact ⟨a, b, c - 1, m, by simp; omega, by simp; omega, by simp; omega⟩
    · rw [z2]; apply ext3 <;> simp; omega

lemma nexch5 : ¬ Exchange 5 A5 := by
  intro H
  obtain ⟨z0, z1, z2⟩ := sing 5
  have g : ∀ x ∈ A5, ∀ n : ℕ, n • x ∈ AddSubmonoid.closure A5 := fun x hx n =>
    nsmul_mem (AddSubmonoid.subset_closure hx) n
  obtain ⟨t, ht, e⟩ := H 1 0 (by decide) (3 • ex 1 4 0) (g _ (by simp [A5]) 3)
    (2 • ex 4 1 0 + 1 • ex 0 5 0) (add_mem (g _ (by simp [A5]) 2) (g _ (by simp [A5]) 1))
    (by rw [z0, z1]; apply ext3 <;> simp)
  have e0 := congrArg (fun f => f 0) e
  have e1 := congrArg (fun f => f 1) e
  have e2 := congrArg (fun f => f 2) e
  rw [z1] at e0 e1 e2
  simp at e0 e1 e2
  obtain ⟨a, b, c, p, q, r, h0, h1, h2⟩ := mem5 t ht
  have ha : a = 0 := by omega
  have hp : p = 0 := by omega
  have hq : q = 0 := by omega
  subst ha hp hq
  omega

lemma lef (k : Type) [Field k] (a b c : k) : (C a * X 0 + C b * X 1 + C c * X 2) * X 0 ^ 4 ∈
    Ideal.span ((fun s => monomial s (1 : k)) '' A5) := by
  have g : ∀ s ∈ A5, monomial s (1 : k) ∈ Ideal.span ((fun s => monomial s (1 : k)) '' A5) :=
    fun s hs => Ideal.subset_span ⟨s, hs, rfl⟩
  have m : ∀ p q r : ℕ, monomial (ex p q r) (1 : k) = X 0 ^ p * X 1 ^ q * X 2 ^ r := by
    intro p q r
    rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul, ex]
    simp
  have e : (C a * X 0 + C b * X 1 + C c * X 2) * X 0 ^ 4 =
      C a * monomial (ex 5 0 0) (1 : k) + C b * monomial (ex 4 1 0) 1 + C c * monomial (ex 4 0 1) 1 := by
    rw [m, m, m]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (g _ (by simp [A5])))
    (Ideal.mul_mem_left _ _ (g _ (by simp [A5])))) (Ideal.mul_mem_left _ _ (g _ (by simp [A5])))

end P201201958

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01958_c2.main :=
  ⟨fun _ _ _ _ h hd => P201201958.criterion h hd,
    fun _ _ => ⟨P201201958.sys3, (P201201958.criterion P201201958.sys3 (by norm_num)).2 P201201958.exch3⟩,
    fun k _ => ⟨P201201958.lef k, P201201958.sys5, fun h =>
      P201201958.nexch5 ((P201201958.criterion P201201958.sys5 (by norm_num)).1 h)⟩⟩

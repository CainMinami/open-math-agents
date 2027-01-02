import OMAStatements.S_arxiv_2503_19696_c2
import Mathlib

namespace Y6_19696
open OMA.S_arxiv_2503_19696_c2

lemma avoid (F : Set ℤ) (hF : F.Finite) (m : ℕ) : ∃ n : ℕ, m ≤ n ∧ (n : ℤ) ∉ F := by
  have h : {n : ℕ | (n : ℤ) ∈ F}.Finite := hF.preimage Nat.cast_injective.injOn
  obtain ⟨n, hn, hm⟩ := (Set.Ici_infinite m).exists_notMem_finite h
  exact ⟨n, hn, hm⟩

lemma q_spec (i j l k : ℕ) (hl : l < i) (hk : k < j) : (q i j : ℤ) ≠ (q i k : ℤ) + q l j - q l k := by
  have hne : {n : ℕ | ∀ (l : Fin i) (k : Fin j), (n : ℤ) ≠ (q i k : ℤ) + q l j - q l k}.Nonempty := by
    obtain ⟨n, -, hn⟩ := avoid (Set.range fun p : Fin i × Fin j => (q i p.2 : ℤ) + q p.1 j - q p.1 p.2)
      (Set.finite_range _) 0
    exact ⟨n, fun l k h => hn ⟨(l, k), h.symm⟩⟩
  have := Nat.sInf_mem hne
  rw [← q] at this
  exact this ⟨l, hl⟩ ⟨k, hk⟩

lemma q_symm (i j : ℕ) : q i j = q j i := by
  induction h : i + j using Nat.strong_induction_on generalizing i j with
  | _ s ih =>
    subst h
    rw [q, q]
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro H l k
      have := H k l
      rw [ih (i + l) (by omega) i l rfl, ih (k + j) (by omega) k j rfl, ih (k + l) (by omega) k l rfl] at this
      intro e; exact this (by rw [e]; ring)
    · intro H l k
      have := H k l
      rw [ih (j + l) (by omega) j l (by omega), ih (k + i) (by omega) k i (by omega),
        ih (k + l) (by omega) k l rfl] at this
      intro e; exact this (by rw [e]; ring)

lemma q_diff (a b : ℕ) (h : a < b) : Function.Injective fun j => (q a j : ℤ) - q b j := by
  have key : ∀ k j, k < j → (q a k : ℤ) - q b k ≠ q a j - q b j := fun k j hk e =>
    q_spec b j a k h hk (by linarith)
  intro k j e
  rcases lt_trichotomy k j with hk | hk | hk
  · exact absurd e (key k j hk)
  · exact hk
  · exact absurd e.symm (key j k hk)

lemma q_zero (j : ℕ) : q 0 j = 0 := by
  rw [q, Nat.sInf_eq_zero]; exact Or.inl fun l => l.elim0

lemma q_row (i : ℕ) (hi : 1 ≤ i) : Function.Injective (q i) := by
  intro k j e
  refine q_diff 0 i hi ?_
  simp only [q_zero, e]

lemma q_one (j : ℕ) : q 1 j = j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [q]
    have : {n : ℕ | ∀ (l : Fin 1) (k : Fin j), (n : ℤ) ≠ (q 1 k : ℤ) + q l j - q l k} = Set.Ici j := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      constructor
      · intro H
        by_contra hn
        push Not at hn
        refine H 0 ⟨n, hn⟩ ?_
        rw [ih n hn]; simp [q_zero]
      · intro hn l k e
        have hl : (l : ℕ) = 0 := by omega
        rw [ih k k.2, hl, q_zero, q_zero] at e
        have := k.2
        push_cast at e; omega
    rw [this]; simp

/-- Two columns may stand in one matrix. -/
def Compat (c e : ℕ → ℕ) : Prop := (∀ i, c i ≠ e i) ∧ ∀ i j, i ≠ j → (c i : ℤ) - c j ≠ e i - e j

lemma Compat.symm {c e : ℕ → ℕ} (h : Compat c e) : Compat e c :=
  ⟨fun i => (h.1 i).symm, fun i j hij => (h.2 i j hij).symm⟩

/-- Fill a column with prescribed values on `D`. -/
lemma fill (P : Set (ℕ → ℕ)) (hP : P.Finite) (D : Finset ℕ) (v : ℕ → ℕ)
    (h1 : ∀ i ∈ D, ∀ p ∈ P, v i ≠ p i)
    (h2 : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ p ∈ P, (v i : ℤ) - v j ≠ p i - p j) :
    ∃ c : ℕ → ℕ, (∀ i ∈ D, c i = v i) ∧ ∀ p ∈ P, Compat p c := by
  have H : ∀ (i : ℕ) (g : ∀ j, j < i → ℕ), ∃ x : ℕ, (i ∈ D → x = v i) ∧ (i ∉ D →
      (∀ p ∈ P, x ≠ p i) ∧ (∀ j (h : j < i), ∀ p ∈ P, (x : ℤ) - g j h ≠ p i - p j) ∧
      ∀ d ∈ D, ∀ p ∈ P, (x : ℤ) - v d ≠ p i - p d) := by
    intro i g
    by_cases hi : i ∈ D
    · exact ⟨v i, fun _ => rfl, fun h => absurd hi h⟩
    · obtain ⟨n, -, hn⟩ := avoid (((fun p : ℕ → ℕ => (p i : ℤ)) '' P) ∪
        ((⋃ j : Fin i, (fun p : ℕ → ℕ => (g j j.2 : ℤ) + p i - p j) '' P) ∪
          ⋃ d ∈ D, (fun p : ℕ → ℕ => (v d : ℤ) + p i - p d) '' P))
        ((hP.image _).union ((Set.finite_iUnion fun j => hP.image _).union
          (D.finite_toSet.biUnion fun d _ => hP.image _))) 0
      simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists, Set.mem_image, not_and] at hn
      refine ⟨n, fun h => absurd h hi, fun _ => ⟨fun p hp e => hn.1 p hp (by rw [e]), fun j h p hp e => ?_,
        fun d hd p hp e => ?_⟩⟩
      · exact hn.2.1 ⟨j, h⟩ p hp (by simp only; linarith)
      · exact hn.2.2 d hd p hp (by linarith)
  choose F hF1 hF2 using H
  let c : ℕ → ℕ := WellFounded.fix (C := fun _ => ℕ) Nat.lt_wfRel.wf F
  have hc : ∀ i, c i = F i fun j _ => c j := fun i => WellFounded.fix_eq _ _ _
  have cD : ∀ i ∈ D, c i = v i := fun i hi => by rw [hc]; exact hF1 i _ hi
  have cN : ∀ i, i ∉ D → (∀ p ∈ P, c i ≠ p i) ∧ (∀ j, j < i → ∀ p ∈ P, (c i : ℤ) - c j ≠ p i - p j) ∧
      ∀ d ∈ D, ∀ p ∈ P, (c i : ℤ) - c d ≠ p i - p d := fun i hi => by
    have := hF2 i (fun j _ => c j) hi
    rw [← hc] at this
    exact ⟨this.1, this.2.1, fun d hd p hp => by rw [cD d hd]; exact this.2.2 d hd p hp⟩
  have lt : ∀ i j, j < i → ∀ p ∈ P, (c i : ℤ) - c j ≠ p i - p j := by
    intro i j hij p hp
    by_cases hi : i ∈ D
    · by_cases hj : j ∈ D
      · rw [cD i hi, cD j hj]; exact h2 i hi j hj hij.ne' p hp
      · intro e; exact (cN j hj).2.2 i hi p hp (by linarith)
    · exact (cN i hi).2.1 j hij p hp
  refine ⟨c, cD, fun p hp => Compat.symm ⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · by_cases hi : i ∈ D
    · rw [cD i hi]; exact h1 i hi p hp
    · exact (cN i hi).1 p hp
  · rcases lt_or_gt_of_ne hij with h | h
    · intro e; exact lt j i h p hp (by linarith)
    · exact lt i j h p hp

/-- A task: a value in a row, or a difference of two rows. -/
def Done (c : ℕ → ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ × ℤ) → Prop
  | .inl (i, n) => c i = n
  | .inr (i, j, z) => i < j → (c i : ℤ) - c j = z

lemma step (P : Set (ℕ → ℕ)) (hP : P.Finite) (t : (ℕ × ℕ) ⊕ (ℕ × ℕ × ℤ)) :
    ∃ c : ℕ → ℕ, (∀ p ∈ P, Compat p c) ∧ ((∃ p ∈ P, Done p t) ∨ Done c t) := by
  by_cases h : ∃ p ∈ P, Done p t
  · obtain ⟨c, -, hc⟩ := fill P hP ∅ (fun _ => 0) (by simp) (by simp)
    exact ⟨c, hc, Or.inl h⟩
  push Not at h
  rcases t with ⟨i, n⟩ | ⟨i, j, z⟩
  · obtain ⟨c, hD, hc⟩ := fill P hP {i} (fun _ => n)
      (fun k hk p hp e => h p hp (by rw [Finset.mem_singleton] at hk; subst hk; exact e.symm))
      (fun k hk l hl hkl => absurd ((Finset.mem_singleton.1 hk).trans (Finset.mem_singleton.1 hl).symm) hkl)
    exact ⟨c, hc, Or.inr (hD i (Finset.mem_singleton_self i))⟩
  · by_cases hij : i < j
    · obtain ⟨n, hn, hn'⟩ := avoid (((fun p : ℕ → ℕ => (p i : ℤ)) '' P) ∪ ((fun p : ℕ → ℕ => (p j : ℤ) + z) '' P))
        ((hP.image _).union (hP.image _)) z.toNat
      simp only [Set.mem_union, not_or, Set.mem_image, not_exists, not_and] at hn'
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = n - z := ⟨(n - z).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hz : ∀ p ∈ P, (p i : ℤ) - p j ≠ z := fun p hp e => h p hp fun _ => e
      have hji : j ≠ i := hij.ne'
      obtain ⟨c, hD, hc⟩ := fill P hP {i, j} (fun k => if k = i then n else m)
        (by
          intro k hk p hp e
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · simp only [if_true] at e; exact hn'.1 p hp (by rw [e])
          · simp only [if_neg hji] at e; exact hn'.2 p hp (by rw [← e, hm]; ring))
        (by
          intro k hk l hl hkl p hp e
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk hl
          rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
          · exact hkl rfl
          · simp only [if_true, if_neg hji] at e; exact hz p hp (by rw [← e, hm]; ring)
          · simp only [if_true, if_neg hji] at e; exact hz p hp (by linarith)
          · exact hkl rfl)
      refine ⟨c, hc, Or.inr fun _ => ?_⟩
      rw [hD i (by simp), hD j (by simp), if_pos rfl, if_neg hji, hm]; ring
    · obtain ⟨c, -, hc⟩ := fill P hP ∅ (fun _ => 0) (by simp) (by simp)
      exact ⟨c, hc, Or.inr fun h' => absurd h' hij⟩

lemma exists_seq : ∃ f : ℕ → ℕ → ℕ, (∀ s t, s < t → Compat (f s) (f t)) ∧ ∀ t, ∃ s, Done (f s) t := by
  obtain ⟨T, hT⟩ := exists_surjective_nat ((ℕ × ℕ) ⊕ (ℕ × ℕ × ℤ))
  choose! G hG1 hG2 using step
  let f : ℕ → ℕ → ℕ := WellFounded.fix (C := fun _ => ℕ → ℕ) Nat.lt_wfRel.wf
    fun t g => G (Set.range fun s : Fin t => g s s.2) (T t)
  have hf : ∀ t, f t = G (Set.range fun s : Fin t => f s) (T t) := fun t => WellFounded.fix_eq _ _ _
  refine ⟨f, fun s t h => ?_, fun t => ?_⟩
  · rw [hf t]; exact hG1 _ (Set.finite_range _) _ _ ⟨⟨s, h⟩, rfl⟩
  · obtain ⟨n, rfl⟩ := hT t
    rcases hG2 (Set.range fun s : Fin n => f s) (Set.finite_range _) (T n) with ⟨_, ⟨s, rfl⟩, h⟩ | h
    · exact ⟨s, h⟩
    · rw [← hf] at h; exact ⟨n, h⟩

lemma exists_matrix : ∃ d : ℕ → ℕ → ℕ, (∀ i, Function.Bijective (d i)) ∧
      ∀ i₁ i₂, i₁ < i₂ → Function.Bijective fun j => (d i₁ j : ℤ) - d i₂ j := by
  obtain ⟨f, hf, hd⟩ := exists_seq
  have hf' : ∀ s t, s ≠ t → Compat (f s) (f t) := fun s t h =>
    (lt_or_gt_of_ne h).elim (hf s t) fun h => (hf t s h).symm
  refine ⟨fun i j => f j i, fun i => ⟨fun s t e => ?_, fun n => hd (.inl (i, n))⟩, fun a b hab => ⟨fun s t e => ?_, fun z => ?_⟩⟩
  · by_contra h; exact (hf' s t h).1 i e
  · by_contra h; exact (hf' s t h).2 a b hab.ne e
  · obtain ⟨s, hs⟩ := hd (.inr (a, b, z))
    exact ⟨s, hs hab⟩

end Y6_19696

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19696_c2.main :=
  ⟨Y6_19696.q_symm, ⟨Y6_19696.q_row, Y6_19696.q_diff, Y6_19696.q_one⟩, Y6_19696.exists_matrix⟩

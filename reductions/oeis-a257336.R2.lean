import OMAStatements.S_oeis_a257336

-- Credit: @djinyus
-- Source: https://oeis.org/A257336 (N. J. A. Sloane)
-- Source: https://lefttosolve.com/p/oeis-a257336

/-!
A quantitative obstruction to missing a value. If v never appears,
none of its multiples can appear either. At any cutoff N = v*M this
forces at least M of the first N entries above N, by counting two
disjoint subsets of [1,N]. Thus two sublinear tail counts suffice:
the entries in (N,2N] and the entries above 2N. No estimate of the
largest individual label, or prescribed rate of convergence, is needed.
-/

namespace OMA.R_oeis_a257336_R2
open OMA.S_oeis_a257336

def H1 : Prop :=
  ∀ a : ℕ → ℕ, (∀ i < 4, a i = i+2) →
    (∀ n, 4 ≤ n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ k : ℕ, ∃ B, ∀ N ≥ B,
      k * ((Finset.range N).filter fun i => N < a i ∧ a i ≤ 2*N).card ≤ N

def H2 : Prop :=
  ∀ a : ℕ → ℕ, (∀ i < 4, a i = i+2) →
    (∀ n, 4 ≤ n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ k : ℕ, ∃ B, ∀ N ≥ B,
      k * ((Finset.range N).filter fun i => 2*N < a i).card ≤ N

lemma available (a : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, 1 < a i) :
    {v | Eligible a n v}.Nonempty := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes ((∑ i ∈ Finset.range n, a i)+1)
  have above (j : ℕ) (hj : j < n) : a j < p := by
    have le : a j ≤ ∑ i ∈ Finset.range n, a i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_range.mpr hj)
    omega
  refine ⟨p,prime.one_lt,fun j hj => (above j hj).ne,?_⟩
  intro j hj _
  exact prime.coprime_iff_not_dvd.mpr fun d =>
    (above j hj).not_ge (Nat.le_of_dvd (by have := h j hj; omega) d)

lemma construct : ∃ a : ℕ → ℕ, (∀ i < 4, a i = i+2) ∧ (∀ i, 1 < a i) ∧
    ∀ n, 4 ≤ n → IsLeast {v | Eligible a n v} (a n) := by
  classical
  let F : (n : ℕ) → ((i : ℕ) → i < n → ℕ) → ℕ := fun n prev =>
    if n < 4 then n+2 else sInf {v | Eligible (fun i => if h : i < n then prev i h else 0) n v}
  let a := Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) F
  have recEq (n : ℕ) : a n = if n < 4 then n+2 else sInf {v | Eligible a n v} := by
    have e : a n = F n (fun i _ => a i) := WellFounded.fix_eq _ F n
    rw [e]
    dsimp only [F]
    split
    · rfl
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, Eligible]
    constructor <;> rintro ⟨hv, h1, h2⟩ <;> refine ⟨hv, ?_, ?_⟩
    · intro i hi
      simpa only [dif_pos hi] using h1 i hi
    · intro i hi adj
      simpa only [dif_pos hi] using h2 i hi adj
    · intro i hi
      simpa only [dif_pos hi] using h1 i hi
    · intro i hi adj
      simpa only [dif_pos hi] using h2 i hi adj
  have pos (i : ℕ) : 1 < a i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [recEq]
      split
      · omega
      exact (Nat.sInf_mem (available a i ih)).1
  refine ⟨a, fun i hi => (recEq i).trans (if_pos hi), pos, ?_⟩
  intro n hn
  have ne := available a n fun i _ => pos i
  rw [recEq n, if_neg (by omega)]
  exact ⟨Nat.sInf_mem ne, fun _ h => Nat.sInf_le h⟩

lemma unused (a : ℕ → ℕ) (init : ∀ i < 4, a i = i+2)
    (greedy : ∀ n, 4 ≤ n → IsLeast {v | Eligible a n v} (a n))
    (v : ℕ) (hv : 1 < v) (miss : ∀ i, a i ≠ v) : ∀ n, ¬ v ∣ a n := by
  intro n dv
  by_cases hn : n < 4
  · have big : 5 < v := by
      by_contra! h
      have m := miss (v-2)
      rw [init _ (by omega)] at m
      omega
    have le := Nat.le_of_dvd (show 0 < a n by rw [init n hn]; omega) dv
    rw [init n hn] at le
    omega
  have g := greedy n (by omega)
  have el : Eligible a n (a n) := g.1
  have cand : Eligible a n v :=
    ⟨hv, fun j _ => miss j, fun j hj adj => Nat.Coprime.of_dvd_left dv (el.2.2 j hj adj)⟩
  exact miss n (le_antisymm (g.2 cand) (Nat.le_of_dvd (by have := el.1; omega) dv))

lemma many_large (a : ℕ → ℕ) (pos : ∀ i, 1 < a i) (inj : Function.Injective a)
    (v M : ℕ) (hv : 1 < v) (avoid : ∀ n, ¬ v ∣ a n) :
    M ≤ ((Finset.range (v*M)).filter fun i => v*M < a i).card := by
  let N := v*M
  let L := (Finset.range N).filter fun i => ¬ N < a i
  let D := (Finset.range M).image fun j => v*(j+1)
  have size : D.card = M := by
    have hi : Function.Injective (fun j : ℕ => v*(j+1)) := by
      intro i j e
      exact Nat.succ.inj (Nat.mul_left_cancel (by omega : 0 < v) e)
    exact (Finset.card_image_of_injective _ hi).trans (Finset.card_range _)
  have dis : Disjoint (L.image a) D := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp h2
    exact avoid i ⟨j+1,e.symm⟩
  have sub : (L.image a) ∪ D ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with l | d
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp l
      exact ⟨(pos i).le, le_of_not_gt (Finset.mem_filter.mp hi).2⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp d
      have g := Finset.mem_range.mp hj
      exact ⟨Nat.mul_pos (by omega) (by omega), Nat.mul_le_mul_left v g⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj, size,
    Nat.card_Icc] at h
  have part := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun i => N < a i)
  rw [Finset.card_range] at part
  change _ + L.card = N at part
  change M ≤ ((Finset.range N).filter fun i => N < a i).card
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257336.main := by
  intro near far
  obtain ⟨a, init, pos, greedy⟩ := construct
  refine ⟨a,init 0 (by decide),init 1 (by decide),init 2 (by decide),init 3 (by decide),greedy,?_⟩
  intro v hv
  by_contra! miss
  have avoid := unused a init greedy v hv miss
  have inc : ∀ i j, i < j → a i ≠ a j := by
    intro i j ij
    by_cases hj : j < 4
    · rw [init i (by omega), init j hj]; omega
    exact (greedy j (by omega)).1.2.1 i ij
  have inj : Function.Injective a := by
    intro i j e
    rcases lt_trichotomy i j with l|m|g
    · exact (inc i j l e).elim
    · exact m
    · exact (inc j i g e.symm).elim
  obtain ⟨b,hb⟩ := near a init greedy (3*v)
  obtain ⟨c,hc⟩ := far a init greedy (3*v)
  let M := b+c+1
  let N := v*M
  have mp : 0 < M := by dsimp [M]; omega
  have ml : M ≤ N := by dsimp [N]; nlinarith
  let S := (Finset.range N).filter fun i => N < a i ∧ a i ≤ 2*N
  let T := (Finset.range N).filter fun i => 2*N < a i
  have upper : 3*v*S.card + 3*v*T.card ≤ N+N :=
    Nat.add_le_add (hb N (by dsimp [M] at ml; omega)) (hc N (by dsimp [M] at ml; omega))
  have sub : ((Finset.range N).filter fun i => N < a i) ⊆ S ∪ T := by
    intro i hi
    obtain ⟨ii,large⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_union.mpr
    rcases le_or_gt (a i) (2*N) with small | big
    · exact Or.inl (Finset.mem_filter.mpr ⟨ii,large,small⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨ii,big⟩)
  have count : M ≤ S.card+T.card :=
    (many_large a pos inj v M hv avoid).trans
      ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
  have lower := Nat.mul_le_mul_left (3*v) count
  dsimp only [N] at upper
  nlinarith [Nat.mul_pos (by omega : 0 < v) mp]

end OMA.R_oeis_a257336_R2

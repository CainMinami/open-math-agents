import OMAStatements.S_mo_332434_c2

section

open OMA.S_mo_332434_c2

namespace Detect

def test {n : ℕ} (b : Fin n → Bool) (x : Fin n → ℤ) : ℤ :=
  ∑ i, if b i then x i else 0

def Good (t : Tests) : Prop :=
  ∀ x : Fin t.cols → ℤ, (∀ i, -1 ≤ x i ∧ x i ≤ 1) →
    (∀ r, test (t.bit r) x = 0) → ∀ i, x i = 0

lemma goodGrow {t : Tests} (ht : Good t) : Good (grow t) := by
  intro x hx h
  have s := fun r => (Fin.sum_univ_add _).symm.trans (h r)
  simp only [Fin.sum_univ_add] at s
  have e0 := s (Fin.castAdd _ (0 : Fin 1))
  have e1 := fun r => s (Fin.natAdd 1 (Fin.castAdd _ r))
  have e2 := fun r => s (Fin.natAdd 1 (Fin.natAdd _ r))
  have nt (p : Bool) (a : ℤ) : (if p = false then a else 0) = a - if p = true then a else 0 := by
    cases p <;> simp
  simp [grow, splitThree, splitFin, -Fin.natAdd_eq_addNat, nt] at e0 e1 e2
  simp only [e0, zero_sub] at e2
  refine Fin.addCases (ht _ (fun _ => hx _) fun r => ?_)
    (Fin.addCases (ht _ (fun _ => hx _) fun r => ?_) fun r => ?_)
  all_goals
    have : -1 ≤ x _ ∧ x _ ≤ 1 := hx (Fin.natAdd t.cols (Fin.natAdd t.cols r))
    have := e1 r
    have := e2 r
    simp only [test] at *
    omega

lemma goodBlock : ∀ k, Good (block k)
  | 0 => fun _ _ h (i : Fin 1) => Fin.fin_one_eq_zero i ▸ (Fin.sum_univ_one _).symm.trans (h (0 : Fin 1))
  | k+1 => goodGrow (goodBlock k)

lemma goodJoin {s t : Tests} (hs : Good s) (ht : Good t) : Good (join s t) := by
  intro x hx h
  have e := fun r => (Fin.sum_univ_add _).symm.trans (h r)
  have a := fun r => e (Fin.castAdd t.rows r)
  have b := fun r => e (Fin.natAdd s.rows r)
  simp [join, splitFin] at a b
  exact Fin.addCases (hs _ (fun _ => hx _) a) (ht _ (fun _ => hx _) b)

lemma resolves {t : Tests} (ht : Good t) {d : ℕ} (q : ℕ) (h : d ≤ t.cols) :
    Resolves t d q := by
  refine ⟨h, fun x y he => funext fun i => ?_⟩
  let z (c : Option (Fin q)) (j : Fin d) : ℤ := (if x j = c then 0 else 1) - (if y j = c then 0 else 1)
  have key (l) : ∑ j, z (landmark t h l j) j = 0 := by
    simpa [z, distance, sub_eq_zero] using congrArg (Nat.cast : ℕ → ℤ) (congrFun he l)
  have row (r c) : test (fun j => t.bit r (Fin.castLE h j)) (z c) = 0 := by
    let b := fun j => t.bit r (Fin.castLE h j)
    have same (c) : test b (z c) = test b (z none) := by
      obtain _ | a := c
      · rfl
      have e := (key (some (r, a))).trans (key none).symm
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
      rw [← sub_eq_zero, test, test, ← Finset.sum_sub_distrib, ← e]
      exact Finset.sum_congr rfl fun j _ => by simp only [landmark, b]; split <;> simp
    have total : ∑ c, test b (z c) = 0 := by
      unfold test
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by
        split <;> simp [z, Finset.sum_ite, Finset.filter_not, Finset.filter_eq, Finset.card_sdiff]
    simp [same] at total
    rw [same]
    exact total.resolve_left (by positivity)
  obtain ⟨n, c, b⟩ := t
  obtain ⟨m, rfl : c = d + m⟩ := Nat.exists_eq_add_of_le h
  have := ht (Fin.append (z (x i)) 0) (Fin.addCases (by simp [z]; intro j; split <;> split <;> omega) (by simp))
    (fun r => by
      unfold test
      rw [Fin.sum_univ_add]
      simp
      exact row r (x i)) (Fin.castAdd m i)
  by_contra ne
  simp [z, Ne.symm ne] at this

lemma sizes : ∀ k, (block k).cols = k * 2^k + 1 ∧ (block k).rows + 1 = 2^(k+1)
  | 0 => by decide
  | k+1 => by
    have := sizes k
    simp only [block, grow, pow_succ] at *
    constructor <;> nlinarith

end Detect

open Detect

theorem OMA.solution : type_of% @OMA.S_mo_332434_c2.main := by
  exact ⟨sizes, fun k _ q h => resolves (goodBlock k) q ((sizes k).1 ▸ h),
    fun k l _ q h => resolves (goodJoin (goodBlock k) (goodBlock l)) q
      (by simpa [join, sizes] using h),
    by decide, fun q => resolves (goodJoin (goodBlock 7) (goodBlock 5)) q (by decide)⟩

end

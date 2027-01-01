import OMAStatements.S_mo_282404_c2

open OMA.S_mo_282404_c2 Function
namespace Tensor282404
variable {m t : ℕ} (w : Idx m t → ℤ)

def F (x : Fin t → Fin m → ℤ) : ℤ := ∑ i, pureCoord x i * w i

lemma step (x : Fin t → Fin m → ℤ) (j : Fin t) (b : Fin m → ℤ) (k : ℤ) :
    F w (update x j (b + k • x j)) = F w (update x j b) + k * F w x := by
  unfold F
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have aux (c : Fin m → ℤ) :
      pureCoord (update x j c) i = c (i j) * ∏ l ∈ Finset.univ.erase j, x l (i l) := by
    unfold pureCoord
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
    congr 1
    exact Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.mem_erase.mp hl).1]
  rw [aux, aux, pureCoord, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma basis (i : Idx m t) : ∃ x, F w x = w i := by
  refine ⟨fun j l => if l = i j then 1 else 0, ?_⟩
  unfold F
  rw [Finset.sum_eq_single i]
  · simp [pureCoord]
  · intro l hl h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    unfold pureCoord
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul]
  · simp

lemma divides (d : ℤ) (hd : d ≠ 0)
    (hmin : ∀ x, F w x ≠ 0 → d.natAbs ≤ (F w x).natAbs)
    (s : Finset (Fin t)) (x y : Fin t → Fin m → ℤ)
    (hx : F w x = d) (h : ∀ j, j ∉ s → y j = x j) : d ∣ F w y := by
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    have e : y = x := funext fun j => h j (by simp)
    rw [e, hx]
  | @insert j s hj ih =>
    let r := F w (update x j (y j))
    let k := 1 - r / d
    have rem : r % d = 0 := by
      by_contra hn
      have e : F w (update x j (y j + (-(r / d)) • x j)) = r % d := by
        rw [step, hx, Int.emod_def]
        change r + _ = _
        ring
      have le := hmin _ (e ▸ hn : F w (update x j (y j + (-(r / d)) • x j)) ≠ 0)
      rw [e] at le
      have lt := Int.emod_lt r hd
      have nn := Int.emod_nonneg r hd
      omega
    have ex : F w (update x j (y j + k • x j)) = d := by
      rw [step, hx]
      change r + (1 - r / d) * d = d
      rw [Int.emod_def] at rem
      linear_combination rem
    let z := update y j (x j)
    have hz : ∀ l, l ∉ s → z l = x l := by
      intro l hl
      by_cases e : l = j
      · simp [z,e]
      · simpa [z,e] using h l (by simp [hl,e])
    have hz' := ih x z hx hz
    have he := ih _ (update z j (y j + k • z j)) ex (by
      intro l hl
      by_cases e : l = j
      · simp [e,z]
      · simp [e,hz l hl])
    rw [step, show update z j (y j) = y by simp [z]] at he
    exact (dvd_add_left (dvd_mul_of_dvd_right hz' k)).mp he

lemma onto (V : Matrix (Idx m t) (Idx m t) ℤ) (hv : LinearIndependent ℤ V.row) :
    Surjective (pairing V) := by
  have hd : V.det ≠ 0 := Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_row hv)
  apply Matrix.mulVec_surjective_iff_isUnit.mpr
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change ((Int.castRingHom ℚ).mapMatrix V).det ≠ 0
  rw [← RingHom.map_det]
  simpa using hd

lemma criterion (a : ℤ) : (∃ x, F w x = a) ↔
    (if t = 0 then (∑ i, w i) = a else Finset.univ.gcd w ∣ a) := by
  classical
  split
  next ht =>
    subst t
    simp [F, pureCoord]
  next ht =>
    constructor
    · rintro ⟨x,rfl⟩
      exact Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (Finset.gcd_dvd hi) _
    intro ha
    by_cases hn : ∃ n : ℕ, ∃ x, F w x ≠ 0 ∧ (F w x).natAbs = n
    · obtain ⟨x,hx,he⟩ := Nat.find_spec hn
      have hm : ∀ y, F w y ≠ 0 → (F w x).natAbs ≤ (F w y).natAbs := by
        intro y hy
        rw [he]
        exact Nat.find_min' hn ⟨y,hy,rfl⟩
      have hg : F w x ∣ Finset.univ.gcd w := by
        apply Finset.dvd_gcd
        intro i _
        obtain ⟨y,hy⟩ := basis w i
        rw [← hy]
        exact divides w _ hx hm Finset.univ x y rfl (by simp)
      obtain ⟨k,rfl⟩ := hg.trans ha
      let j : Fin t := ⟨0,Nat.pos_of_ne_zero ht⟩
      refine ⟨update x j (x j + (k-1) • x j), ?_⟩
      rw [step, update_eq_self]
      ring
    · have hz (x) : F w x = 0 := by
        by_contra h
        exact hn ⟨_,x,h,rfl⟩
      have hg : (0 : ℤ) ∣ Finset.univ.gcd w := by
        apply Finset.dvd_gcd
        intro i _
        obtain ⟨x,hx⟩ := basis w i
        rw [← hx,hz]
      exact ⟨0,(hz 0).trans (zero_dvd_iff.mp (hg.trans ha)).symm⟩
end Tensor282404

open Tensor282404

theorem OMA.solution : type_of% @OMA.S_mo_282404_c2.main := by
  intro m t a V w hv _
  rw [← criterion]
  have castF (x : Fin t → Fin m → ℤ) :
      ((fun i => (pureCoord x i : ℚ)) ⬝ᵥ (fun i => (w i : ℚ))) = (F w x : ℚ) := by
    simp [dotProduct,F]
  constructor
  · rintro ⟨v,ha,⟨x,hx⟩⟩
    change pairing V v ⬝ᵥ (fun i => (w i : ℚ)) = (a : ℚ) at ha
    rw [hx,castF] at ha
    exact ⟨x,by exact_mod_cast ha⟩
  · rintro ⟨x,hx⟩
    obtain ⟨v,hv'⟩ := onto V hv (fun i => (pureCoord x i : ℚ))
    refine ⟨v,?_,x,hv'⟩
    change pairing V v ⬝ᵥ (fun i => (w i : ℚ)) = (a : ℚ)
    rw [hv',castF,hx]

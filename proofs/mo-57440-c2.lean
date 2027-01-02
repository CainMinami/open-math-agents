import OMAStatements.S_mo_57440_c2

open OMA.S_mo_57440_c2

namespace HammingProof

private theorem lower {p q : ℕ} (hq : 2 ≤ q)
    (S : Finset (Fin p → Fin q)) (hS : Dominates S) :
    q ^ p ≤ S.card * (p * (q - 1) + 1) := by
  classical
  let : NeZero q := ⟨by omega⟩
  let E := Option (Fin p × {a : Fin q // a ≠ 0})
  let cover : S × E → Fin p → Fin q := fun z j =>
    z.1.val j + z.2.elim 0 (fun ia => if j = ia.1 then ia.2.val else 0)
  have hs : Function.Surjective cover := by
    intro x
    obtain ⟨y, hy, i, hi⟩ := hS x
    by_cases he : x i = y i
    · refine ⟨(⟨y, hy⟩, none), ?_⟩
      funext j
      by_cases hj : j = i
      · simp [cover, hj, he]
      · simp [cover, hi j hj]
    · refine ⟨(⟨y, hy⟩, some (i, ⟨x i - y i, sub_ne_zero.mpr he⟩)), ?_⟩
      funext j
      by_cases hj : j = i
      · simp [cover, hj]
      · simp [cover, hj, hi j hj]
  simpa [E, Fintype.card_fun] using Fintype.card_le_of_surjective cover hs

private theorem power {p q : ℕ} (hq : IsPrimePow q)
    (hd : p * (q - 1) + 1 ∣ q ^ p) :
    ∃ r : ℕ, p * (q - 1) + 1 = q ^ r := by
  obtain ⟨l, k, hl, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  rw [← pow_mul] at hd
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hl).mp hd
  have hm : (l ^ a - 1) % (l ^ k - 1) = 0 := by
    rw [← ha, Nat.add_sub_cancel, Nat.mul_mod_left]
  rw [Nat.pow_sub_one_mod_pow_sub_one] at hm
  have hz : a % k = 0 := by
    by_contra hn
    have := Nat.one_lt_pow hn hl.one_lt
    omega
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hz
  exact ⟨r, by rw [ha, hr, pow_mul]⟩

/-- 每个一维子空间选一个代表作校验矩阵的列。 -/
private theorem construct (K : Type) [Field K] [Fintype K]
    {p q r : ℕ} (hp : 0 < p) (hq : 2 ≤ q) (hK : Fintype.card K = q)
    (hr : p * (q - 1) + 1 = q ^ r) :
    ∃ S : Finset (Fin p → Fin q), Dominates S ∧
      S.card * (p * (q - 1) + 1) = q ^ p := by
  classical
  let V := Fin r → K
  let P := Projectivization K V
  let : Fintype P := Fintype.ofFinite _
  have hv : Fintype.card V = q ^ r := by simp [V, hK]
  have hc : Fintype.card P = p := by
    have h := Projectivization.card' K V
    change Nat.card V = Nat.card P * (Nat.card K - 1) + 1 at h
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, hv, hK, ← hr] at h
    exact Nat.mul_right_cancel (show 0 < q - 1 by omega) (Nat.succ.inj h.symm)
  let e : Fin p ≃ P := (Fintype.equivFinOfCardEq hc).symm
  let col : Fin p → V := fun i => (e i).rep
  let syn : (Fin p → K) → V := fun x => ∑ i, x i • col i
  have single : ∀ v : V, ∃ w : Fin p → K, syn w = v ∧
      ∃ i : Fin p, ∀ j, j ≠ i → w j = 0 := by
    intro v
    by_cases h : v = 0
    · exact ⟨0, by simp [syn, h], ⟨0, hp⟩, fun _ _ => rfl⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v h
    let i := e.symm (Projectivization.mk K v h)
    have hi : col i = a • v := by simp [col, i, ha]
    refine ⟨fun j => if j = i then (↑(a⁻¹) : K) else 0, ?_, i, ?_⟩
    · simp [syn, ite_smul, hi, Units.smul_def, smul_smul]
    · intro j hj
      simp [hj]
  choose err herr hsupport using single
  let C : Finset (Fin p → K) := Finset.univ.filter (fun x => syn x = 0)
  have memC (x : Fin p → K) : x ∈ C ↔ syn x = 0 := by simp [C]
  have add (x y : Fin p → K) : syn (x + y) = syn x + syn y := by
    simp [syn, add_smul, Finset.sum_add_distrib]
  -- 各个校验值对应的平移互不相交。
  let pack : C × V → Fin p → K := fun z => z.1.val + err z.2
  have hinj : Function.Injective pack := by
    rintro ⟨x, u⟩ ⟨y, v⟩ h
    change x.val + err u = y.val + err v at h
    have he := congrArg syn h
    rw [add, add, (memC _).mp x.property, (memC _).mp y.property,
      herr, herr, zero_add, zero_add] at he
    subst v
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  have size : C.card * (p * (q - 1) + 1) ≤ q ^ p := by
    rw [hr]
    simpa only [Fintype.card_prod, Fintype.card_coe, hv, Fintype.card_fun,
      Fintype.card_fin, hK] using Fintype.card_le_of_injective pack hinj
  let b : K ≃ Fin q := Fintype.equivFinOfCardEq hK
  let encode : (Fin p → K) → Fin p → Fin q := fun x j => b (x j)
  let S := C.image encode
  have dom : Dominates S := by
    intro x
    let y := fun j => b.symm (x j)
    let z := y + err (-syn y)
    have hz : z ∈ C := (memC _).mpr (by unfold z; rw [add, herr]; exact add_neg_cancel _)
    obtain ⟨i, hi⟩ := hsupport (-syn y)
    refine ⟨encode z, Finset.mem_image_of_mem encode hz, i, ?_⟩
    intro j hj
    simp [encode, z, hi j hj, y]
  exact ⟨S, dom, le_antisymm ((Nat.mul_le_mul_right _ Finset.card_image_le).trans size)
    (lower hq S dom)⟩

end HammingProof

theorem OMA.solution : type_of% @OMA.S_mo_57440_c2.main := by
  intro p q hp hq
  refine ⟨HammingProof.lower hq, fun hpp => ⟨?_, ?_⟩⟩
  · rintro ⟨S, _, hs⟩
    exact ⟨S.card, hs.symm.trans (Nat.mul_comm _ _)⟩
  · intro hd
    obtain ⟨r, hr⟩ := HammingProof.power hpp hd
    obtain ⟨l, k, hl, hk, hlk⟩ := (isPrimePow_nat_iff q).mp hpp
    let : Fact l.Prime := ⟨hl⟩
    let : Fintype (GaloisField l k) := Fintype.ofFinite _
    exact HammingProof.construct (GaloisField l k) hp hq
      (by rw [← Nat.card_eq_fintype_card, GaloisField.card l k hk.ne', hlk]) hr

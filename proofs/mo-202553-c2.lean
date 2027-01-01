import OMAStatements.S_mo_202553_c2

open OMA.S_mo_202553_c2
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_202553_c2.main := by
  intro k R ι _ _ _ _ _ _ D H hD heq
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let I := ⨆ i, H i
  let J := ⨆ i, closureIdeal D (H i)
  let K := closureIdeal D I
  have hIJ : I ≤ J := by
    refine iSup_le fun i => le_trans ?_ (le_iSup (fun j => closureIdeal D (H j)) i)
    intro x hx s hs
    exact ⟨0, by simpa using hx⟩
  have hJK : J ≤ K := by
    refine iSup_le fun i => ?_
    intro x hx s hs
    obtain ⟨n, hn⟩ := hx s hs
    exact ⟨n, (le_iSup H i : H i ≤ I) hn⟩
  refine le_antisymm ?_ hJK
  obtain ⟨S, hS, hcover⟩ := hD
  have hK : K ≤ J ⊔ D * K := by
    intro x hx
    have hx' : x ∈ J ⊔ D := heq ▸ (show x ∈ K ⊔ D from Ideal.mem_sup_left hx)
    obtain ⟨j, hj, y, hy, rfl⟩ := Submodule.mem_sup.mp hx'
    have hyK : y ∈ K := by simpa using K.sub_mem hx (hJK hj)
    apply Submodule.mem_sup.mpr
    refine ⟨j, hj, y, ?_, rfl⟩
    apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ S hS
    rintro ⟨t, ht⟩
    obtain ⟨d, hd, _, hdiv⟩ := hcover t ht
    obtain ⟨z, hz⟩ := hdiv y hy
    have htz : t * z ∈ K := by
      intro s hs
      obtain ⟨b, hb⟩ := hdiv s hs
      obtain ⟨n, hn⟩ := hyK s hs
      refine ⟨n + 1, ?_⟩
      rw [show s ^ (n + 1) * (t * z) = (t * b) * (s ^ n * y) by
        calc
          _ = s ^ n * (t * s) * z := by ring
          _ = s ^ n * b * (d * z) := by rw [hb]; ring
          _ = _ := by rw [← hz]; ring]
      exact I.mul_mem_left _ hn
    refine ⟨2, ?_⟩
    change t ^ 2 * y ∈ D * K
    rw [show t ^ 2 * y = d * (t * z) by rw [mul_left_comm d t z, ← hz]; ring]
    exact Ideal.mul_mem_mul hd htz
  obtain ⟨a, ha, hmul⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (I := D) (N := J) (N' := K) (P := K) (IsNoetherian.noetherian K) le_rfl hK
  intro x hx
  obtain ⟨n, hn⟩ := hx (1 - a) (by simpa using D.neg_mem ha)
  have hpow : (1 - a) ^ n * x ∈ J := hIJ hn
  clear hn
  induction n with
  | zero => simpa using hpow
  | succ n ih =>
    apply ih
    have hax : a * ((1 - a) ^ n * x) ∈ J :=
      hmul (Submodule.smul_mem_pointwise_smul _ a K (K.mul_mem_left _ hx))
    convert J.add_mem hpow hax using 1
    ring

import OMAStatements.S_oeis_a025486

open OMA.S_oeis_a025486 Function

private def Depth (f : ℕ → ℕ) (b n x : ℕ) :=
  f^[n] x ≤ b ∧ ∀ t : Fin n, b < f^[t.val] x

private lemma readMin {f : ℕ → ℕ} {b n x : ℕ} (h : IsLeast {y | Depth f b n y} x) :
    leastInput f b n = x := by
  have eq : {y | Reaches f b y ∧ firstHit f b y = n} = {y | Depth f b n y} := by
    ext y
    change (Reaches f b y ∧ firstHit f b y = n) ↔ Depth f b n y
    let A := {t : ℕ | f^[t] y ≤ b}
    change (A.Nonempty ∧ sInf A = n) ↔ _
    constructor
    · rintro ⟨hne,rfl⟩
      exact ⟨Nat.sInf_mem hne, fun t => lt_of_not_ge fun e =>
        t.isLt.not_ge (Nat.sInf_le (show t.val ∈ A from e))⟩
    · rintro ⟨hn,ht⟩
      have ne : A.Nonempty := ⟨n,hn⟩
      exact ⟨ne,le_antisymm (Nat.sInf_le (show n ∈ A from hn))
        (le_of_not_gt fun t => (ht ⟨_,t⟩).not_ge (Nat.sInf_mem ne))⟩
  unfold leastInput
  rw [eq]
  exact h.csInf_eq

-- A minimal preimage of the whole upper tail transfers the least depth witness.
private lemma liftMin {f : ℕ → ℕ} {b n x y : ℕ} (h : IsLeast {z | Depth f b n z} x)
    (hy : b < y) (e : f y = x) (small : ∀ z, z < y → f z < x) :
    IsLeast {z | Depth f b (n+1) z} y := by
  constructor
  · refine ⟨by rw [iterate_succ_apply, e]; exact h.1.1, ?_⟩
    rintro ⟨_|t,ht⟩
    · exact hy
    · simp only [iterate_succ_apply, e]
      exact h.1.2 ⟨t,by omega⟩
  · intro z hz
    apply le_of_not_gt
    intro lt
    apply (small z lt).not_ge
    apply h.2
    refine ⟨(iterate_succ_apply f n z) ▸ hz.1, fun t => ?_⟩
    rw [← iterate_succ_apply]
    exact hz.2 ⟨t.val+1,by omega⟩

private lemma initial {f : ℕ → ℕ} {b n x : ℕ} (a : Depth f b n x)
    (d : ∀ z : Fin x, ¬Depth f b n z.val) : IsLeast {z | Depth f b n z} x :=
  ⟨a, fun z hz => le_of_not_gt fun lt => d ⟨z,lt⟩ hz⟩

-- The two least inputs share a parameter t, replaced by t²+t at the next depth.
private lemma pairMin (n : ℕ) (hn : 3 ≤ n) : ∃ t : ℕ, 2 ≤ t ∧
    IsLeast {z | Depth complement 2 n z} (4*t+2) ∧
    IsLeast {z | Depth subtractSquare 0 (n+1) z} (4*t-1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨2, le_rfl, ?_, ?_⟩ <;> apply initial <;> unfold Depth <;> decide +kernel
  | succ n _ ih =>
    obtain ⟨t,ht,c,s⟩ := ih
    refine ⟨t^2+t,by omega,?_,?_⟩
    · have step : 4*(t^2+t)+2 = (2*t+1)*(2*t+1)+1 := by ring
      rw [step]
      apply liftMin c (by omega)
      · simp only [complement, ceilRoot, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
          Nat.sqrt_eq]
        exact Nat.sub_eq_of_eq_add (by ring)
      · intro z hz
        by_cases h : z = 0
        · simp [h,complement,ceilRoot]
        have hr := Nat.sqrt_lt.mpr (show z - 1 < (2*t+1)*(2*t+1) by omega)
        rw [complement, ceilRoot, if_neg h]
        have hl := Nat.sqrt_le (z-1)
        have : ((z-1).sqrt+1)^2 < z + (4*t+2) := by
          nlinarith [Nat.sub_add_cancel (show 1 ≤ z by omega)]
        omega
    · let y := 4*(t^2+t)-1
      have hy : y = (2*t)^2 + (4*t-1) := by
        have e : 4*(t^2+t) = (2*t)^2 + 4*t := by ring
        unfold y
        omega
      have hs : y.sqrt = 2*t := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by nlinarith [Nat.sub_add_cancel (show 1 ≤ 4*t by omega)]))
        · exact Nat.le_sqrt.mpr (by nlinarith)
      change IsLeast _ y
      apply liftMin s (by omega)
      · rw [subtractSquare, hs, hy, Nat.add_sub_cancel_left]
      · intro z hz
        unfold subtractSquare
        by_cases h : z.sqrt < 2*t
        · have : z < z.sqrt ^ 2 + 4*t-1 := by
            have := Nat.lt_succ_sqrt' z
            rw [Nat.lt_sub_iff_add_lt]
            nlinarith
          omega
        · have := Nat.pow_le_pow_left (le_of_not_gt h) 2
          omega

theorem OMA.solution : type_of% @OMA.S_oeis_a025486.main := by
  intro n hn
  obtain ⟨t,ht,c,s⟩ := pairMin n hn
  rw [readMin c,readMin s]
  omega

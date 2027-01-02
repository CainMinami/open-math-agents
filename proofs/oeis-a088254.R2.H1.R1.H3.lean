import OMAReductions.R_oeis_a088254_R2_H1_R1
import Mathlib

/-!
If there is no prime triple, assign to each input a composite prime
power and its exponent. Recording also the quotient of the input by K
gives at most three inputs for each label.
-/

open Finset

private theorem higher {m M : ℕ} (hm : IsPrimePow m) (low : ¬ m.Prime) (top : m ≤ M) :
    ∃ e : ℕ, 2 ≤ e ∧ e ≤ Nat.log 2 M ∧ ∃ u : ℕ, u^e = m := by
  obtain ⟨u,e,hu,he,rfl⟩ := (isPrimePow_nat_iff m).mp hm
  have ne : e ≠ 1 := by intro hh; apply low; rwa [hh,pow_one]
  exact ⟨e,by omega,Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left hu.two_le _).trans top),u,rfl⟩

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a088254_R2_H1_R1.H3 := by
  intro K h a b c hk bound S sub hits many
  by_contra no
  let M := (2*K^8)^3+a*(2*K^8)^2+b*(2*K^8)+c+h
  let F (n i : ℕ) := if i = 0 then n else if i = 1 then n+h else (n^3+a*n^2+b*n+c)
  have bad (n : ℕ) (mem : n ∈ S) :
      ∃ v : ℕ × ℕ, v.1 < 3 ∧ 2 ≤ v.2 ∧ v.2 ≤ Nat.log 2 M ∧
        ∃ u : ℕ, u^v.2 = F n v.1 := by
    have hi := (mem_Icc.mp (sub mem)).2
    have up : n^3+a*n^2+b*n+c+h ≤ M := by unfold M; gcongr
    have hn : n ≤ n^3 := Nat.le_self_pow (by decide) n
    obtain ⟨hnp,hhp,hcp⟩ := hits n mem
    by_cases z : n.Prime
    · by_cases o : (n+h).Prime
      · have neq : ¬ (n^3+a*n^2+b*n+c).Prime := fun q => no ⟨n,mem,z,o,q⟩
        obtain ⟨e,he⟩ := higher hcp neq (by omega : n^3+a*n^2+b*n+c ≤ M)
        exact ⟨(2,e),by norm_num,he⟩
      · obtain ⟨e,he⟩ := higher hhp o (by omega : n+h ≤ M)
        exact ⟨(1,e),by norm_num,he⟩
    · obtain ⟨e,he⟩ := higher hnp z (by omega : n ≤ M)
      exact ⟨(0,e),by norm_num,he⟩
  choose! v hv using bad
  let f (n : ℕ) := ((v n).1,(v n).2,n/K)
  let U := range 3 ×ˢ range (Nat.log 2 M + 1) ×ˢ range (2*K^7+1)
  have kp : 0 < K := by omega
  have maps (n : ℕ) (mem : n ∈ S) : f n ∈ U := by
    obtain ⟨hi,_,he,_⟩ := hv n mem
    have block : n / K ≤ 2*K^7 :=
      Nat.div_le_of_le_mul ((mem_Icc.mp (sub mem)).2.trans_eq (by ring))
    simp only [f,U,mem_product,mem_range]
    exact ⟨hi,by omega,by omega⟩
  have card : U.card * 3 < S.card := by
    simp only [U,card_product,card_range]
    change 9*(Nat.log 2 M + 1)*(2*K^7+1) < S.card at many
    nlinarith only [many]
  obtain ⟨⟨i,e,j⟩,_,big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps card
  let T := S.filter (fun n => f n = (i,e,j))
  have info (n : ℕ) (mem : n ∈ T) : n ∈ S ∧ (v n).1 = i ∧ (v n).2 = e ∧ n/K = j := by
    simpa only [T,mem_filter,f,Prod.mk.injEq] using mem
  obtain ⟨n,mem⟩ := card_pos.mp (show 0 < T.card by exact lt_trans (by decide : 0 < 3) big)
  obtain ⟨hs,_,ee,_⟩ := info n mem
  have he : 2 ≤ e := ee ▸ (hv n hs).2.1
  apply (not_le.mpr big)
  apply bound (max (K^8) (K*j)) (le_max_left _ _) i e he T
  · intro z hz
    obtain ⟨zS,_,_,eq⟩ := info z hz
    have lo := (mem_Icc.mp (sub zS)).1
    have re := Nat.mod_add_div z K
    rw [eq] at re
    have sm := Nat.mod_lt z kp
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro z hz
    obtain ⟨zS,hi,he',_⟩ := info z hz
    rw [← hi,← he']
    exact (hv z zS).2.2.2
